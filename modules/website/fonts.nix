# `nix run .#website-fonts' subsets the website's faces into
# website/src/fonts/ (website/scripts/fonts.py says how and which
# characters) and writes their advance widths, which the figures measure
# their labels with, to website/src/fonts/metrics.json. Run it by hand when
# a face changes or the text needs a character outside the subsets (the unit
# tests say so for the Lean sources); its output is committed, so neither the
# site build nor the shell needs fontTools.
#
# The faces come from nixpkgs, all under the SIL Open Font License 1.1:
# `stix-two' (STIX Two Text, the prose and headings, its variable fonts;
# STIX Two Math, the formulas) and `julia-mono' (JuliaMono, the Lean code:
# it covers every symbol Lean and Mathlib write). The licence text is
# JuliaMono's own LICENSE, and for STIX Two, whose release carries no licence
# file, the same OFL text under STIX Two's copyright line (the one its fonts'
# name table gives).
{
  perSystem =
    { pkgs, ... }:
    {
      packages.website-fonts = pkgs.writeShellApplication {
        name = "website-fonts";
        runtimeInputs = [
          (pkgs.python3.withPackages (ps: [
            ps.fonttools
            ps.brotli # fontTools writes WOFF2 through it
          ]))
        ];
        text = ''
          root="''${PRJ_ROOT:-$(pwd)}"
          while [ "$root" != / ] && [ ! -e "$root/flake.nix" ]; do root=$(dirname "$root"); done
          python3 "$root/website/scripts/fonts.py" \
            ${pkgs.stix-two}/share/fonts/truetype \
            ${pkgs.julia-mono}/share/fonts/truetype \
            "$root" \
            "$root/website/src/fonts"
          install -m 644 ${pkgs.julia-mono.src}/LICENSE "$root/website/src/fonts/JuliaMono-OFL.txt"
          {
            echo "Copyright 2001-2021 The STIX Fonts Project Authors (https://github.com/stipub/stixfonts)"
            tail -n +3 ${pkgs.julia-mono.src}/LICENSE
          } > "$root/website/src/fonts/STIX-Two-OFL.txt"
        '';
      };
    };
}
