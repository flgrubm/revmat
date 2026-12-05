# What `nix flake check' covers beyond the `treefmt' check treefmt-nix adds
# on its own: only the nix side. The Lean side is Lake's -- Mathlib's oleans
# are downloaded by `lake exe cache get', which needs the network the
# sandbox denies, and building Mathlib from source instead runs for hours --
# so `lake build', `lake test' and `lake lint' happen in the shell, where the
# `check' command chains them in front of `nix flake check'.
{
  perSystem =
    { lib, pkgs, ... }:
    let
      # Every .nix file in the repo, rooted at the flake so deadnix reports
      # repo-relative paths.
      nixSources = lib.fileset.toSource {
        root = ../.;
        fileset = lib.fileset.unions [
          (lib.fileset.fileFilter (file: file.hasExt "nix") ./.)
          ../flake.nix
        ];
      };
    in
    {
      checks.deadnix = pkgs.runCommand "check-deadnix" { nativeBuildInputs = [ pkgs.deadnix ]; } ''
        cd ${nixSources}
        deadnix --fail .
        touch $out
      '';
    };
}
