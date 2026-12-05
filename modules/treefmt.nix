# One formatter per file type in the tree, all behind `nix fmt' and the
# `treefmt' flake check treefmt-nix adds by itself.
#
# The Lean sources have no formatter (devshell.nix says why), and
# lake-manifest.json is Lake's to write -- no JSON formatter, so it is left
# alone. The GitHub workflows are left as `lake new' generates them.
{ inputs, ... }:
{
  imports = [ inputs.treefmt-nix.flakeModule ];

  perSystem =
    { config, ... }:
    {
      treefmt = {
        programs = {
          nixfmt.enable = true;

          # lakefile.toml
          taplo.enable = true;
        };

        # Lake's build tree holds every dependency's sources -- their TOML files
        # included -- and treefmt walks the whole directory when it is not a git
        # tree (or the files are not ignored); .direnv is nix-direnv's. Both are
        # gitignored too, but that alone only helps inside a repository.
        settings.global.excludes = [
          ".lake/**"
          ".direnv/**"
        ];
      };

      # treefmt itself on the shell's PATH, configured exactly as `nix fmt'
      # is: an editor formats a buffer the way `nix fmt' would with
      # `treefmt --stdin FILE' (Emacs does on save), and a bare `treefmt'
      # formats the tree without evaluating the flake again.
      devshells.default.devshell.packages = [ config.treefmt.build.wrapper ];
    };
}
