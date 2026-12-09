# The website's checks, each named `website-<what>', so that `nix flake
# check' runs them with the repository's own (checks.nix). Each is also a
# target of its own: `nix build --no-link .#checks.x86_64-linux.website-<what>'.
#
#   site       the site builds without the API docs (site.nix), as from a
#              fresh clone: the docs' links keep their words, quoted
#              declarations are placeholders
#   unit       Vitest: the site's logic (website/src/**/*.test.ts) against
#              fixtures and the repository's files as the build reads them
#              (.cache/repo), among them that the code font covers every
#              character of the Lean sources
#   typecheck  astro check: TypeScript over .ts and .astro
#   lint       biome lint, from website/biome.json, over every file the
#              shell's `lint' lints
#   csp        the built site: each page carries one Content-Security-Policy
#              <meta>, first in its <head>, strict, covering every inline
#              script and style of the page by a hash recomputed here; no
#              `style' attribute anywhere; `_headers' gives the same policy
#              with every page's hashes (_checks/csp.py)
{
  perSystem =
    {
      config,
      lib,
      pkgs,
      ...
    }:
    let
      inherit (config.website) fileSets npmTask;

      unitSources = lib.fileset.unions [
        fileSets.npm
        ../../website/src
        ../../website/public
        ../../website/astro.config.ts
      ];

      # What biome lints in the shell: the website's files of the kinds it
      # reads, but the lock (biome.json ignores it).
      biomeSources = lib.fileset.toSource {
        root = ../../website;
        fileset = lib.fileset.difference (lib.fileset.fileFilter (
          f:
          lib.any f.hasExt [
            "ts"
            "js"
            "mjs"
            "json"
            "css"
            "astro"
          ]
        ) ../../website) ../../website/package-lock.json;
      };
    in
    {
      checks = {
        website-site = config.packages.website;

        website-unit = npmTask {
          name = "unit";
          script = "npm test";
          sources = unitSources;
          files = [ ../../website/vitest.config.ts ];
        };

        website-typecheck = npmTask {
          name = "typecheck";
          script = "npm run typecheck";
          sources = lib.fileset.unions [
            fileSets.site
            unitSources
            ../../website/vitest.config.ts
          ];
        };

        website-lint = pkgs.runCommand "check-website-lint" { nativeBuildInputs = [ pkgs.biome ]; } ''
          cd ${biomeSources}
          biome lint --error-on-warnings
          touch $out
        '';

        website-csp = pkgs.runCommand "check-website-csp" { nativeBuildInputs = [ pkgs.python3 ]; } ''
          python3 ${./_checks/csp.py} ${config.packages.website}
          touch $out
        '';
      };
    };
}
