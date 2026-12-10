# The website's shell, `devshells.website' (website/.envrc, or
# `nix develop .#website'): Node.js, Biome and Python, and the site's
# commands. node_modules is linked from the store (node-modules.nix), one
# link per entry, so that the directory stays writable for Vite's and
# Astro's caches; website/.cache/node-modules roots it against the garbage
# collector.
#
# What the site reads from outside website/ is linked at website/.cache/:
#   - `repo': the repository's working tree, so that `dev' shows the
#     README, the bibliography and the Lean sources as they are now;
#   - `lean-docs': doc-gen4's output, ../.lake/build/doc, linked by `dev'
#     and `build' when it exists (the root shell's `docs' builds it). Without
#     it the site builds, with placeholders for the API documentation.
#
# PRJ_ROOT is the repository root: devshell sets it to the directory the
# shell is entered from, which under direnv is website/, so it is first
# corrected to the nearest directory up that holds flake.nix.
{
  perSystem =
    {
      config,
      lib,
      pkgs,
      ...
    }:
    let
      nodeModules = "${config.packages.website-node-modules}/node_modules";

      # Links website/.cache/lean-docs to the API docs if they are built,
      # and removes a stale link otherwise.
      linkDocs = ''
        docs="$PRJ_ROOT/.lake/build/doc"
        if [ -e "$docs/declarations/declaration-data.bmp" ]; then
          ln -sfn "$docs" "$PRJ_ROOT/website/.cache/lean-docs"
        else
          rm -f "$PRJ_ROOT/website/.cache/lean-docs"
          echo "no API docs at .lake/build/doc (run \`docs' in the root shell): building without them" >&2
        fi
      '';
    in
    {
      devshells.website = {
        devshell.name = "revmat-website";
        devshell.packages = [
          config.website.nodejs
          pkgs.biome
          pkgs.python3
        ];

        env = lib.mkBefore [
          {
            name = "PRJ_ROOT";
            eval = ''"$(d=$PRJ_ROOT; while [ "$d" != / ] && [ ! -e "$d/flake.nix" ]; do d=''${d%/*}; d=''${d:-/}; done; if [ -e "$d/flake.nix" ]; then echo "$d"; else echo "$PRJ_ROOT"; fi)"'';
          }
          {
            name = "PATH";
            prefix = "${nodeModules}/.bin";
          }
          {
            name = "ASTRO_TELEMETRY_DISABLED";
            value = "1";
          }
        ];

        # The release-age gate's waiver (website/README.md §5.7) ends on
        # 2027-01-15: from then, while website/.npmrc still has its `before='
        # line, every entry says so, until that line and this warning are
        # deleted.
        devshell.startup.age-gate-waiver.text = ''
          if [ "$(date -u +%Y%m%d)" -ge 20270115 ] && grep -q '^before=' "$PRJ_ROOT/website/.npmrc" 2>/dev/null; then
            echo "warning: the release-age gate's waiver ended on 2027-01-15, but website/.npmrc still has its before= line." >&2
            echo "  Delete it, this warning (modules/website/shell.nix) and website/README.md §5.7," >&2
            echo "  and commit that as restoring the regular 14-day gate." >&2
          fi
        '';

        devshell.startup.website-links.text = ''
          site="$PRJ_ROOT/website"
          nm="$site/node_modules"
          mkdir -p "$nm" "$site/.cache"
          nix-store --add-root "$site/.cache/node-modules" --realise ${config.packages.website-node-modules} >/dev/null \
            || echo "could not root node_modules at website/.cache/node-modules" >&2
          ln -sfn "$PRJ_ROOT" "$site/.cache/repo"
          for entry in ${nodeModules}/* ${nodeModules}/.[!.]*; do
            [ -e "$entry" ] || continue
            link="$nm/''${entry##*/}"
            if [ -e "$link" ] && [ ! -L "$link" ]; then
              echo "website/node_modules/''${entry##*/} is not a link into the store; leaving it alone" >&2
              continue
            fi
            ln -sfn "$entry" "$link"
          done
          for link in "$nm"/* "$nm"/.[!.]*; do
            [ -L "$link" ] || continue
            case "$(readlink "$link")" in
              ${nodeModules}/*) ;;
              ${builtins.storeDir}/*) rm "$link" ;;
            esac
          done
        '';

        commands = [
          {
            category = "website";
            name = "dev";
            help = "astro dev: the site on http://localhost:4321 with hot reload, with the API docs if built";
            command = ''
              ${linkDocs}
              cd "$PRJ_ROOT/website" && exec astro dev --ignore-lock "$@"
            '';
          }
          {
            category = "website";
            name = "build";
            help = "astro build into website/dist, with the API docs if built (BASE_PATH, REQUIRE_LEAN_DOCS=1 as in CI)";
            command = ''
              set -e
              ${linkDocs}
              cd "$PRJ_ROOT/website" && exec astro build "$@"
            '';
          }
          {
            category = "website";
            name = "preview";
            help = "Serve website/dist as GitHub Pages will, under /revmat/ with the API docs in the site's look at /revmat/docs/, on http://localhost:8000/revmat/ (build with BASE_PATH=/revmat/ first)";
            # The API docs are linked entry by entry, as the site is, but
            # for the themed stylesheet and its fonts, which are written into
            # the preview, so that doc-gen4's output stays as Lake wrote it.
            command = ''
              set -e
              root="$PRJ_ROOT/website/.cache/preview"
              rm -rf "$root"
              mkdir -p "$root"
              mkdir "$root/revmat"
              for entry in "$PRJ_ROOT/website/dist"/* "$PRJ_ROOT/website/dist"/.[!.]*; do
                [ -e "$entry" ] && ln -s "$entry" "$root/revmat/''${entry##*/}"
              done
              docs="$PRJ_ROOT/.lake/build/doc"
              if [ -e "$docs" ]; then
                mkdir "$root/revmat/docs"
                for entry in "$docs"/*; do
                  case "''${entry##*/}" in
                    style.css | fonts) ;;
                    *) ln -s "$entry" "$root/revmat/docs/''${entry##*/}" ;;
                  esac
                done
                python3 "$PRJ_ROOT/website/scripts/docs_theme.py" "$docs" "$root/revmat/docs"
              fi
              exec python3 -m http.server -d "$root" "''${1:-8000}"
            '';
          }
          {
            category = "website";
            name = "tests";
            help = "vitest: the site's unit tests (a file or -t NAME narrows them)";
            command = ''cd "$PRJ_ROOT/website" && exec vitest run "$@"'';
          }
          {
            category = "website";
            name = "lint";
            help = "biome lint, then astro check (TypeScript over .ts and .astro)";
            command = ''cd "$PRJ_ROOT/website" && biome lint --error-on-warnings && astro check'';
          }
          {
            category = "website";
            name = "check-site";
            help = "tests, lint, then the policy check (_checks/csp.py) over website/dist";
            command = ''
              set -e
              cd "$PRJ_ROOT/website"
              vitest run
              biome lint --error-on-warnings
              astro check
              python3 "$PRJ_ROOT/modules/website/_checks/csp.py" dist
            '';
          }
        ];
      };
    };
}
