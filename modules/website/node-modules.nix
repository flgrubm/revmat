# The website's node_modules, built by nix from website/package-lock.json,
# and `website.npmTask', which runs an npm script against them in the
# sandbox. npm only resolves (website/.npmrc sets package-lock-only and the
# release-age gate); nixpkgs' importNpmLock installs from the integrity
# hashes in the lock, so a change of the lock is the whole of a dependency
# change, with no hash of nix's own to keep in step.
#
# Packages for another platform are dropped before fetching (the lock lists
# every prebuilt binary of esbuild, rolldown, lightningcss and Tailwind's
# oxide); without `resolved' an entry is not fetched, and npm skips an
# optional package for another platform without needing it.
#
# `npmTask' copies `sources' (a fileset under website/, the site's unless a
# check reads less) and links what the site reads from outside its
# directory at .cache/<name>, as the dev shell does (shell.nix):
# `website.links' (site.nix).
{
  perSystem =
    {
      config,
      lib,
      pkgs,
      ...
    }:
    let
      inherit (pkgs.stdenv) hostPlatform;
      cfg = config.website;

      package = lib.importJSON ../../website/package.json;
      lock = lib.importJSON ../../website/package-lock.json;

      npmPlatform = {
        os =
          {
            linux = "linux";
            darwin = "darwin";
          }
          .${hostPlatform.parsed.kernel.name};
        cpu =
          {
            x86_64 = "x64";
            aarch64 = "arm64";
          }
          .${hostPlatform.parsed.cpu.name};
        libc = if hostPlatform.isMusl then "musl" else "glibc";
      };

      admits =
        field: module:
        let
          spec = module.${field} or [ ];
          value = npmPlatform.${field};
          denied = map (lib.removePrefix "!") (builtins.filter (lib.hasPrefix "!") spec);
          allowed = builtins.filter (e: !lib.hasPrefix "!" e) spec;
        in
        !(builtins.elem value denied) && (allowed == [ ] || builtins.elem value allowed);

      foreign =
        module:
        (module.optional or false)
        && !(builtins.all (field: admits field module) [
          "os"
          "cpu"
          "libc"
        ]);

      packageLock = lock // {
        packages = lib.mapAttrs (
          _: module:
          if foreign module then
            removeAttrs module [
              "resolved"
              "integrity"
            ]
          else
            module
        ) lock.packages;
      };

      fileSets = rec {
        npm = lib.fileset.unions [
          ../../website/package.json
          ../../website/package-lock.json
          ../../website/tsconfig.json
        ];
        # The site build: its sources but their tests and test fixtures,
        # and the public files.
        site = lib.fileset.unions [
          npm
          ../../website/astro.config.ts
          (lib.fileset.difference ../../website/src (
            lib.fileset.unions [
              (lib.fileset.fileFilter (f: lib.hasSuffix ".test.ts" f.name) ../../website/src)
              ../../website/src/lib/__fixtures__
            ]
          ))
          ../../website/public
        ];
      };
    in
    {
      options.website = {
        nodejs = lib.mkOption {
          type = lib.types.package;
          default = pkgs.nodejs_24;
          defaultText = lib.literalExpression "pkgs.nodejs_24";
          description = "The Node.js that builds and serves the website (Node 24 LTS, stack-spec §2).";
        };

        fileSets = lib.mkOption {
          type = lib.types.lazyAttrsOf lib.types.raw;
          readOnly = true;
          default = fileSets;
          description = "The website's files by who reads them, as `lib.fileset` values: `npm` and `site`.";
        };

        npmTask = lib.mkOption {
          type = lib.types.functionTo lib.types.package;
          readOnly = true;
          description = ''
            `{ name, script, sources ? fileSets.site, files ? [ ], installPhase ? "touch $out", nativeBuildInputs ? [ ], env ? { } }`
            to a derivation that runs `script` in a copy of `sources` plus
            `files`, with node_modules linked from `packages.website-node-modules`
            and every `website.links` entry at .cache/<name>.
          '';
        };
      };

      config = {
        packages.website-node-modules = pkgs.importNpmLock.buildNodeModules {
          inherit package packageLock;
          inherit (cfg) nodejs;
        };

        website.npmTask =
          {
            name,
            script,
            sources ? fileSets.site,
            files ? [ ],
            installPhase ? "touch $out",
            nativeBuildInputs ? [ ],
            env ? { },
          }:
          pkgs.stdenvNoCC.mkDerivation {
            pname = "${package.name}-${name}";
            inherit (package) version;
            src = lib.fileset.toSource {
              root = ../../website;
              fileset = lib.fileset.unions ([ sources ] ++ files);
            };

            nativeBuildInputs = [
              cfg.nodejs
              pkgs.importNpmLock.hooks.linkNodeModulesHook
            ]
            ++ nativeBuildInputs;
            npmDeps = config.packages.website-node-modules;

            env = {
              ASTRO_TELEMETRY_DISABLED = "1";
            }
            // env;

            buildPhase = ''
              runHook preBuild
              ${lib.concatMapAttrsStringSep "\n" (name: dir: ''
                mkdir -p "$(dirname .cache/${name})"
                ln -s ${dir} .cache/${name}
              '') cfg.links}
              ${script}
              runHook postBuild
            '';

            installPhase = ''
              runHook preInstall
              ${installPhase}
              runHook postInstall
            '';
          };
      };
    };
}
