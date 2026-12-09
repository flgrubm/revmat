# The website as static files: `nix build .#website' runs `astro build' in
# the sandbox and puts the output at result/: plain HTML and CSS, every page
# at <route>/index.html, a Content-Security-Policy in each page's <meta> and
# in `_headers', both with the hashes of the page's inline code.
#
# This build has no API documentation: doc-gen4's output needs Lake and
# Mathlib's cache, which the sandbox cannot fetch (devshell.nix, `docs').
# So it shows what a fresh clone shows: links into the API docs keep their
# words, and quoted declarations are placeholders saying the docs are not
# built. It is the flake check `website-site'; the site that is deployed is
# built by the workflow (.github/workflows/site.yml) in the website shell,
# with the docs linked at website/.cache/lean-docs and REQUIRE_LEAN_DOCS=1.
#
# BASE_PATH (starting and ending with `/') becomes Astro's `base': here
# `/revmat/', where GitHub Pages serves the project.
#
# The site reads a few of the repository's files, linked at
# website/.cache/repo (`website.links'): the README (its Lean code, on the
# front page), the bibliography and the Lean sources (the snippets the pages
# quote, and the characters the code font must cover). `repoFiles' is
# exactly those, so an edit elsewhere does not rebuild the site.
{
  perSystem =
    { config, lib, ... }:
    let
      repoFiles = lib.fileset.toSource {
        root = ../..;
        fileset = lib.fileset.unions [
          ../../README.md
          ../../docs/references.bib
          ../../ReverseMath.lean
          ../../ReverseMathTest.lean
          (lib.fileset.fileFilter (f: f.hasExt "lean") ../../ReverseMath)
        ];
      };
    in
    {
      options.website.links = lib.mkOption {
        type = lib.types.attrsOf lib.types.package;
        readOnly = true;
        description = ''
          What the site build reads from outside website/, by its path under
          website/.cache/: `repo`, the repository's files it shows. The dev
          shell links the working tree there instead.
        '';
      };

      config = {
        website.links.repo = repoFiles;

        packages.website = config.website.npmTask {
          name = "site";
          script = "npm run build";
          installPhase = "cp -r dist $out";
          env.BASE_PATH = "/revmat/";
        };
      };
    };
}
