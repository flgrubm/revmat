# The development shell (`numtide/devshell'), entered automatically by direnv
# through .envrc, or by hand with `nix develop'. `menu' lists the commands.
#
# The toolchain itself comes from toolchain.nix (elan). Building is Lake's
# job here, not nix's -- Mathlib's and Foundation's build artifacts are
# downloaded by `cache', not compiled -- so `check' runs Lake's three verbs
# before `nix flake check'.
# The language server is `lean --server', which editors start through
# `lake serve' from PATH (VS Code's lean4 extension, Emacs' lean4-mode,
# ...); it resolves imports from the .lake artifacts, so `cache' and
# `lake build' come before opening a file that imports Mathlib.
#
# There is deliberately no Lean formatter: the Lean FRO's own is on its
# roadmap (September 2026 -- February 2027) but not shipped, and none of the
# interim third-party ones is in nixpkgs. treefmt.nix formats everything
# around the Lean sources.
{ inputs, ... }:
{
  imports = [ inputs.devshell.flakeModule ];

  perSystem = {
    devshells.default = {
      commands = [
        {
          name = "up";
          help = "Update this flake and commit the lock file (jj)";
          # `nix flake update --commit-lock-file' makes a *git* commit, which
          # bypasses jj (no GPG signing, tangles the colocated working copy).
          # Do the update jj-natively instead, reproducing nix's commit
          # message. Same script as in ~/Projects/own/flake.
          command = ''
            set -eu

            # Isolate the lock update in its own jj change when the working
            # copy already holds work, so flake.lock never lands on
            # unrelated edits.
            isolated=0
            if [ -n "$(jj diff -r @ --name-only)" ] || \
               [ -n "$(jj log --no-graph -r @ -T description)" ]; then
              jj new
              isolated=1
            fi

            # nix prints its update summary to stderr; those bullet lines
            # are exactly the body `nix flake update --commit-lock-file'
            # writes.
            err=$(mktemp)
            trap 'rm -f "$err"' EXIT

            if ! nix flake update 2>"$err"; then
              cat "$err" >&2
              if [ "$isolated" = 1 ]; then jj abandon; fi
              exit 1
            fi
            cat "$err" >&2

            if [ -z "$(jj diff -r @ --name-only)" ]; then
              echo "flake.lock is already up to date; nothing to commit."
              if [ "$isolated" = 1 ]; then jj abandon; fi
              exit 0
            fi

            updates=$(awk '/^•/{p=1} p' "$err")
            if [ -n "$updates" ]; then
              msg="flake.lock: Update

            Flake lock file updates:

            $updates"
            else
              msg="flake.lock: Update"
            fi

            jj commit -m "$msg"
          '';
        }
        {
          name = "cache";
          help = "Download Mathlib's and Foundation's prebuilt build artifacts for the pinned revisions";
          # Mathlib through its own `cache' executable; Foundation through
          # Lake's built-in artifact cache and the service lake-cache.toml
          # names. Lake then unpacks Foundation's modules on `lake build'
          # instead of compiling them.
          command = ''
            set -e
            lake exe cache get
            LAKE_CONFIG=lake-cache.toml lake cache get \
              --service ffl --max-revs=100 \
              --repo FormalizedFormalLogic/Foundation --package Foundation
          '';
        }
        {
          name = "docs";
          help = "Build the HTML API docs with doc-gen4 into .lake/build/doc";
          # doc-gen4 is in the workspace because Foundation requires it. It
          # cannot skip dependencies: the site covers ReverseMath plus
          # everything it imports (Foundation, Mathlib, Lean core), about
          # 3900 pages and 370 MB; the first run takes minutes. Its parallel
          # doc-gen4 processes can run out of memory next to other builds;
          # rerunning resumes where it stopped. DISABLE_EQUATIONS=1 skips the
          # pages' "Equations" sections, which cost much time and memory.
          # Open the result through a web server, not file://:
          # `python3 -m http.server -d .lake/build/doc'.
          command = ''
            DISABLE_EQUATIONS=1 lake build ReverseMath:docs
          '';
        }
        {
          name = "check";
          help = "lake build, test and lint, then nix flake check (deadnix, formatter check)";
          command = ''
            set -e
            lake build
            lake test
            lake lint
            nix flake check
          '';
        }
      ];
    };
  };
}
