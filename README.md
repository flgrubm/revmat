# reverse_math

A Lean 4 project depending on [Mathlib](https://github.com/leanprover-community/mathlib4).
`ReverseMath.lean` is the library root, `ReverseMath/Basic.lean` its first module and
`ReverseMathTest.lean` the test driver `lake test` builds.

The toolchain is managed by [elan](https://github.com/leanprover/elan) from
nixpkgs: its `lean` and `lake` run — and on first use download into
`~/.elan` — the release named in `lean-toolchain`, which Lake keeps in step
with Mathlib. Mathlib itself is pinned to a release tag in `lakefile.toml`
and to an exact commit in `lake-manifest.json`; its compiled oleans come from
the community's cache (`lake exe cache get`), never from a local build.
`modules/toolchain.nix` explains why this project builds with Lake in the
shell rather than with `nix build`.

## Usage

Enter the devshell — automatically via [`direnv`](https://direnv.net/) (this
repo's `.envrc` runs `use flake`; `direnv allow` once), or manually with
`nix develop`. `menu` lists the shell's own commands:

- `cache` — `lake exe cache get`: download Mathlib's prebuilt oleans for the
  pinned revision. First thing after cloning, and after every `lake update`
  (which runs it by itself)
- `check` — `lake build`, `lake test`, `lake lint`, then `nix flake check`
  (`deadnix` over the nix files, formatting)
- `up` — update the flake (nixpkgs, devshell, …) and commit the resulting
  `flake.lock` with `jj`, reusing nix's own update summary as the message.
  This does not touch Mathlib; see below

Inside the shell, Lake works as anywhere else:

```sh
lake build            # compile the default target (`ReverseMath`)
lake test             # build the test driver (`ReverseMathTest`)
lake lint             # Batteries' `runLinter` over `ReverseMath` (the first run compiles it: ~1 min)
lake serve            # the language server, which editors start themselves
```

Editors talk to `lean --server` through `lake serve` on `PATH` — the VS Code
`lean4` extension, Emacs' `lean4-mode` and the others do this on their own —
and resolve imports from `.lake/`, so `cache` and `lake build` come before
opening a file that imports Mathlib. There is no Lean formatter: the Lean
FRO's own is on its roadmap but not shipped. `nix fmt` formats the rest of
the tree (`nixfmt`, `taplo`; see `modules/treefmt.nix`).

`lakefile.toml` enables Mathlib's standard linter set and style options
(`weak.linter.mathlibStandardSet`, `relaxedAutoImplicit = false`, …) the way
`lake new … math` does, so the build itself reports style issues; every
module therefore starts with an `import` block followed by a `/-! … -/`
module docstring.

## Layout

`flake.nix` is inputs plus one expression:
`mkFlake { inherit inputs; } (inputs.import-tree ./modules)` — the
[dendritic pattern](https://github.com/mightyiam/dendritic). Every `.nix` file
under `modules/` is discovered by
[`import-tree`](https://github.com/denful/import-tree) and configures one
aspect of the flake; no file is ever added to an imports list, and a path
segment starting with `_` is skipped. Each module explains itself in its
header comment:

| file | does |
|---|---|
| `modules/toolchain.nix` | elan in the shell, and why the toolchain is not a nix package here |
| `modules/devshell.nix` | the shell: the commands above |
| `modules/treefmt.nix` | one formatter per file type, behind `nix fmt` |
| `modules/checks.nix` | what `nix flake check` covers (the nix side only) |
| `modules/systems.nix` | the platforms the flake is instantiated for |

The Lean side is the standard `lake new reverse_math math` layout — `lakefile.toml`,
`lean-toolchain`, `lake-manifest.json`, `ReverseMath.lean` and `ReverseMath/` — plus the
`ReverseMathTest` library registered as `testDriver` and Batteries' `runLinter` as
`lintDriver`. `.github/workflows/` carries the three workflows `lake new`
generates: CI with `leanprover/lean-action` and `docgen-action`, the Mathlib
update action (manual trigger; uncomment the `schedule` to automate), and
`lean-release-tag`, which tags the repository whenever `lean-toolchain`
changes on the main branch. Delete what the project does not need; the
README section below is what `lake new` asks of a fresh GitHub repository.

## Updating Mathlib

Mathlib publishes a tag per Lean release (`v4.33.1`, `v4.34.0-rc1`, …) and
its oleans only match the toolchain they were built with, so the two move
together:

```sh
# edit rev = "v4.33.1" in lakefile.toml to the new tag, then
lake update mathlib   # rewrites lake-manifest.json *and* lean-toolchain, then fetches the cache
lake build
```

elan downloads the new toolchain the first time `lake` runs against the new
`lean-toolchain`; release candidates and nightlies work the same way. The
Mathlib wiki's
[Using mathlib4 as a dependency](https://github.com/leanprover-community/mathlib4/wiki/Using-mathlib4-as-a-dependency)
is the reference, and the `update.yml` workflow automates the same steps.

## GitHub configuration

To set up a new GitHub repository for the workflows `lake new` generated:

- Under the repository name, click **Settings**.
- In the **Actions** section of the sidebar, click "General", and check
  **Allow GitHub Actions to create and approve pull requests**.
- In the **Pages** section of the settings sidebar, select "GitHub Actions"
  in the **Source** dropdown.

## Version control

A `jj` repo colocated with Git; history is managed with `jj` (`jj st`,
`jj commit -m`, `jj log`). Git is only there so nix and remotes keep working —
note that nix sees only files in the Git tree, so `jj st` after creating a file
and before `nix flake check`.

## Claude Code

`.claude/settings.json` registers one hook for
[Claude Code](https://code.claude.com): `claude-jj-worktree`, a command the
author's NixOS configuration installs. When Claude Code isolates a sub-agent,
a session started in a worktree or a workflow agent, it makes a jj workspace
beside the project (`../<directory>-wt-NAME`) in place of a git worktree under
`.claude/worktrees/`, which jj would not see, so an agent's edits and commits
stay out of your working copy. Claude Code leaves the empty workspaces of
sub-agents behind; `claude-jj-worktree prune` removes them. The hook works
only in a jj repository: in a plain git repository, one shared with
collaborators, on a machine without the command or without Claude Code,
delete `.claude/`, and Claude Code makes its own git worktrees there.
