# reverse-math

A Lean 4 library for reverse mathematics in second-order arithmetic: proving that a theorem
holds at a given axiom level (`RCA₀`, `WKL₀`, `ACA₀`, …) and proving non-implications by
countermodels, written the way they are written on paper. It is built on the
[Foundation](https://github.com/FormalizedFormalLogic/Foundation) library's syntax and
semantics of second-order arithmetic and reuses its first-order arithmetic (`𝗜𝚺₁`, coding of
sequences) inside every model of `RCA₀`.

```lean
import ReverseMath

open ReverseMath FFL FFL.FirstOrder.Arithmetic

variable {𝔐 : Model} [RCA₀ 𝔐] {X Y : Set 𝔐.N}

-- Δ⁰₁ comprehension inside an arbitrary (possibly nonstandard) model of RCA₀:
-- that the defining formula is Σ⁰₁ and Π⁰₁ is found by `rm_definability`.
example (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : {x | x ∈ X ∧ x + 1 ∉ Y} ∈ 𝔐.sets :=
  RCA₀.setOf_mem

-- Σ⁰₁ induction, with the same automation.
example (hX : X ∈ 𝔐.sets) (h0 : ∃ y, 0 + y ∈ X)
    (hs : ∀ x, (∃ y, x + y ∈ X) → ∃ y, x + 1 + y ∈ X) (x : 𝔐.N) : ∃ y, x + y ∈ X :=
  RCA₀.induction (P := fun x ↦ ∃ y, x + y ∈ X) h0 hs x

-- A separation: the ω-model of computable sets satisfies RCA₀ but not ACA.
example : ¬(RCA₀ ⊨ₛ ACA) := not_rca₀_entails_aca
```

`DESIGN.md` records the design decisions and the research behind them: the strategies
considered (deep embedding, shallow ω-models, semantic consequence over Henkin models),
related projects, why this is a separate library on top of Foundation rather than part of it,
and the roadmap. `ReverseMath/Examples/Tutorial.lean` is a worked introduction.

## How it works

A `Model` is a Henkin structure for second-order arithmetic: a type of numbers `𝔐.N` with
`0 1 + · <` and a collection `𝔐.sets : Set (Set 𝔐.N)`. Subsystems are typeclasses on models
(`RCA₀ 𝔐`, `ACA₀ 𝔐`, `WKL₀ 𝔐`, `Pi11CA₀ 𝔐`, `Z₂ 𝔐`), each scheme stated with
`𝔐.Definable c P`: the predicate `P` is defined by a formula of class `c` (`𝚺⁰ 1`, `𝚷⁰ 2`,
`.arith`, `𝚷¹ 1`, …) of Foundation's second-order language, with parameters from the model.
`T ⊨ₛ P` says `P` holds in every model of `T`. When `P` expresses an `L₂` sentence, this is
provability in `T` by the completeness theorem, which is not formalized here.

- **Proving in a subsystem.** Assume `[RCA₀ 𝔐]` and argue in Lean. The toolkit
  (`ReverseMath/RCA0/Basic.lean`) provides induction and the least number principle for
  `Σ⁰₁` and `Π⁰₁` predicates, `Σ⁰₁` bounding, and closure of `𝔐.sets` under Boolean
  operations, each taking its definability side condition as an `autoParam` discharged by
  `rm_definability` (an Aesop rule set over the closure lemmas of
  `ReverseMath/Model/Definable.lean`). Every model of `RCA₀` is an instance of
  `𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁`, so Foundation's `𝗜𝚺₁` library (pairing, exponentiation, finite
  sequences) applies to `𝔐.N` directly, and its `definability` tactic's results transfer
  through `Definable.of_firstOrder`.
- **Countermodels.** `Model.omega 𝓢` is the ω-model with second-order part `𝓢`; for it the
  subsystems reduce to closure properties of `𝓢` (`rca₀_omega_iff`, `aca₀_omega_iff`).
  `Model.REC` (computable sets) is a model of `RCA₀` and not of `ACA₀`; `Model.full` is a model
  of `Z₂`.

| module | contents |
|---|---|
| `Syntax/Hierarchy` | the arithmetical and analytical hierarchies on Foundation's `L₂` formulas |
| `Model/Basic` | `Model`, evaluation of formulas, simp lemmas for `Realize` |
| `Model/Definable` | `Definable`, closure lemmas, the `rm_definability` tactic |
| `Model/FirstOrder` | first-order formulas inside `L₂`; models of `RCA₀` are models of `𝗜𝚺₁` |
| `Theories/Basic` | the schemes, the subsystems as classes, `⊨ₛ` |
| `RCA0/Basic` | the `RCA₀` toolkit |
| `Principles/WKL` | trees, paths, weak König's lemma, `WKL₀` |
| `OmegaModel/Basic`, `OmegaModel/Computable` | ω-models, `REC`, the separation of `RCA₀` from `ACA₀` |
| `Examples/Tutorial` | worked examples |

## Status

Everything listed is proved, with no `sorry`. The headline results depend only on Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). About 2.6k lines.

- **Formula classes.** The generalized arithmetical hierarchy and the analytical hierarchy on
  Foundation's `L₂` formulas. Lemmas: negation, monotonicity, preservation under substitution.
- **Definability.** Closure under connectives, bounded and unbounded quantifiers and
  substitution of terms. `rm_definability` closes every side condition in the tests and the
  tutorial.
- **`RCA₀`.** Induction, strong induction and the least number principle for `Σ⁰₁` and `Π⁰₁`
  predicates; `Σ⁰₁` bounding; `Δ⁰₁` comprehension; Boolean closure of the sets; joins.
- **First-order bridge.** The embedding of Foundation's first-order formulas preserves truth and
  level. Every model of `RCA₀` is a model of `𝗜𝚺₁`.
- **`WKL₀`.** Binary trees and paths coded with Foundation's finite sequences; every model of `ACA₀` satisfies `WKL`
  through the leftmost path; the full ω-model satisfies `WKL₀`.
- **ω-models.** `RCA₀` and `ACA₀` as closure conditions; the full model satisfies `Z₂`;
  `REC ⊨ RCA₀` and `REC ⊭ ACA₀`, hence `¬(RCA₀ ⊨ₛ ACA)`.

Not yet done (`DESIGN.md` has the roadmap):
- a formal link between `⊨ₛ` and Foundation's derivability: Foundation has no soundness or
  completeness theorem for second-order logic yet;
- `REC ⊭ WKL`;
- `ATR₀`;
- closure lemmas for the analytical hierarchy;
- codings of reals and countable structures;
- the classical equivalences.

## Usage

Enter the devshell, automatically through [`direnv`](https://direnv.net/) (`direnv allow`
once) or by hand with `nix develop`. Then:

```sh
cache        # download Mathlib's and Foundation's build artifacts (first thing after cloning)
lake build   # the library
lake test    # ReverseMathTest.lean: the examples above and more must keep elaborating
check        # lake build, test, lint, then nix flake check
```

`menu` lists the shell's commands; `up` updates the flake inputs and commits `flake.lock`
with jj. Editors start the language server through `lake serve` on `PATH`; run `cache` and
`lake build` before opening a file.

### Dependencies and toolchain

Foundation has no release tags: it is pinned to a commit in `lakefile.toml`, and Mathlib and
the Lean toolchain follow whatever Foundation pins. To move it, edit `rev`, then

```sh
lake update Foundation   # rewrites lake-manifest.json and lean-toolchain
cache
lake build
```

`cache` fetches Mathlib's oleans with `lake exe cache get` and Foundation's artifacts from
Foundation's own cache service, named in `lake-cache.toml`, so neither is compiled locally.
The toolchain is managed by [elan](https://github.com/leanprover/elan) from nixpkgs;
`modules/toolchain.nix` explains why the project builds with Lake in the shell rather than with
`nix build`.

### Layout of the flake

`flake.nix` is `mkFlake { inherit inputs; } (inputs.import-tree ./modules)`, the
[dendritic pattern](https://github.com/mightyiam/dendritic): every `.nix` file under `modules/`
configures one aspect of the flake and explains itself in its header comment (`toolchain`,
`devshell`, `treefmt`, `checks`, `systems`). `nix fmt` formats everything except the Lean
sources (there is no Lean formatter yet).

`.github/workflows/` runs CI (`lean-action`, with both caches, and `docgen-action`) and tags
releases when `lean-toolchain` changes. For a new GitHub repository: under **Settings →
Actions → General** allow GitHub Actions to create and approve pull requests, and under
**Settings → Pages** select "GitHub Actions" as the source.

### Version control and Claude Code

A `jj` repository colocated with Git. Nix sees only files in the Git tree, so run `jj st` after
creating a file and before `nix flake check`. `.claude/settings.json` registers the author's
`claude-jj-worktree` hook, which gives isolated Claude Code agents jj workspaces beside the
project (`../reverse-math-wt-NAME`) instead of git worktrees; `claude-jj-worktree prune` removes
the empty ones. On a machine without the command, delete `.claude/`.
