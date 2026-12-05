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

-- Functions of the model and primitive recursion: a factorial in every model of RCA₀.
example : ∃ f ∈ 𝔐.funs, f 0 = 1 ∧ ∀ n, f (n + 1) = (n + 1) * f n :=
  RCA₀.primrec 1 (g := fun n y ↦ (n + 1) * y)

-- A reversal (Simpson, Theorem III.7.2): over RCA₀, König's lemma is equivalent to ACA.
example : KL 𝔐 ↔ ACA 𝔐 := RCA₀.kl_iff_aca

-- Separations: the ω-model of computable sets satisfies RCA₀ but neither ACA nor WKL.
example : ¬(RCA₀ ⊨ₛ ACA) := not_rca₀_entails_aca
example : ¬(RCA₀ ⊨ₛ WKL₀) := not_rca₀_entails_wkl₀

-- An ω-model of WKL₀ without the halting set (cone avoidance): WKL₀ does not prove ACA.
example : ¬(WKL₀ ⊨ₛ ACA) := not_wkl₀_entails_aca

-- Arithmetical transfinite recursion along a well-ordering X (Simpson, §V.2): the operator
-- θ(n, Z) is a Lean function, uniformly arithmetical by `rm_definability`.
example {𝔐 : Model} [ATR₀ 𝔐] {X A : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hwo : Model.WO X)
    (hA : A ∈ 𝔐.sets) :
    ∃ Y ∈ 𝔐.sets, Model.IsHierarchy (fun Z n ↦ n ∈ A ∨ ∃ i m, ⟪i, ⟪m, n⟫⟫ ∈ Z) X Y :=
  ATR₀.exists_isHierarchy hX hwo
```

`DESIGN.md` records the design decisions and the research behind them: the strategies
considered (deep embedding, shallow ω-models, semantic consequence over Henkin models),
related projects, why this is a separate library on top of Foundation rather than part of it,
and the roadmap. `ReverseMath/Examples/Tutorial.lean` is a worked introduction.

## How it works

A `Model` is a Henkin structure for second-order arithmetic: a type of numbers `𝔐.N` with
`0 1 + · <` and a collection `𝔐.sets : Set (Set 𝔐.N)`. Subsystems are typeclasses on models
(`RCA₀ 𝔐`, `ACA₀ 𝔐`, `WKL₀ 𝔐`, `ATR₀ 𝔐`, `Pi11CA₀ 𝔐`, `Z₂ 𝔐`), each scheme stated with
`𝔐.Definable c P`: the predicate `P` is defined by a formula of class `c` (`𝚺⁰ 1`, `𝚷⁰ 2`,
`.arith`, `𝚷¹ 1`, …) of Foundation's second-order language, with parameters from the model.
`T ⊨ₛ P` says `P` holds in every model of `T`. When `P` expresses an `L₂` sentence, this is
provability in `T` by the completeness theorem, which is not formalized here.

- **Proving in a subsystem.** Assume `[RCA₀ 𝔐]` and argue in Lean. The toolkit
  (`ReverseMath/RCA0/Basic.lean`) provides induction and the least number principle for
  `Σ⁰₁` and `Π⁰₁` predicates, `Σ⁰₁` bounding, and closure of `𝔐.sets` under Boolean
  operations, each taking its definability side condition as an `autoParam` discharged by
  `rm_definability`. The tactic reads the formula from the outside in and applies, at each
  connective, quantifier or atom, the closure lemma of `ReverseMath/Model/Definable.lean` for
  it, so its cost grows linearly with the formula. Every model of `RCA₀` is an instance of
  `𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁`, so Foundation's `𝗜𝚺₁` library (pairing, exponentiation, finite
  sequences) applies to `𝔐.N` directly, and its `definability` tactic's results transfer
  through `Definable.of_firstOrder`.
- **Functions and coding.** A function of a model is a Lean function `f : 𝔐.N → 𝔐.N` whose
  graph is a set of the model, `f ∈ 𝔐.funs`; it is applied and rewritten as in Lean, and
  `rm_definability` treats `f x`, pairing `⟪x, y⟫` and Foundation's sequence operations
  (`lh`, `znth`, `s ⁀' x`) as definable function terms. `RCA₀.fun_mem` and `RCA₀.primrec`
  produce functions; trees are sets of Foundation's finite sequences.
- **Transfinite recursion.** A formula `θ(n, Z)` with a free set variable is a family
  `Θ : Set 𝔐.N → 𝔐.N → Prop` defined by one formula for every set `Z`
  (`𝔐.UDefinablePred c Θ`); `rm_definability` proves this from a Lean `fun Z n ↦ …`, with
  `t ∈ Z` as a new atom, and substitutes such families at sets defined from other sets.
  Countable orderings are sets of pairs (`Model.WO X`), and `Model.IsHierarchy Θ X Y` is
  Simpson's `H_θ(X, Y)`.
- **Reversals.** A principle is a `Prop` about a model (`KL 𝔐`, `Sigma01Sep 𝔐`, `RangeInj 𝔐`),
  and an equivalence over `RCA₀` is a Lean `↔` under `[RCA₀ 𝔐]`. In `ACA₀` the toolkit extends
  to arithmetical predicates (`ACA₀.setOf_mem`, `ACA₀.induction`, …).
- **Countermodels.** `Model.omega 𝓢` is the ω-model with second-order part `𝓢`; for it the
  subsystems reduce to closure properties of `𝓢` (`rca₀_omega_iff`, `aca₀_omega_iff`).
  `Model.REC` (computable sets) is a model of `RCA₀` and not of `ACA₀`; `Model.full` is a model
  of `Z₂`. Computably inseparable c.e. sets show that `REC` is not a model of `WKL₀`. Relative
  computability is `Δ⁰₁` definability with parameters (`Model.deltaClosure`); with it the
  cone-avoidance basis theorem builds an ω-model of `WKL₀` without the halting set
  (`Model.exists_wkl₀_not_mem`).

| module | contents |
|---|---|
| `Syntax/Hierarchy` | the arithmetical and analytical hierarchies on Foundation's `L₂` formulas |
| `Syntax/Countable` | countability of `L₂` formulas |
| `Model/Basic` | `Model`, evaluation of formulas, simp lemmas for `Realize` |
| `Model/Definable` | `Definable` and its closure lemmas |
| `Meta/Rules`, `Meta/Definability` | the `rm_definability` tactic and the attribute registering its lemmas for atoms and functions |
| `Model/FirstOrder` | first-order formulas inside `L₂`; models of `RCA₀` are models of `𝗜𝚺₁` |
| `Model/Seq` | facts about Foundation's finite sequences: entries, inclusion as initial segment, appending |
| `Model/DefinableFn` | definable functions (`Σ⁰₁` graphs) and their use inside formulas; tuple coding |
| `Model/Uniform` | uniform definability of families `Θ : Set N → (Fin k → N) → Prop` (formulas with a set variable), substitution of families of sets, set quantifiers |
| `Theories/Basic` | the schemes, the subsystems as classes, `⊨ₛ` |
| `RCA0/Basic` | the `RCA₀` toolkit |
| `RCA0/Functions` | functions of a model (`𝔐.funs`), finite sequences of values, primitive recursion |
| `RCA0/NormalForm` | the `Σ⁰₁` normal form; Simpson's strict `RCA₀` has the same models |
| `Principles/WKL` | trees, paths, weak König's lemma, `WKL₀` |
| `Principles/ACA` | `ACA ↔ Σ⁰₁-CA ↔` ranges of injections (Simpson III.1.3); the `ACA₀` toolkit |
| `Principles/KL` | König's lemma `↔ ACA` (Simpson III.7.2) |
| `Principles/SigmaSep` | `WKL ↔ Σ⁰₁` separation (Simpson IV.4.4) |
| `Principles/Ordering` | countable orderings (`LO`, `WF`, `WO`), least elements, transfinite induction (Simpson §V.1) |
| `Principles/ATR` | hierarchies `H_θ(X, Y)`, `ATR₀`, uniqueness in `ACA₀`, `Π¹₁-CA₀ ⊢ ATR₀`, the full model (Simpson §V.2) |
| `OmegaModel/Basic`, `OmegaModel/Computable` | ω-models, `REC`, the separation of `RCA₀` from `ACA₀` |
| `OmegaModel/Separation` | `REC ⊭ WKL₀`, hence `¬(RCA₀ ⊨ₛ WKL₀)` |
| `OmegaModel/DeltaClosure` | the `Δ⁰₁` closure of a family of sets (relative computability); evaluation with separate readings of `∈` and `∉`, its definability and the use principle |
| `OmegaModel/ConeAvoidance` | the cone-avoidance basis theorem (Jockusch–Soare), by forcing with `Π⁰₁` trees |
| `OmegaModel/ScottIdeal` | an ω-model of `WKL₀` without the halting set, hence `¬(WKL₀ ⊨ₛ ACA)` |
| `Examples/Tutorial` | worked examples |

## Status

Everything listed is proved, with no `sorry`. The headline results depend only on Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). About 6.9k lines.

- **Formula classes.** The generalized arithmetical hierarchy and the analytical hierarchy on
  Foundation's `L₂` formulas. Lemmas: negation, monotonicity, preservation under substitution.
- **Definability.** Closure under connectives, bounded and unbounded quantifiers, substitution
  of terms and of definable functions (`Σ⁰₁` graphs). `rm_definability` closes every side
  condition in the tests, the tutorial and the proofs of the classical equivalences, including
  trees defined with function bounds and sequence operations.
- **`RCA₀`.** Induction, strong induction and the least number principle for `Σ⁰₁` and `Π⁰₁`
  predicates; `Σ⁰₁` bounding; `Δ⁰₁` comprehension; Boolean closure of the sets; joins;
  functions of the model, finite sequences of their values, primitive recursion (Simpson,
  Theorem II.3.4).
- **Strict and generalized hierarchy.** The `Σ⁰₁` normal form (every `Σ⁰₁` predicate with
  bounded quantifiers anywhere is `∃ m, θ` with `θ` bounded) and `rca₀_iff_strictRCA₀`: Simpson's
  `RCA₀`, with strict formula classes, has the same models as the library's.
- **First-order bridge.** The embedding of Foundation's first-order formulas preserves truth and
  level. Every model of `RCA₀` is a model of `𝗜𝚺₁`.
- **Classical equivalences over `RCA₀`.**
  - `ACA ↔ Σ⁰₁-CA ↔` "the range of every injection exists" (Simpson, Lemma III.1.3);
  - König's lemma `↔ ACA` (Simpson, Theorem III.7.2);
  - `WKL ↔ Σ⁰₁` separation (Simpson, Lemma IV.4.4).
- **`WKL₀`.** Binary trees and paths coded with Foundation's finite sequences; `ACA₀ ⊢ WKL`
  through the leftmost path; the full ω-model satisfies `WKL₀`.
- **Countable orderings and `ATR₀`** (Simpson, §V.1–V.2). Orderings as sets of pairs with
  Simpson's `LO`, `WF` and `WO`. In `RCA₀`, `WF(X)` gives minimal elements of the nonempty sets
  of the model; in `ACA₀` the converse holds, and transfinite induction holds for arithmetical
  predicates (for `Δ⁰₁` ones in `RCA₀`). Uniform definability of formulas `θ(n, Z)` with a set
  variable, with `rm_definability` support. Hierarchies `H_θ(X, Y)`, the scheme `ATR` and
  `ATR₀`; hierarchies are unique in `ACA₀`; `Π¹₁-CA₀` proves `ATR₀`; the full ω-model
  satisfies `ATR₀`.
- **ω-models.** `RCA₀` and `ACA₀` as closure conditions; the full model satisfies `Z₂`;
  `REC ⊨ RCA₀`, `REC ⊭ ACA` and `REC ⊭ WKL`, hence `¬(RCA₀ ⊨ₛ ACA)` and `¬(RCA₀ ⊨ₛ WKL₀)`.
  The cone-avoidance basis theorem (Jockusch–Soare): an infinite binary tree `Δ⁰₁` in a
  countable family of sets has a path that keeps a set not `Δ⁰₁` in the family out of the
  `Δ⁰₁` closure of the family and the path. From it, an ω-model of `WKL₀` without the halting
  set, hence `¬(WKL₀ ⊨ₛ ACA)`.

Not yet done (`DESIGN.md` has the roadmap):
- a formal link between `⊨ₛ` and Foundation's derivability: Foundation has no soundness or
  completeness theorem for second-order logic yet;
- the theorems of `ATR₀` (comparability of countable well-orderings, `Σ¹₁` separation, …) and
  `¬(ACA₀ ⊨ₛ ATR₀)` (through `ARITH`); closure lemmas for the analytical hierarchy beyond set
  quantifiers at the head of a formula; the converse of "`WF(X)` gives minimal elements" in
  `RCA₀`, which needs a finite pigeonhole principle;
- codings of integers, rationals, reals and countable structures, and the equivalences that
  need them (Heine–Borel, Bolzano–Weierstraß, …).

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
