# reverse-math

A Lean 4 library for reverse mathematics in second-order arithmetic, following Simpson,
*Subsystems of Second Order Arithmetic*. It proves that a theorem holds over a subsystem
(`RCA₀`, `WKL₀`, `ACA₀`, `ATR₀`, `Π¹₁-CA₀`, `Σ¹ₖ-AC₀`, …), proves reversals (equivalences over
`RCA₀`), and proves non-implications by countermodels, in the way these arguments are written
on paper: "argue in `RCA₀`; by `Δ⁰₁` comprehension let `X = {n | …}`". The bookkeeping of
formula classes (is this formula `Σ⁰₁`?) is done by a tactic. Proofs work in arbitrary, possibly
nonstandard, models. The library is built on
[Foundation](https://github.com/FormalizedFormalLogic/Foundation), which supplies the syntax and
semantics of second-order arithmetic and the first-order arithmetic (`𝗜𝚺₁`, coding of finite
sequences) used inside every model of `RCA₀`. Every result listed below is checked by Lean; there
is no `sorry` in the library.

API documentation: start at the [landing page](https://flgrubm.github.io/revmat/ReverseMath.html)
(overview, headline results, map of the modules); the [References](https://flgrubm.github.io/revmat/references.html)
page lists the literature. Introduction for readers who know Simpson's book but not Lean: the
[tutorial](https://flgrubm.github.io/revmat/ReverseMath/Examples/Tutorial.html)
(`ReverseMath/Examples/Tutorial.lean`). Design decisions and prior art: `DESIGN.md`.

## How it works

A `Model` is a structure for the language `L₂` in the general (Henkin) sense: a type of numbers
`𝔐.N` with `0 1 + · <`, and a collection of sets `𝔐.sets : Set (Set 𝔐.N)`. Sets are Lean
sets, so membership and extensionality are Lean's own.

- **Subsystems are classes of models.** `RCA₀ 𝔐`, `ACA₀ 𝔐`, `WKL₀ 𝔐`, `ATR₀ 𝔐`, `Pi11CA₀ 𝔐`,
  `Z₂ 𝔐`, `Sigma1AC₀ 𝔐 k`, `Sigma1DC₀ 𝔐 k`. Each scheme is stated with `𝔐.Definable c P`: `P`
  is defined, with parameters from `𝔐`, by a formula of class `c` (`𝚺⁰ 1`, `𝚷⁰ 2`, `.arith`,
  `𝚷¹ 1`, …) of Foundation's language.
- **A proof in `T` is a Lean proof** about an arbitrary model `𝔐` with `[T 𝔐]`.
- **Consequence.** `T ⊨ₛ P` says that the property `P` of models holds in every model of `T`. A
  non-implication `¬(T ⊨ₛ P)` is a model of `T` in which `P` fails. When `T` and `P` have an
  `L₂` meaning, `T ⊨ₛ P` is provability in `T` by Gödel's completeness theorem for two-sorted
  first-order logic; this theorem is not formalized (see "Not formalized").
- **`rm_definability`.** Side conditions of comprehension, induction and bounding ("this
  predicate is `Σ⁰₁`") are discharged by this tactic, which reads the formula once from the
  outside in. Toolkit lemmas take the side condition as an `autoParam`, so it does not appear in
  the proof.
- **Functions.** A function of a model is a Lean function `f : 𝔐.N → 𝔐.N` whose graph is a set
  of the model (`f ∈ 𝔐.funs`). It is applied and rewritten as in Lean, and `rm_definability`
  treats `f x`, pairing and finite sequences as definable terms.
- **Operators on sets.** A formula `θ(n, Z)` with a free set variable is a Lean `fun Z n ↦ …`,
  uniformly definable (`𝔐.UDefinablePred c`); this is what `ATR₀` and the choice schemes quantify
  over.
- **Countermodels.** `Model.omega 𝓢` is the ω-model with sets `𝓢`; `Model.REC` (computable
  sets), `Model.ARITH` (arithmetical sets), `Model.full` (all sets) are instances. Models that are
  not ω-models come from first-order models (`Model.ofFirstOrder`, `Model.ofFirstOrderArith`).
- **Link to deduction.** The axiom systems also exist as sets of `L₂` sentences, with the same
  models as the semantic definitions, and a proof calculus (Foundation's second-order LK with
  restricted comprehension) that is sound for them. This makes `¬(T ⊨ₛ P)` a statement of
  non-derivability.

Examples (all compile; see `ReverseMathTest.lean` and the tutorial):

```lean
import ReverseMath

open ReverseMath FFL FFL.FirstOrder.Arithmetic

variable {𝔐 : Model} [RCA₀ 𝔐] {X Y : Set 𝔐.N}

-- Δ⁰₁ comprehension in an arbitrary (possibly nonstandard) model of RCA₀:
-- that the defining formula is Σ⁰₁ and Π⁰₁ is found by `rm_definability`.
example (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : {x | x ∈ X ∧ x + 1 ∉ Y} ∈ 𝔐.sets :=
  RCA₀.setOf_mem

-- Σ⁰₁ induction, with the same automation.
example (hX : X ∈ 𝔐.sets) (h0 : ∃ y, 0 + y ∈ X)
    (hs : ∀ x, (∃ y, x + y ∈ X) → ∃ y, x + 1 + y ∈ X) (x : 𝔐.N) : ∃ y, x + y ∈ X :=
  RCA₀.induction (P := fun x ↦ ∃ y, x + y ∈ X) h0 hs x

-- Primitive recursion: a factorial in every model of RCA₀.
example : ∃ f ∈ 𝔐.funs, f 0 = 1 ∧ ∀ n, f (n + 1) = (n + 1) * f n :=
  RCA₀.primrec 1 (g := fun n y ↦ (n + 1) * y)

-- A reversal (Simpson, Theorem III.7.2): over RCA₀, König's lemma is equivalent to ACA.
example : KL 𝔐 ↔ ACA 𝔐 := RCA₀.kl_iff_aca

-- Separations by countermodels.
example : ¬(RCA₀ ⊨ₛ ACA) := not_rca₀_entails_aca
example : ¬(RCA₀ ⊨ₛ WKL₀) := not_rca₀_entails_wkl₀
example : ¬(WKL₀ ⊨ₛ ACA) := not_wkl₀_entails_aca
example : ¬(ACA₀ ⊨ₛ ATR₀) := not_aca₀_entails_atr₀

-- Non-derivability in a proof calculus: RCA₀ does not prove Σ⁰₁ comprehension for the halting set.
example : ¬(Deduction.rca₀Calculus ⊢ Deduction.haltingComprehension) :=
  Deduction.rca₀_not_proves_haltingComprehension
```

## What is formalized

References are to Simpson's book. Names are in the namespace `ReverseMath`.

### Systems and toolkits

| system or topic | Lean | reference |
|---|---|---|
| `RCA₀`: `Δ⁰₁` comprehension, `Σ⁰₁` induction, least number, bounding, Boolean closure | `RCA₀`, `RCA₀.setOf_mem`, `RCA₀.induction`, `RCA₀.bounding` | II.1–II.3 |
| functions of a model, finite sequences of values, primitive recursion | `Model.funs`, `RCA₀.fun_mem`, `RCA₀.primrec` | II.3.4 |
| `Σ⁰₁` normal form; Simpson's strict `RCA₀` has the same models | `RCA₀.sigma01_normalForm`, `rca₀_iff_strictRCA₀` | — |
| bounded `Σ⁰₁` and `Π⁰₁` comprehension: `{i < n ∣ φ(i)}` is a set and has a finite-set code | `RCA₀.bounded_sigma01_comprehension`, `RCA₀.bounded_pi01_comprehension`, `RCA₀.exists_code_of_sigma01` | II.3 |
| induction, least number, bounding fragments `IΣ⁰ₙ`, `IΠ⁰ₙ`, `LΣ⁰ₙ`, `LΠ⁰ₙ`, `BΣ⁰ₙ`, `BΠ⁰ₙ`; equivalences and `BΣ⁰ₙ₊₁ ↔ BΠ⁰ₙ`, `BΣ⁰ₙ₊₁ → IΣ⁰ₙ`, `IΣ⁰ₙ → BΣ⁰ₙ` | `ISigma0`, `BSigma0`, `iSigma0_iff_iPi0`, `bSigma0_succ_iff_bPi0`, `ISigma0.of_bSigma0_succ`, `ISigma0.bSigma0` | Hájek–Pudlák, Ch. I |
| `RCA₀` proves `IΣ⁰₁`, `BΣ⁰₁`; `ACA₀` proves `IΣ⁰ₙ`, `BΣ⁰ₙ` for all `n` | `iSigma0_one`, `bSigma0_one`, `aca₀_entails_iSigma0` | — |
| `RCA₀*` (`Σ⁰₀` induction, exponentiation, `Δ⁰₁` comprehension); `RCA₀ ↔ RCA₀* + IΣ⁰₁` | `RCA₀Star`, `rca₀_iff_rca₀Star` | X.4 |
| integers and rationals as codes, forming an ordered ring and an ordered field (Mathlib instances); `rm_definability` understands their operations | `ZCode`, `QCode`, `qAdd`, `qLt`, … | II.4 |
| real numbers as Cauchy sequences of rationals: `=ℝ`, `Σ⁰₁` order, arithmetic in `RCA₀`, ordered field laws up to `=ℝ`, Archimedean property | `ModelReal`, `ModelReal.REq`, `ModelReal.mul_inv_cancel`, `ModelReal.exists_lt_ofV` | II.4 |
| the reals modulo `=ℝ` form an ordered field (Mathlib instances, so `ring`, `field_simp`, `linarith`, `positivity` apply), with the rationals as an ordered subfield | `RealQuot`, `RealQuot.instField`, `RealQuot.ofQ` | II.4 |

### Reversals over `RCA₀`

| equivalence | Lean | reference |
|---|---|---|
| `ACA ↔ Σ⁰₁-CA ↔` the range of every injection exists | `RCA₀.aca_iff_sigma01CA`, `RCA₀.aca_iff_rangeInj` | Lemma III.1.3 |
| König's lemma `↔ ACA` | `RCA₀.kl_iff_aca` | Theorem III.7.2 |
| monotone convergence `↔ ACA`; Cauchy completeness `↔ ACA` | `RCA₀.mct_iff_aca`, `RCA₀.cauchyComplete_iff_aca` | III.2 |
| `WKL ↔ Σ⁰₁` separation | `RCA₀.wkl_iff_sigma01Sep` | Lemma IV.4.4 |
| `ACA₀ ⊢ WKL` | `ACA₀.wkl` | III.7 |
| `WKL` with paths as sets `↔` with Simpson's paths as functions; infinite binary trees have nodes of every length | `RCA₀.wkl_iff_wklFun`, `IsBinaryTree.isInfinite_iff` | I.10, IV.1 |

### Implications between systems

| result | Lean | reference |
|---|---|---|
| `Π¹₁-CA₀ ⊢ ATR₀` | `Pi11CA₀.toATR₀` | V.2 |
| hierarchies `H_θ(X, Y)` are unique in `ACA₀` | `ACA₀.isHierarchy_unique` | V.2 |
| `Σ¹ₖ-DC₀ ⊢ Σ¹ₖ-AC₀` | `Sigma1DC₀.toSigma1AC₀` | VII.6 |
| `Σ¹ₖ-AC₀ ⊢ Δ¹ₖ-CA` | `Sigma1AC₀.delta1CA` | VII.6 |
| `Σ¹ₖ₊₁-AC₀ ⊢ Π¹ₖ-CA` and `Σ¹ₖ-CA`; so `Σ¹₂-AC₀ ⊢ Π¹₁-CA₀`, hence `ATR₀` | `Sigma1AC₀.pi1_comprehension`, `Sigma1AC₀.sigma1_comprehension`, `Sigma1AC₀.toPi11CA₀` | VII.6 |
| `Π¹ₖ-CA ↔ Σ¹ₖ-CA` over `RCA₀` | `RCA₀.comprehension_pi_iff_sigma`, `Pi11CA₀.of_sigma11_comprehension` | I.5 |
| `Σ¹ₖ'-AC₀ ⊢ Σ¹ₖ-AC₀` and likewise for `DC` when `k ≤ k'` | `Sigma1AC₀.of_le`, `Sigma1DC₀.of_le` | VII.6 |
| Ramsey-type principles `RT¹`, `RT²`, `SRT²`, `COH`, `ADS`, `CAC`; `RCA₀ ⊢ RT¹ₖ` for each standard `k`, `RT²ₖ → RT¹ₖ, SRT²ₖ`, `CAC → ADS` | `RCA₀.rt1_nat`, `RT2.rt1`, `RT2.srt2`, `CAC.ads` | Hirschfeldt 2014 |
| Hirst's theorem `RT¹<∞ ↔ BΣ⁰₂` over `RCA₀`; `ADS` with sequences as sets `↔` as functions | `RCA₀.rt1_all_iff_bSigma0_two`, `RCA₀.ads_iff_adsFun` | Hirst 1987, Hirschfeldt 2014 |
| `ACA₀ ⊢ RT²ₖ` and `SRT²ₖ` for every `k` of the model | `ACA₀.rt2`, `ACA₀.srt2` | III.7 |
| countable orderings: `WF(X)` iff every nonempty set has a minimal element (in `RCA₀` for linear `X`, in `ACA₀` for all `X`), `WO(X)` iff least elements; transfinite induction (`Δ⁰₁` in `RCA₀`, arithmetical in `ACA₀`) | `RCA₀.wf_iff_exists_minimal`, `RCA₀.wo_iff_exists_least`, `ACA₀.wf_iff_exists_minimal`, `ACA₀.transfinite_induction` | V.1 |

### Separations

| non-implication | Lean | model |
|---|---|---|
| `RCA₀ ⊬ ACA₀` | `not_rca₀_entails_aca` | `REC`, the computable sets, the minimum ω-model of `RCA₀` (`Model.recSets_subset_of_rca₀`) |
| `RCA₀ ⊬ WKL₀` | `not_rca₀_entails_wkl₀` | `REC` (computably inseparable c.e. sets) |
| `WKL₀ ⊬ ACA₀` | `not_wkl₀_entails_aca` | an ω-model omitting the halting set (cone avoidance, Jockusch–Soare) |
| `ACA₀ ⊬ ATR₀` | `not_aca₀_entails_atr₀` | `ARITH`, the arithmetical sets, the minimum ω-model of `ACA₀` (`Model.arithSets_subset_of_aca₀`) |
| `ACA₀ ⊬ Σ¹ₖ-AC₀` for every `k` | `not_aca₀_entails_sigma1AC₀` | `ARITH` fails arithmetical choice (`Model.not_sigma1AC_arith`) |
| `RCA₀ ⊬ Con(𝗜𝚺₁)` | `not_rca₀_entails_con_isigma1` | nonstandard model, by Gödel's second theorem |
| `ACA₀ ⊬ Con(𝗣𝗔)` | `not_aca₀_entails_con_peano` | nonstandard model, by Gödel's second theorem |
| `𝗥𝗖𝗔₀ ⊬ Σ⁰₁` comprehension for the halting set | `Deduction.rca₀_not_proves_haltingComprehension` | `REC` and soundness of the calculus |

The **low basis theorem** (Jockusch–Soare) is proved relativized to a set `A`: every infinite
binary tree computable in `A` has a path `P` low over `A`, that is, every `Σ⁰₁(A, P)` set is
`Δ⁰₂(A)` (`Model.exists_isPath_low_of_mem_deltaClosure`). Iterating it gives an ω-model of
`WKL₀` whose sets are all low (`Model.exists_wkl₀_low`); such a model fails `ACA₀`
(`Model.not_aca₀_lowSets`). The Kreisel basis theorem (a `Δ⁰₂` path) follows
(`Model.exists_isPath_deltaDefinable_of_computablePred`).

`Theories.Zoo` derives the remaining combinations, such as `RCA₀ ⊬ Z₂` and
`WKL₀ ⊬ Σ¹ₖ-DC₀`, and lists all implications and separations in two tables.

The full model `Model.full` satisfies `Z₂`, `WKL₀`, `ATR₀`, `Σ¹ₖ-AC₀` and `Σ¹ₖ-DC₀` for every
`k` (`Model.sigma1AC_full`, `Model.sigma1DC_full`).

### Deduction

`ReverseMath/Deduction/` connects the semantic definitions to Foundation's proof calculus.

- `Deduction.rca₀`, `Deduction.aca₀`: the axiom systems as sets of `L₂` sentences.
- Faithfulness: `Deduction.rca₀_iff_models`, `Deduction.aca₀_iff_models`.
- Soundness of second-order LK with restricted comprehension for Henkin structures
  (`Deduction.rca₀_sound`, `Deduction.aca₀_sound`). Foundation's calculus with full comprehension
  is not sound for Henkin semantics; the restricted one is.
- `Deduction.aca₀_iff_z₂`: Foundation's `𝗔𝗖𝗔₀` has the models of `ACA₀`.

## Not formalized

- **Completeness** of the second-order calculus for Henkin semantics. Soundness gives "model
  implies non-derivable"; the converse, which would make `⊨ₛ` coincide with `⊢`, is missing.
  Until then `⊨ₛ` is a semantic notion, and `P` must be stated with `L₂` meaning (for example
  "bounded", not Lean's `Set.Finite`).
- **`ATR₀ ⊢ Σ¹₁-AC₀`** (§V.8) and the other theorems of `ATR₀`: comparability of countable
  well-orderings, `Σ¹₁` separation. They need the `Σ¹₁` normal form and Kleene–Brouwer
  orderings.
- **Hyperarithmetic and higher separations**, such as `ATR₀ ⊬ Π¹₁-CA₀`, and strictness of the
  `Σ¹ₖ` choice and `Δ¹ₖ` comprehension hierarchies. The reversals of `ATR₀` and `Π¹₁-CA₀` are also missing.
- **Strictness of the induction hierarchy** (`IΣ⁰ₙ ⊬ BΣ⁰ₙ₊₁`, `RCA₀* ⊬ IΣ⁰₁`): it needs further
  nonstandard models.
- **`rm_definability` for some analytical formulas**: it handles set quantifiers under `∧`, `∨`,
  `→` and number quantifiers of the same polarity, but not `↔`, a `∀` number quantifier before an
  `∃` set quantifier (which needs choice), or substitution of set families that depend on number
  variables.
- **Further analysis reversals** (Heine–Borel, Bolzano–Weierstraß, …): the reals, sequences of
  reals, monotone convergence and Cauchy completeness are formalized, but continuous functions,
  complete separable metric spaces and countable algebraic structures are not.
- **Separations between Ramsey-type principles** (`RT²₂`, `SRT²₂`, `COH`, `ADS`, `CAC`) and
  `RT²₂ → COH`, `RT²₂ → ADS`: they need computability-theoretic constructions beyond the low
  basis theorem.

## Usage

Enter the dev shell, automatically through [`direnv`](https://direnv.net/) (`direnv allow`
once) or with `nix develop`. Then:

```sh
cache        # download Mathlib's and Foundation's build artifacts (first thing after cloning)
lake build   # the library
lake test    # ReverseMathTest.lean: examples must elaborate; every theorem has a docstring
lake lint    # every definition has a docstring, plus Mathlib's linters
check        # lake build, test, lint, then nix flake check
docs         # build the API docs locally into .lake/build/doc
```

`menu` lists the shell's commands; `up` updates the flake inputs and commits `flake.lock` with
jj. Editors start the language server through `lake serve` on `PATH`; run `cache` and
`lake build` before opening a file.

The API docs are rebuilt by `.github/workflows/docs.yml` on every push to `main` and published at
<https://flgrubm.github.io/revmat/> (landing page:
<https://flgrubm.github.io/revmat/ReverseMath.html>; tutorial:
<https://flgrubm.github.io/revmat/ReverseMath/Examples/Tutorial.html>; References:
<https://flgrubm.github.io/revmat/references.html>). The local build is about 370 MB, because doc-gen4 also
documents Foundation, Mathlib and Lean core. Serve it over HTTP, since `file://` breaks search:

```sh
python3 -m http.server -d .lake/build/doc
```

## Module layout

| module | contents |
|---|---|
| `Syntax/Hierarchy`, `Rewriting`, `FormulaClass`, `Countable` | arithmetical and analytical hierarchies on Foundation's `L₂` formulas, closure under rewriting, the classes as a parameter; countability of formulas |
| `Model/Basic`, `Substitution` | `Model`, evaluation of formulas; semantics of rewriting and substitution |
| `Model/Definable` | `Definable` and its closure lemmas |
| `Model/FirstOrder`, `Model/Seq` | Foundation's first-order formulas inside `L₂`; facts about its finite sequences |
| `Model/DefinableFn` | definable functions (`Σ⁰₁` graphs), tuple coding |
| `Model/Uniform`, `Analytical`, `Column` | uniformly definable families of predicates (formulas with a set variable), set quantifiers; closure of `Σ¹ₖ`/`Π¹ₖ` definability; columns of a set |
| `Meta/Rules`, `Meta/Definability` | the `rm_definability` tactic |
| `Theories/Basic` | the schemes, `RCA₀`, `ACA₀`, `Π¹₁-CA₀`, `Z₂`, `⊨ₛ` |
| `Theories/Induction`, `Collection` | `IΣ⁰ₙ`, `BΣ⁰ₙ` and their relations |
| `Theories/RCA0Star` | `RCA₀*` |
| `RCA0/Basic`, `Functions`, `NormalForm` | the `RCA₀` toolkit; functions and primitive recursion; the `Σ⁰₁` normal form |
| `Principles/Trees`, `WKL`, `TreePaths`, `ACA`, `KL`, `SigmaSep` | trees and paths; `WKL₀` and the classical reversals; `ACA₀` proves `IΣ⁰ₙ`, `BΣ⁰ₙ` |
| `Principles/Ordering`, `ADS`, `Ramsey`, `RamseyBounding`, `RamseyACA`, `ATR` | countable orderings; `ADS` and `CAC`; `RT¹`, `RT²`; Hirst's theorem; `ACA₀ ⊢ RT²`; `ATR₀` |
| `Principles/Choice`, `Analytic` | `Σ¹ₖ-AC₀`, `Σ¹ₖ-DC₀`, `Δ¹ₖ-CA`; `Π¹ₖ-CA ↔ Σ¹ₖ-CA` |
| `OmegaModel/Basic`, `Full`, `Computable`, `Separation` | ω-models; the full ω-model satisfies `WKL₀`, `ATR₀`, `Σ¹ₖ-AC₀`; `REC`; `RCA₀ ⊬ ACA₀`, `RCA₀ ⊬ WKL₀` |
| `OmegaModel/DeltaClosure`, `Forcing`, `ConeAvoidance`, `ScottIdeal` | relative computability as `Δ⁰₁` definability; the cone-avoidance basis theorem; `WKL₀ ⊬ ACA₀` |
| `OmegaModel/Arith` | `ARITH`; `ACA₀ ⊬ ATR₀` |
| `NonstandardModel/Basic`, `Peano`, `Incompleteness` | models of `RCA₀` and `ACA₀` from first-order models; `Con(𝗜𝚺₁)`, `Con(𝗣𝗔)` |
| `Deduction/Soundness`, `Axioms`, `Faithful`, `Calculus`, `NonDerivability` | the proof-calculus link |
| `Examples/Tutorial` | guided tour |

## Dependencies and toolchain

Lean `v4.36.0`. Foundation has no release tags: it is pinned to a commit in `lakefile.toml`, and
Mathlib and the Lean toolchain follow whatever Foundation pins. To move it, edit `rev`, then

```sh
lake update Foundation   # rewrites lake-manifest.json and lean-toolchain
cache
lake build
```

`cache` fetches Mathlib's oleans with `lake exe cache get` and Foundation's artifacts from
Foundation's own cache service, named in `lake-cache.toml`, so neither is compiled locally. The
toolchain is managed by [elan](https://github.com/leanprover/elan) from nixpkgs;
`modules/toolchain.nix` explains why the project builds with Lake in the shell rather than with
`nix build`.

Licensed under the Apache License 2.0 (`LICENSE`), like Foundation.

## Layout of the flake

`flake.nix` is `mkFlake { inherit inputs; } (inputs.import-tree ./modules)`, the
[dendritic pattern](https://github.com/mightyiam/dendritic): every `.nix` file under `modules/`
configures one aspect of the flake and explains itself in its header comment (`toolchain`,
`devshell`, `treefmt`, `checks`, `systems`). `nix fmt` formats everything except the Lean
sources (there is no Lean formatter yet).

`.github/workflows/` runs CI (`lean-action` with both caches), publishes the API docs, and tags
releases when `lean-toolchain` changes. For a new GitHub repository: under **Settings →
Actions → General** allow GitHub Actions to create and approve pull requests, and under
**Settings → Pages** select "GitHub Actions" as the source.

## Version control and Claude Code

A `jj` repository colocated with Git. Nix sees only files in the Git tree, so run `jj st` after
creating a file and before `nix flake check`. `.claude/settings.json` registers the author's
`claude-jj-worktree` hook, which gives isolated Claude Code agents jj workspaces beside the
project (`../reverse-math-wt-NAME`) instead of git worktrees; `claude-jj-worktree prune` removes
the empty ones. On a machine without the command, delete `.claude/`.
