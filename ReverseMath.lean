module

public import ReverseMath.Syntax.Hierarchy
public import ReverseMath.Syntax.Rewriting
public import ReverseMath.Syntax.FormulaClass
public import ReverseMath.Syntax.Countable
public import ReverseMath.Model.Basic
public import ReverseMath.Model.Substitution
public import ReverseMath.Model.Definable
public import ReverseMath.Model.FirstOrder
public import ReverseMath.Model.DefinableFn
public import ReverseMath.Model.Seq
public import ReverseMath.Model.Uniform
public import ReverseMath.Model.Analytical
public import ReverseMath.Model.Column
public import ReverseMath.Theories.Basic
public import ReverseMath.Theories.Induction
public import ReverseMath.Theories.Collection
public import ReverseMath.Theories.RCA0Star
public import ReverseMath.RCA0.Basic
public import ReverseMath.RCA0.Functions
public import ReverseMath.RCA0.NormalForm
public import ReverseMath.RCA0.Finite
public import ReverseMath.Numbers.Int
public import ReverseMath.Numbers.Rat
public import ReverseMath.Numbers.Real
public import ReverseMath.Numbers.RealQuot
public import ReverseMath.Numbers.RealSeq
public import ReverseMath.OmegaModel.Basic
public import ReverseMath.OmegaModel.Full
public import ReverseMath.OmegaModel.Reals
public import ReverseMath.OmegaModel.DeltaClosure
public import ReverseMath.OmegaModel.Computable
public import ReverseMath.OmegaModel.Separation
public import ReverseMath.OmegaModel.Forcing
public import ReverseMath.OmegaModel.ConeAvoidance
public import ReverseMath.OmegaModel.ScottIdeal
public import ReverseMath.OmegaModel.UniversalSigma
public import ReverseMath.OmegaModel.LowBasis
public import ReverseMath.OmegaModel.LowCompose
public import ReverseMath.OmegaModel.LowModel
public import ReverseMath.Principles.Trees
public import ReverseMath.Principles.WKL
public import ReverseMath.Principles.TreePaths
public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.KL
public import ReverseMath.Principles.SigmaSep
public import ReverseMath.Principles.Ordering
public import ReverseMath.Principles.ADS
public import ReverseMath.Principles.Ramsey
public import ReverseMath.Principles.RamseyBounding
public import ReverseMath.Principles.RamseyACA
public import ReverseMath.Principles.ATR
public import ReverseMath.Principles.Choice
public import ReverseMath.Principles.Analysis
public import ReverseMath.Principles.Analytic
public import ReverseMath.Deduction.Soundness
public import ReverseMath.Deduction.Axioms
public import ReverseMath.Deduction.Faithful
public import ReverseMath.Deduction.Calculus
public import ReverseMath.Deduction.NonDerivability
public import ReverseMath.NonstandardModel.Basic
public import ReverseMath.NonstandardModel.Peano
public import ReverseMath.NonstandardModel.Incompleteness
public import ReverseMath.OmegaModel.Arith
public import ReverseMath.OmegaModel.ArithChoice
public import ReverseMath.Theories.Zoo

-- The tables below have one row per line, as Markdown requires.
set_option linter.style.longLine false

/-!
# Reverse mathematics in Lean 4: start here

A Lean 4 library for reverse mathematics in second-order arithmetic, following
[Simpson2009]. It proves that theorems hold over subsystems such as `RCA₀`, `WKL₀`, `ACA₀`,
`ATR₀` and `Π¹₁-CA₀`, proves reversals (equivalences over `RCA₀`), and proves non-implications
by countermodels. Proofs are written as on paper ("argue in `RCA₀`; by `Δ⁰₁` comprehension let
`X = {n | …}`") and hold in arbitrary, possibly nonstandard, models. Every result is checked by
Lean; the library has no `sorry`.

## How to use these docs

* **Sidebar.** The `ReverseMath` tree lists the modules (see the map below). Each module page
  starts with a description of the file, then lists its definitions and theorems in source order.
* **Search.** The search box finds declarations by name, for example `rca₀_iff_rca₀Star` or
  `kl_iff_aca`.
* **Source.** The link next to each declaration opens its source code, where the proof is.
* **References.** Citations such as [Simpson2009] link to the
  [References](https://flgrubm.github.io/revmat/references.html) page.
* **Lean notation.** `∀ x, P x` and `∃ x, P x` are the quantifiers, `x ∈ X` is membership,
  `fun x ↦ t` is the function `x ↦ t`, and `h : P` names a hypothesis. The
  [`Examples.Tutorial`](##ReverseMath.Examples.Tutorial) page explains the rest, for readers who
  know Simpson's book but not Lean.

## Approach

A structure for the language `L₂` of second-order arithmetic is a
[`Model`](##ReverseMath.Model): a type of numbers `𝔐.N` with `0, 1, +, ·, <` and a collection of
sets `𝔐.sets ⊆ 𝒫(𝔐.N)`. A subsystem is a property of models: [`RCA₀`](##ReverseMath.RCA₀),
[`ACA₀`](##ReverseMath.ACA₀), [`WKL₀`](##ReverseMath.WKL₀), [`ATR₀`](##ReverseMath.ATR₀), …

* **Proofs.** A proof in `RCA₀` is a Lean proof about an arbitrary model `𝔐` with `[RCA₀ 𝔐]`.
* **Consequence.** `T ⊨ₛ P` ([`Entails`](##ReverseMath.Entails)) says that the property `P` of
  models holds in every model of `T`.
* **Countermodels.** A non-implication `¬(T ⊨ₛ P)` is a model of `T` in which `P` fails.
* **Side conditions.** Comprehension and induction apply to predicates of a formula class
  (`Σ⁰₁`, `Δ⁰₁`, arithmetical, …). The tactic
  [`rm_definability`](##ReverseMath.Meta.Definability) proves these conditions
  automatically.

Completeness of second-order logic for Henkin semantics is not formalized, so `⊨ₛ` is a semantic
notion; the `Deduction` modules link it to a proof calculus for non-derivability results.

## Headline results

References are to [Simpson2009] unless stated otherwise. The
[`Theories.Zoo`](##ReverseMath.Theories.Zoo) page tabulates all implications and separations
between the systems, with their countermodels.

| result | Lean | reference |
|---|---|---|
| Δ⁰₁ comprehension, `Σ⁰₁` induction in `RCA₀` | [`RCA₀.setOf_mem`](##ReverseMath.RCA₀.setOf_mem), [`RCA₀.induction`](##ReverseMath.RCA₀.induction) | §II.3 |
| Primitive recursion in `RCA₀` | [`RCA₀.primrec`](##ReverseMath.RCA₀.primrec) | Theorem II.3.4 |
| Bounded `Σ⁰₁` comprehension in `RCA₀` | [`RCA₀.bounded_sigma01_comprehension`](##ReverseMath.RCA₀.bounded_sigma01_comprehension) | §II.3 |
| `WO(X) ↔` least elements, for linear `X`, in `RCA₀` | [`RCA₀.wo_iff_exists_least`](##ReverseMath.RCA₀.wo_iff_exists_least), [`RCA₀.wf_iff_exists_minimal`](##ReverseMath.RCA₀.wf_iff_exists_minimal) | §V.1 |
| `ACA ↔ Σ⁰₁-CA` over `RCA₀` | [`RCA₀.aca_iff_sigma01CA`](##ReverseMath.RCA₀.aca_iff_sigma01CA) | Lemma III.1.3 |
| `ACA ↔` the range of every injection exists | [`RCA₀.aca_iff_rangeInj`](##ReverseMath.RCA₀.aca_iff_rangeInj) | Lemma III.1.3 |
| `KL ↔ ACA` over `RCA₀` | [`RCA₀.kl_iff_aca`](##ReverseMath.RCA₀.kl_iff_aca) | Theorem III.7.2 |
| Monotone convergence `↔ ACA` and Cauchy completeness `↔ ACA` over `RCA₀` | [`RCA₀.mct_iff_aca`](##ReverseMath.RCA₀.mct_iff_aca), [`RCA₀.cauchyComplete_iff_aca`](##ReverseMath.RCA₀.cauchyComplete_iff_aca) | §III.2 |
| `WKL ↔ Σ⁰₁` separation over `RCA₀` | [`RCA₀.wkl_iff_sigma01Sep`](##ReverseMath.RCA₀.wkl_iff_sigma01Sep) | Lemma IV.4.4 |
| `ACA₀ ⊢ WKL` | [`ACA₀.wkl`](##ReverseMath.ACA₀.wkl) | §III.7 |
| `WKL` with paths as sets `↔` with paths as functions | [`RCA₀.wkl_iff_wklFun`](##ReverseMath.RCA₀.wkl_iff_wklFun) | §I.10 |
| `RCA₀ ⊢ RT¹ₖ` for each standard `k`; `RT¹<∞ ↔ BΣ⁰₂` over `RCA₀` (Hirst) | [`RCA₀.rt1_nat`](##ReverseMath.RCA₀.rt1_nat), [`RCA₀.rt1_all_iff_bSigma0_two`](##ReverseMath.RCA₀.rt1_all_iff_bSigma0_two) | [Hirst1987] |
| `ACA₀ ⊢ RT²ₖ` for every `k` of the model | [`ACA₀.rt2`](##ReverseMath.ACA₀.rt2) | §III.7 |
| `ADS` with sequences as sets `↔` with sequences as functions | [`RCA₀.ads_iff_adsFun`](##ReverseMath.RCA₀.ads_iff_adsFun) | [Hirschfeldt2014] |
| The rationals, and the reals modulo `=ℝ`, of a model of `RCA₀` form ordered fields | [`QCode.instField`](##ReverseMath.QCode.instField), [`RealQuot.instField`](##ReverseMath.RealQuot.instField) | §II.4 |
| `Π¹₁-CA₀ ⊢ ATR₀` | [`Pi11CA₀.toATR₀`](##ReverseMath.Pi11CA₀.toATR₀) | §V.2 |
| `Σ¹ₖ-DC₀ ⊢ Σ¹ₖ-AC₀` | [`Sigma1DC₀.toSigma1AC₀`](##ReverseMath.Sigma1DC₀.toSigma1AC₀) | §VII.6 |
| `Σ¹ₖ-AC₀ ⊢ Δ¹ₖ-CA` | [`Sigma1AC₀.delta1CA`](##ReverseMath.Sigma1AC₀.delta1CA) | §VII.6 |
| `Σ¹ₖ₊₁-AC₀ ⊢ Π¹ₖ-CA`, so `Σ¹₂-AC₀ ⊢ Π¹₁-CA₀` | [`Sigma1AC₀.pi1_comprehension`](##ReverseMath.Sigma1AC₀.pi1_comprehension), [`Sigma1AC₀.toPi11CA₀`](##ReverseMath.Sigma1AC₀.toPi11CA₀) | §VII.6 |
| `Π¹ₖ-CA ↔ Σ¹ₖ-CA` over `RCA₀` | [`RCA₀.comprehension_pi_iff_sigma`](##ReverseMath.RCA₀.comprehension_pi_iff_sigma) | §I.5 |
| `RCA₀ ↔ RCA₀* + IΣ⁰₁` | [`rca₀_iff_rca₀Star`](##ReverseMath.rca₀_iff_rca₀Star) | §X.4, [SimpsonSmith1986] |
| `REC` is the minimum ω-model of `RCA₀` | [`Model.recSets_subset_of_rca₀`](##ReverseMath.Model.recSets_subset_of_rca₀) | §VIII.1 |
| `RCA₀ ⊬ ACA₀` (the computable sets) | [`not_rca₀_entails_aca`](##ReverseMath.not_rca₀_entails_aca) | §VIII.1 |
| `RCA₀ ⊬ WKL₀` | [`not_rca₀_entails_wkl₀`](##ReverseMath.not_rca₀_entails_wkl₀) | §VIII.1, Lemma IV.4.4 |
| `WKL₀ ⊬ ACA₀` (cone avoidance) | [`not_wkl₀_entails_aca`](##ReverseMath.not_wkl₀_entails_aca) | §VIII.2, [JockuschSoare1972] |
| Low basis theorem: every infinite binary tree computable in `A` has a path low over `A` | [`Model.exists_isPath_low_of_mem_deltaClosure`](##ReverseMath.Model.exists_isPath_low_of_mem_deltaClosure) | §VIII.2, [JockuschSoare1972] |
| An ω-model of `WKL₀` all of whose sets are low; it fails `ACA₀` | [`Model.exists_wkl₀_low`](##ReverseMath.Model.exists_wkl₀_low), [`Model.not_aca₀_lowSets`](##ReverseMath.Model.not_aca₀_lowSets) | §VIII.2, [JockuschSoare1972] |
| `ACA₀ ⊬ ATR₀` (the arithmetical sets) | [`not_aca₀_entails_atr₀`](##ReverseMath.not_aca₀_entails_atr₀) | §VIII.1 |
| `ACA₀ ⊬ Σ¹ₖ-AC₀` (the arithmetical sets fail arithmetical choice) | [`not_aca₀_entails_sigma1AC₀`](##ReverseMath.not_aca₀_entails_sigma1AC₀) | §VIII.1, §VIII.4 |
| `RCA₀ ⊬ Con(𝗜𝚺₁)` | [`not_rca₀_entails_con_isigma1`](##ReverseMath.not_rca₀_entails_con_isigma1) | §IX.1, [HajekPudlak1993] |
| `ACA₀ ⊬ Con(𝗣𝗔)` | [`not_aca₀_entails_con_peano`](##ReverseMath.not_aca₀_entails_con_peano) | §IX.1 |
| `𝗥𝗖𝗔₀` does not prove `Σ⁰₁` comprehension for the halting set | [`Deduction.rca₀_not_proves_haltingComprehension`](##ReverseMath.Deduction.rca₀_not_proves_haltingComprehension) | — |

## Map of the modules

The library builds on Foundation (Formalized Formal Logic), which provides first-order
arithmetic, the coding of finite sequences, and the syntax of second-order logic.

### Syntax

* [`Syntax.Hierarchy`](##ReverseMath.Syntax.Hierarchy): the classes `Σ⁰ₙ`, `Π⁰ₙ`, `Σ¹ₙ`, `Π¹ₙ` of formulas of `L₂`.
* [`Syntax.Rewriting`](##ReverseMath.Syntax.Rewriting): rewriting and substitution preserve these classes.
* [`Syntax.FormulaClass`](##ReverseMath.Syntax.FormulaClass): the classes as a parameter of the schemes.
* [`Syntax.Countable`](##ReverseMath.Syntax.Countable): countability of formulas.

### Models and definability

* [`Model.Basic`](##ReverseMath.Model.Basic): `Model` and the evaluation of formulas.
* [`Model.Substitution`](##ReverseMath.Model.Substitution): semantics of rewriting and of substituting formulas for set variables.
* [`Model.Definable`](##ReverseMath.Model.Definable): definability with parameters and its closure lemmas.
* [`Model.FirstOrder`](##ReverseMath.Model.FirstOrder): the first-order part inside `L₂`.
* [`Model.Seq`](##ReverseMath.Model.Seq): facts about finite sequences.
* [`Model.DefinableFn`](##ReverseMath.Model.DefinableFn): definable functions and tuple coding.
* [`Model.Uniform`](##ReverseMath.Model.Uniform): uniform definability (operators on sets).
* [`Model.Analytical`](##ReverseMath.Model.Analytical): closure of `Σ¹ₙ` and `Π¹ₙ` definability under connectives and substitution.
* [`Model.Column`](##ReverseMath.Model.Column): the columns `Yⱼ` and parts `Yʲ` of a set.

### Tactic

* [`Meta.Definability`](##ReverseMath.Meta.Definability): the `rm_definability` tactic.
* [`Meta.Rules`](##ReverseMath.Meta.Rules): the rules it uses.

### Theories

* [`Theories.Basic`](##ReverseMath.Theories.Basic): the schemes, the systems `RCA₀`, `ACA₀`, `Π¹₁-CA₀`, `Z₂`, and `⊨ₛ`.
* [`Theories.Induction`](##ReverseMath.Theories.Induction): schemes `IΣ⁰ₙ`, `LΣ⁰ₙ`, `BΣ⁰ₙ` and their duals.
* [`Theories.Collection`](##ReverseMath.Theories.Collection): bounding and the induction hierarchy.
* [`Theories.RCA0Star`](##ReverseMath.Theories.RCA0Star): `RCA₀*`.
* [`Theories.Zoo`](##ReverseMath.Theories.Zoo): all implications and separations between the systems.

### Toolkit for `RCA₀`

* [`RCA0.Basic`](##ReverseMath.RCA0.Basic): comprehension, induction, least number, bounding.
* [`RCA0.Functions`](##ReverseMath.RCA0.Functions): functions of a model and primitive recursion.
* [`RCA0.NormalForm`](##ReverseMath.RCA0.NormalForm): the `Σ⁰₁` normal form.
* [`RCA0.Finite`](##ReverseMath.RCA0.Finite): bounded `Σ⁰₁` and `Π⁰₁` comprehension.

### Numbers

* [`Numbers.Int`](##ReverseMath.Numbers.Int): integers as codes; an ordered ring.
* [`Numbers.Rat`](##ReverseMath.Numbers.Rat): rationals as codes; an ordered field.
* [`Numbers.Real`](##ReverseMath.Numbers.Real): real numbers as Cauchy sequences of rationals.
* [`Numbers.RealQuot`](##ReverseMath.Numbers.RealQuot): the reals modulo `=ℝ`; an ordered field.
* [`Numbers.RealSeq`](##ReverseMath.Numbers.RealSeq): sequences of reals; fast Cauchy sequences converge in `RCA₀`.

### Principles and reversals

* [`Principles.Trees`](##ReverseMath.Principles.Trees): trees, paths, and the notation for finite sequences.
* [`Principles.WKL`](##ReverseMath.Principles.WKL): weak König's lemma and `WKL₀`.
* [`Principles.TreePaths`](##ReverseMath.Principles.TreePaths): Simpson's paths as functions; `WKL` with either kind of path.
* [`Principles.ACA`](##ReverseMath.Principles.ACA): arithmetical comprehension; `ACA₀` proves `IΣ⁰ₙ` and `BΣ⁰ₙ`.
* [`Principles.KL`](##ReverseMath.Principles.KL): König's lemma.
* [`Principles.SigmaSep`](##ReverseMath.Principles.SigmaSep): `Σ⁰₁` separation.
* [`Principles.Ordering`](##ReverseMath.Principles.Ordering): countable orderings and well-orderings.
* [`Principles.ADS`](##ReverseMath.Principles.ADS): `ADS` and `CAC`; `ADS` with sequences as sets or functions.
* [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey): `RT¹`, `RT²`, `SRT²`, `COH`.
* [`Principles.RamseyBounding`](##ReverseMath.Principles.RamseyBounding): Hirst's theorem `RT¹<∞ ↔ BΣ⁰₂`.
* [`Principles.RamseyACA`](##ReverseMath.Principles.RamseyACA): `ACA₀` proves `RT²`.
* [`Principles.ATR`](##ReverseMath.Principles.ATR): arithmetical transfinite recursion and `ATR₀`.
* [`Principles.Analytic`](##ReverseMath.Principles.Analytic): `Π¹ₖ` and `Σ¹ₖ` comprehension are equivalent.
* [`Principles.Analysis`](##ReverseMath.Principles.Analysis): monotone convergence and Cauchy completeness are equivalent to `ACA`.
* [`Principles.Choice`](##ReverseMath.Principles.Choice): `Σ¹ₖ-AC₀`, `Σ¹ₖ-DC₀`; they prove `Δ¹ₖ-CA` and `Π¹ₖ₋₁-CA`.

### ω-models and separations

* [`OmegaModel.Basic`](##ReverseMath.OmegaModel.Basic): ω-models.
* [`OmegaModel.Full`](##ReverseMath.OmegaModel.Full): the full ω-model satisfies `WKL₀`, `ATR₀`, `Σ¹ₖ-AC₀` and `Σ¹ₖ-DC₀`.
* [`OmegaModel.Reals`](##ReverseMath.OmegaModel.Reals): the reals of an ω-model are Archimedean.
* [`OmegaModel.Computable`](##ReverseMath.OmegaModel.Computable): `REC`, the minimum ω-model of `RCA₀`; `RCA₀ ⊬ ACA₀`.
* [`OmegaModel.Separation`](##ReverseMath.OmegaModel.Separation): `RCA₀ ⊬ WKL₀`.
* [`OmegaModel.DeltaClosure`](##ReverseMath.OmegaModel.DeltaClosure): relative computability as `Δ⁰₁` definability.
* [`OmegaModel.Forcing`](##ReverseMath.OmegaModel.Forcing): formulas about a generic set: transfer and compactness.
* [`OmegaModel.ConeAvoidance`](##ReverseMath.OmegaModel.ConeAvoidance): the cone-avoidance basis theorem.
* [`OmegaModel.ScottIdeal`](##ReverseMath.OmegaModel.ScottIdeal): an ω-model of `WKL₀` omitting the halting set; `WKL₀ ⊬ ACA₀`.
* [`OmegaModel.UniversalSigma`](##ReverseMath.OmegaModel.UniversalSigma): a universal `Σ⁰₁` relation with a set variable, and uniform forcing.
* [`OmegaModel.LowBasis`](##ReverseMath.OmegaModel.LowBasis): the low basis theorem.
* [`OmegaModel.LowCompose`](##ReverseMath.OmegaModel.LowCompose): composing lowness; the low basis theorem without parameters; the Kreisel basis theorem.
* [`OmegaModel.LowModel`](##ReverseMath.OmegaModel.LowModel): an ω-model of `WKL₀` whose sets are all low.
* [`OmegaModel.Arith`](##ReverseMath.OmegaModel.Arith): `ARITH`; `ACA₀ ⊬ ATR₀`.
* [`OmegaModel.ArithChoice`](##ReverseMath.OmegaModel.ArithChoice): `ARITH` fails arithmetical choice; `ACA₀ ⊬ Σ¹ₖ-AC₀`.

### Nonstandard models

* [`NonstandardModel.Basic`](##ReverseMath.NonstandardModel.Basic): models of `RCA₀` from models of `𝗜𝚺₁`.
* [`NonstandardModel.Peano`](##ReverseMath.NonstandardModel.Peano): models of `ACA₀` from models of `𝗣𝗔`.
* [`NonstandardModel.Incompleteness`](##ReverseMath.NonstandardModel.Incompleteness): `RCA₀ ⊬ Con(𝗜𝚺₁)`, `ACA₀ ⊬ Con(𝗣𝗔)`.

### Deduction

* [`Deduction.Soundness`](##ReverseMath.Deduction.Soundness): soundness of second-order LK with restricted comprehension.
* [`Deduction.Axioms`](##ReverseMath.Deduction.Axioms): the axiom systems as sets of sentences.
* [`Deduction.Faithful`](##ReverseMath.Deduction.Faithful): the sentence versions have the same models.
* [`Deduction.Calculus`](##ReverseMath.Deduction.Calculus): soundness for the axiom systems.
* [`Deduction.NonDerivability`](##ReverseMath.Deduction.NonDerivability): a concrete non-derivability result.

### Examples

* [`Examples.Tutorial`](##ReverseMath.Examples.Tutorial): a guided tour for reverse mathematicians.
  Start there if you know Simpson's book but not Lean.
-/
