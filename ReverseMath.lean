module

public import ReverseMath.Syntax.Hierarchy
public import ReverseMath.Syntax.Countable
public import ReverseMath.Model.Basic
public import ReverseMath.Model.Definable
public import ReverseMath.Model.FirstOrder
public import ReverseMath.Model.DefinableFn
public import ReverseMath.Model.Seq
public import ReverseMath.Model.Uniform
public import ReverseMath.Theories.Basic
public import ReverseMath.Theories.Induction
public import ReverseMath.Theories.Collection
public import ReverseMath.Theories.ACAFragments
public import ReverseMath.Theories.RCA0Star
public import ReverseMath.RCA0.Basic
public import ReverseMath.RCA0.Functions
public import ReverseMath.RCA0.NormalForm
public import ReverseMath.OmegaModel.Basic
public import ReverseMath.OmegaModel.DeltaClosure
public import ReverseMath.OmegaModel.Computable
public import ReverseMath.OmegaModel.Separation
public import ReverseMath.OmegaModel.ConeAvoidance
public import ReverseMath.OmegaModel.ScottIdeal
public import ReverseMath.Principles.WKL
public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.KL
public import ReverseMath.Principles.SigmaSep
public import ReverseMath.Principles.Ordering
public import ReverseMath.Principles.ATR
public import ReverseMath.Principles.Choice
public import ReverseMath.Deduction.Substitution
public import ReverseMath.Deduction.Soundness
public import ReverseMath.Deduction.Axioms
public import ReverseMath.Deduction.Faithful
public import ReverseMath.Deduction.Calculus
public import ReverseMath.Deduction.NonDerivability
public import ReverseMath.NonstandardModel.Basic
public import ReverseMath.NonstandardModel.Incompleteness
public import ReverseMath.NonstandardModel.Peano
public import ReverseMath.OmegaModel.Arith

/-!
# Reverse mathematics in Lean 4

A formalization of reverse mathematics following Simpson, *Subsystems of Second Order
Arithmetic*: subsystems of second-order arithmetic, equivalences between mathematical
principles over `RCA₀`, and separations by countermodels.

## Approach

A structure for the language `L₂` of second-order arithmetic is a `Model`: a type of numbers
`𝔐.N` and a collection of sets `𝔐.sets ⊆ 𝒫(𝔐.N)`. A subsystem such as `RCA₀` or `ACA₀` is a
property of models, and `T ⊨ₛ P` says that `P` holds in every model of `T`. A proof in `RCA₀` is
a Lean proof about an arbitrary model `𝔐` with `[RCA₀ 𝔐]`; a non-implication is a model of `T`
in which `P` fails. The side conditions of comprehension and induction (a predicate is `Σ⁰₁`,
`Δ⁰₁`, arithmetical, …) are discharged by the tactic `rm_definability`. The place to start is
`ReverseMath/Examples/Tutorial.lean`.

## Modules

* `Syntax`: the classes `Σ⁰ₙ`, `Π⁰ₙ`, `Σ¹ₙ`, `Π¹ₙ` of formulas of `L₂`, and countability of
  formulas.
* `Model`: models of `L₂`, definability with parameters, definable functions, uniform
  definability (operators on sets), and the first-order part with finite sequences.
* `Meta`: the `rm_definability` tactic and its rules.
* `Theories`: the schemes of induction, least number, bounding and comprehension, and the
  systems `RCA₀*`, `RCA₀`, `ACA₀`, `Π¹₁-CA₀`, `Z₂` as classes of models; semantic consequence.
* `RCA0`: the toolkit for working inside `RCA₀`: induction, bounding, primitive recursion,
  functions, the `Σ⁰₁` normal form.
* `Principles`: principles over `RCA₀` and their reversals: `WKL₀`, arithmetical comprehension
  (Simpson, Lemma III.1.3), König's lemma (Theorem III.7.2), `Σ⁰₁` separation (Lemma IV.4.4),
  countable well-orderings (§V.1), `ATR₀` (§V.2), and the choice schemes `Σ¹ₖ-AC₀`, `Σ¹ₖ-DC₀`
  (§VII.6).
* `OmegaModel`: ω-models and the separations they give: the computable sets `REC`
  (`RCA₀ ⊬ ACA₀`, `RCA₀ ⊬ WKL₀`), and an ω-model of `WKL₀` omitting the halting set
  (`WKL₀ ⊬ ACA₀`), via the cone-avoidance basis theorem; the arithmetical sets `ARITH`, the
  minimal ω-model of `ACA₀` (`ACA₀ ⊬ ATR₀`).
* `NonstandardModel`: models of `RCA₀` and `ACA₀` built from nonstandard first-order models,
  showing `RCA₀ ⊬ Con(𝗜𝚺₁)` and `ACA₀ ⊬ Con(𝗣𝗔)`.
* `Deduction`: the axiom systems as sets of sentences for Foundation's proof calculus, their
  faithfulness to the semantic definitions, soundness, and non-derivability results.
* `Examples.Tutorial`: a guided tour for reverse mathematicians.

The library builds on Foundation (Formalized Formal Logic), which provides first-order
arithmetic, the coding of finite sequences, and the syntax of second-order logic.
-/
