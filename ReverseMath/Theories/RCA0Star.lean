module

public import ReverseMath.Theories.Induction

/-!
# `RCA₀*`

The system `RCA₀*` ([SimpsonSmith1986]; [Simpson2009], Definition X.4.1): the basic axioms, bounded
(`Σ⁰₀`) induction, totality of exponentiation, and `Δ⁰₁` comprehension. It is `RCA₀` with `Σ⁰₁`
induction replaced by `Σ⁰₀` induction and exponentiation; the second-order counterpart of
Foundation's `𝗜𝚺₀ + exp`. Models of `RCA₀*` are the setting of the "finitistic" reverse mathematics
of [SimpsonSmith1986] (`WKL₀*` and the like).

## Main results

* `RCA₀Star`: the class of models.
* `RCA₀Star.Base.models_ISigma0`: the first-order part of a model of `RCA₀*` satisfies `𝗜𝚺₀`.
* `RCA₀.toRCA₀Star`, `rca₀_iff_rca₀Star`: `RCA₀` proves exponentiation, so `RCA₀ → RCA₀*`;
  conversely `RCA₀* + IΣ⁰₁` is `RCA₀`.
* `RCA₀Star.induction`, `strong_induction`, `least_number`: bounded induction toolkit.
* `RCA₀Star.setOf_mem`: `Δ⁰₁` comprehension. The closure of `𝔐.sets` under Boolean operations is
  `Model.DeltaComprehensionScheme.empty_mem`
  ([`Theories.Basic`](##ReverseMath.Theories.Basic)) and its companions, applied to
  `RCA₀Star.delta01_comprehension`.

## Implementation notes

Totality of exponentiation is stated with Foundation's `Exponential x y`, the formula
`y = 2ˣ` of `ℒₒᵣ` from its bounded-arithmetic library
([`Exponential.Exp`](##Foundation.FirstOrder.Arithmetic.Exponential.Exp)). It is `Σ⁰₀` (a bounded
formula of Gödel-β type: `y = 2ˣ` iff there are
sequences `X, Y ≤ y⁴` coded in `y⁴` that witness the doubling), and over `𝗜𝚺₀` it has the
properties of the graph of `2ˣ` (functionality, `Exponential x y → Exponential (x + 1) (2y)`, …).
So the axiom `∀ x ∃ y, Exponential x y` says exactly what `∀ x ∃ y (y = 2ˣ)` says in
[Simpson2009], without a choice of coding, and the whole of Foundation's library on `Exponential`
applies in a model of `RCA₀*` through the instance `RCA₀Star.Base.models_ISigma0`. The function
`Exp.exp` of Foundation is available only over `𝗜𝚺₁` (its totality is proved there) and so is not
used in the definition.

`RCA₀*` does not prove `Σ⁰₁` induction (`IΣ⁰₁`), so it is strictly weaker than `RCA₀`
([`not_rca₀Star_entails_rca₀`](##ReverseMath.not_rca₀Star_entails_rca₀)). The countermodel has
nonstandard numbers, because the two systems have the same ω-models. `RCA₀*` does prove `Σ⁰₁`
bounding (`BΣ⁰₁`; [Simpson2009], Theorem X.4.2), which the library does not show.

## See also

* [`Theories.Basic`](##ReverseMath.Theories.Basic): `RCA₀` and the other subsystems.
* [`RCA0.Basic`](##ReverseMath.RCA0.Basic): the corresponding toolkit for `RCA₀`. Both systems
  share their basic axioms `𝗣𝗔⁻` and `Δ⁰₁` comprehension with it, by design.
* [`NonstandardModel.ExponentialCut`](##ReverseMath.NonstandardModel.ExponentialCut): models of
  `RCA₀*` as initial segments of models of `RCA₀`; `RCA₀*` does not prove `RCA₀`.

## References

* [Simpson2009]
* [SimpsonSmith1986]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ### The system -/

/-- The part of `RCA₀*` needed to state totality of exponentiation: the basic axioms and `Σ⁰₀`
induction. Foundation's `Exponential` is defined over `𝗜𝚺₀`, which this class provides
(`RCA₀Star.Base.models_ISigma0`), so the exponentiation axiom of `RCA₀Star` can be stated
only after it. -/
class RCA₀Star.Base (𝔐 : Model.{u}) : Prop where
  /-- The first-order part satisfies the basic axioms `𝗣𝗔⁻`. -/
  basic : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻
  /-- `Σ⁰₀` (bounded) induction. -/
  sigma00_induction : 𝔐.InductionScheme (𝚺⁰ 0)

/-- The first-order part of a model of `RCA₀Star.Base` satisfies the basic axioms `𝗣𝗔⁻`. -/
instance (𝔐 : Model.{u}) [RCA₀Star.Base 𝔐] : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := RCA₀Star.Base.basic

/-- The first-order part of a model of `RCA₀Star.Base` satisfies `𝗜𝚺₀`. -/
instance RCA₀Star.Base.models_ISigma0 (𝔐 : Model.{u}) [RCA₀Star.Base 𝔐] :
    𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ :=
  ISigma0.models_ISigma (n := 0) RCA₀Star.Base.sigma00_induction

/-- `𝔐` is a model of `RCA₀*` ([Simpson2009], Definition X.4.1): basic axioms, `Σ⁰₀` induction,
totality of exponentiation (`Exponential x y` is Foundation's bounded formula for `y = 2ˣ`), and
`Δ⁰₁` comprehension. -/
class RCA₀Star (𝔐 : Model.{u}) : Prop extends RCA₀Star.Base 𝔐 where
  /-- Totality of exponentiation: `∀ x, ∃ y, y = 2ˣ`. -/
  exp_total : ∀ x : 𝔐.N, ∃ y, Exponential x y
  /-- `Δ⁰₁` comprehension. -/
  delta01_comprehension : 𝔐.DeltaComprehensionScheme 1

/-- `RCA₀` proves totality of exponentiation (Foundation's `Exponential.range_exists` in the
`𝗜𝚺₁` part), hence `RCA₀*`. -/
instance RCA₀.toRCA₀Star (𝔐 : Model.{u}) [RCA₀ 𝔐] : RCA₀Star 𝔐 where
  basic := RCA₀.basic
  sigma00_induction P hP := RCA₀.sigma01_induction P hP.arithHier_zero
  exp_total := Exponential.range_exists
  delta01_comprehension := RCA₀.delta01_comprehension

/-- `RCA₀` is `RCA₀*` together with `Σ⁰₁` induction ([Simpson2009], §X.4, after Definition
X.4.1). -/
theorem rca₀_iff_rca₀Star (𝔐 : Model.{u}) : RCA₀ 𝔐 ↔ RCA₀Star 𝔐 ∧ ISigma0 1 𝔐 :=
  ⟨fun _ ↦ ⟨inferInstance, iSigma0_one 𝔐⟩, fun ⟨h, hI⟩ ↦
    { basic := h.basic, sigma01_induction := hI,
      delta01_comprehension := h.delta01_comprehension }⟩

/-- `RCA₀ ⊨ RCA₀*`. -/
theorem rca₀_entails_rca₀Star : RCA₀ ⊨ₛ @RCA₀Star := fun _ _ ↦ RCA₀.toRCA₀Star _

/-! ### Toolkit -/

namespace RCA₀Star

variable {𝔐 : Model.{u}} [RCA₀Star 𝔐]

/-- `Σ⁰₀` (bounded) induction. -/
theorem induction {P : 𝔐.N → Prop} (zero : P 0) (succ : ∀ x, P x → P (x + 1)) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚺⁰ 0) P := by rm_definability) : P x :=
  RCA₀Star.Base.sigma00_induction P hP zero succ x

/-- Bounded induction is `IΣ⁰₀`, a principle in the sense of
[`Theories.Induction`](##ReverseMath.Theories.Induction). -/
theorem iSigma0_zero : ISigma0 0 𝔐 := RCA₀Star.Base.sigma00_induction

/-- Strong (course-of-values) bounded induction. -/
theorem strong_induction {P : 𝔐.N → Prop} (ind : ∀ x, (∀ y < x, P y) → P x) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚺⁰ 0) P := by rm_definability) : P x :=
  Model.InductionScheme.strong (Γ := 𝚺) (n := 0) RCA₀Star.Base.sigma00_induction hP ind x

/-- The bounded least number principle (`LΣ⁰₀`, from `iSigma0_iff_lSigma0`). -/
theorem least_number {P : 𝔐.N → Prop} {a : 𝔐.N} (ha : P a)
    (hP : 𝔐.DefinablePred (𝚺⁰ 0) P := by rm_definability) : ∃ x, P x ∧ ∀ y < x, ¬P y :=
  iSigma0_iff_lSigma0.1 iSigma0_zero P hP ⟨a, ha⟩

/-- `Δ⁰₁` comprehension: a set defined both by a `Σ⁰₁` and by a `Π⁰₁` formula with parameters is
in the model. -/
theorem setOf_mem {P : 𝔐.N → Prop} (hσ : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability)
    (hπ : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : {x | P x} ∈ 𝔐.sets :=
  RCA₀Star.delta01_comprehension P hσ hπ

end RCA₀Star

end ReverseMath
