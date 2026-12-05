module

public import ReverseMath.Theories.Collection
public import ReverseMath.Principles.ACA

/-!
# `ACA₀` proves all arithmetical induction and bounding

In a model of `ACA₀` every arithmetical predicate is `Δ⁰₁` with parameters
([`ACA₀.deltaDefinable`](##ReverseMath.ACA₀.deltaDefinable)), so the induction, least number and
bounding schemes for all arithmetical formulas hold: `IΣ⁰ₙ`, `IΠ⁰ₙ`, `LΣ⁰ₙ`, `LΠ⁰ₙ`, `BΣ⁰ₙ` and
`BΠ⁰ₙ` for every `n` ([Simpson2009], §III.1). The classes are the library's generalized ones; the
schemes for the larger class of all arithmetical formulas are `ACA₀.inductionScheme`,
`ACA₀.boundingScheme`.

## Main results

* `ACA₀.inductionScheme`, `ACA₀.boundingScheme`, `ACA₀.leastNumberScheme`: the schemes for
  `FormulaClass.arith`.
* `iSigma0_of_aca₀` and its companions, and `aca₀_entails_iSigma0`: `ACA₀ ⊨ IΣ⁰ₙ`, `BΣ⁰ₙ`, ….

## See also

* [`Theories.Induction`](##ReverseMath.Theories.Induction): the schemes `ISigma0`, `BSigma0`, ….
* [`Principles.ACA`](##ReverseMath.Principles.ACA): arithmetical comprehension.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## Schemes for all arithmetical formulas -/

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

/-- Induction for all arithmetical formulas with parameters. -/
theorem inductionScheme : 𝔐.InductionScheme .arith :=
  fun _ hP zero succ x ↦ induction zero succ x hP

/-- The least number principle for all arithmetical formulas with parameters. -/
theorem leastNumberScheme : 𝔐.LeastNumberScheme .arith :=
  fun _ hP ⟨_, ha⟩ ↦ least_number ha hP

/-- Bounding for all arithmetical relations with parameters. -/
theorem boundingScheme : 𝔐.BoundingScheme .arith :=
  fun _ hR _ h ↦ bounding h hR

end ACA₀

/-! ## The fragments of the arithmetical hierarchy -/

variable (𝔐 : Model.{u}) [ACA₀ 𝔐] (n : ℕ)

/-- `ACA₀` proves `IΣ⁰ₙ`. -/
theorem iSigma0_of_aca₀ : ISigma0 n 𝔐 :=
  fun P hP ↦ ACA₀.inductionScheme P hP.arith_of_arithHier

/-- `ACA₀` proves `IΠ⁰ₙ`. -/
theorem iPi0_of_aca₀ : IPi0 n 𝔐 :=
  fun P hP ↦ ACA₀.inductionScheme P hP.arith_of_arithHier

/-- `ACA₀` proves `LΣ⁰ₙ`. -/
theorem lSigma0_of_aca₀ : LSigma0 n 𝔐 :=
  fun P hP ↦ ACA₀.leastNumberScheme P hP.arith_of_arithHier

/-- `ACA₀` proves `LΠ⁰ₙ`. -/
theorem lPi0_of_aca₀ : LPi0 n 𝔐 :=
  fun P hP ↦ ACA₀.leastNumberScheme P hP.arith_of_arithHier

/-- `ACA₀` proves `BΣ⁰ₙ`. -/
theorem bSigma0_of_aca₀ : BSigma0 n 𝔐 :=
  fun R hR ↦ ACA₀.boundingScheme R hR.arith_of_arithHier

/-- `ACA₀` proves `BΠ⁰ₙ`. -/
theorem bPi0_of_aca₀ : BPi0 n 𝔐 :=
  fun R hR ↦ ACA₀.boundingScheme R hR.arith_of_arithHier

/-- `ACA₀ ⊨ IΣ⁰ₙ`. -/
theorem aca₀_entails_iSigma0 : ACA₀ ⊨ₛ ISigma0 n := fun _ _ ↦ iSigma0_of_aca₀ _ n

/-- `ACA₀ ⊨ BΣ⁰ₙ`. -/
theorem aca₀_entails_bSigma0 : ACA₀ ⊨ₛ BSigma0 n := fun _ _ ↦ bSigma0_of_aca₀ _ n

end ReverseMath
