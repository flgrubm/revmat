module

public import ReverseMath.Model.Analytical
public import ReverseMath.RCA0.Basic

/-!
# `Π¹ₛ` and `Σ¹ₛ` comprehension

`Π¹ₛ` comprehension and `Σ¹ₛ` comprehension are equivalent over `RCA₀`: the complement of a set
defined by a `Σ¹ₛ` formula is defined by the negated, `Π¹ₛ`, formula, and sets of a model of
`RCA₀` are closed under complement ([Simpson2009], §I.5). In particular `Π¹₁-CA₀` is
`ACA₀` with `Σ¹₁` comprehension.

## Main results

* `RCA₀.comprehension_pi_iff_sigma`: `Π¹ₛ` comprehension ↔ `Σ¹ₛ` comprehension, over `RCA₀`.
* `RCA₀.comprehension_pi11_iff_sigma11`: the case `s = 1`.
* `Pi11CA₀.sigma11_comprehension`, `Pi11CA₀.of_sigma11_comprehension`: `Π¹₁-CA₀` is `ACA₀` with
  `Σ¹₁` comprehension.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder

/-- Comprehension for a class `c` follows from comprehension for a class `c'` of negations: the set
defined by `P` is the complement of the set defined by `¬P`, and `RCA₀` sets are closed under
complement. -/
private lemma comprehensionScheme_of_not (𝔐 : Model.{u}) [RCA₀ 𝔐] {c c' : FormulaClass}
    (hdual : ∀ P : 𝔐.N → Prop, 𝔐.DefinablePred c P → 𝔐.DefinablePred c' fun x ↦ ¬P x)
    (h : 𝔐.ComprehensionScheme c') : 𝔐.ComprehensionScheme c := by
  intro P hP
  have hc := h (fun x ↦ ¬P x) (hdual P hP)
  have : {x | P x} = {x | ¬P x}ᶜ := by ext; simp
  rw [this]
  exact RCA₀.compl_mem hc

/-- **`Π¹ₛ` comprehension is equivalent to `Σ¹ₛ` comprehension** over `RCA₀`
([Simpson2009], §I.5). A set defined by a `Σ¹ₛ` formula `φ` is the complement of the set
defined by the `Π¹ₛ` formula `¬φ`, and conversely. -/
theorem RCA₀.comprehension_pi_iff_sigma (𝔐 : Model.{u}) [RCA₀ 𝔐] (s : ℕ) :
    𝔐.ComprehensionScheme (𝚷¹ s) ↔ 𝔐.ComprehensionScheme (𝚺¹ s) :=
  ⟨comprehensionScheme_of_not 𝔐 fun _ hP ↦ Model.Definable.not_sigma1 hP,
    comprehensionScheme_of_not 𝔐 fun _ hP ↦ Model.Definable.not_pi1 hP⟩

/-- **`Π¹₁` comprehension is equivalent to `Σ¹₁` comprehension** over `RCA₀`
([Simpson2009], §I.5). -/
theorem RCA₀.comprehension_pi11_iff_sigma11 (𝔐 : Model.{u}) [RCA₀ 𝔐] :
    𝔐.ComprehensionScheme (𝚷¹ 1) ↔ 𝔐.ComprehensionScheme (𝚺¹ 1) :=
  RCA₀.comprehension_pi_iff_sigma 𝔐 1

/-- A model of `Π¹₁-CA₀` satisfies `Σ¹₁` comprehension. -/
theorem Pi11CA₀.sigma11_comprehension (𝔐 : Model.{u}) [Pi11CA₀ 𝔐] :
    𝔐.ComprehensionScheme (𝚺¹ 1) :=
  (RCA₀.comprehension_pi11_iff_sigma11 𝔐).1 Pi11CA₀.pi11_comprehension

/-- A model of `ACA₀` with `Σ¹₁` comprehension is a model of `Π¹₁-CA₀`. -/
theorem Pi11CA₀.of_sigma11_comprehension (𝔐 : Model.{u}) [ACA₀ 𝔐]
    (h : 𝔐.ComprehensionScheme (𝚺¹ 1)) : Pi11CA₀ 𝔐 :=
  { ‹ACA₀ 𝔐› with pi11_comprehension := (RCA₀.comprehension_pi11_iff_sigma11 𝔐).2 h }

end ReverseMath
