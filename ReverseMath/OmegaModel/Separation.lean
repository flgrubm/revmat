module

public import ReverseMath.Principles.SigmaSep
public import ReverseMath.OmegaModel.Computable

/-!
# `REC` is not a model of `WKL₀`

The two sets `{e | φₑ(e) = 0}` and `{e | φₑ(e) = 1}` are computably enumerable, disjoint and
computably inseparable. If a computable `X` separated them, the index `e` of the
characteristic function of `X` would satisfy `e ∈ X ↔ φₑ(e) = 1 ↔ e ∉ X`. So `Σ⁰₁` separation
fails in `REC`. Because `WKL₀` proves `Σ⁰₁` separation (`Principles/SigmaSep.lean`), `REC` is not a
model of `WKL₀`, and `RCA₀` does not prove weak König's lemma.

This route avoids the Kleene tree. Mathlib provides the computability theory (codes,
`Nat.Partrec.Code.eval`), and Foundation's representation theorem turns computably enumerable
sets into `Σ₁` definitions.

## Main results

* `Model.not_sigma01Sep_rec`: `Σ⁰₁` separation fails in `REC`.
* `Model.not_wkl₀_rec`: `REC` is not a model of `WKL₀`.
* `not_rca₀_entails_wkl₀`: `¬(RCA₀ ⊨ₛ WKL₀)`.
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

/-- `Σ⁰₁` separation fails in `REC`: computably inseparable c.e. sets exist. -/
theorem not_sigma01Sep_rec : ¬Sigma01Sep REC := by
  sorry

/-- `REC` is not a model of `WKL₀`. -/
theorem not_wkl₀_rec : ¬WKL₀ REC := fun _ ↦ not_sigma01Sep_rec WKL₀.sigma01Sep

end Model

/-- `RCA₀` does not prove weak König's lemma. -/
theorem not_rca₀_entails_wkl₀ : ¬(RCA₀ ⊨ₛ WKL₀) :=
  not_entails_of_model Model.REC inferInstance Model.not_wkl₀_rec

end ReverseMath
