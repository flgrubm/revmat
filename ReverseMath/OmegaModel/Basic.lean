import ReverseMath.Theories.Basic

/-!
# ω-models

An ω-model has the standard natural numbers as its first-order part; it is determined by its
second-order part `𝓢 ⊆ 𝒫(ℕ)` (Simpson, §VIII.1). In an ω-model induction holds for every
formula, so being a model of `RCA₀`, `ACA₀`, … is a closure property of `𝓢` alone.

## Main definitions and results

* `Model.omega 𝓢`: the ω-model with second-order part `𝓢`.
* `Model.omega_inductionScheme`: full induction holds in every ω-model.
* `Model.rca₀_omega_iff`, `Model.aca₀_omega_iff`: the ω-models of `RCA₀` and `ACA₀`.
* `Model.full`: the ω-model of all subsets of `ℕ`, a model of `Z₂`.
-/

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

/-- The ω-model with second-order part `𝓢`. -/
def omega (𝓢 : Set (Set ℕ)) : Model.{0} := ⟨ℕ, 𝓢⟩

@[simp] lemma omega_N (𝓢 : Set (Set ℕ)) : (omega 𝓢).N = ℕ := rfl

@[simp] lemma omega_sets (𝓢 : Set (Set ℕ)) : (omega 𝓢).sets = 𝓢 := rfl

variable (𝓢 : Set (Set ℕ))

lemma omega_basic : (omega 𝓢).N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := by
  sorry

/-- Induction holds in an ω-model for every formula. -/
lemma omega_inductionScheme (c : FormulaClass) : (omega 𝓢).InductionScheme c := by
  sorry

/-- An ω-model is a model of `RCA₀` iff its second-order part is closed under `Δ⁰₁`
definability with parameters. -/
lemma rca₀_omega_iff : RCA₀ (omega 𝓢) ↔ (omega 𝓢).DeltaComprehensionScheme 1 := by
  sorry

/-- An ω-model is a model of `ACA₀` iff its second-order part is closed under arithmetical
definability with parameters. -/
lemma aca₀_omega_iff : ACA₀ (omega 𝓢) ↔ (omega 𝓢).ComprehensionScheme .arith := by
  sorry

/-- The full ω-model: all subsets of `ℕ`. -/
abbrev full : Model.{0} := omega Set.univ

instance : Z₂ full := by
  sorry

end Model

end ReverseMath
