import ReverseMath.OmegaModel.Basic
import ReverseMath.Model.FirstOrder
import Mathlib.Computability.Halting
import Foundation.FirstOrder.Arithmetic.R0.Representation

/-!
# The ω-model `REC` of computable sets

`REC`, the ω-model whose sets are the computable subsets of `ℕ`, is the minimal ω-model of
`RCA₀` (Simpson, §VIII.1). It is not a model of `ACA₀`: the halting set is `Σ⁰₁`-definable
without parameters but not computable. Hence `RCA₀` does not prove `ACA₀`.

## Main results

* `Model.REC`, `Model.rec_rca₀`: `REC` is a model of `RCA₀`.
* `Model.not_aca₀_rec`: `REC` is not a model of `ACA₀`.
* `not_rca₀_entails_aca`: `¬(RCA₀ ⊨ₛ ACA)`.
-/

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

/-- The computable subsets of `ℕ`. -/
def recSets : Set (Set ℕ) := {X | ComputablePred (· ∈ X)}

/-- The ω-model `REC` of the computable sets. -/
abbrev REC : Model.{0} := omega recSets

/-- `REC` is a model of `RCA₀`: a set that is `Δ⁰₁`-definable from computable parameters is
computable. -/
instance rec_rca₀ : RCA₀ REC := by
  sorry

/-- `REC` is not a model of `ACA₀`. -/
theorem not_aca₀_rec : ¬ACA₀ REC := by
  sorry

end Model

/-- `RCA₀` does not prove arithmetical comprehension. -/
theorem not_rca₀_entails_aca : ¬(RCA₀ ⊨ₛ ACA) :=
  not_entails_of_model Model.REC inferInstance fun h ↦
    Model.not_aca₀_rec ((aca₀_iff _).2 ⟨inferInstance, h⟩)

end ReverseMath
