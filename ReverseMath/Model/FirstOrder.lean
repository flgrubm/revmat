import ReverseMath.RCA0.Basic
import Foundation.FirstOrder.Arithmetic.Schemata
import Foundation.FirstOrder.Arithmetic.Definability

/-!
# The first-order part

Foundation's first-order arithmetic embeds into `L₂` (`FirstOrder.Semiformula.toSecondOrder`).
This file shows that the embedding preserves truth and the arithmetical hierarchy, and
draws two consequences:

* `Model.Definable.of_firstOrder`: a predicate that Foundation shows definable in the
  first-order part (for instance with its `definability` tactic, for all the functions of its
  `𝗜𝚺₁` library: pairing, sequences, exponentiation, …) is definable in the model at the same
  level. This is how Foundation's coding machinery feeds comprehension and induction.
* The first-order part of a model of `RCA₀` is a model of `𝗜𝚺₁`, so all of Foundation's
  `𝗜𝚺₁` library is available in `𝔐.N` (instance `RCA₀.models_ISigma1`).
-/

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {Ξ ξ : Type*} {N : ℕ}

namespace Model

variable {𝔐 : Model.{u}}

/-- The embedding of first-order formulas preserves truth. -/
@[simp] lemma realize_toSecondOrder {k : ℕ} (φ : FirstOrder.Semiformula ℒₒᵣ 𝔐.N k)
    (v : Fin k → 𝔐.N) :
    𝔐.Realize (φ.toSecondOrder 𝔐.sets 0) v ↔ FirstOrder.Semiformula.Eval v id φ := by
  sorry

/-- The embedding of first-order formulas preserves the arithmetical hierarchy. -/
lemma isArithHier_toSecondOrder {Γ : Polarity} {s n : ℕ} {φ : FirstOrder.Semiformula ℒₒᵣ ξ n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) : IsArithHier Γ s (φ.toSecondOrder Ξ N) := by
  sorry

/-- A predicate on the first-order part that Foundation shows `𝚺ᴬ_[s]`/`𝚷ᴬ_[s]`-definable with
parameters is definable in `𝔐` at the same level. -/
lemma Definable.of_firstOrder {Γ : Polarity} {s k : ℕ} {P : (Fin k → 𝔐.N) → Prop}
    (h : Bounding.HierarchySymbol.Definable
      (V := 𝔐.N) (⟨(Γ : SigmaPiDelta), s⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) P) :
    𝔐.Definable (.arithHier Γ s) P := by
  sorry

end Model

/-- The first-order part of a model of `RCA₀` satisfies `𝗜𝚺₁`. -/
instance RCA₀.models_ISigma1 (𝔐 : Model.{u}) [RCA₀ 𝔐] : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := by
  sorry

end ReverseMath
