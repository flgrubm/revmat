module

public import ReverseMath.NonstandardModel.Basic
public import Foundation.FirstOrder.Incompleteness.Examples
public import Foundation.FirstOrder.Arithmetic.Definability.Absoluteness

/-!
# `RCA₀` does not prove the consistency of `𝗜𝚺₁`

Gödel's second incompleteness theorem gives a model of [`RCA₀`](##ReverseMath.RCA₀) in which the
consistency of `𝗜𝚺₁` fails. The model is not an ω-model.

## Main results

* `exists_model_isigma1_not_con`: there is a model `M : Type` of `𝗜𝚺₁` in which the consistency
  sentence `Con(𝗜𝚺₁)` is false (Gödel's second theorem and Foundation's completeness theorem
  for arithmetic).
* `exists_nonstandard_of_not_models`: a first-order model of `𝗣𝗔⁻` that fails a sentence true in
  `ℕ` has a nonstandard element.
* `not_rca₀_entails_con_isigma1`: `¬(RCA₀ ⊨ₛ Con(𝗜𝚺₁))`, that is, some model of `RCA₀` fails
  `Con(𝗜𝚺₁)` ([`Entails`](##ReverseMath.Entails)).
* `exists_nonstandard_rca₀_not_con`: a model of `RCA₀` that falsifies `Con(𝗜𝚺₁)`, built as
  `Model.ofFirstOrder M`, whose first-order part has a nonstandard element.

## Implementation notes

Models live in `Type` (universe `0`), as `⊨ₛ` requires. Foundation's `Arithmetic.complete` is
universe polymorphic: instantiated at universe `0`, it needs `Con(𝗜𝚺₁)` only in the models in
`Type`, so a failure of provability yields a countermodel there, with no `ULift`.

## See also

* [`NonstandardModel.Basic`](##ReverseMath.NonstandardModel.Basic): `Model.ofFirstOrder`, the
  construction of models of `RCA₀` from models of `𝗜𝚺₁`.
* [`NonstandardModel.Peano`](##ReverseMath.NonstandardModel.Peano): the same for `ACA₀` and
  `Con(𝗣𝗔)`.
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- The consistency of `𝗜𝚺₁`, as a sentence of arithmetic. -/
noncomputable abbrev conISigma1 : ArithmeticSentence := (𝗜𝚺₁ : ArithmeticTheory).consistent

/-- `Con(𝗜𝚺₁)` is true in `ℕ`. -/
lemma conISigma1_nat : ℕ↓[ℒₒᵣ] ⊧ conISigma1 :=
  Semantics.ModelsSet.models (T := 𝗜𝚺₁ ∪ 𝗜𝚺₁.Con) ℕ↓[ℒₒᵣ] (Set.mem_union_right _ rfl)

/-- **A model of `𝗜𝚺₁` in `Type` in which `Con(𝗜𝚺₁)` fails.** -/
theorem exists_model_isigma1_not_con :
    ∃ (M : Type) (_ : ORingStructure M), M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ ∧ ¬M↓[ℒₒᵣ] ⊧ conISigma1 := by
  by_contra hcon
  push Not at hcon
  refine consistent_unprovable 𝗜𝚺₁ ?_
  exact Arithmetic.complete 𝗜𝚺₁ _ fun M _ hM ↦ hcon M ‹_› hM

/-- A first-order model of `𝗣𝗔⁻` that disagrees with `ℕ` on a sentence has a nonstandard
element: one that is not the value of a numeral. -/
theorem exists_nonstandard_of_not_models {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    {σ : ArithmeticSentence} (hℕ : ℕ↓[ℒₒᵣ] ⊧ σ) (hM : ¬M↓[ℒₒᵣ] ⊧ σ) :
    ∃ x : M, ∀ n : ℕ, x ≠ ORingStructure.numeral n := by
  by_contra h
  push Not at h
  have hsurj : Function.Surjective (Nat.cast : ℕ → M) := fun x ↦ by
    obtain ⟨n, hn⟩ := h x
    exact ⟨n, by rw [hn, numeral_eq_natCast_app]⟩
  let I : ℕ ≃ M := Equiv.ofBijective Nat.cast ⟨Nat.cast_injective, hsurj⟩
  let e := natCastEmbedding M
  have hI : ∀ n, I n = e n := fun n ↦ rfl
  have hequiv : ℕ↓[ℒₒᵣ] ≡ₑ[ℒₒᵣ] M↓[ℒₒᵣ] := by
    refine Tarski.Structure.ElementaryEquiv.of_equiv I ?_ ?_
    · intro k R v₁ v₂ hv
      obtain rfl : v₂ = I ∘ v₁ := funext fun i ↦ (hv i).symm
      exact (Tarski.Structure.EmbeddingClass.rel e R v₁).symm
    · intro k f v₁ v₂ hv
      obtain rfl : v₂ = I ∘ v₁ := funext fun i ↦ (hv i).symm
      exact Tarski.Structure.EmbeddingClass.func e f v₁
  exact hM (hequiv.models.mp hℕ)

/-- **`RCA₀` does not prove `Con(𝗜𝚺₁)`.** The countermodel is `Model.ofFirstOrder M` for a model
`M` of `𝗜𝚺₁ + ¬Con(𝗜𝚺₁)`; unlike the other countermodels of the library, it is no ω-model
(`exists_nonstandard_rca₀_not_con`). -/
theorem not_rca₀_entails_con_isigma1 :
    ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ 𝔐.N↓[ℒₒᵣ] ⊧ conISigma1) := by
  obtain ⟨M, _, hM, hcon⟩ := exists_model_isigma1_not_con
  exact not_entails_of_model (Model.ofFirstOrder M) inferInstance hcon

/-- A countermodel to `Con(𝗜𝚺₁)` that is a model of `RCA₀` and has a nonstandard element. -/
theorem exists_nonstandard_rca₀_not_con :
    ∃ 𝔐 : Model.{0}, RCA₀ 𝔐 ∧ ¬𝔐.N↓[ℒₒᵣ] ⊧ conISigma1 ∧
      ∃ x : 𝔐.N, ∀ n : ℕ, x ≠ ORingStructure.numeral n := by
  obtain ⟨M, _, hM, hcon⟩ := exists_model_isigma1_not_con
  have : (Model.ofFirstOrder M).N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstanceAs (M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻)
  exact ⟨Model.ofFirstOrder M, inferInstance, hcon, exists_nonstandard_of_not_models
    (M := M) conISigma1_nat hcon⟩

end ReverseMath
