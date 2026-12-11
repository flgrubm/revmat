module

public import ReverseMath.NonstandardModel.Peano
public import Foundation.FirstOrder.Incompleteness.Examples
public import Foundation.FirstOrder.Arithmetic.Definability.Absoluteness

/-!
# Models of `RCA₀` and `ACA₀` that fail their own consistency

Gödel's second incompleteness theorem gives, for `T = 𝗜𝚺₁` and `T = 𝗣𝗔`, a first-order model of `T`
in which `Con(T)` fails. The second-order models built from it
([`Model.ofFirstOrder`](##ReverseMath.Model.ofFirstOrder),
[`Model.ofFirstOrderArith`](##ReverseMath.Model.ofFirstOrderArith)) satisfy
[`RCA₀`](##ReverseMath.RCA₀) and [`ACA₀`](##ReverseMath.ACA₀) respectively and fail `Con(T)`. They
are not ω-models. Hence `RCA₀` does not prove `Con(𝗜𝚺₁)` and `ACA₀` does not prove `Con(𝗣𝗔)`. In
[Simpson2009] this follows from Gödel's theorem and the first-order parts of `RCA₀` and `ACA₀`
(Corollaries IX.1.11 and IX.1.6).

## Main results

* `exists_model_not_con`: for a consistent arithmetic theory `T` that is `Δ₁`-definable and extends
  `𝗜𝚺₁`, there is a model `M : Type` of `T` in which `Con(T)` is false (Gödel's second theorem
  and Foundation's completeness theorem for arithmetic).
* `exists_nonstandard_of_not_models`: a first-order model of `𝗣𝗔⁻` that fails a sentence true in
  `ℕ` has a nonstandard element.
* `not_rca₀_entails_con_isigma1`: `¬(RCA₀ ⊨ₛ Con(𝗜𝚺₁))`, that is, some model of `RCA₀` fails
  `Con(𝗜𝚺₁)` ([`Entails`](##ReverseMath.Entails)).
* `not_aca₀_entails_con_peano`: `¬(ACA₀ ⊨ₛ Con(𝗣𝗔))`.
* `exists_nonstandard_rca₀_not_con`, `exists_nonstandard_aca₀_not_con`: the countermodels have a
  nonstandard element.

## Implementation notes

Models live in `Type` (universe `0`), as `⊨ₛ` requires. Foundation's `Arithmetic.complete` is
universe polymorphic: instantiated at universe `0`, it needs `Con(T)` only in the models in
`Type`, so a failure of provability yields a countermodel there, with no `ULift`.

## See also

* [`NonstandardModel.Basic`](##ReverseMath.NonstandardModel.Basic): `Model.ofFirstOrder`, the
  construction of models of `RCA₀` from models of `𝗜𝚺₁`.
* [`NonstandardModel.Peano`](##ReverseMath.NonstandardModel.Peano): `Model.ofFirstOrderArith`, the
  same for `ACA₀` and `𝗣𝗔`.

## References

* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic FFL.Entailment

/-- `Con(T)` is true in `ℕ`, for a `Δ₁`-definable theory `T` that `ℕ` satisfies. -/
lemma consistent_nat (T : ArithmeticTheory) [T.Δ₁] [𝗜𝚺₁ ⪯ T] [ℕ↓[ℒₒᵣ] ⊧* T] :
    ℕ↓[ℒₒᵣ] ⊧ T.consistent.val :=
  Semantics.ModelsSet.models (T := T ∪ T.Con) ℕ↓[ℒₒᵣ] (Set.mem_union_right _ rfl)

/-- **Gödel's second incompleteness theorem as a countermodel.** A consistent
`Δ₁`-definable arithmetic theory `T` extending `𝗜𝚺₁` has a model `M : Type` in which `Con(T)`
fails. -/
theorem exists_model_not_con (T : ArithmeticTheory) [T.Δ₁] [𝗜𝚺₁ ⪯ T] [Consistent T] :
    ∃ (M : Type) (_ : ORingStructure M), M↓[ℒₒᵣ] ⊧* T ∧ ¬M↓[ℒₒᵣ] ⊧ T.consistent.val := by
  by_contra hcon
  push Not at hcon
  exact consistent_unprovable T (Arithmetic.complete T _ fun M _ hM ↦ hcon M ‹_› hM)

/-- The consistency of `𝗜𝚺₁`, as a sentence of arithmetic. -/
noncomputable abbrev conISigma1 : ArithmeticSentence := (𝗜𝚺₁ : ArithmeticTheory).consistent

/-- The consistency of `𝗣𝗔`, as a sentence of arithmetic. -/
noncomputable abbrev conPeano : ArithmeticSentence := (𝗣𝗔 : ArithmeticTheory).consistent

/-- A first-order model of `𝗣𝗔⁻` that disagrees with `ℕ` on a sentence has a nonstandard
element: one that is not the value of a numeral.

Proof: if every element is a numeral, `x ↦ x` identifies `ℕ` with `M` as structures, so they are
elementarily equivalent and agree on `σ`. -/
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

/-- **`RCA₀` does not prove `Con(𝗜𝚺₁)`**, by Gödel's second incompleteness theorem and
[Simpson2009], Corollary IX.1.11. The countermodel is `Model.ofFirstOrder M` for a model `M` of
`𝗜𝚺₁ + ¬Con(𝗜𝚺₁)`; unlike the other countermodels of the library, it is no ω-model
(`exists_nonstandard_rca₀_not_con`). -/
theorem not_rca₀_entails_con_isigma1 :
    ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ 𝔐.N↓[ℒₒᵣ] ⊧ conISigma1) := by
  obtain ⟨M, _, hM, hcon⟩ := exists_model_not_con 𝗜𝚺₁
  exact not_entails_of_model (Model.ofFirstOrder M) inferInstance hcon

/-- A countermodel to `Con(𝗜𝚺₁)` that is a model of `RCA₀` and has a nonstandard element. -/
theorem exists_nonstandard_rca₀_not_con :
    ∃ 𝔐 : Model.{0}, RCA₀ 𝔐 ∧ ¬𝔐.N↓[ℒₒᵣ] ⊧ conISigma1 ∧
      ∃ x : 𝔐.N, ∀ n : ℕ, x ≠ ORingStructure.numeral n := by
  obtain ⟨M, _, hM, hcon⟩ := exists_model_not_con 𝗜𝚺₁
  have : (Model.ofFirstOrder M).N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstanceAs (M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻)
  exact ⟨Model.ofFirstOrder M, inferInstance, hcon, exists_nonstandard_of_not_models
    (M := M) (consistent_nat 𝗜𝚺₁) hcon⟩

/-- **`ACA₀` does not prove `Con(𝗣𝗔)`**, by Gödel's second incompleteness theorem and [Simpson2009],
Corollary IX.1.6. -/
theorem not_aca₀_entails_con_peano :
    ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ 𝔐.N↓[ℒₒᵣ] ⊧ conPeano) := by
  obtain ⟨M, _, hM, hcon⟩ := exists_model_not_con 𝗣𝗔
  exact not_entails_of_model (Model.ofFirstOrderArith M) inferInstance hcon

/-- A countermodel to `Con(𝗣𝗔)` that is a model of `ACA₀` and has a nonstandard element. -/
theorem exists_nonstandard_aca₀_not_con :
    ∃ 𝔐 : Model.{0}, ACA₀ 𝔐 ∧ ¬𝔐.N↓[ℒₒᵣ] ⊧ conPeano ∧
      ∃ x : 𝔐.N, ∀ n : ℕ, x ≠ ORingStructure.numeral n := by
  obtain ⟨M, _, hM, hcon⟩ := exists_model_not_con 𝗣𝗔
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory hM
  exact ⟨Model.ofFirstOrderArith M, inferInstance, hcon,
    exists_nonstandard_of_not_models (M := M) (consistent_nat 𝗣𝗔) hcon⟩

end ReverseMath
