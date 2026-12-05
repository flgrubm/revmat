module

public import ReverseMath.Theories.Basic

/-!
# ω-models

An ω-model has the standard natural numbers as its first-order part; it is determined by its
second-order part `𝓢 ⊆ 𝒫(ℕ)` ([Simpson2009], §VIII.1). In an ω-model induction holds for every
formula, so being a model of [`RCA₀`](##ReverseMath.RCA₀), [`ACA₀`](##ReverseMath.ACA₀), … is a
closure property of `𝓢` alone.

## Main definitions

* `Model.omega`: the ω-model with second-order part `𝓢`.
* `Model.full`: the ω-model of all subsets of `ℕ`, a model of `Z₂`.

## Main results

* `Model.omega_inductionScheme`: full induction holds in every ω-model.
* `Model.rca₀_omega_iff`, `Model.aca₀_omega_iff`: the ω-models of `RCA₀` and `ACA₀`.

## See also

* [`OmegaModel.Computable`](##ReverseMath.OmegaModel.Computable): `REC`, the computable sets.
* [`OmegaModel.Arith`](##ReverseMath.OmegaModel.Arith): `ARITH`, the arithmetical sets.

## References

* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

/-- The ω-model with second-order part `𝓢`. -/
abbrev omega (𝓢 : Set (Set ℕ)) : Model.{0} := ⟨ℕ, 𝓢⟩

/-- The numbers of `omega 𝓢` are the standard natural numbers. -/
@[simp] lemma omega_N (𝓢 : Set (Set ℕ)) : (omega 𝓢).N = ℕ := rfl

/-- The sets of `omega 𝓢` are the members of `𝓢`. -/
@[simp] lemma omega_sets (𝓢 : Set (Set ℕ)) : (omega 𝓢).sets = 𝓢 := rfl

variable (𝓢 : Set (Set ℕ))

/-- The first-order part of an ω-model satisfies the basic axioms `𝗣𝗔⁻`, being `ℕ`. -/
lemma omega_basic : (omega 𝓢).N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := by
  exact inferInstanceAs (ℕ↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻)

/-- Induction holds in an ω-model for every formula. -/
lemma omega_inductionScheme (c : FormulaClass) : (omega 𝓢).InductionScheme c :=
  fun _ _ h0 hs x ↦ Nat.rec h0 (fun n ih ↦ hs n ih) x

/-- An ω-model is a model of `RCA₀` iff its second-order part is closed under `Δ⁰₁`
definability with parameters. -/
lemma rca₀_omega_iff : RCA₀ (omega 𝓢) ↔ (omega 𝓢).DeltaComprehensionScheme 1 :=
  ⟨fun h ↦ h.delta01_comprehension, fun h ↦
    { basic := omega_basic 𝓢
      sigma01_induction := omega_inductionScheme 𝓢 _
      delta01_comprehension := h }⟩

/-- An ω-model is a model of `ACA₀` iff its second-order part is closed under arithmetical
definability with parameters. -/
lemma aca₀_omega_iff : ACA₀ (omega 𝓢) ↔ (omega 𝓢).ComprehensionScheme .arith :=
  ⟨fun h ↦ h.arith_comprehension, fun h ↦
    { (rca₀_omega_iff 𝓢).2 fun P h₁ _ ↦
        h P (Model.Definable.arith_of_arithHier h₁) with
      arith_comprehension := h }⟩

/-- The full ω-model: all subsets of `ℕ`. -/
abbrev full : Model.{0} := omega Set.univ

/-- The full ω-model satisfies `Z₂`: it has every subset of `ℕ`, so every comprehension instance
holds. -/
instance : Z₂ full where
  toACA₀ := (aca₀_omega_iff _).2 fun _ _ ↦ Set.mem_univ _
  full_comprehension _ _ := Set.mem_univ _

end Model

end ReverseMath
