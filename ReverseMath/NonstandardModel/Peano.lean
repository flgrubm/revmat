module

public import ReverseMath.NonstandardModel.Incompleteness

/-!
# Models of `ACA₀` from models of `𝗣𝗔`

For a first-order model `M` of `𝗣𝗔`, `Model.ofFirstOrderArith M` is the `L₂` model whose sets are
all the first-order definable subsets of `M` with parameters. It is a model of
[`ACA₀`](##ReverseMath.ACA₀) ([Simpson2009], §IX.1). With Gödel's second incompleteness theorem
for `𝗣𝗔` this separates `ACA₀` from `Con(𝗣𝗔)` by a countermodel that is not an ω-model.

## Main definitions

* `Model.ofFirstOrderArith`: the model whose sets are the first-order definable subsets of `M`.

## Main results

* `Model.ofFirstOrderArith_aca₀`: it is a model of `ACA₀` if `M ⊧ 𝗣𝗔`.
* `exists_model_peano_not_con`: a model of `𝗣𝗔` in `Type` in which `Con(𝗣𝗔)` fails.
* `not_aca₀_entails_con_peano`: `¬(ACA₀ ⊨ₛ Con(𝗣𝗔))`, that is, some model of `ACA₀` fails
  `Con(𝗣𝗔)` ([`Entails`](##ReverseMath.Entails)).
* `exists_nonstandard_aca₀_not_con`: the countermodel has a nonstandard element.

## Implementation notes

A first-order formula of any complexity is `Σₛ` for some `s`; the arithmetical formulas of `L₂`
with such set parameters then define relations that are `Σₛ` for some `s` (Foundation's
`Bounding.HierarchySymbol.Definable`, which is closed under bounded quantification).

## See also

* [`NonstandardModel.Basic`](##ReverseMath.NonstandardModel.Basic): the analogous construction
  `Model.ofFirstOrder` for `RCA₀`.
* [`NonstandardModel.Incompleteness`](##ReverseMath.NonstandardModel.Incompleteness): the
  corresponding countermodel for `RCA₀`.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## The model of first-order definable sets -/

/-- The first-order definable subsets of `M`, with parameters from `M`: those that are `Σₛ` for
some `s`. -/
def arithSets (M : Type u) [ORingStructure M] : Set (Set M) :=
  {X | ∃ s : ℕ, Bounding.HierarchySymbol.DefinablePred
    (V := M) (⟨𝚺, s⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) (· ∈ X)}

namespace Model

/-- The `L₂` model on `M` whose sets are all its first-order definable subsets with parameters.
It is a model of `ACA₀` when `M ⊧ 𝗣𝗔` (`Model.ofFirstOrderArith_aca₀`). -/
abbrev ofFirstOrderArith (M : Type u) [ORingStructure M] : Model.{u} := ⟨M, arithSets M⟩

variable {M : Type u} [ORingStructure M]

private lemma sigma_mono {k s s' : ℕ} {P : (Fin k → M) → Prop}
    (h : Bounding.HierarchySymbol.Definable (V := M)
      (⟨𝚺, s⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) P) (hs : s ≤ s') :
    Bounding.HierarchySymbol.Definable (V := M)
      (⟨𝚺, s'⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) P := by
  rcases hs.lt_or_eq with hs | rfl
  · exact Bounding.HierarchySymbol.Definable.of_lt (Γ := 𝚺) h hs
  · exact h

private lemma definable_realize_toSecondOrder {n : ℕ} {ψ : FirstOrder.Semiformula ℒₒᵣ M n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 ψ) {φ : (ofFirstOrderArith M).Formula n}
    (hφ : φ = ψ.toSecondOrder (arithSets M) 0) :
    Bounding.HierarchySymbol.Definable (V := M) (⟨𝚺, 0⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ])
      fun v ↦ (ofFirstOrderArith M).Realize φ v := by
  subst hφ
  exact (Bounding.definable_of_hierarchy (Γ := 𝚺) h id).of_iff fun v ↦
    realize_toSecondOrder (𝔐 := ofFirstOrderArith M) ψ v

/-! ## `ofFirstOrderArith` is a model of `ACA₀` -/

/-- An arithmetical formula of `ofFirstOrderArith M` defines a first-order definable relation
of `M`: one that is `Σₛ` for some `s`. -/
theorem exists_definable_realize_of_isArith {n : ℕ} {φ : (ofFirstOrderArith M).Formula n}
    (h : IsArith φ) :
    ∃ s : ℕ, Bounding.HierarchySymbol.Definable (V := M)
      (⟨𝚺, s⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) fun v ↦ (ofFirstOrderArith M).Realize φ v := by
  induction h with
  | verum =>
    exact ⟨0, definable_realize_toSecondOrder (ψ := ⊤) (Bounding.Hierarchy.verum _ _ _) rfl⟩
  | falsum =>
    exact ⟨0, definable_realize_toSecondOrder (ψ := ⊥) (Bounding.Hierarchy.falsum _ _ _) rfl⟩
  | rel R v =>
    exact ⟨0, definable_realize_toSecondOrder (ψ := .rel R v) (Bounding.Hierarchy.rel _ _ R v) rfl⟩
  | nrel R v =>
    exact ⟨0,
      definable_realize_toSecondOrder (ψ := .nrel R v) (Bounding.Hierarchy.nrel _ _ R v) rfl⟩
  | @bvar _ X t => exact X.elim0
  | @nbvar _ X t => exact X.elim0
  | @fvar _ X t =>
    obtain ⟨s, hX⟩ := X.2
    exact ⟨s, (hX.retractiont ![t]).of_iff fun v ↦ realize_mem⟩
  | @nfvar _ X t =>
    obtain ⟨s, hX⟩ := X.2
    exact ⟨s + 1, (Bounding.HierarchySymbol.Definable.of_lt (Γ := 𝚺)
      (hX.retractiont ![t]).notSigma (Nat.lt_succ_self s)).of_iff fun v ↦ realize_nmem⟩
  | and _ _ _ _ ih₁ ih₂ =>
    obtain ⟨s₁, h₁⟩ := ih₁
    obtain ⟨s₂, h₂⟩ := ih₂
    exact ⟨max s₁ s₂, ((sigma_mono h₁ (le_max_left _ _)).and
      (sigma_mono h₂ (le_max_right _ _))).of_iff fun v ↦ realize_and⟩
  | or _ _ _ _ ih₁ ih₂ =>
    obtain ⟨s₁, h₁⟩ := ih₁
    obtain ⟨s₂, h₂⟩ := ih₂
    exact ⟨max s₁ s₂, ((sigma_mono h₁ (le_max_left _ _)).or
      (sigma_mono h₂ (le_max_right _ _))).of_iff fun v ↦ realize_or⟩
  | @exs₁ _ φ _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s + 1, (Bounding.HierarchySymbol.Definable.exsCons
      (Bounding.HierarchySymbol.Definable.of_lt (Γ := 𝚺) hs (Nat.lt_succ_self s))).of_iff
      fun v ↦ realize_exs⟩
  | @all₁ _ φ _ ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s + 2, Bounding.HierarchySymbol.Definable.of_lt (Γ := 𝚺) (C := ⟨𝚷, s + 1⟩)
      ((Bounding.HierarchySymbol.Definable.all
        (P := fun v x ↦ (ofFirstOrderArith M).Realize φ (x :> v))
        ((Bounding.HierarchySymbol.Definable.of_lt (Γ := 𝚷) hs (Nat.lt_succ_self s)).of_iff
          fun w ↦ ?_)).of_iff fun v ↦ realize_all) (Nat.lt_succ_self _)⟩
    simp

/-- In `ofFirstOrderArith M`, arithmetical comprehension holds by construction. -/
theorem ofFirstOrderArith_comprehension :
    (ofFirstOrderArith M).ComprehensionScheme .arith := by
  rintro P ⟨φ, hφ, hP⟩
  obtain ⟨s, hs⟩ := exists_definable_realize_of_isArith hφ
  exact ⟨s, hs.of_iff hP⟩

/-- Induction for arithmetical formulas holds in `ofFirstOrderArith M` if `M ⊧ 𝗣𝗔`. -/
theorem ofFirstOrderArith_inductionScheme [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    (ofFirstOrderArith M).InductionScheme .arith := by
  rintro P ⟨φ, hφ, hP⟩ h0 hs
  obtain ⟨s, hs'⟩ := exists_definable_realize_of_isArith hφ
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺s := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔)
  have hD : Bounding.HierarchySymbol.DefinablePred (V := M)
      (⟨𝚺, s⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) P := hs'.of_iff hP
  exact InductionOnHierarchy.succ_induction 𝚺 s hD h0 hs

/-- **`ofFirstOrderArith M` is a model of `ACA₀`** when `M ⊧ 𝗣𝗔`. -/
instance ofFirstOrderArith_aca₀ [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : ACA₀ (ofFirstOrderArith M) where
  basic := models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔)
  sigma01_induction P hP := ofFirstOrderArith_inductionScheme P (Definable.arith_of_arithHier hP)
  delta01_comprehension P hP _ :=
    ofFirstOrderArith_comprehension P (Definable.arith_of_arithHier hP)
  arith_comprehension := ofFirstOrderArith_comprehension

end Model

/-! ## Separating `ACA₀` from `Con(𝗣𝗔)` -/

/-- The consistency of `𝗣𝗔`, as a sentence of arithmetic. -/
noncomputable abbrev conPeano : ArithmeticSentence := (𝗣𝗔 : ArithmeticTheory).consistent

/-- `Con(𝗣𝗔)` is true in `ℕ`. -/
lemma conPeano_nat : ℕ↓[ℒₒᵣ] ⊧ conPeano :=
  Semantics.ModelsSet.models (T := 𝗣𝗔 ∪ 𝗣𝗔.Con) ℕ↓[ℒₒᵣ] (Set.mem_union_right _ rfl)

/-- **A model of `𝗣𝗔` in `Type` in which `Con(𝗣𝗔)` fails.** -/
theorem exists_model_peano_not_con :
    ∃ (M : Type) (_ : ORingStructure M), M↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∧ ¬M↓[ℒₒᵣ] ⊧ conPeano := by
  by_contra hcon
  push Not at hcon
  refine consistent_unprovable 𝗣𝗔 ?_
  exact Arithmetic.complete 𝗣𝗔 _ fun M _ hM ↦ hcon M ‹_› hM

/-- **`ACA₀` does not prove `Con(𝗣𝗔)`.** -/
theorem not_aca₀_entails_con_peano :
    ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ 𝔐.N↓[ℒₒᵣ] ⊧ conPeano) := by
  obtain ⟨M, _, hM, hcon⟩ := exists_model_peano_not_con
  exact not_entails_of_model (Model.ofFirstOrderArith M) inferInstance hcon

/-- A countermodel to `Con(𝗣𝗔)` that is a model of `ACA₀` and has a nonstandard element. -/
theorem exists_nonstandard_aca₀_not_con :
    ∃ 𝔐 : Model.{0}, ACA₀ 𝔐 ∧ ¬𝔐.N↓[ℒₒᵣ] ⊧ conPeano ∧
      ∃ x : 𝔐.N, ∀ n : ℕ, x ≠ ORingStructure.numeral n := by
  obtain ⟨M, _, hM, hcon⟩ := exists_model_peano_not_con
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory hM
  exact ⟨Model.ofFirstOrderArith M, inferInstance, hcon,
    exists_nonstandard_of_not_models (M := M) conPeano_nat hcon⟩

end ReverseMath
