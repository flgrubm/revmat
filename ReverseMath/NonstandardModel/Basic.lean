module

public import ReverseMath.Model.FirstOrder
public import ReverseMath.Theories.Basic
public import Foundation.FirstOrder.Arithmetic.Induction.Equiv

/-!
# Models of second-order arithmetic from first-order models

From a first-order structure `M` we build the `L₂` model `Model.ofFirstOrder M` whose sets are the
`Δ₁`-definable subsets of `M` with parameters. This is the standard construction of a model of
[`RCA₀`](##ReverseMath.RCA₀) on top of a model of `𝗜𝚺₁` ([Simpson2009], Lemma IX.1.8;
[HajekPudlak1993], §I.2).

## Main definitions

* `Model.ofFirstOrder`: the model of second-order arithmetic with sets the `Δ₁`-definable subsets
  of `M`.

## Main results

* `Model.definable_realize_of_isArithHier`: the key lemma. A formula of `L₂` of class `Σ⁰ₛ` or
  `Π⁰ₛ` with set parameters from `ofFirstOrder M` defines a relation that Foundation's
  first-order hierarchy puts in `Σₛ` or `Πₛ` (in `Δ₁` for bounded formulas).
* `Model.ofFirstOrder_rca₀`: `ofFirstOrder M` is a model of `RCA₀` if `M ⊧ 𝗜𝚺₁`.
* `Model.ofFirstOrder_inductionScheme`: `Σ⁰ₙ` induction in `ofFirstOrder M` follows from
  `M ⊧ 𝗜𝚺n`, for `n ≥ 1`; `Model.models_ISigma_of_inductionScheme` is the converse.

## Implementation notes

Foundation's first-order hierarchy `ℬ[<, ℒₒᵣ].Hierarchy` allows bounded quantifiers anywhere, as
`IsArithHier` does, and its definability predicates are closed under them
(`Bounding.HierarchySymbol.Definable.ball`). The key lemma is therefore a plain induction
over `IsArithHier`, with no substitution of formulas for set parameters. The collection
principle `𝗕𝚺₁` is used inside Foundation, to identify the prenex and the broad induction
schemes (`𝗜𝚺 s` and `𝗜𝚺⁺ s`).

## See also

* [`NonstandardModel.Peano`](##ReverseMath.NonstandardModel.Peano): the analogous model of
  `ACA₀`, built from a model of `𝗣𝗔`.
* [`NonstandardModel.Incompleteness`](##ReverseMath.NonstandardModel.Incompleteness): a model of
  `RCA₀` in which `Con(𝗜𝚺₁)` fails.

## References

* [Simpson2009]
* [HajekPudlak1993]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- The `Δ₁`-definable subsets of `M`, with parameters from `M`. -/
def deltaSets (M : Type u) [ORingStructure M] : Set (Set M) :=
  {X | Bounding.HierarchySymbol.DefinablePred
    (V := M) (⟨𝚫, 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) (· ∈ X)}

namespace Model

/-- The `L₂` model on a first-order structure `M` whose sets are its `Δ₁`-definable subsets with
parameters. It is a model of `RCA₀` when `M ⊧ 𝗜𝚺₁` (`Model.ofFirstOrder_rca₀`). -/
abbrev ofFirstOrder (M : Type u) [ORingStructure M] : Model.{u} := ⟨M, deltaSets M⟩

variable {M : Type u} [ORingStructure M]

/-- The level `Γ s` of the hierarchy, except that level `0` is replaced by `Δ₁`: the first-order
class that the bounded formulas of `ofFirstOrder M` reach. -/
def hierSym (Γ : Polarity) : ℕ → Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]
  | 0 => ⟨𝚫, 1⟩
  | s + 1 => ⟨(Γ : SigmaPiDelta), s + 1⟩

section Key

local notation "𝚫₁" => (⟨𝚫, 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ])

/-- A formula `ψ.toSecondOrder S 0` obtained from a first-order `Σ₀` formula is `Σ₀`-definable in
every model `⟨M, S⟩`. -/
lemma definable_realize_toSecondOrder {S : Set (Set M)} {n : ℕ} {ψ : FirstOrder.Semiformula ℒₒᵣ M n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 ψ) {φ : (Model.mk M S).Formula n}
    (hφ : φ = ψ.toSecondOrder S 0) :
    Bounding.HierarchySymbol.Definable (V := M) (⟨𝚺, 0⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ])
      fun v ↦ (Model.mk M S).Realize φ v := by
  subst hφ
  exact (Bounding.definable_of_hierarchy (Γ := 𝚺) h id).of_iff fun v ↦
    realize_toSecondOrder (𝔐 := Model.mk M S) ψ v

private lemma definable_realize_toSecondOrder' {n : ℕ} {ψ : FirstOrder.Semiformula ℒₒᵣ M n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 ψ) {φ : (ofFirstOrder M).Formula n}
    (hφ : φ = ψ.toSecondOrder (deltaSets M) 0) :
    Bounding.HierarchySymbol.Definable (V := M) 𝚫₁ fun v ↦ (ofFirstOrder M).Realize φ v :=
  Bounding.HierarchySymbol.Definable.of_zero (Γ' := 𝚺) (definable_realize_toSecondOrder h hφ)

section Quantifiers

variable {𝔐 : Model.{u}} {C : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]} {n : ℕ}

/-- Definability in `C` is preserved by bounded universal quantification in any model. -/
private lemma definable_realize_ball {φ : 𝔐.Formula (n + 1)} {t : 𝔐.Term (n + 1)} (ht : t.Positive)
    (h : Bounding.HierarchySymbol.Definable (V := 𝔐.N) C fun v ↦ 𝔐.Realize φ v) :
    Bounding.HierarchySymbol.Definable (V := 𝔐.N) C
      fun v : Fin n → 𝔐.N ↦ 𝔐.Realize (∀¹[ltFormula #0 t] φ) v := by
  obtain ⟨t, rfl⟩ := Rew.positive_iff.1 ht
  refine (Bounding.HierarchySymbol.Definable.arithmetic_ball
    (P := fun v x ↦ 𝔐.Realize φ (x :> v)) (h.of_iff fun w ↦ ?_) t).of_iff fun v ↦ ?_
  · simp
  · rw [realize_ball]; simp [Semiterm.val_bShift]

/-- Definability in `C` is preserved by bounded existential quantification in any model. -/
private lemma definable_realize_bexs {φ : 𝔐.Formula (n + 1)} {t : 𝔐.Term (n + 1)} (ht : t.Positive)
    (h : Bounding.HierarchySymbol.Definable (V := 𝔐.N) C fun v ↦ 𝔐.Realize φ v) :
    Bounding.HierarchySymbol.Definable (V := 𝔐.N) C
      fun v : Fin n → 𝔐.N ↦ 𝔐.Realize (∃¹[ltFormula #0 t] φ) v := by
  obtain ⟨t, rfl⟩ := Rew.positive_iff.1 ht
  refine (Bounding.HierarchySymbol.Definable.arithmetic_bexs
    (P := fun v x ↦ 𝔐.Realize φ (x :> v)) (h.of_iff fun w ↦ ?_) t).of_iff fun v ↦ ?_
  · simp
  · rw [realize_bexs]; simp [Semiterm.val_bShift]

/-- `Σₘ₊₁`-definability is preserved by existential number quantification in any model. -/
lemma definable_realize_exs {m : ℕ} {φ : 𝔐.Formula (n + 1)}
    (h : Bounding.HierarchySymbol.Definable (V := 𝔐.N)
      (⟨𝚺, m + 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) fun v ↦ 𝔐.Realize φ v) :
    Bounding.HierarchySymbol.Definable (V := 𝔐.N)
      (⟨𝚺, m + 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ])
      fun v : Fin n → 𝔐.N ↦ 𝔐.Realize (∃¹ φ) v :=
  (Bounding.HierarchySymbol.Definable.exsCons h).of_iff fun _ ↦ realize_exs

/-- `Πₘ₊₁`-definability is preserved by universal number quantification in any model. -/
lemma definable_realize_all {m : ℕ} {φ : 𝔐.Formula (n + 1)}
    (h : Bounding.HierarchySymbol.Definable (V := 𝔐.N)
      (⟨𝚷, m + 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) fun v ↦ 𝔐.Realize φ v) :
    Bounding.HierarchySymbol.Definable (V := 𝔐.N)
      (⟨𝚷, m + 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ])
      fun v : Fin n → 𝔐.N ↦ 𝔐.Realize (∀¹ φ) v := by
  refine (Bounding.HierarchySymbol.Definable.all
    (P := fun v x ↦ 𝔐.Realize φ (x :> v)) (h.of_iff fun w ↦ ?_)).of_iff fun v ↦ realize_all
  simp

end Quantifiers

/-- A bounded formula of `ofFirstOrder M` defines a `Δ₁` relation of `M`.

Proof: induction on boundedness, with the same steps as `definable_realize_of_isArithHier`; the
atoms with a set parameter are `Δ₁` because the sets of `ofFirstOrder M` are. -/
private lemma definable_realize_of_isBounded {n : ℕ} {φ : (ofFirstOrder M).Formula n}
    (h : IsBounded φ) :
    Bounding.HierarchySymbol.Definable (V := M) 𝚫₁ fun v ↦ (ofFirstOrder M).Realize φ v := by
  induction h with
  | verum =>
    exact definable_realize_toSecondOrder' (ψ := ⊤) (Bounding.Hierarchy.verum _ _ _) rfl
  | falsum =>
    exact definable_realize_toSecondOrder' (ψ := ⊥) (Bounding.Hierarchy.falsum _ _ _) rfl
  | rel R v =>
    exact (definable_realize_toSecondOrder (ψ := .rel R v) (Bounding.Hierarchy.rel _ _ R v)
      rfl).of_zero
  | nrel R v =>
    exact (definable_realize_toSecondOrder (ψ := .nrel R v) (Bounding.Hierarchy.nrel _ _ R v)
      rfl).of_zero
  | bvar X t => exact X.elim0
  | nbvar X t => exact X.elim0
  | @fvar _ X t =>
    have hX : Bounding.HierarchySymbol.Definable (V := M) 𝚫₁ fun v : Fin 1 → M ↦ v 0 ∈ X.1 :=
      X.2
    exact (hX.retractiont ![t]).of_iff fun v ↦ realize_mem
  | @nfvar _ X t =>
    have hX : Bounding.HierarchySymbol.Definable (V := M) 𝚫₁ fun v : Fin 1 → M ↦ v 0 ∈ X.1 :=
      X.2
    exact ((hX.retractiont ![t]).notDelta).of_iff fun v ↦ realize_nmem
  | and _ _ ih₁ ih₂ => exact (ih₁.and ih₂).of_iff fun v ↦ realize_and
  | or _ _ ih₁ ih₂ => exact (ih₁.or ih₂).of_iff fun v ↦ realize_or
  | ball ht _ ih => exact definable_realize_ball ht ih
  | bexs ht _ ih => exact definable_realize_bexs ht ih

/-- **Key lemma.** A formula of class `Σ⁰ₛ`/`Π⁰ₛ` of `ofFirstOrder M`, with set parameters,
defines a relation that is `Σₛ`/`Πₛ` in Foundation's first-order hierarchy over `M` (`Δ₁` if
`s = 0`).

Proof: induction on `IsArithHier`. Foundation's definability predicates are closed under the
connectives and under (bounded) quantifiers, with the same level changes as `IsArithHier`;
atoms with a set parameter are definable by the choice of the sets of `ofFirstOrder M`. -/
theorem definable_realize_of_isArithHier {Γ : Polarity} {s n : ℕ}
    {φ : (ofFirstOrder M).Formula n} (h : IsArithHier Γ s φ) :
    Bounding.HierarchySymbol.Definable (V := M) (hierSym Γ s)
      fun v ↦ (ofFirstOrder M).Realize φ v := by
  induction h with
  | @bounded Γ s n φ hφ =>
    have hb := definable_realize_of_isBounded hφ
    cases s with
    | zero => exact hb
    | succ s => exact Bounding.HierarchySymbol.Definable.of_deltaOne hb
  | and _ _ ih₁ ih₂ => exact (ih₁.and ih₂).of_iff fun v ↦ realize_and
  | or _ _ ih₁ ih₂ => exact (ih₁.or ih₂).of_iff fun v ↦ realize_or
  | ball ht _ ih => exact definable_realize_ball ht ih
  | bexs ht _ ih => exact definable_realize_bexs ht ih
  | exs _ ih => exact definable_realize_exs (𝔐 := ofFirstOrder M) ih
  | all _ ih => exact definable_realize_all (𝔐 := ofFirstOrder M) ih
  | @sigma s _ _ _ ih =>
    cases s with
    | zero =>
      exact definable_realize_exs (𝔐 := ofFirstOrder M)
        (Bounding.HierarchySymbol.Definable.of_delta (Γ := 𝚺) ih)
    | succ t =>
      exact definable_realize_exs (𝔐 := ofFirstOrder M)
        (Bounding.HierarchySymbol.Definable.of_lt (Γ := 𝚺) ih (Nat.lt_succ_self _))
  | @pi s _ _ _ ih =>
    cases s with
    | zero =>
      exact definable_realize_all (𝔐 := ofFirstOrder M)
        (Bounding.HierarchySymbol.Definable.of_delta (Γ := 𝚷) ih)
    | succ t =>
      exact definable_realize_all (𝔐 := ofFirstOrder M)
        (Bounding.HierarchySymbol.Definable.of_lt (Γ := 𝚷) ih (Nat.lt_succ_self _))
  | @dummy_sigma s _ _ _ ih =>
    exact Bounding.HierarchySymbol.Definable.of_lt (Γ := 𝚺) (C := ⟨𝚷, s + 1⟩)
      (definable_realize_all (𝔐 := ofFirstOrder M) ih) (Nat.lt_succ_self _)
  | @dummy_pi s _ _ _ ih =>
    exact Bounding.HierarchySymbol.Definable.of_lt (Γ := 𝚷) (C := ⟨𝚺, s + 1⟩)
      (definable_realize_exs (𝔐 := ofFirstOrder M) ih) (Nat.lt_succ_self _)

end Key

/-! ## `Σ⁰ₙ` induction -/

/-- `Σ⁰ₙ` induction in `ofFirstOrder M` follows from `𝗜𝚺n`, for `n ≥ 1`. -/
theorem ofFirstOrder_inductionScheme {n : ℕ} (hn : 1 ≤ n) [M↓[ℒₒᵣ] ⊧* 𝗜𝚺n] :
    (ofFirstOrder M).InductionScheme (𝚺⁰ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rintro P ⟨φ, hφ, hP⟩ h0 hs
  have hD : Bounding.HierarchySymbol.DefinablePred (V := M)
      (⟨𝚺, m + 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) P :=
    (definable_realize_of_isArithHier hφ).of_iff hP
  exact InductionOnHierarchy.succ_induction 𝚺 (m + 1) hD h0 hs

variable {𝔐 : Model.{u}}

/-- `Σ⁰ₙ` induction in a model `𝔐` whose first-order part satisfies `𝗣𝗔⁻` gives `𝗜𝚺n` in its
first-order part.

Proof: an axiom of `𝗜𝚺n` is induction for a `Σₙ` formula; its relation, with the first-order
parameters substituted, is `Σ⁰ₙ`-definable in `𝔐`, so the hypothesis applies. -/
theorem models_ISigma_of_inductionScheme {n : ℕ} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    (h : 𝔐.InductionScheme (𝚺⁰ n)) : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺n := by
  simp only [ISigma, InductionOnPrenexHierarchy, Semantics.ModelsSet.union_iff]
  refine ⟨inferInstance, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  suffices ∀ f : ℕ → 𝔐.N, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
      ∀ x, φ.Eval ![x] f by
    simpa [FirstOrder.models_iff, Semiformula.eval_univCl, succInd,
      Matrix.constant_eq_singleton, Semiformula.eval_substs]
  intro f hzero hsucc
  refine h (fun x ↦ φ.Eval ![x] f) ?_ hzero hsucc
  refine ⟨(Rew.rewriteMap f ▹ φ).toSecondOrder 𝔐.sets 0,
    isArithHier_toSecondOrder (hφ.hierarchy.rew _), fun v ↦ ?_⟩
  rw [realize_toSecondOrder, Semiformula.eval_rewriteMap, Matrix.fun_eq_vec_one v]
  rfl

/-! ## `RCA₀` -/

/-- **`ofFirstOrder M` is a model of `RCA₀`** when `M ⊧ 𝗜𝚺₁` ([Simpson2009], Lemma IX.1.8): a set
defined both by a `Σ⁰₁` and by a `Π⁰₁` formula with `Δ₁` parameters is `Δ₁`-definable. -/
instance ofFirstOrder_rca₀ [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : RCA₀ (ofFirstOrder M) where
  basic := mod_paMinus_of_ISigma (s := 1)
  sigma01_induction := ofFirstOrder_inductionScheme le_rfl
  delta01_comprehension := by
    rintro P ⟨φ, hφ, hPφ⟩ ⟨ψ, hψ, hPψ⟩
    have h₁ : Bounding.HierarchySymbol.DefinablePred (V := M)
        (⟨𝚺, 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) P :=
      (definable_realize_of_isArithHier hφ).of_iff hPφ
    have h₂ : Bounding.HierarchySymbol.DefinablePred (V := M)
        (⟨𝚷, 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) P :=
      (definable_realize_of_isArithHier hψ).of_iff hPψ
    exact Bounding.HierarchySymbol.Definable.delta_iff_sigma_and_pi.mpr ⟨h₂, h₁⟩

end Model

end ReverseMath
