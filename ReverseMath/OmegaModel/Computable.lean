module

public import ReverseMath.OmegaModel.DeltaClosure
public import ReverseMath.RCA0.Basic
public import Mathlib.Computability.Halting
public import Foundation.FirstOrder.Arithmetic.R0.Representation

/-!
# The ω-model `REC` of computable sets

`REC`, the ω-model whose sets are the computable subsets of `ℕ`, is the minimum ω-model of
[`RCA₀`](##ReverseMath.RCA₀) ([Simpson2009], Corollary II.1.8): it is contained in every ω-model of
`RCA₀`. It is not a model of [`ACA₀`](##ReverseMath.ACA₀): the halting set is `Σ⁰₁`-definable
without parameters but not computable. Hence `RCA₀` does not prove `ACA₀`.

## Main definitions

* `Model.REC`: the ω-model of the computable sets.
* `Model.haltingSet`: the halting set.
* `Model.Halts`: the universal r.e. relation.

## Main results

* `Model.rec_rca₀`: `REC` is a model of `RCA₀`.
* `Model.recSets_subset_of_rca₀`: every ω-model of `RCA₀` contains every computable set.
* `Model.deltaClosure_empty`: the sets `Δ⁰₁` without parameters are the computable sets.
* `Model.definable_haltingSet`, `Model.not_computablePred_haltingSet`: the halting set is r.e.
  but not computable.
* `Model.Halts`, `Model.exists_halts`: the universal r.e. relation and the enumeration of the r.e.
  predicates by it.
* `Model.not_aca₀_rec`: `REC` is not a model of `ACA₀`.
* `not_rca₀_entails_aca`: `¬(RCA₀ ⊨ₛ ACA)`, that is, some model of `RCA₀` fails `ACA`
  ([`Entails`](##ReverseMath.Entails)).

## Implementation notes

A `Σ⁰₁` formula whose set parameters are computable sets defines a recursively enumerable
relation: replacing each atom `t ∈ X` by a first-order `Σ₁` definition of `X`, and each atom
`t ∉ X` by one of its complement, turns it into a first-order `Σ₁` formula
(`Model.elimSetParams`), whose relation is r.e. by Foundation's `sigma1_re`. A `Δ⁰₁`-definable
set is therefore r.e. with r.e. complement, hence computable.

## See also

* [`OmegaModel.Separation`](##ReverseMath.OmegaModel.Separation): `REC` is not a model of `WKL₀`.
* [`OmegaModel.ScottIdeal`](##ReverseMath.OmegaModel.ScottIdeal): an ω-model of `WKL₀` that omits
  the halting set.

## References

* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

/-! ## Eliminating set parameters -/

section ElimSetParams

variable {Ξ ξ : Type*}

/-- Replace every atom `t ∈ X` of a second-order formula by the first-order formula `σ X` at `t`,
and every atom `t ∉ X` by `τ X` at `t`. Atoms with bound set variables and set quantifiers,
which do not occur in the formulas this is used for, become `⊥`. -/
def elimSetParams (σ τ : Ξ → FirstOrder.Semiformula ℒₒᵣ ξ 1) :
    {N n : ℕ} → SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n → FirstOrder.Semiformula ℒₒᵣ ξ n
  | _, _, .rel R v => .rel R v
  | _, _, .nrel R v => .nrel R v
  | _, _, .bvar _ _ => ⊥
  | _, _, .nbvar _ _ => ⊥
  | _, _, .fvar X t => σ X ⇜ ![t]
  | _, _, .nfvar X t => τ X ⇜ ![t]
  | _, _, .verum => ⊤
  | _, _, .falsum => ⊥
  | _, _, .and φ ψ => elimSetParams σ τ φ ⋏ elimSetParams σ τ ψ
  | _, _, .or φ ψ => elimSetParams σ τ φ ⋎ elimSetParams σ τ ψ
  | _, _, .all₁ φ => ∀¹ elimSetParams σ τ φ
  | _, _, .exs₁ φ => ∃¹ elimSetParams σ τ φ
  | _, _, .all₂ _ => ⊥
  | _, _, .exs₂ _ => ⊥

variable {σ τ : Ξ → FirstOrder.Semiformula ℒₒᵣ ξ 1} {N : ℕ}

/-- `elimSetParams` commutes with bounded universal quantification. -/
private lemma elimSetParams_ball {n : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1))
    (t : Semiterm ℒₒᵣ ξ (n + 1)) :
    elimSetParams σ τ (∀¹[ltFormula #0 t] φ) =
      ∀¹[Semiformula.Operator.LT.lt.operator ![#0, t]] elimSetParams σ τ φ := by
  rw [Semiformula.Operator.lt_def]
  rfl

/-- `elimSetParams` commutes with bounded existential quantification. -/
private lemma elimSetParams_bexs {n : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1))
    (t : Semiterm ℒₒᵣ ξ (n + 1)) :
    elimSetParams σ τ (∃¹[ltFormula #0 t] φ) =
      ∃¹[Semiformula.Operator.LT.lt.operator ![#0, t]] elimSetParams σ τ φ := by
  rw [Semiformula.Operator.lt_def]
  rfl

/-- `elimSetParams` preserves truth in `ℕ`, when `σ X` defines `F X` and `τ X` its
complement.

Proof: induction on the formula without set quantifiers. Only the atoms `t ∈ X` and `t ∉ X`
change, and are read through `σ X` and `τ X`; the other steps commute with `elimSetParams`. -/
private lemma eval_elimSetParams {𝓢 : Set (Set ℕ)} {F : Ξ → Set ℕ} {f : ξ → ℕ}
    (hσ : ∀ X x, (σ X).Eval ![x] f ↔ x ∈ F X) (hτ : ∀ X x, (τ X).Eval ![x] f ↔ x ∉ F X)
    {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ 0 n} (hφ : φ.IsSecondOrderQuantifierFree)
    (e : Fin n → ℕ) :
    (elimSetParams σ τ φ).Eval e f ↔ φ.Eval 𝓢 F f ![] e := by
  induction hφ with
  | rel R v => exact Iff.rfl
  | nrel R v => exact Iff.rfl
  | @bvar _ X t => exact X.elim0
  | @nbvar _ X t => exact X.elim0
  | @fvar _ X t => simpa [elimSetParams] using hσ X (t.val e f)
  | @nfvar _ X t => simpa [elimSetParams] using hτ X (t.val e f)
  | verum => simp [elimSetParams]
  | falsum => simp [elimSetParams]
  | and φ ψ _ _ ihφ ihψ => simp [elimSetParams, ihφ, ihψ]
  | or φ ψ _ _ ihφ ihψ => simp [elimSetParams, ihφ, ihψ]
  | all₁ φ _ ih => simp [elimSetParams, ih]
  | exs₁ φ _ ih => simp [elimSetParams, ih]

variable (hσ : ∀ X, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (σ X)) (hτ : ∀ X, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (τ X))
include hσ hτ

/-- With `Σ₁` formulas for the atoms, `elimSetParams` takes bounded formulas to `Σ₁` ones.

Proof: induction on boundedness. The atoms become `Σ₁` by assumption, and `Σ₁` is closed under
conjunction, disjunction and bounded quantification. -/
private lemma hierarchy_elimSetParams_of_isBounded {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : IsBounded φ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (elimSetParams σ τ φ) := by
  induction h with
  | verum => exact Bounding.Hierarchy.verum _ _ _
  | falsum => exact Bounding.Hierarchy.falsum _ _ _
  | rel R v => exact Bounding.Hierarchy.rel _ _ R v
  | nrel R v => exact Bounding.Hierarchy.nrel _ _ R v
  | bvar X t => exact Bounding.Hierarchy.falsum _ _ _
  | nbvar X t => exact Bounding.Hierarchy.falsum _ _ _
  | fvar X t => exact (hσ X).rew _
  | nfvar X t => exact (hτ X).rew _
  | and _ _ ihφ ihψ => exact ihφ.and ihψ
  | or _ _ ihφ ihψ => exact ihφ.or ihψ
  | ball ht _ ih =>
    rw [elimSetParams_ball]
    exact Bounding.Hierarchy.ball (R := Semiformula.Operator.LT.lt) rfl ht ih
  | bexs ht _ ih =>
    rw [elimSetParams_bexs]
    exact Bounding.Hierarchy.bexs (R := Semiformula.Operator.LT.lt) rfl ht ih

/-- With `Σ₁` formulas for the atoms, `elimSetParams` takes `Σ⁰₁` formulas (and `Σ⁰₀`, `Π⁰₀`
ones) to `Σ₁` ones.

Proof: induction on the hierarchy class. The bounded matrix is handled by
`hierarchy_elimSetParams_of_isBounded`; the connectives, bounded quantifiers and the single
leading `∃` of a `Σ⁰₁` formula keep the formula `Σ₁`. -/
private lemma hierarchy_elimSetParams {Γ : Polarity} {s n : ℕ}
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (h : IsArithHier Γ s φ)
    (hs : s = 0 ∨ (Γ = 𝚺 ∧ s = 1)) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (elimSetParams σ τ φ) := by
  induction h with
  | bounded _ _ h => exact hierarchy_elimSetParams_of_isBounded hσ hτ h
  | and _ _ ihφ ihψ => exact (ihφ hs).and (ihψ hs)
  | or _ _ ihφ ihψ => exact (ihφ hs).or (ihψ hs)
  | ball ht _ ih =>
    rw [elimSetParams_ball]
    exact Bounding.Hierarchy.ball (R := Semiformula.Operator.LT.lt) rfl ht (ih hs)
  | bexs ht _ ih =>
    rw [elimSetParams_bexs]
    exact Bounding.Hierarchy.bexs (R := Semiformula.Operator.LT.lt) rfl ht (ih hs)
  | @exs s _ _ _ ih =>
    obtain rfl : s = 0 := by simpa using hs
    exact (ih (.inr ⟨rfl, rfl⟩)).exs
  | all _ _ => simp at hs
  | @sigma s _ _ _ ih =>
    obtain rfl : s = 0 := by simpa using hs
    exact (ih (.inl rfl)).exs
  | pi _ _ => simp at hs
  | dummy_sigma _ _ => simp at hs
  | dummy_pi _ _ => simp at hs

end ElimSetParams

/-- The computable subsets of `ℕ`. -/
def recSets : Set (Set ℕ) := {X | ComputablePred (· ∈ X)}

/-- The ω-model `REC` of the computable sets. -/
abbrev REC : Model.{0} := omega recSets

/-! ## `Σ⁰₁` formulas over `REC` define r.e. relations -/

/-- A computable set and its complement have first-order `Σ₁` definitions with parameters. -/
private lemma exists_sigma1_defs (X : Set ℕ) (hX : ComputablePred (· ∈ X)) :
    ∃ σ τ : FirstOrder.Semiformula ℒₒᵣ ℕ 1,
      ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ ∧ ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 τ ∧
      ∀ x, (σ.Eval ![x] id ↔ x ∈ X) ∧ (τ.Eval ![x] id ↔ x ∉ X) := by
  obtain ⟨h₁, h₂⟩ := ComputablePred.computable_iff_re_compl_re'.mp hX
  obtain ⟨⟨σ, hσ⟩⟩ := rePred_iff_sigma1.mp h₁
  obtain ⟨⟨τ, hτ⟩⟩ := rePred_iff_sigma1.mp h₂
  exact ⟨σ.val, τ.val, σ.sigma_prop, τ.sigma_prop, fun x ↦ ⟨hσ ![x], hτ ![x]⟩⟩

/-- A `Σ⁰₁` formula with parameters from `REC` defines an r.e. relation. -/
lemma rePred_realize_of_sigma1 {k : ℕ} {φ : REC.Formula k} (hφ : IsArithHier 𝚺 1 φ) :
    REPred fun v : List.Vector ℕ k ↦ REC.Realize φ v.get := by
  have key (X : REC.sets) : ∃ σ τ : FirstOrder.Semiformula ℒₒᵣ ℕ 1,
      ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ ∧ ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 τ ∧
      ∀ x, (σ.Eval ![x] id ↔ x ∈ X.1) ∧ (τ.Eval ![x] id ↔ x ∉ X.1) :=
    exists_sigma1_defs X.1 X.2
  choose σ τ hσ hτ hστ using key
  have h := sigma1_re (ε := (id : REC.N → ℕ))
    (hierarchy_elimSetParams (σ := σ) (τ := τ) hσ hτ hφ (.inr ⟨rfl, rfl⟩))
  exact h.of_eq fun v ↦ eval_elimSetParams (𝓢 := REC.sets) (F := Subtype.val)
    (fun X x ↦ (hστ X x).1) (fun X x ↦ (hστ X x).2) hφ.isArith v.get

/-- `REC` is a model of `RCA₀`: a set that is `Δ⁰₁`-definable from computable parameters is
computable.

Proof: by `rePred_realize_of_sigma1`, a set defined by a `Σ⁰₁` formula and its complement, defined
by a `Σ⁰₁` formula too, are r.e., so the set is computable. -/
instance rec_rca₀ : RCA₀ REC := by
  refine (rca₀_omega_iff recSets).2 fun P hS hP ↦ ?_
  obtain ⟨φ, hφ, hPφ⟩ := hS
  obtain ⟨ψ, hψ, hPψ⟩ := hP
  have hcons : Computable fun x : ℕ ↦ x ::ᵥ List.Vector.nil :=
    Primrec.to_comp (Primrec.vector_cons.comp .id (.const _))
  have h₁ : REPred fun x : ℕ ↦ P x :=
    ((rePred_realize_of_sigma1 hφ).comp hcons).of_eq fun x ↦ (hPφ _).symm
  have h₂ : REPred fun x : ℕ ↦ ¬P x :=
    ((rePred_realize_of_sigma1 hψ.neg).comp hcons).of_eq fun x ↦
      realize_neg.trans (not_congr (hPψ _).symm)
  exact ComputablePred.computable_iff_re_compl_re'.2 ⟨h₁, h₂⟩

/-! ## The universal r.e. relation and the halting set -/

open Nat.Partrec in
/-- The universal r.e. relation: `Halts ⟪e, y⟫` holds iff the `e`-th partial recursive function
(Mathlib's `Nat.Partrec.Code`) halts on input `y`. -/
def Halts (x : ℕ) : Prop :=
  (Code.eval (Denumerable.ofNat Code (Nat.unpair x).1) (Nat.unpair x).2).Dom

open Nat.Partrec in
/-- `Halts` is recursively enumerable. -/
lemma rePred_halts : REPred Halts := by
  have h : Partrec fun x : ℕ ↦
      Code.eval (Denumerable.ofNat Code (Nat.unpair x).1) (Nat.unpair x).2 :=
    Code.eval_part.comp ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair)
  exact h.dom_re

/-- `Halts` is `Σ⁰₁`-definable without parameters, in every ω-model. -/
lemma definable_halts (𝓢 : Set (Set ℕ)) : (omega 𝓢).DefinablePred (𝚺⁰ 1) Halts :=
  Definable.of_firstOrder (rePred_iff_sigma1.mp rePred_halts)

open Nat.Partrec in
/-- **Enumeration of the r.e. predicates**: every r.e. predicate `R` is `Halts ⟪e, ·⟫` for some
index `e`. -/
lemma exists_halts {R : ℕ → Prop} (hR : REPred R) : ∃ e, ∀ y, R y ↔ Halts ⟪e, y⟫ := by
  have h : Partrec fun y : ℕ ↦ (Part.assert (R y) fun _ ↦ Part.some 0 : Part ℕ) :=
    hR.map (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 h)
  refine ⟨Encodable.encode c, fun y ↦ ?_⟩
  simp only [Halts, pair_eq_natPair, Nat.unpair_pair, Denumerable.ofNat_encode, hc]
  exact ⟨fun h ↦ ⟨h, trivial⟩, fun ⟨h, _⟩ ↦ h⟩

/-- A predicate that is `Σ⁰₁`-definable without parameters is r.e. -/
lemma rePred_of_definable {R : ℕ → Prop} (h : (omega ∅).DefinablePred (𝚺⁰ 1) R) : REPred R := by
  obtain ⟨φ, hφ, hR⟩ := Definable.sigma01_of_subset (𝓑 := recSets)
    (Set.empty_subset _ |>.trans subset_deltaClosure) h
  have hcons : Computable fun x : ℕ ↦ x ::ᵥ List.Vector.nil :=
    Primrec.to_comp (Primrec.vector_cons.comp .id (.const _))
  exact ((rePred_realize_of_sigma1 hφ).comp hcons).of_eq fun x ↦ (hR _).symm

/-- The halting set: the codes `c` of partial recursive functions that halt on input `0`. -/
def haltingSet : Set ℕ := {c | Halts ⟪c, 0⟫}

/-- A code is in the halting set iff its partial recursive function halts on input `0`. -/
lemma mem_haltingSet {c : ℕ} :
    c ∈ haltingSet ↔ (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) 0).Dom := by
  simp [haltingSet, Halts, pair_eq_natPair]

/-- The halting set is recursively enumerable. -/
lemma rePred_haltingSet : REPred (· ∈ haltingSet) :=
  ((ComputablePred.halting_problem_re 0).comp (Computable.ofNat Nat.Partrec.Code)).of_eq
    fun _ ↦ mem_haltingSet.symm

/-- The halting set is not computable. -/
lemma not_computablePred_haltingSet : ¬ComputablePred (· ∈ haltingSet) := by
  intro hc
  apply ComputablePred.halting_problem_not_re 0
  have := (ComputablePred.computable_iff_re_compl_re'.mp hc).2.comp
    (Computable.encode (α := Nat.Partrec.Code))
  simpa [mem_haltingSet] using this

/-- The halting set is not in `REC`. -/
lemma haltingSet_not_mem_recSets : haltingSet ∉ recSets :=
  not_computablePred_haltingSet

/-- The halting set is `Σ⁰₁`-definable without parameters, in every ω-model. -/
lemma definable_haltingSet (𝓢 : Set (Set ℕ)) :
    (omega 𝓢).DefinablePred (𝚺⁰ 1) (· ∈ haltingSet) :=
  Definable.of_firstOrder (rePred_iff_sigma1.mp rePred_haltingSet)

/-- An ω-model of `ACA₀`, indeed any ω-model satisfying `ACA`, contains the halting set. -/
lemma haltingSet_mem_of_aca {𝓢 : Set (Set ℕ)} (h : ACA (omega 𝓢)) : haltingSet ∈ 𝓢 :=
  h _ (Definable.arith_of_arithHier (definable_haltingSet 𝓢))

/-- `REC` is not a model of `ACA₀`: it omits the halting set. -/
theorem not_aca₀_rec : ¬ACA₀ REC := fun h ↦
  haltingSet_not_mem_recSets (haltingSet_mem_of_aca h.arith_comprehension)

/-! ## `REC` is the minimum ω-model of `RCA₀` -/

/-- A computable set is `Δ⁰₁`-definable without parameters in every ω-model: it is r.e., hence
`Σ⁰₁`, and so is its complement, so the set is also `Π⁰₁`. -/
lemma definable_delta01_of_computablePred (𝓢 : Set (Set ℕ)) {X : Set ℕ}
    (hX : ComputablePred (· ∈ X)) :
    (omega 𝓢).DefinablePred (𝚺⁰ 1) (· ∈ X) ∧ (omega 𝓢).DefinablePred (𝚷⁰ 1) (· ∈ X) := by
  obtain ⟨h₁, h₂⟩ := ComputablePred.computable_iff_re_compl_re'.mp hX
  refine ⟨Definable.of_firstOrder (rePred_iff_sigma1.mp h₁), ?_⟩
  have h : (omega 𝓢).DefinablePred (𝚺⁰ 1) (· ∉ X) :=
    Definable.of_firstOrder (rePred_iff_sigma1.mp h₂)
  exact (Definable.not_pi h).of_iff fun v ↦ not_not

/-- **`REC` is the minimum ω-model of `RCA₀`** ([Simpson2009], Corollary II.1.8): every ω-model of
`RCA₀` contains every computable set, by `Δ⁰₁` comprehension. -/
theorem recSets_subset_of_rca₀ {𝓢 : Set (Set ℕ)} [RCA₀ (omega 𝓢)] : recSets ⊆ 𝓢 := fun X hX ↦ by
  obtain ⟨hσ, hπ⟩ := definable_delta01_of_computablePred 𝓢 hX
  exact RCA₀.setOf_mem (𝔐 := omega 𝓢) (P := (· ∈ X)) hσ hπ

/-- The sets `Δ⁰₁` without parameters are the computable sets. -/
lemma deltaClosure_empty : deltaClosure ∅ = recSets := by
  refine subset_antisymm (fun X hX ↦ ?_) fun X hX ↦ ?_
  · have h : deltaClosure ∅ ⊆ deltaClosure recSets := deltaClosure_mono (Set.empty_subset _)
    simpa using (rca₀_omega_iff recSets).1 rec_rca₀ (· ∈ X) (h hX).1 (h hX).2
  · exact definable_delta01_of_computablePred ∅ hX

end Model

/-- `RCA₀` does not prove arithmetical comprehension. -/
theorem not_rca₀_entails_aca : ¬(RCA₀ ⊨ₛ ACA) :=
  not_entails_of_model Model.REC inferInstance fun h ↦
    Model.not_aca₀_rec ((aca₀_iff _).2 ⟨inferInstance, h⟩)

end ReverseMath
