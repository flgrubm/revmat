module

public import ReverseMath.OmegaModel.LowBasis
public import ReverseMath.Theories.Collection
public import ReverseMath.Principles.ACA

/-!
# Substitution at level 2 and composition of lowness

Lowness is a statement about `Σ⁰₁` sets and `Δ⁰₂` sets, so composing it along a chain of sets
needs a substitution lemma one level up from
[`definable_evalPN`](##ReverseMath.Model.definable_evalPN): a `Σ⁰₁` set in a `Δ⁰₂` set is not
`Δ⁰₂` in general (it is only `Σ⁰₂`), but `Σ⁰₂` and `Π⁰₂` relations of `𝓐` are `Σ⁰₂` and `Π⁰₂`
relations of `𝓑` as soon as every `Σ⁰₁` set of `𝓐` is `Δ⁰₂` in `𝓑`. In recursion-theoretic
terms: if `𝓐′ ≤_T 𝓑′` for the jumps, then `Σ⁰₂` in `𝓐` implies `Σ⁰₂` in `𝓑`.

## Main definitions

* `Model.Sigma01ToDelta02`: every set `Σ⁰₁` in `𝓐` is `Δ⁰₂` in `𝓑`. `Low 𝓐 P` is
  `Sigma01ToDelta02 (insert P 𝓐) 𝓐`.

## Main results

* `Model.Sigma01ToDelta02.sigma02`, `pi02`, `delta02`: the level-2 substitution lemma. A `Σ⁰₂`
  (`Π⁰₂`, `Δ⁰₂`) relation in `𝓐` is a `Σ⁰₂` (`Π⁰₂`, `Δ⁰₂`) relation in `𝓑`.
* `Model.sigma01ToDelta02_of_subset`: the case `𝓐 ⊆ deltaClosure 𝓑`, substituting `Δ⁰₁`
  definitions in `Σ⁰₂` formulas.
* `Model.Sigma01ToDelta02.trans`: composition of lowness.
* `Model.exists_isPath_low_empty_of_computablePred`: every infinite computable binary tree has a
  path `P` with `Low ∅ P`, the low basis theorem without parameters ([JockuschSoare1972]).
* `Model.exists_isPath_deltaDefinable_of_computablePred`: every infinite computable binary tree
  has a `Δ⁰₂` path, the Kreisel basis theorem ([Simpson2009], §VIII.2).
* `Model.not_aca₀_of_low`: an ω-model all of whose sets are low does not satisfy
  [`ACA₀`](##ReverseMath.ACA₀). The proof diagonalizes against the `Σ⁰₂` sets
  (`Model.not_sigma02_diagSet`).

## Implementation notes

The substitution lemma uses the normal form of `Σ⁰₂` relations, `∃ m, θ` for a `Π⁰₁` relation
`θ` ([`Model.SigmaNormalForm`](##ReverseMath.Model.SigmaNormalForm), which holds in every
ω-model by bounding). The relation `¬θ` is `Σ⁰₁` in `𝓐`, hence `Δ⁰₂` in `𝓑`, so `θ` is `Σ⁰₂` in
`𝓑` and so is `∃ m, θ`. The hypothesis is stated for sets, as `Low` is. It is turned into a
statement about relations of any arity by coding a tuple as one number (`Model.tup`) and decoding
it with definable functions.

## See also

* [`OmegaModel.LowBasis`](##ReverseMath.OmegaModel.LowBasis): the low basis theorem for one
  parameter.
* [`OmegaModel.LowModel`](##ReverseMath.OmegaModel.LowModel): an ω-model of `WKL₀` of low sets,
  which composes lowness along its stages.

## References

* [JockuschSoare1972]
* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

/-! ## Relations of any arity -/

/-- The `i`-th entry of the tuple coded by `x` (`Model.tup`); the entries are decoded with `π₁`
and `π₂`. -/
noncomputable def untup : {k : ℕ} → Fin k → ℕ → ℕ
  | 0, i, _ => i.elim0
  | _ + 1, i, x => Fin.cases (π₁ x) (fun j ↦ untup j (π₂ x)) i

/-- Decoding the code of a tuple returns its entries. -/
lemma untup_tup {k : ℕ} (i : Fin k) (v : Fin k → ℕ) : untup i (tup v) = v i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp [untup]
    | succ j => simp [untup, ih]

/-- `untup i` is a definable function. -/
lemma definableFn_untup {𝓢 : Set (Set ℕ)} {k m : ℕ} (i : Fin k) {f : (Fin m → ℕ) → ℕ}
    (hf : (omega 𝓢).DefinableFn f) : (omega 𝓢).DefinableFn fun v ↦ untup i (f v) := by
  induction k generalizing f with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact hf.pi₁
    | succ j => exact ih j hf.pi₂

/-! ## From `Σ⁰₁` to `Δ⁰₂` -/

/-- Every set `Σ⁰₁`-definable with parameters from `𝓐` is `Δ⁰₂`-definable with parameters from
`𝓑`. -/
def Sigma01ToDelta02 (𝓐 𝓑 : Set (Set ℕ)) : Prop :=
  ∀ X : Set ℕ, (omega 𝓐).DefinablePred (𝚺⁰ 1) (· ∈ X) → (omega 𝓑).DeltaDefinablePred 2 (· ∈ X)

/-- `P` is low over `𝓐` iff every set `Σ⁰₁` in `𝓐 ∪ {P}` is `Δ⁰₂` in `𝓐`. -/
lemma low_iff {𝓐 : Set (Set ℕ)} {P : Set ℕ} : Low 𝓐 P ↔ Sigma01ToDelta02 (insert P 𝓐) 𝓐 :=
  Iff.rfl

variable {𝓐 𝓑 𝓒 : Set (Set ℕ)}

/-- The hypothesis of `Sigma01ToDelta02` for relations of any arity: a `Σ⁰₁` relation in `𝓐` is
`Δ⁰₂` in `𝓑`. -/
lemma Sigma01ToDelta02.rel (h : Sigma01ToDelta02 𝓐 𝓑) {k : ℕ} {R : (Fin k → ℕ) → Prop}
    (hR : (omega 𝓐).Definable (𝚺⁰ 1) R) : (omega 𝓑).DeltaDefinable 2 R := by
  let X : Set ℕ := {x | R fun i ↦ untup i x}
  have hX : (omega 𝓐).DefinablePred (𝚺⁰ 1) (· ∈ X) :=
    (hR.compFn (t := fun i v ↦ untup i (v 0)) Nat.one_pos
      fun i ↦ definableFn_untup i (DefinableFn.var 0)).of_iff fun v ↦ Iff.rfl
  obtain ⟨h₁, h₂⟩ := h X hX
  have ht : ∀ i : Fin 1, (omega 𝓑).DefinableFn (![fun v : Fin k → ℕ ↦ tup v] i) :=
    Fin.forall_fin_one.mpr (DefinableFn.tup fun i ↦ DefinableFn.var i)
  have key (v : Fin k → ℕ) : R v ↔ (fun w : Fin 1 → ℕ ↦ w 0 ∈ X) ![tup v] := by
    simp [X, untup_tup]
  exact ⟨(h₁.compFn (t := ![fun v ↦ tup v]) (by norm_num) ht).of_iff fun v ↦ (key v).symm,
    (h₂.compFn (t := ![fun v ↦ tup v]) (by norm_num) ht).of_iff fun v ↦ (key v).symm⟩

/-- Bounding for `Π⁰₁` relations holds in every ω-model. -/
lemma bPi0_one_omega (𝓢 : Set (Set ℕ)) : BPi0 1 (omega 𝓢) :=
  (ISigma0.bSigma0 (by norm_num) (omega_inductionScheme 𝓢 _)).bPi0_pred (n := 1)

/-! ## Substitution at level 2 -/

/-- **Substitution at level 2.** If every `Σ⁰₁` set of `𝓐` is `Δ⁰₂` in `𝓑`, a `Σ⁰₂` relation in
`𝓐` is `Σ⁰₂` in `𝓑`. -/
theorem Sigma01ToDelta02.sigma02 (h : Sigma01ToDelta02 𝓐 𝓑) {k : ℕ} {R : (Fin k → ℕ) → Prop}
    (hR : (omega 𝓐).Definable (𝚺⁰ 2) R) : (omega 𝓑).Definable (𝚺⁰ 2) R := by
  obtain ⟨θ, hθ, hRθ⟩ := SigmaNormalForm.of_definable (bPi0_one_omega 𝓐) hR
  have h₁ := (h.rel (Definable.not_sigma hθ)).2
  refine (Definable.exs (𝔐 := omega 𝓑) (P' := fun x v ↦ θ (x :> v)) _root_.two_pos
    ((Definable.not_sigma h₁).of_iff fun w ↦
      not_not.trans (Iff.of_eq (congrArg θ (Fin.cons_self_tail w).symm)))).of_iff
    fun v ↦ (hRθ v).symm

/-- A `Π⁰₂` relation in `𝓐` is `Π⁰₂` in `𝓑`, if every `Σ⁰₁` set of `𝓐` is `Δ⁰₂` in `𝓑`. -/
theorem Sigma01ToDelta02.pi02 (h : Sigma01ToDelta02 𝓐 𝓑) {k : ℕ} {R : (Fin k → ℕ) → Prop}
    (hR : (omega 𝓐).Definable (𝚷⁰ 2) R) : (omega 𝓑).Definable (𝚷⁰ 2) R :=
  (Definable.not_pi (h.sigma02 (Definable.not_sigma hR))).of_iff fun _ ↦ not_not

/-- A `Δ⁰₂` relation in `𝓐` is `Δ⁰₂` in `𝓑`, if every `Σ⁰₁` set of `𝓐` is `Δ⁰₂` in `𝓑`. -/
theorem Sigma01ToDelta02.delta02 (h : Sigma01ToDelta02 𝓐 𝓑) {k : ℕ} {R : (Fin k → ℕ) → Prop}
    (hR : (omega 𝓐).DeltaDefinable 2 R) : (omega 𝓑).DeltaDefinable 2 R :=
  ⟨h.sigma02 hR.1, h.pi02 hR.2⟩

/-- A set `Σ⁰₁` in a family that is `Δ⁰₁` in `𝓑` is `Σ⁰₁` in `𝓑`, hence `Δ⁰₂`. -/
lemma sigma01ToDelta02_of_subset (h : 𝓐 ⊆ deltaClosure 𝓑) : Sigma01ToDelta02 𝓐 𝓑 :=
  fun _ hX ↦ have h := Definable.sigma01_of_subset h hX; ⟨h.arithHier_succ, h.arithHier_succ⟩

/-- Substituting `Δ⁰₁` definitions for set parameters in `Σ⁰₂` formulas: if `𝓐 ⊆ deltaClosure 𝓑`,
a `Σ⁰₂` relation in `𝓐` is `Σ⁰₂` in `𝓑`. -/
theorem Definable.sigma02_of_subset (h : 𝓐 ⊆ deltaClosure 𝓑) {k : ℕ} {R : (Fin k → ℕ) → Prop}
    (hR : (omega 𝓐).Definable (𝚺⁰ 2) R) : (omega 𝓑).Definable (𝚺⁰ 2) R :=
  (sigma01ToDelta02_of_subset h).sigma02 hR

/-- `Definable.sigma02_of_subset` for `Π⁰₂` relations. -/
theorem Definable.pi02_of_subset (h : 𝓐 ⊆ deltaClosure 𝓑) {k : ℕ} {R : (Fin k → ℕ) → Prop}
    (hR : (omega 𝓐).Definable (𝚷⁰ 2) R) : (omega 𝓑).Definable (𝚷⁰ 2) R :=
  (sigma01ToDelta02_of_subset h).pi02 hR

/-- `Definable.sigma02_of_subset` for `Δ⁰₂` relations. -/
theorem DeltaDefinable.of_subset₂ (h : 𝓐 ⊆ deltaClosure 𝓑) {k : ℕ} {R : (Fin k → ℕ) → Prop}
    (hR : (omega 𝓐).DeltaDefinable 2 R) : (omega 𝓑).DeltaDefinable 2 R :=
  (sigma01ToDelta02_of_subset h).delta02 hR

/-! ## Composition of lowness -/

/-- **Composition.** If every `Σ⁰₁` set of `𝓐` is `Δ⁰₂` in `𝓑`, and every `Σ⁰₁` set of `𝓑` is
`Δ⁰₂` in `𝓒`, then every `Σ⁰₁` set of `𝓐` is `Δ⁰₂` in `𝓒`. -/
lemma Sigma01ToDelta02.trans (h₁ : Sigma01ToDelta02 𝓐 𝓑) (h₂ : Sigma01ToDelta02 𝓑 𝓒) :
    Sigma01ToDelta02 𝓐 𝓒 :=
  fun X hX ↦ h₂.delta02 (h₁ X hX)

/-- `Sigma01ToDelta02` holds for a source family that is `Δ⁰₁` in the original one. -/
lemma Sigma01ToDelta02.mono_left {𝓐' : Set (Set ℕ)} (h : Sigma01ToDelta02 𝓐 𝓑)
    (h𝓐 : 𝓐' ⊆ deltaClosure 𝓐) : Sigma01ToDelta02 𝓐' 𝓑 :=
  fun _ hX ↦ h _ (Definable.sigma01_of_subset h𝓐 hX)

/-- `Sigma01ToDelta02` holds for a target family in whose `Δ⁰₁` closure the original one lies. -/
lemma Sigma01ToDelta02.mono_right (h : Sigma01ToDelta02 𝓐 𝓑) (h𝓑 : 𝓑 ⊆ deltaClosure 𝓒) :
    Sigma01ToDelta02 𝓐 𝓒 :=
  h.trans (sigma01ToDelta02_of_subset h𝓑)

/-- A set `Δ⁰₁` in `𝓐 ∪ {P}` is low over `𝓐` if `P` is. -/
lemma Low.of_mem_deltaClosure_insert {P P' : Set ℕ} (h : Low 𝓐 P)
    (hP : P' ∈ deltaClosure (insert P 𝓐)) : Low 𝓐 P' :=
  Sigma01ToDelta02.mono_left h (Set.insert_subset hP
    (subset_deltaClosure.trans' (Set.subset_insert _ _)))

/-- Lowness over `𝓐` is lowness over any family with the same `Δ⁰₁` closure, in the sense that
each family lies in the closure of the other. -/
lemma Low.of_subset {P : Set ℕ} (h : Low 𝓐 P) (h𝓐 : 𝓐 ⊆ deltaClosure 𝓒)
    (h𝓒 : 𝓒 ⊆ deltaClosure 𝓐) : Low 𝓒 P :=
  Sigma01ToDelta02.mono_right (Sigma01ToDelta02.mono_left h
    (Set.insert_subset (subset_deltaClosure (Set.mem_insert _ _))
      (h𝓒.trans (deltaClosure_mono (Set.subset_insert _ _))))) h𝓐

/-! ## The low basis theorem without parameters -/

/-- **The low basis theorem for computable trees** ([JockuschSoare1972]): every infinite
computable binary tree has a path `P` with `P′ ≤_T ∅′`, that is, every set `Σ⁰₁` in `P` is `Δ⁰₂`
without parameters. -/
theorem exists_isPath_low_empty_of_computablePred {T : Set ℕ} (hT : ComputablePred (· ∈ T))
    (hBT : IsBinaryTree T) (hinf : IsInfinite T) : ∃ P, IsPath T P ∧ Low ∅ P :=
  let ⟨P, hP, h⟩ := exists_isPath_low_of_computablePred hT hBT hinf
  ⟨P, hP, h.of_subset (by simp [empty_mem_deltaClosure]) (Set.empty_subset _)⟩

/-- **The Kreisel basis theorem** ([Simpson2009], §VIII.2): every infinite
computable binary tree has a `Δ⁰₂` path. -/
theorem exists_isPath_deltaDefinable_of_computablePred {T : Set ℕ}
    (hT : ComputablePred (· ∈ T)) (hBT : IsBinaryTree T) (hinf : IsInfinite T) :
    ∃ P, IsPath T P ∧ (omega ∅).DeltaDefinablePred 2 (· ∈ P) :=
  let ⟨P, hP, h⟩ := exists_isPath_low_empty_of_computablePred hT hBT hinf
  ⟨P, hP, h P (Definable.mem (𝔐 := omega (insert P ∅)) (Set.mem_insert _ _) (.var 0))⟩

/-! ## Low ω-models do not satisfy `ACA₀` -/

/-- The diagonal set `{n | ∀ x, Halts ⟪n, ⟪x, n⟫⟫}`: the complement of the diagonal of the
universal `Σ⁰₂` set `{⟪e, n⟫ | ∃ x, ¬Halts ⟪e, ⟪x, n⟫⟫}`. -/
def diagSet : Set ℕ := {n | ∀ x, Halts ⟪n, ⟪x, n⟫⟫}

/-- The diagonal set is `Π⁰₂`. -/
lemma definable_diagSet (𝓢 : Set (Set ℕ)) : (omega 𝓢).DefinablePred (𝚷⁰ 2) (· ∈ diagSet) := by
  have hH := definable_halts 𝓢
  have h : (omega 𝓢).Definable (𝚺⁰ 1) fun w : Fin (1 + 1) → ℕ ↦ Halts ⟪w 1, ⟪w 0, w 1⟫⟫ := by
    rm_definability
  exact (Definable.all_of_sigma (𝔐 := omega 𝓢) (s := 2) (P' := fun x v ↦ Halts ⟪v 0, ⟪x, v 0⟫⟫)
    (by norm_num) (h.of_iff fun w ↦ Iff.rfl)).of_iff fun v ↦ Iff.rfl

/-- The diagonal set is not `Σ⁰₂` without parameters: a `Σ⁰₂` set is `∃ x, ¬Halts ⟪e, ⟪x, n⟫⟫`
for some `e`, and the diagonal argument at `n = e` gives a contradiction. -/
lemma not_sigma02_diagSet : ¬(omega ∅).DefinablePred (𝚺⁰ 2) (· ∈ diagSet) := by
  intro h
  obtain ⟨θ, hθ, hDθ⟩ := SigmaNormalForm.of_definable (bPi0_one_omega ∅) h
  have hf : (omega ∅).DefinableFn fun v : Fin 1 → ℕ ↦ v 0 := DefinableFn.var 0
  have hR : (omega ∅).DefinablePred (𝚺⁰ 1) fun y ↦ ¬θ ![π₁ y, π₂ y] :=
    ((Definable.not_sigma hθ).compFn (t := ![fun v ↦ π₁ (v 0), fun v ↦ π₂ (v 0)]) Nat.one_pos
      (Fin.forall_fin_two.mpr ⟨hf.pi₁, hf.pi₂⟩)).of_iff fun v ↦ by
        refine not_congr (iff_of_eq (congrArg θ ?_))
        ext i
        match i with | 0 => rfl | 1 => rfl
  obtain ⟨e, he⟩ := exists_halts (rePred_of_definable hR)
  have h1 : ∀ m n : ℕ, θ ![m, n] ↔ ¬Halts ⟪e, ⟪m, n⟫⟫ := fun m n ↦ by
    have := he ⟪m, n⟫
    simp only [pi₁_pair, pi₂_pair] at this
    rw [← this, not_not]
  have h2 : e ∈ diagSet ↔ ∃ m, θ ![m, e] := hDθ ![e]
  have h3 : e ∈ diagSet ↔ ∀ x, Halts ⟪e, ⟪x, e⟫⟫ := Iff.rfl
  have h4 := h2.trans (exists_congr fun m ↦ h1 m e)
  rw [h3] at h4
  exact iff_not_self (h4.trans not_forall.symm)

/-- **An ω-model all of whose sets are low is not a model of `ACA₀`.** An ω-model of `ACA₀`
contains the `Π⁰₂` set `diagSet`. If it were low, `diagSet`, being `Σ⁰₁` in itself, would be
`Δ⁰₂`, hence `Σ⁰₂`, without parameters. -/
theorem not_aca₀_of_low {𝓢 : Set (Set ℕ)} (h : ∀ X ∈ 𝓢, Low ∅ X) : ¬ACA₀ (omega 𝓢) := by
  intro hA
  have hD : diagSet ∈ 𝓢 := ACA₀.setOf_mem (𝔐 := omega 𝓢) (P := (· ∈ diagSet))
    (Definable.arith_of_arithHier (definable_diagSet 𝓢))
  exact not_sigma02_diagSet
    (h _ hD diagSet (Definable.mem (𝔐 := omega (insert diagSet ∅)) (Set.mem_insert _ _) (.var 0))).1

end Model

end ReverseMath
