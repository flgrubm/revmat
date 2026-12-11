module

public import ReverseMath.OmegaModel.LowCompose
public import ReverseMath.OmegaModel.ScottIdeal

/-!
# An ω-model of `WKL₀` all of whose sets are low

There is an ω-model of [`WKL₀`](##ReverseMath.WKL₀) all of whose sets are *low*: every set `Σ⁰₁` in
one of its sets is `Δ⁰₂` without parameters ([Simpson2009], Corollary VIII.2.18). It comes from the
low basis theorem of [JockuschSoare1972] and the ω-models of `WKL₀` of [Scott1962].

## Main definitions

* `Model.setJoin`: the join `A ⊕ B` of two sets.
* `Model.lowSet`: the chain `G₀ ≤ G₁ ≤ …` of low sets that the model is built from.
* `Model.lowSets`: the model, the sets `Δ⁰₁` in some `Gⱼ`.

## Main results

* `Model.low_lowSet`: every `Gⱼ` is low.
* `Model.wkl₀_lowSets`: `lowSets` is an ω-model of `WKL₀`.
* `Model.exists_wkl₀_low`: an ω-model of `WKL₀` all of whose sets are low ([Simpson2009], Corollary
  VIII.2.18).
* `Model.not_aca₀_lowSets`: `lowSets` is not a model of `ACA₀`, so `WKL₀` does not prove `ACA₀`.

## Implementation notes

The model is built in stages, as the ω-model of
[`OmegaModel.ScottIdeal`](##ReverseMath.OmegaModel.ScottIdeal) omitting a set. One set `Gⱼ` codes
all the paths chosen before stage `j`, so each stage has one parameter and the low basis theorem
for one parameter (`Model.exists_isPath_low`) suffices. Stage `j = ⟪a, k⟫` looks at the `k`-th
set `Δ⁰₁` in `Gₐ`, which is a tree `T` that is `Δ⁰₁` in `Gⱼ` (as `a ≤ j`). It chooses a path `P`
through `T` that is low over `{Gⱼ}` and sets `Gⱼ₊₁ = Gⱼ ⊕ P`.

Lowness of `Gⱼ₊₁` follows by composition (`Model.Sigma01ToDelta02.trans`, the substitution of
`Σ⁰₂` definitions of [`OmegaModel.LowCompose`](##ReverseMath.OmegaModel.LowCompose)). A set
`Σ⁰₁` in `Gⱼ₊₁` is `Σ⁰₁` in `{Gⱼ, P}`, hence `Δ⁰₂` in `Gⱼ`, hence `Δ⁰₂` without parameters
since `Gⱼ` is low. Every set of the model is `Δ⁰₁` in some `Gⱼ`, so it is low.

## See also

* [`OmegaModel.ScottIdeal`](##ReverseMath.OmegaModel.ScottIdeal): the same staging for the
  cone-avoidance basis theorem.
* [`OmegaModel.LowBasis`](##ReverseMath.OmegaModel.LowBasis): the low basis theorem.

## References

* [JockuschSoare1972]
* [Scott1962]
* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

/-! ## The join of two sets -/

/-- The join `A ⊕ B`: the numbers `⟪0, n⟫` with `n ∈ A` and `⟪1, n⟫` with `n ∈ B`. -/
def setJoin (A B : Set ℕ) : Set ℕ := {x | (π₁ x = 0 ∧ π₂ x ∈ A) ∨ (π₁ x = 1 ∧ π₂ x ∈ B)}

/-- `⟪0, n⟫ ∈ A ⊕ B` iff `n ∈ A`. -/
@[simp] private lemma pair_zero_mem_setJoin {A B : Set ℕ} {n : ℕ} :
    ⟪0, n⟫ ∈ setJoin A B ↔ n ∈ A := by
  simp [setJoin]

/-- `⟪1, n⟫ ∈ A ⊕ B` iff `n ∈ B`. -/
@[simp] private lemma pair_one_mem_setJoin {A B : Set ℕ} {n : ℕ} :
    ⟪1, n⟫ ∈ setJoin A B ↔ n ∈ B := by
  simp [setJoin]

/-- The join of two sets of `𝓐` is `Δ⁰₁` in `𝓐`. -/
private lemma setJoin_mem_deltaClosure {𝓐 : Set (Set ℕ)} {A B : Set ℕ} (hA : A ∈ 𝓐) (hB : B ∈ 𝓐) :
    setJoin A B ∈ deltaClosure 𝓐 := by
  have hA : A ∈ (omega 𝓐).sets := hA
  have hB : B ∈ (omega 𝓐).sets := hB
  exact ⟨(by rm_definability : (omega 𝓐).DefinablePred (𝚺⁰ 1) fun x ↦
      (π₁ x = 0 ∧ π₂ x ∈ A) ∨ (π₁ x = 1 ∧ π₂ x ∈ B)).of_iff fun v ↦ Iff.rfl,
    (by rm_definability : (omega 𝓐).DefinablePred (𝚷⁰ 1) fun x ↦
      (π₁ x = 0 ∧ π₂ x ∈ A) ∨ (π₁ x = 1 ∧ π₂ x ∈ B)).of_iff fun v ↦ Iff.rfl⟩

/-- The first set is `Δ⁰₁` in the join. -/
private lemma left_mem_deltaClosure_setJoin (A B : Set ℕ) : A ∈ deltaClosure {setJoin A B} := by
  have hJ : setJoin A B ∈ (omega {setJoin A B}).sets := rfl
  have h : ∀ n, n ∈ A ↔ ⟪0, n⟫ ∈ setJoin A B := fun n ↦ pair_zero_mem_setJoin.symm
  exact ⟨(by rm_definability : (omega {setJoin A B}).DefinablePred (𝚺⁰ 1)
      fun n ↦ ⟪0, n⟫ ∈ setJoin A B).of_iff fun v ↦ (h _).symm,
    (by rm_definability : (omega {setJoin A B}).DefinablePred (𝚷⁰ 1)
      fun n ↦ ⟪0, n⟫ ∈ setJoin A B).of_iff fun v ↦ (h _).symm⟩

/-- The second set is `Δ⁰₁` in the join. -/
private lemma right_mem_deltaClosure_setJoin (A B : Set ℕ) : B ∈ deltaClosure {setJoin A B} := by
  have hJ : setJoin A B ∈ (omega {setJoin A B}).sets := rfl
  have h : ∀ n, n ∈ B ↔ ⟪1, n⟫ ∈ setJoin A B := fun n ↦ pair_one_mem_setJoin.symm
  exact ⟨(by rm_definability : (omega {setJoin A B}).DefinablePred (𝚺⁰ 1)
      fun n ↦ ⟪1, n⟫ ∈ setJoin A B).of_iff fun v ↦ (h _).symm,
    (by rm_definability : (omega {setJoin A B}).DefinablePred (𝚷⁰ 1)
      fun n ↦ ⟪1, n⟫ ∈ setJoin A B).of_iff fun v ↦ (h _).symm⟩

/-- **One stage.** If `A` is low and `P` is low over `{A}`, then `A ⊕ P` is low: a set `Σ⁰₁` in
`A ⊕ P` is `Σ⁰₁` in `{A, P}`, so `Δ⁰₂` in `A`, so `Δ⁰₂` without parameters. -/
lemma Low.setJoin {A P : Set ℕ} (hA : Low ∅ A) (hP : Low {A} P) : Low ∅ (setJoin A P) := by
  have hA' : Sigma01ToDelta02 {A} ∅ := by rw [Set.singleton_def]; exact hA
  refine ((low_iff.1 hP).trans hA').mono_left ?_
  refine Set.insert_subset (setJoin_mem_deltaClosure (Set.mem_insert_of_mem _ rfl)
    (Set.mem_insert _ _)) ?_
  simp

/-! ## The stages -/

open Classical in
/-- A path through `T` that is low over `{A}`, if there is one, and `∅` otherwise. -/
noncomputable def lowPath (A T : Set ℕ) : Set ℕ :=
  if h : ∃ P, IsPath T P ∧ Low {A} P then h.choose else ∅

/-- `lowPath A T` is low over `{A}`, whether or not it is a path. -/
private lemma low_lowPath (A T : Set ℕ) : Low {A} (lowPath A T) := by
  unfold lowPath
  split_ifs with h
  · exact h.choose_spec.2
  · exact Low.of_mem_deltaClosure empty_mem_deltaClosure

/-- For an infinite binary tree `T` that is `Δ⁰₁` in `A`, `lowPath A T` is a path through `T`
(the low basis theorem). -/
private lemma isPath_lowPath {A T : Set ℕ} (hT : T ∈ deltaClosure {A}) (hBT : IsBinaryTree T)
    (hinf : IsInfinite T) : IsPath T (lowPath A T) := by
  have h := exists_isPath_low_of_mem_deltaClosure A hT hBT hinf
  rw [lowPath, dite_eq_left h]
  exact h.choose_spec.1

/-- The chain of sets that the model is built from. `lowSet 0 = ∅`, and `lowSet (j + 1)` joins
`lowSet j` with a low path through the `k`-th set `Δ⁰₁` in `lowSet a`, where `⟪a, k⟫ = j`. -/
noncomputable def lowSet : ℕ → Set ℕ
  | 0 => ∅
  | j + 1 => setJoin (lowSet j)
      (lowPath (lowSet j) (enumDeltaClosure {lowSet j.unpair.1} j.unpair.2))
termination_by j => j
decreasing_by
  · exact Nat.lt_succ_self j
  · exact Nat.lt_succ_of_le (Nat.unpair_left_le j)

/-- The recursion equation of `lowSet`. -/
private lemma lowSet_succ (j : ℕ) : lowSet (j + 1) = setJoin (lowSet j)
    (lowPath (lowSet j) (enumDeltaClosure {lowSet j.unpair.1} j.unpair.2)) := by
  rw [lowSet]

/-- Every `lowSet j` is low. -/
theorem low_lowSet (j : ℕ) : Low ∅ (lowSet j) := by
  induction j with
  | zero =>
    rw [lowSet]
    exact Low.of_mem_deltaClosure empty_mem_deltaClosure
  | succ j ih =>
    rw [lowSet_succ]
    exact ih.setJoin (low_lowPath _ _)

/-- The sets `Δ⁰₁` in `lowSet j` increase with `j`. -/
private lemma monotone_deltaClosure_lowSet : Monotone fun j ↦ deltaClosure {lowSet j} := by
  refine monotone_nat_of_le_succ fun j ↦ deltaClosure_subset ?_
  rw [Set.singleton_subset_iff, lowSet_succ]
  exact left_mem_deltaClosure_setJoin _ _

/-! ## The model -/

/-- The model: the sets `Δ⁰₁` in some `lowSet j`. -/
noncomputable def lowSets : Set (Set ℕ) := ⋃ j, deltaClosure {lowSet j}

/-- `lowSets` is the `Δ⁰₁` closure of an increasing union of `Δ⁰₁` closures. -/
private lemma lowSets_eq : lowSets = deltaClosure (⋃ j, deltaClosure {lowSet j}) := by
  rw [deltaClosure_iUnion monotone_deltaClosure_lowSet]
  simp [lowSets]

/-- `lowSets` satisfies `RCA₀`, being a `Δ⁰₁` closure. -/
instance lowSets_rca₀ : RCA₀ (omega lowSets) := by
  rw [lowSets_eq]
  exact deltaClosure_rca₀ _

/-- Every set of `lowSets` is low. -/
private theorem low_of_mem_lowSets {X : Set ℕ} (hX : X ∈ lowSets) : Low ∅ X := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hX
  exact (low_lowSet j).of_mem_deltaClosure_insert (by simpa using hj)

/-- `lowSets` satisfies weak König's lemma: an infinite binary tree `Δ⁰₁` in `lowSet a`, the
`k`-th one, receives a low path at stage `⟪a, k⟫`. -/
private theorem wkl_lowSets : WKL (omega lowSets) := by
  intro T hT hBT hinf
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hT
  obtain ⟨k, hk⟩ := exists_enumDeltaClosure_eq (Set.countable_singleton (lowSet a)) ha
  have hT' : T ∈ deltaClosure {lowSet (Nat.pair a k)} :=
    monotone_deltaClosure_lowSet (Nat.left_le_pair a k) ha
  refine ⟨lowPath (lowSet (Nat.pair a k)) T, Set.mem_iUnion.2 ⟨Nat.pair a k + 1, ?_⟩,
    isPath_lowPath hT' hBT hinf⟩
  rw [lowSet_succ, Nat.unpair_pair, hk]
  exact right_mem_deltaClosure_setJoin _ _

/-- `lowSets` is an ω-model of `WKL₀`. -/
theorem wkl₀_lowSets : WKL₀ (omega lowSets) :=
  (wkl₀_iff_of_rca₀ _).2 wkl_lowSets

/-- **An ω-model of `WKL₀` all of whose sets are low** ([Simpson2009], Corollary VIII.2.18): every
set `Σ⁰₁` in one of its sets is `Δ⁰₂` without parameters. -/
theorem exists_wkl₀_low : ∃ 𝓢 : Set (Set ℕ), WKL₀ (omega 𝓢) ∧ ∀ X ∈ 𝓢, Low ∅ X :=
  ⟨lowSets, wkl₀_lowSets, fun _ ↦ low_of_mem_lowSets⟩

/-- `lowSets` does not satisfy `ACA₀`, since it consists of low sets. -/
theorem not_aca₀_lowSets : ¬ACA₀ (omega lowSets) :=
  not_aca₀_of_low fun _ ↦ low_of_mem_lowSets

end Model

end ReverseMath
