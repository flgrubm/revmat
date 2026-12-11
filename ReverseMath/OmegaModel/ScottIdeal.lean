module

public import ReverseMath.OmegaModel.ConeAvoidance
public import ReverseMath.OmegaModel.Computable
public import ReverseMath.Principles.WKL

/-!
# An ω-model of `WKL₀` omitting the halting set

The ω-models of [`WKL₀`](##ReverseMath.WKL₀) are the *Scott ideals* ([Scott1962]): families of sets
closed under `Δ⁰₁` definability with parameters and containing a path through each of their infinite
binary trees. For every set `C` that is not computable, some Scott ideal omits `C` ([Simpson2009],
Corollary VIII.2.25). Every ω-model of [`ACA₀`](##ReverseMath.ACA₀) contains the halting set, so
`WKL₀` does not prove `ACA₀`.

## Main results

* `Model.exists_wkl₀_not_mem`: an ω-model of `WKL₀` omitting a given non-computable set
  ([Simpson2009], Corollary VIII.2.25, for one set).
* `not_wkl₀_entails_aca`: `¬(WKL₀ ⊨ₛ ACA)`, that is, some model of `WKL₀` fails `ACA`
  ([`Entails`](##ReverseMath.Entails)); a theorem of Friedman ([Friedman1975]; [Hirschfeldt2014],
  Corollary 4.24).

## Implementation notes

Paths are chosen in stages. A tree `Δ⁰₁` in the paths of the first `a` stages is the `k`-th such
tree for some `k`, and is looked at in stage `⟪a, k⟫ ≥ a`; the path chosen there keeps `C` out of
the `Δ⁰₁` closure of the paths chosen so far (the cone-avoidance basis theorem,
`Model.exists_isPath_not_mem_deltaClosure`). The model is the `Δ⁰₁` closure of all the chosen
paths. It contains a path through each of its infinite binary trees, and it omits `C`, since a
set `Δ⁰₁` in all the paths is `Δ⁰₁` in those of some stage (`Model.deltaClosure_iUnion`).

## See also

* [`OmegaModel.ConeAvoidance`](##ReverseMath.OmegaModel.ConeAvoidance): the cone-avoidance basis
  theorem used at each stage.
* [`OmegaModel.Separation`](##ReverseMath.OmegaModel.Separation): `REC` is not a model of `WKL₀`.

## References

* [Friedman1975]
* [Hirschfeldt2014]
* [JockuschSoare1972]
* [Scott1962]
* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {C : Set ℕ} {𝓐 : Set (Set ℕ)}

/-- A set that is not computable is not `Δ⁰₁` without parameters. -/
private lemma not_mem_deltaClosure_empty (hC : ¬ComputablePred (· ∈ C)) : C ∉ deltaClosure ∅ :=
  fun h ↦ hC (show C ∈ recSets from
    deltaClosure_empty ▸ h)

/-! ## One stage -/

open Classical in
/-- A path through `T` keeping `C` out of the `Δ⁰₁` closure of `𝓐` and the path, if there is
one, and `∅` otherwise. -/
noncomputable def avoidingPath (C : Set ℕ) (𝓐 : Set (Set ℕ)) (T : Set ℕ) : Set ℕ :=
  if h : ∃ P, IsPath T P ∧ C ∉ deltaClosure (insert P 𝓐) then h.choose else ∅

/-- If `C` is not `Δ⁰₁` in `𝓐`, it is not `Δ⁰₁` in `𝓐` together with `avoidingPath C 𝓐 T`. -/
private lemma not_mem_deltaClosure_insert_avoidingPath (hC : C ∉ deltaClosure 𝓐) (T : Set ℕ) :
    C ∉ deltaClosure (insert (avoidingPath C 𝓐 T) 𝓐) := by
  unfold avoidingPath
  split_ifs with h
  · exact h.choose_spec.2
  · exact fun hC' ↦ hC (deltaClosure_subset
      (Set.insert_subset empty_mem_deltaClosure subset_deltaClosure) hC')

/-- For a countable `𝓐` with `C ∉ deltaClosure 𝓐` and an infinite binary tree `T` that is `Δ⁰₁` in
`𝓐`, `avoidingPath C 𝓐 T` is a path through `T` (cone avoidance). -/
private lemma isPath_avoidingPath (h𝓐 : 𝓐.Countable) (hC : C ∉ deltaClosure 𝓐) {T : Set ℕ}
    (hT : T ∈ deltaClosure 𝓐) (hBT : IsBinaryTree T) (hinf : IsInfinite T) :
    IsPath T (avoidingPath C 𝓐 T) := by
  have h := exists_isPath_not_mem_deltaClosure h𝓐 hC hT hBT hinf
  rw [avoidingPath, dite_eq_left h]
  exact h.choose_spec.1

open Classical in
/-- An enumeration of the sets `Δ⁰₁` in `𝓑`, when there are countably many. -/
noncomputable def enumDeltaClosure (𝓑 : Set (Set ℕ)) (k : ℕ) : Set ℕ :=
  if h : (deltaClosure 𝓑).Countable then
    (h.exists_eq_range ⟨∅, empty_mem_deltaClosure⟩).choose k
  else ∅

/-- Every set `Δ⁰₁` in a countable family `𝓑` occurs in the enumeration `enumDeltaClosure 𝓑`. -/
lemma exists_enumDeltaClosure_eq {𝓑 : Set (Set ℕ)} (h𝓑 : 𝓑.Countable) {T : Set ℕ}
    (hT : T ∈ deltaClosure 𝓑) : ∃ k, enumDeltaClosure 𝓑 k = T := by
  have h := countable_deltaClosure h𝓑
  have hr := (h.exists_eq_range ⟨∅, empty_mem_deltaClosure⟩).choose_spec
  rw [hr] at hT
  obtain ⟨k, hk⟩ := hT
  exact ⟨k, by rw [enumDeltaClosure, dite_eq_left h, hk]⟩

/-! ## The stages -/

/-- The paths chosen in the first `j` stages. Stage `j`, with `j = ⟪a, k⟫`, looks at the `k`-th
set `Δ⁰₁` in the paths of the first `a` stages. -/
noncomputable def stage (C : Set ℕ) : ℕ → List (Set ℕ)
  | 0 => []
  | j + 1 => stage C j ++ [avoidingPath C {X | X ∈ stage C j}
      (enumDeltaClosure {X | X ∈ (stage C j).take j.unpair.1} j.unpair.2)]

/-- The paths chosen in the first `j` stages, as a family. -/
def stageSets (C : Set ℕ) (j : ℕ) : Set (Set ℕ) := {X | X ∈ stage C j}

/-- Exactly `j` paths are chosen in the first `j` stages. -/
private lemma length_stage (j : ℕ) : (stage C j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [stage, ih]

/-- The paths of stage `a` are an initial part of those of stage `b ≥ a`. -/
private lemma stage_prefix {a b : ℕ} (h : a ≤ b) : stage C a <+: stage C b := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

/-- The first `a` paths chosen in the first `j ≥ a` stages are those of stage `a`. -/
private lemma take_stage {a j : ℕ} (h : a ≤ j) : (stage C j).take a = stage C a := by
  have := List.prefix_iff_eq_take.1 (stage_prefix (C := C) h)
  rw [length_stage] at this
  exact this.symm

/-- The families `stageSets C j` increase with `j`. -/
private lemma monotone_stageSets : Monotone (stageSets C) := fun _ _ h _ hX ↦
  (stage_prefix h).subset hX

/-- Each `stageSets C j` is finite, hence countable. -/
private lemma countable_stageSets (j : ℕ) : (stageSets C j).Countable :=
  (List.finite_toSet (stage C j)).countable

/-- Stage `j + 1` extends stage `j` by `avoidingPath` for the `j.unpair.2`-th member of the `Δ⁰₁`
closure of stage `j.unpair.1`. -/
private lemma stageSets_succ (j : ℕ) :
    stageSets C (j + 1) = insert (avoidingPath C (stageSets C j)
      (enumDeltaClosure (stageSets C j.unpair.1) j.unpair.2)) (stageSets C j) := by
  ext X
  simp only [stageSets, stage, take_stage (Nat.unpair_left_le j), Set.mem_ofPred_eq,
    List.mem_append, List.mem_singleton, Set.mem_insert_iff]
  exact or_comm

/-- The set `C` is not `Δ⁰₁` in the paths of any stage, provided `C ∉ deltaClosure ∅`. -/
private lemma not_mem_deltaClosure_stageSets (hC : C ∉ deltaClosure ∅) (j : ℕ) :
    C ∉ deltaClosure (stageSets C j) := by
  induction j with
  | zero => simpa [stageSets, stage] using hC
  | succ j ih =>
    rw [stageSets_succ]
    exact not_mem_deltaClosure_insert_avoidingPath ih _

/-! ## The model -/

/-- The sets `Δ⁰₁` in the paths chosen in some stage. -/
def wklSets (C : Set ℕ) : Set (Set ℕ) := deltaClosure (⋃ j, stageSets C j)

/-- The ω-model `wklSets C` satisfies `RCA₀`, being a `Δ⁰₁` closure. -/
instance wklSets_rca₀ (C : Set ℕ) : RCA₀ (omega (wklSets C)) := deltaClosure_rca₀ _

/-- `wklSets C` omits `C`: a set `Δ⁰₁` in all the chosen paths is `Δ⁰₁` in those of one stage
(`deltaClosure_iUnion`). -/
private theorem not_mem_wklSets (hC : C ∉ deltaClosure ∅) : C ∉ wklSets C := by
  rw [wklSets, deltaClosure_iUnion monotone_stageSets, Set.mem_iUnion]
  exact fun ⟨j, hj⟩ ↦ not_mem_deltaClosure_stageSets hC j hj

/-- `wklSets C` satisfies weak König's lemma: an infinite binary tree `Δ⁰₁` in the paths of some
stages receives a path at a later stage. -/
private theorem wkl_wklSets (hC : C ∉ deltaClosure ∅) : WKL (omega (wklSets C)) := by
  intro T hT hBT hinf
  have hT : T ∈ ⋃ j, deltaClosure (stageSets C j) := by
    rw [← deltaClosure_iUnion monotone_stageSets]
    exact hT
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hT
  obtain ⟨k, hk⟩ := exists_enumDeltaClosure_eq (countable_stageSets a) ha
  have hT' : T ∈ deltaClosure (stageSets C (Nat.pair a k)) :=
    deltaClosure_mono (monotone_stageSets (Nat.left_le_pair a k)) ha
  refine ⟨avoidingPath C (stageSets C (Nat.pair a k)) T,
    subset_deltaClosure (Set.mem_iUnion.2 ⟨Nat.pair a k + 1, ?_⟩),
    isPath_avoidingPath (countable_stageSets _) (not_mem_deltaClosure_stageSets hC _) hT' hBT
      hinf⟩
  rw [stageSets_succ, Nat.unpair_pair, hk]
  exact Set.mem_insert _ _

/-- `wklSets C` is an ω-model of `WKL₀` that omits `C`, for `C` not computable. -/
private theorem wkl₀_wklSets (hC : C ∉ deltaClosure ∅) : WKL₀ (omega (wklSets C)) :=
  (wkl₀_iff_of_rca₀ _).2 (wkl_wklSets hC)

/-- **An ω-model of `WKL₀` omitting a given non-computable set** ([Simpson2009], Corollary
VIII.2.25, for one set instead of countably many). The paths are chosen by the cone-avoidance basis
theorem of [JockuschSoare1972]. -/
theorem exists_wkl₀_not_mem (hC : ¬ComputablePred (· ∈ C)) :
    ∃ 𝓢 : Set (Set ℕ), WKL₀ (omega 𝓢) ∧ C ∉ 𝓢 :=
  have hC := not_mem_deltaClosure_empty hC
  ⟨wklSets C, wkl₀_wklSets hC, not_mem_wklSets hC⟩

end Model

/-- **`WKL₀` does not prove arithmetical comprehension** ([Friedman1975]; [Hirschfeldt2014],
Corollary 4.24): some ω-model of `WKL₀` omits the halting set, which every ω-model of `ACA`
contains. -/
theorem not_wkl₀_entails_aca : ¬(WKL₀ ⊨ₛ ACA) := by
  obtain ⟨𝓢, h𝓢, hK⟩ := Model.exists_wkl₀_not_mem Model.not_computablePred_haltingSet
  exact not_entails_of_model (Model.omega 𝓢) h𝓢 fun h ↦ hK (Model.haltingSet_mem_of_aca h)

end ReverseMath
