module

public import Foundation.FirstOrder.Arithmetic.HFS.Seq

/-!
# Facts about Foundation's finite sequences

Foundation codes finite sequences by hereditarily finite sets in models of `𝗜𝚺₁`
([`HFS.Seq`](##Foundation.FirstOrder.Arithmetic.HFS.Seq)): `Seq s` says that `s` is a set of pairs
`⟪i, x⟫`, one for each `i < lh s`, and `znth s i` is the `i`-th entry (`0` out of range). This
file adds the facts about entries, inclusion, appending `s ⁀' x` and restriction `s ↾ under j`
that trees and paths need.

The lemmas live in Foundation's namespace, so that dot notation works for `hs : Seq s` as it
does for Foundation's own lemmas (`hs.seqCons x`, `hs.znth hi`, …).

## Main results

* `Seq.subset_iff`: for sequences, inclusion is the initial-segment relation.
* `Seq.ext_znth`: sequences of the same length with the same entries are equal.
* `Seq.restr_succ`: the initial segment of length `j + 1` is the one of length `j` followed by
  entry `j`.

## See also

* [`Model.DefinableFn`](##ReverseMath.Model.DefinableFn): `rm_definability` rules for `lh`,
  `znth` and `⁀'`.
-/

public section

namespace FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {s t x i j : V}

namespace Seq

/-! ## Entries and inclusion -/

/-- The pairs in a sequence are its entries. -/
lemma pair_mem_iff (hs : Seq s) : ⟪i, x⟫ ∈ s ↔ i < lh s ∧ x = znth s i :=
  ⟨fun h ↦ ⟨hs.lt_lh_of_mem h, (hs.znth_eq_of_mem h).symm⟩, by
    rintro ⟨hi, rfl⟩
    exact hs.znth hi⟩

/-- A sequence included in another one is at most as long. -/
lemma lh_le_of_subset (hs : Seq s) (ht : Seq t) (h : s ⊆ t) : lh s ≤ lh t :=
  not_lt.1 fun hlt ↦ _root_.lt_irrefl _ (ht.lt_lh_of_mem (h (hs.znth hlt)))

/-- A sequence included in another one has the same entries where it is defined. -/
lemma znth_eq_of_subset (hs : Seq s) (ht : Seq t) (h : s ⊆ t) (hi : i < lh s) :
    znth s i = znth t i :=
  (ht.znth_eq_of_mem (h (hs.znth hi))).symm

/-- For sequences, inclusion is the initial-segment relation. -/
lemma subset_iff (hs : Seq s) (ht : Seq t) :
    s ⊆ t ↔ lh s ≤ lh t ∧ ∀ i < lh s, znth s i = znth t i := by
  refine ⟨fun h ↦ ⟨hs.lh_le_of_subset ht h, fun _ ↦ hs.znth_eq_of_subset ht h⟩,
    fun ⟨hl, h⟩ ↦ subset_pair fun i x hx ↦ ?_⟩
  obtain ⟨hi, rfl⟩ := hs.pair_mem_iff.1 hx
  exact ht.pair_mem_iff.2 ⟨hi.trans_le hl, h i hi⟩

/-- Sequences of the same length with the same entries are equal. -/
lemma ext_znth (hs : Seq s) (ht : Seq t) (hl : lh s = lh t)
    (h : ∀ i < lh s, znth s i = znth t i) : s = t :=
  hs.eq_of_eq_of_subset ht hl ((hs.subset_iff ht).2 ⟨hl.le, h⟩)

/-! ## Appending and restriction -/

/-- Appending an element keeps the entries. -/
lemma znth_seqCons_of_lt (hs : Seq s) (hi : i < lh s) : znth (s ⁀' x) i = znth s i :=
  (hs.znth_eq_of_subset (hs.seqCons x) (subset_seqCons s x) hi).symm

/-- The last entry of `s ⁀' x` is `x`. -/
@[simp] lemma znth_seqCons_lh (hs : Seq s) : znth (s ⁀' x) (lh s) = x :=
  (hs.seqCons x).znth_eq_of_mem (mem_seqCons s x)

/-- If `s` is a proper initial segment of `t`, so is `s` followed by the next entry of `t`. -/
lemma seqCons_znth_subset (ht : Seq t) (hst : s ⊆ t) (hl : lh s < lh t) :
    s ⁀' znth t (lh s) ⊆ t :=
  subset_pair fun i x hx ↦ by
    rcases mem_seqCons_iff.1 hx with ⟨rfl, rfl⟩ | hx
    exacts [ht.znth hl, hst hx]

/-- The initial segment of length `j` has the entries below `j`. -/
lemma znth_restr (hs : Seq s) (hj : j ≤ lh s) (hi : i < j) :
    znth (s ↾ under j) i = znth s i :=
  (hs.restr hj).znth_eq_of_mem
    (pair_mem_restr_iff.2 ⟨hs.znth (hi.trans_le hj), mem_under_iff.2 hi⟩)

/-- The initial segment of length `j + 1` is the one of length `j` followed by entry `j`. -/
lemma restr_succ (hs : Seq s) (hj : j < lh s) :
    s ↾ under (j + 1) = (s ↾ under j) ⁀' znth s j := by
  have hj' : j + 1 ≤ lh s := succ_le_iff_lt.2 hj
  have hr := hs.restr hj.le
  refine (hs.restr hj').ext_znth (hr.seqCons _)
    (by rw [hs.restr_lh hj', hr.lh_seqCons, hs.restr_lh hj.le]) fun i hi ↦ ?_
  rw [hs.restr_lh hj'] at hi
  rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
  · rw [hs.znth_restr hj' (hi.trans (lt_add_one _)),
      hr.znth_seqCons_of_lt (by rwa [hs.restr_lh hj.le]), hs.znth_restr hj.le hi]
  · have := hr.znth_seqCons_lh (x := znth s i)
    rw [hs.restr_lh hj.le] at this
    rw [hs.znth_restr hj' (lt_add_one _), this]

end Seq

/-- Foundation's pairing `⟪x, y⟫` on `ℕ` is Mathlib's `Nat.pair`. -/
lemma pair_eq_natPair (x y : ℕ) : ⟪x, y⟫ = Nat.pair x y := by
  simp [Arithmetic.pair, Nat.pair]

end FFL.FirstOrder.Arithmetic
