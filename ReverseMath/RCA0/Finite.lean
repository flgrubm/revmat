module

public import ReverseMath.RCA0.Functions

/-!
# Bounded `Σ⁰₁` comprehension and maximal sets in `RCA₀`

Proves that `{i | i < n ∧ φ i}` is a set of the model for every `Σ⁰₁` predicate `φ` with parameters
([Simpson2009], Theorem II.3.9), and the `Π⁰₁` version.

The proof codes the set by a number `s` below `2ⁿ` (Foundation's bit coding of finite sets):
`s` is taken largest such that `s ⊆ {i | i < n}` and all its elements satisfy `φ`. The
requirement "some such `s` is at least `k`" is `Σ⁰₁` in `k`, so the `Π⁰₁` least number principle
finds the largest `s`.

A similar argument gives maximal finite sets. Let `G` be a `Π⁰₁` property of finite sets that holds
for at least one set, and only for sets of numbers below some bound. Among the sets with the
property `G`, the one with the greatest code is maximal, because adding an element increases the
code. Such sets are, for example, finite approximations to prime ideals
([`Principles.PrimeIdeal`](##ReverseMath.Principles.PrimeIdeal)).

A set that may be infinite is constructed greedily: go through the numbers `0, 1, …` and take every
number that can be added to those taken so far without losing the property `G`. If all subsets of a
set with the property `G` have it too, no further number can be added to the result, so it is
maximal. The construction makes a decision about `G` for every number, so `G` must be decidable, not
only `Π⁰₁`.

## Main results

* `RCA₀.exists_code_of_sigma01`: a `Σ⁰₁` predicate bounded by `n` is coded by a finite set `s`.
* `RCA₀.bounded_sigma01_comprehension`, `RCA₀.bounded_pi01_comprehension`: bounded `Σ⁰₁` and
  `Π⁰₁` comprehension, with `rm_definability` side conditions as in
  [`RCA₀.setOf_mem`](##ReverseMath.RCA₀.setOf_mem).
* `RCA₀.exists_greatest`: if a bounded `Σ⁰₁` property holds for some number, there is a greatest
  number for which it holds.
* `RCA₀.exists_maximal`: a finite set with a given `Π⁰₁` property that is lost when any element is
  added.
* `RCA₀.exists_greedy`: the greedy construction of a set, which goes through the numbers and takes
  every number that can be added without losing a given decidable property.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- A `Σ⁰₁` predicate is coded below `n` by a finite set: there is `s` (a number, in
Foundation's bit coding of finite sets) whose elements are exactly the `i < n` with `φ i`.

Let `P k` say that some finite set of solutions below `n`, as a number, is at least `k`.
`P` is `Σ⁰₁` and fails at `2ⁿ`. At the least `k + 1` where `P` fails (`Π⁰₁` least number
principle), a witness `s` of `P k` contains every solution `i < n`: otherwise `s ∪ {i}` would
witness `P (k + 1)`. -/
theorem exists_code_of_sigma01 {φ : 𝔐.N → Prop} (n : 𝔐.N)
    (hφ : 𝔐.DefinablePred (𝚺⁰ 1) φ := by rm_definability) :
    ∃ s : 𝔐.N, ∀ i, i ∈ s ↔ i < n ∧ φ i := by
  -- `P k`: some finite set of numbers below `n` satisfying `φ` is at least `k`.
  let P : 𝔐.N → Prop := fun k ↦ ∃ s, k ≤ s ∧ ∀ i < s, i ∈ s → i < n ∧ φ i
  have hP : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability
  have hP0 : P 0 := ⟨0, le_rfl, fun i _ hi ↦ absurd hi (by simp)⟩
  have hPn : ¬P (Exp.exp n) := by
    rintro ⟨s, hks, hs⟩
    refine absurd hks (not_le.2 (lt_exp_iff.2 fun j hj ↦ ?_))
    exact (hs j (lt_of_mem hj) hj).1
  obtain ⟨x, hx, hlt⟩ := pi01_least_number (P := fun x ↦ ¬P x) hPn (Model.Definable.not_pi hP)
  obtain ⟨k, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.2 fun h : x = 0 ↦ hx (h ▸ hP0))
  obtain ⟨s, hks, hs⟩ := not_not.1 (hlt k (lt_add_one k))
  refine ⟨s, fun i ↦ ⟨fun hi ↦ hs i (lt_of_mem hi) hi, fun ⟨hin, hφi⟩ ↦ ?_⟩⟩
  by_contra his
  refine hx ⟨insert i s, ?_, fun j _ hj ↦ ?_⟩
  · have : insert i s = s + Exp.exp i := by simp [insert_eq, bitInsert, his]
    rw [this]
    exact (succ_le_iff_lt.2 (lt_add_of_le_of_pos hks (exp_pos i))).trans' le_rfl
  · rcases mem_bitInsert_iff.1 hj with rfl | hj
    · exact ⟨hin, hφi⟩
    · exact hs j (lt_of_mem hj) hj

/-- If a `Σ⁰₁` property `φ` holds for some number, and only for numbers below `n`, then there is a
greatest number `m` with `φ m`. The numbers with the property form a finite set
(`exists_code_of_sigma01`), and `m + 1` is the least number that is greater than all its
elements. -/
theorem exists_greatest {φ : 𝔐.N → Prop} {n : 𝔐.N} (h : ∃ i, φ i) (hn : ∀ i, φ i → i < n)
    (hφ : 𝔐.DefinablePred (𝚺⁰ 1) φ := by rm_definability) :
    ∃ m, φ m ∧ ∀ i, φ i → i ≤ m := by
  obtain ⟨s, hs⟩ := exists_code_of_sigma01 n hφ
  have hs (i : 𝔐.N) : i ∈ s ↔ φ i := (hs i).trans (and_iff_right_of_imp (hn i))
  obtain ⟨m, hm, hmin⟩ := least_number (P := fun m ↦ ∀ i < s, i ∈ s → i < m)
    (a := s) fun i hi _ ↦ hi
  obtain ⟨i₀, hi₀⟩ := h
  have hi₀ := (hs i₀).2 hi₀
  obtain ⟨m, rfl⟩ := eq_succ_of_pos (zero_le.trans_lt (hm i₀ (lt_of_mem hi₀) hi₀))
  have hms : m ∈ s := by
    by_contra h
    refine hmin m (lt_add_one m) fun i his hi ↦ ?_
    exact lt_of_le_of_ne (lt_succ_iff_le.1 (hm i his hi)) fun h' ↦ h (h' ▸ hi)
  exact ⟨m, (hs m).1 hms, fun i hi ↦
    lt_succ_iff_le.1 (hm i (lt_of_mem ((hs i).2 hi)) ((hs i).2 hi))⟩

/-- **Bounded `Σ⁰₁` comprehension** ([Simpson2009], Theorem II.3.9): for every `Σ⁰₁` predicate `φ`
with parameters and every `n`, the set `{i | i < n ∧ φ i}` is in the model. -/
theorem bounded_sigma01_comprehension {φ : 𝔐.N → Prop} (n : 𝔐.N)
    (hφ : 𝔐.DefinablePred (𝚺⁰ 1) φ := by rm_definability) : {i | i < n ∧ φ i} ∈ 𝔐.sets := by
  obtain ⟨s, hs⟩ := exists_code_of_sigma01 n hφ
  have : {i | i < n ∧ φ i} = {i | i < n ∧ i ∈ s} := by
    ext i; simp only [Set.mem_ofPred_eq, hs i, and_self_left]
  rw [this]; exact setOf_mem

/-- **Bounded `Π⁰₁` comprehension**: for every `Π⁰₁` predicate `φ` with parameters and every
`n`, the set `{i | i < n ∧ φ i}` is in the model. -/
theorem bounded_pi01_comprehension {φ : 𝔐.N → Prop} (n : 𝔐.N)
    (hφ : 𝔐.DefinablePred (𝚷⁰ 1) φ := by rm_definability) : {i | i < n ∧ φ i} ∈ 𝔐.sets := by
  obtain ⟨s, hs⟩ := exists_code_of_sigma01 (φ := fun i ↦ ¬φ i) n (Model.Definable.not_sigma hφ)
  have : {i | i < n ∧ φ i} = {i | i < n ∧ i ∉ s} := by
    ext i
    simp only [Set.mem_ofPred_eq, hs i]
    tauto
  rw [this]; exact setOf_mem

/-- **Maximal finite sets.** Let `G` be a `Π⁰₁` property of finite sets that holds for at least one
set, and only for sets of numbers below `n`. Then some finite set `y` has the property `G`, but no
`y ∪ {i}` with `i ∉ y` has it. Among the sets with the property `G`, take as `y` the one with the
greatest code, which exists by the `Π⁰₁` least number principle. Adding an element to `y` increases
the code, so the result does not have the property `G`. -/
theorem exists_maximal {G : 𝔐.N → Prop} {n a : 𝔐.N} (ha : G a)
    (hn : ∀ y, G y → ∀ i ∈ y, i < n)
    (hG : 𝔐.DefinablePred (𝚷⁰ 1) G := by rm_definability) :
    ∃ y, G y ∧ ∀ i, i ∉ y → ¬G (insert i y) := by
  have hlt {y : 𝔐.N} (hy : G y) : y < Exp.exp n := lt_exp_iff.2 (hn y hy)
  obtain ⟨b, hb⟩ := le_iff_exists_add.1 (hlt ha).le
  obtain ⟨z, ⟨y, hyn, hyz, hy⟩, hz⟩ := pi01_least_number
    (P := fun z ↦ ∃ y < Exp.exp n + 1, y + z = Exp.exp n ∧ G y) (a := b)
    ⟨a, (hlt ha).trans (lt_add_one _), hb.symm, ha⟩
  refine ⟨y, hy, fun i hi hGi ↦ ?_⟩
  have hins : insert i y = y + Exp.exp i := by simp [insert_eq, bitInsert, hi]
  obtain ⟨d, hd⟩ := le_iff_exists_add.1 (hlt hGi).le
  refine hz d ?_ ⟨_, (hlt hGi).trans (lt_add_one _), hd.symm, hGi⟩
  by_contra! hzd
  have h : y < insert i y := hins ▸ lt_add_of_pos_right _ (exp_pos _)
  exact absurd (hyz.trans hd) (add_lt_add_of_lt_of_le h hzd).ne

/-- **Greedy construction.** Let `G` be a property of finite sets that holds for `∅`, and let it be
decidable: the finite sets with the property `G` form a set of the model. Go through the numbers
`0, 1, …` and put `i` into `X` if `G` still holds after adding `i` to the numbers chosen so far.
`RCA₀` proves by primitive recursion that this set `X` exists.

In the statement, `t n` is the part of `X` below `n`, a finite set. It has the property `G` for
every `n`, and a number `i` is missing from `X` only if `t i ∪ {i}` does not have the property `G`.
-/
theorem exists_greedy {G : 𝔐.N → Prop} (hG0 : G ∅) (hG : {y | G y} ∈ 𝔐.sets) :
    ∃ X ∈ 𝔐.sets, ∃ t : 𝔐.N → 𝔐.N, (∀ n i, i ∈ t n ↔ i < n ∧ i ∈ X) ∧ (∀ n, G (t n)) ∧
      ∀ i, i ∉ X → ¬G (insert i (t i)) := by
  classical
  obtain ⟨S, hS, hSG⟩ : ∃ S ∈ 𝔐.sets, ∀ y, y ∈ S ↔ G y := ⟨_, hG, fun _ ↦ Iff.rfl⟩
  simp only [← hSG] at hG0 ⊢
  obtain ⟨t, ht, ht0, htS⟩ := primrec (∅ : 𝔐.N) (g := fun n y ↦
    if insert n y ∈ S then insert n y else y)
  have hlt (n : 𝔐.N) : ∀ i < t n, i ∈ t n → i < n := by
    refine induction (P := fun n ↦ ∀ i < t n, i ∈ t n → i < n) ?_ (fun n ih i _ hi ↦ ?_) n
    · rw [ht0]
      exact fun i _ hi ↦ absurd hi (by simp)
    · rw [htS] at hi
      split_ifs at hi
      · rcases mem_bitInsert_iff.1 hi with rfl | hi
        · exact lt_add_one _
        · exact (ih i (lt_of_mem hi) hi).trans (lt_add_one _)
      · exact (ih i (lt_of_mem hi) hi).trans (lt_add_one _)
  have hstep (n i : 𝔐.N) (hi : i < n) : i ∈ t (n + 1) ↔ i ∈ t n := by
    rw [htS]
    split_ifs
    · exact mem_bitInsert_iff.trans (or_iff_right hi.ne)
    · rfl
  have hstable (i d : 𝔐.N) : i ∈ t (i + 1 + d) ↔ i ∈ t (i + 1) := by
    refine induction (P := fun d ↦ i ∈ t (i + 1 + d) ↔ i ∈ t (i + 1)) (by simp)
      (fun d ih ↦ ?_) d
    rw [← _root_.add_assoc, hstep _ _ ((lt_add_one i).trans_le (by simp)), ih]
  refine ⟨{i | i ∈ t (i + 1)}, setOf_mem, t, fun n i ↦ ⟨fun hi ↦ ?_, fun ⟨hin, hi⟩ ↦ ?_⟩,
    fun n ↦ ?_, fun i hi h ↦ hi ?_⟩
  · have hin := hlt n i (lt_of_mem hi) hi
    obtain ⟨d, rfl⟩ := le_iff_exists_add.1 (succ_le_iff_lt.2 hin)
    exact ⟨hin, (hstable i d).1 hi⟩
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.1 (succ_le_iff_lt.2 hin)
    exact (hstable i d).2 hi
  · refine induction (P := fun n ↦ t n ∈ S) (by rwa [ht0]) (fun n ih ↦ ?_) n
    rw [htS]
    split_ifs with h
    exacts [h, ih]
  · rw [Set.mem_ofPred_eq, htS, ite_eq_left h]
    exact mem_bitInsert_iff.2 (.inl rfl)

end RCA₀

end ReverseMath
