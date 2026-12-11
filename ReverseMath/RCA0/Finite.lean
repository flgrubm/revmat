module

public import ReverseMath.RCA0.Basic
public import ReverseMath.Model.DefinableFn

/-!
# Bounded `Σ⁰₁` comprehension in `RCA₀`

Proves that `{i | i < n ∧ φ i}` is a set of the model for every `Σ⁰₁` predicate `φ` with parameters
([Simpson2009], Theorem II.3.9), and the `Π⁰₁` version.

The proof codes the set by a number `s` below `2ⁿ` (Foundation's bit coding of finite sets):
`s` is taken largest such that `s ⊆ {i | i < n}` and all its elements satisfy `φ`. The
requirement "some such `s` is at least `k`" is `Σ⁰₁` in `k`, so the `Π⁰₁` least number principle
finds the largest `s`.

## Main results

* `RCA₀.exists_code_of_sigma01`: a `Σ⁰₁` predicate bounded by `n` is coded by a finite set `s`.
* `RCA₀.bounded_sigma01_comprehension`, `RCA₀.bounded_pi01_comprehension`: bounded `Σ⁰₁` and
  `Π⁰₁` comprehension, with `rm_definability` side conditions as in
  [`RCA₀.setOf_mem`](##ReverseMath.RCA₀.setOf_mem).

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

end RCA₀

end ReverseMath
