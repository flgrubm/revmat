module

public import ReverseMath.Principles.Ordering

/-!
# Linear extensions of partial orderings

[`RCA₀`](##ReverseMath.RCA₀) proves that every countable partial ordering `X` extends to a linear
ordering of the same elements ([DzhafarovMummert2022], Exercise 9.13.1).

## Main results

* `RCA₀.exists_linearExtension`: every partial ordering has a linear extension.

## Implementation notes

The usual proof inserts the elements of `X` into the linear ordering one by one. Here the linear
ordering is defined directly. For two different elements `x` and `y` of `X`, let `i` be the least
number that is `≤_X` exactly one of them. Put `x` below `y` if `i ≤_X y`, and `y` below `x` if
`i ≤_X x`. In other words, the sets `{i | i ≤_X x}` are ordered lexicographically. For example, if
no two different elements of `X` are comparable, then `i` is the smaller one of the numbers `x` and
`y`. So the linear ordering is the reversed ordering of the numbers.

* The number `i` exists and is at most `max x y`, because `x` or `y` itself is `≤_X` exactly one of
  the two: `x ≤_X x` and `y ≤_X y`, and since `X` is antisymmetric, `x ≤_X y` and `y ≤_X x` do not
  both hold. So the search for `i` is bounded, and the linear ordering is a set by `Δ⁰₁`
  comprehension.
* The linear ordering extends `X`: if `x ≤_X y`, then every number that is `≤_X x` is also `≤_X y`.
  So `i ≤_X y`, and `x` is put below `y`.

## See also

* [`Principles.StableOrdering`](##ReverseMath.Principles.StableOrdering): an application to the
  ascending or descending sequences principle.

## References

* [DzhafarovMummert2022], §9.2
-/

public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open Model

variable {𝔐 : Model.{u}} {X : Set 𝔐.N} {x y z : 𝔐.N}

/-- `x` is put below `y`: the least number `i` that is `≤_X` exactly one of `x` and `y` is
`≤_X y`. -/
private def PredLT [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (X : Set 𝔐.N) (x y : 𝔐.N) : Prop :=
  ∃ i, (∀ j < i, ⟪j, x⟫ ∈ X ↔ ⟪j, y⟫ ∈ X) ∧ ⟪i, x⟫ ∉ X ∧ ⟪i, y⟫ ∈ X

namespace PredLT

private lemma irrefl [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : 𝔐.N) : ¬PredLT X x x :=
  fun ⟨_, _, h, h'⟩ ↦ h h'

private lemma trans [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (h₁ : PredLT X x y) (h₂ : PredLT X y z) :
    PredLT X x z := by
  obtain ⟨i, hi, hix, hiy⟩ := h₁
  obtain ⟨k, hk, hky, hkz⟩ := h₂
  rcases lt_trichotomy i k with h | rfl | h
  · exact ⟨i, fun j hj ↦ (hi j hj).trans (hk j (hj.trans h)), hix, (hk i h).1 hiy⟩
  · exact absurd hiy hky
  · exact ⟨k, fun j hj ↦ (hi j (hj.trans h)).trans (hk j hj), fun hkx ↦ hky ((hi k h).1 hkx), hkz⟩

/-- If `x` is put below `y`, then not `y ≤_X x`. -/
private lemma not_mem [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (hX : PO X) (h : PredLT X x y) : ⟪y, x⟫ ∉ X :=
  fun hyx ↦ let ⟨_, _, hix, hiy⟩ := h; hix (hX.trans hiy hyx)

/-- In the definition of `PredLT X x y`, the number `i` is at most `y`. Otherwise `y < i`, and since
`y ≤_X y`, also `y ≤_X x`. With `i ≤_X y` this gives `i ≤_X x`, a contradiction. -/
private lemma iff_bounded [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (hX : PO X) (hy : y ∈ field X) :
    PredLT X x y ↔ ∃ i ≤ y, (∀ j < i, ⟪j, x⟫ ∈ X ↔ ⟪j, y⟫ ∈ X) ∧ ⟪i, x⟫ ∉ X ∧ ⟪i, y⟫ ∈ X := by
  refine ⟨fun ⟨i, h, hix, hiy⟩ ↦ ⟨i, ?_, h, hix, hiy⟩, fun ⟨i, _, h⟩ ↦ ⟨i, h⟩⟩
  by_contra! hlt
  exact hix (hX.trans hiy ((h y hlt).2 hy))

private lemma total [RCA₀ 𝔐] (hXs : X ∈ 𝔐.sets) (hX : PO X) (hx : x ∈ field X) (hy : y ∈ field X) :
    x = y ∨ PredLT X x y ∨ PredLT X y x := by
  by_cases h : ∃ i, (⟪i, x⟫ ∈ X ∧ ⟪i, y⟫ ∉ X) ∨ (⟪i, x⟫ ∉ X ∧ ⟪i, y⟫ ∈ X)
  · obtain ⟨i, hi⟩ := h
    obtain ⟨i, hi, hmin⟩ := RCA₀.least_number
      (P := fun i ↦ (⟪i, x⟫ ∈ X ∧ ⟪i, y⟫ ∉ X) ∨ (⟪i, x⟫ ∉ X ∧ ⟪i, y⟫ ∈ X)) hi
    have hag (j : 𝔐.N) (hj : j < i) : ⟪j, x⟫ ∈ X ↔ ⟪j, y⟫ ∈ X := by have := hmin j hj; tauto
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr (.inr ⟨i, fun j hj ↦ (hag j hj).symm, h2, h1⟩)
    · exact .inr (.inl ⟨i, hag, h1, h2⟩)
  · push Not at h
    exact .inl (hX.antisymm ((h x).1 hx) (by by_contra hn; exact (h y).2 hn hy))

end PredLT

namespace RCA₀

/-- **Linear extensions**: every partial ordering `X` is contained in a linear ordering with the
same field ([DzhafarovMummert2022], Exercise 9.13.1). -/
theorem exists_linearExtension [RCA₀ 𝔐] (hXs : X ∈ 𝔐.sets) (hX : PO X) :
    ∃ L ∈ 𝔐.sets, LO L ∧ field L = field X ∧ X ⊆ L := by
  refine ⟨ordOf (· ∈ field X) (PredLT X), ?_, lo_ordOf PredLT.irrefl (fun _ _ _ ↦ PredLT.trans)
    fun _ _ ↦ PredLT.total hXs hX, Set.ext fun _ ↦ mem_field_ordOf, fun p hp ↦ ?_⟩
  · have h : ordOf (· ∈ field X) (PredLT X) = {p | π₁ p ∈ field X ∧ π₂ p ∈ field X ∧
        (π₁ p = π₂ p ∨ ∃ i ≤ π₂ p, (∀ j < i, ⟪j, π₁ p⟫ ∈ X ↔ ⟪j, π₂ p⟫ ∈ X) ∧
          ⟪i, π₁ p⟫ ∉ X ∧ ⟪i, π₂ p⟫ ∈ X)} := by
      ext p
      exact and_congr_right fun _ ↦ and_congr_right fun hy ↦
        or_congr_right (PredLT.iff_bounded hX hy)
    rw [h]
    simp only [mem_field]
    exact setOf_mem
  · obtain ⟨x, y, rfl⟩ : ∃ x y, p = ⟪x, y⟫ := ⟨π₁ p, π₂ p, (pair_unpair p).symm⟩
    have hx := hX.left_mem_field hp
    have hy := hX.right_mem_field hp
    exact pair_mem_ordOf.2 ⟨hx, hy, (PredLT.total hXs hX hx hy).imp_right
      fun h ↦ h.resolve_right fun h ↦ h.not_mem hX hp⟩

end RCA₀

end ReverseMath
