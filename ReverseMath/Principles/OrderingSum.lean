module

public import ReverseMath.Principles.Ordering
public import ReverseMath.Model.Column

/-!
# Sums of countable orderings

The sum `L₀ + L₁ + L₂ + ⋯` of a sequence of countable orderings puts the elements of `L₀` first,
then those of `L₁`, and so on ([Simpson2009], Definition V.6.7). In [`RCA₀`](##ReverseMath.RCA₀), a
sum of well-orderings is a well-ordering. So countably many transfinite recursions, one along each
`Lᵢ`, can be carried out as a single one along the sum.

## Main definitions

* `Model.ordSum L`: the sum of the orderings `Lᵢ`, given as the columns of one set `L`. Its elements
  are the pairs `⟪i, x⟫` with `x` in the field of `Lᵢ`.

## Main results

* `Model.lo_ordSum`: a sum of linear orderings is a linear ordering.
* `RCA₀.wo_ordSum`: a sum of well-orderings is a well-ordering.

## See also

* [`Principles.Ordering`](##ReverseMath.Principles.Ordering): countable orderings.
* [`Principles.AnalyticSeparation`](##ReverseMath.Principles.AnalyticSeparation): a transfinite
  recursion along a sum of Kleene–Brouwer orderings.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {L : Set 𝔐.N} {i j x y : 𝔐.N}

/-- The sum `L₀ + L₁ + ⋯` of the orderings `Lᵢ`, the columns of `L` ([Simpson2009], Definition
V.6.7). The pair `⟪i, x⟫` stands for the element `x` of `Lᵢ`. For such pairs, `⟪i, x⟫ ≤ ⟪j, y⟫` iff
`i < j`, or `i = j` and `x ≤ y` in `Lᵢ`. -/
def ordSum (L : Set 𝔐.N) : Set 𝔐.N :=
  {p | (π₁ (π₁ p) = π₁ (π₂ p) ∧ ⟪π₂ (π₁ p), π₂ (π₂ p)⟫ ∈ column L (π₁ (π₁ p))) ∨
    (π₁ (π₁ p) < π₁ (π₂ p) ∧ π₂ (π₁ p) ∈ field (column L (π₁ (π₁ p))) ∧
      π₂ (π₂ p) ∈ field (column L (π₁ (π₂ p))))}

/-- The ordering of the sum: `⟪i, x⟫ ≤ ⟪j, y⟫` iff `i = j` and `x ≤ y` in `Lᵢ`, or `i < j` and `x`
and `y` are elements of `Lᵢ` and `Lⱼ`. -/
lemma pair_mem_ordSum : ⟪⟪i, x⟫, ⟪j, y⟫⟫ ∈ ordSum L ↔
    (i = j ∧ ⟪x, y⟫ ∈ column L i) ∨ (i < j ∧ x ∈ field (column L i) ∧ y ∈ field (column L j)) := by
  simp [ordSum]

/-- The elements of the sum are the pairs `⟪i, x⟫` with `x` in the field of `Lᵢ`. -/
lemma pair_mem_field_ordSum : ⟪i, x⟫ ∈ field (ordSum L) ↔ x ∈ field (column L i) := by
  simp [ordSum]

/-- The strict ordering of the sum: `⟪i, x⟫ < ⟪j, y⟫` iff `i = j` and `x < y` in `Lᵢ`, or `i < j`
and `x` and `y` are elements of `Lᵢ` and `Lⱼ`. -/
lemma ordLT_ordSum : OrdLT (ordSum L) ⟪i, x⟫ ⟪j, y⟫ ↔
    (i = j ∧ OrdLT (column L i) x y) ∨
      (i < j ∧ x ∈ field (column L i) ∧ y ∈ field (column L j)) := by
  rw [OrdLT, pair_mem_ordSum, OrdLT, ne_eq, pair_ext_iff, not_and]
  constructor
  · rintro ⟨⟨rfl, h⟩ | h, hne⟩
    · exact .inl ⟨rfl, h, hne rfl⟩
    · exact .inr h
  · rintro (⟨rfl, h, hne⟩ | h)
    · exact ⟨.inl ⟨rfl, h⟩, fun _ ↦ hne⟩
    · exact ⟨.inr h, fun h' ↦ absurd h' h.1.ne⟩

/-- A sum of linear orderings is a linear ordering. -/
theorem lo_ordSum (h : ∀ i, LO (column L i)) : LO (ordSum L) where
  left_mem_field {p q} hpq := by
    rw [← pair_unpair p, ← pair_unpair q, pair_mem_ordSum] at hpq
    rw [← pair_unpair p, pair_mem_field_ordSum]
    exact hpq.elim (fun h' ↦ (h _).left_mem_field h'.2) fun h' ↦ h'.2.1
  right_mem_field {p q} hpq := by
    rw [← pair_unpair p, ← pair_unpair q, pair_mem_ordSum] at hpq
    rw [← pair_unpair q, pair_mem_field_ordSum]
    exact hpq.elim (fun h' ↦ h'.1 ▸ (h _).right_mem_field h'.2) fun h' ↦ h'.2.2
  antisymm {p q} hpq hqp := by
    rw [← pair_unpair p, ← pair_unpair q, pair_mem_ordSum] at hpq hqp
    rcases hpq with ⟨he, h₁⟩ | ⟨hlt, -⟩
    · rcases hqp with ⟨-, h₂⟩ | ⟨hlt', -⟩
      · rw [← pair_unpair p, ← pair_unpair q, he, (h _).antisymm h₁ (he ▸ h₂)]
      · exact absurd he hlt'.ne'
    · rcases hqp with ⟨he, -⟩ | ⟨hlt', -⟩
      · exact absurd he hlt.ne'
      · exact absurd hlt hlt'.asymm
  trans {p q r} hpq hqr := by
    rw [← pair_unpair p, ← pair_unpair q, pair_mem_ordSum] at hpq
    rw [← pair_unpair q, ← pair_unpair r, pair_mem_ordSum] at hqr
    rw [← pair_unpair p, ← pair_unpair r, pair_mem_ordSum]
    rcases hpq with ⟨he, h₁⟩ | ⟨hlt, h₁, h₂⟩ <;> rcases hqr with ⟨he', h₃⟩ | ⟨hlt', h₃, h₄⟩
    · exact .inl ⟨he.trans he', (h _).trans h₁ (he ▸ h₃)⟩
    · exact .inr ⟨he ▸ hlt', (h _).left_mem_field h₁, h₄⟩
    · exact .inr ⟨he' ▸ hlt, h₁, he' ▸ (h _).right_mem_field h₃⟩
    · exact .inr ⟨hlt.trans hlt', h₁, h₄⟩
  total {p q} hp hq := by
    rw [← pair_unpair p, pair_mem_field_ordSum] at hp
    rw [← pair_unpair q, pair_mem_field_ordSum] at hq
    rw [← pair_unpair p, ← pair_unpair q, pair_mem_ordSum, pair_mem_ordSum]
    rcases lt_trichotomy (π₁ p) (π₁ q) with hlt | he | hlt
    · exact .inl (.inr ⟨hlt, hp, hq⟩)
    · rw [← he] at hq ⊢
      exact ((h _).total hp hq).imp (fun h ↦ .inl ⟨rfl, h⟩) fun h ↦ .inl ⟨rfl, h⟩
    · exact .inr (.inr ⟨hlt, hq, hp⟩)

end Model

namespace RCA₀

open Model

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {L : Set 𝔐.N}

/-- The sum of a sequence of orderings of the model is a set of the model. -/
theorem ordSum_mem (hL : L ∈ 𝔐.sets) : ordSum L ∈ 𝔐.sets := by
  simp only [ordSum, mem_column, mem_field]
  exact setOf_mem

/-- **A sum of well-orderings is a well-ordering**, in `RCA₀`. In a descending sequence of pairs
`⟪i, x⟫` the first components never increase. So once the least first component `i` is reached, it
stays, and from there on the second components form a descending sequence in `Lᵢ`, which contradicts
that `Lᵢ` is a well-ordering. -/
theorem wo_ordSum (h : ∀ i, WO (column L i)) : WO (ordSum L) := by
  refine ⟨lo_ordSum fun i ↦ (h i).lo, ?_⟩
  rintro ⟨f, hf, hdesc⟩
  have hstep (n : 𝔐.N) : (π₁ (f (n + 1)) = π₁ (f n) ∧
      OrdLT (column L (π₁ (f n))) (π₂ (f (n + 1))) (π₂ (f n))) ∨ π₁ (f (n + 1)) < π₁ (f n) := by
    have := hdesc n
    rw [← pair_unpair (f (n + 1)), ← pair_unpair (f n), ordLT_ordSum] at this
    rcases this with ⟨he, hlt⟩ | ⟨hlt, -⟩
    · exact .inl ⟨he, he ▸ hlt⟩
    · exact .inr hlt
  obtain ⟨i, ⟨m, rfl⟩, hmin⟩ := least_number (P := fun i ↦ ∃ m, π₁ (f m) = i)
    (a := π₁ (f 0)) ⟨0, rfl⟩
  have hc (n : 𝔐.N) : π₁ (f (m + n)) = π₁ (f m) := by
    refine induction (P := fun n ↦ π₁ (f (m + n)) = π₁ (f m)) (by simp) (fun n ih ↦ ?_) n
    rw [← add_assoc]
    rcases hstep (m + n) with h' | h'
    · exact h'.1.trans ih
    · exact absurd ⟨_, rfl⟩ (hmin _ (ih ▸ h'))
  refine (h (π₁ (f m))).wf ⟨fun n ↦ π₂ (f (m + n)), fun_mem (by rm_definability), fun n ↦ ?_⟩
  rcases hstep (m + n) with h' | h'
  · simpa only [← add_assoc, ← hc n] using h'.2
  · exact absurd ⟨_, rfl⟩ (hmin _ (hc n ▸ h'))

end RCA₀

end ReverseMath
