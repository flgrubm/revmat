module

public import ReverseMath.RCA0.Functions

/-!
# The lexicographic ordering of finite sequences

For a strict ordering `r` of numbers, the finite sequences of numbers are ordered lexicographically,
like words in a dictionary: a sequence is below its proper extensions, and otherwise the first place
where two sequences differ decides. For example, `⟨1⟩ < ⟨1, 0⟩ < ⟨1, 2⟩ < ⟨2⟩` for the usual
ordering of the numbers.

## Main definitions

* `SeqLT r σ τ`: `σ` is lexicographically below `τ`.

## Main results

* `seq_compare`: two finite sequences are equal, or one properly extends the other, or they differ
  at some first place.
* `SeqLT.irrefl`, `SeqLT.trans`, `SeqLT.total`: `SeqLT r` is irreflexive, transitive, and total on
  sequences with entries in a set `A`, if `r` is irreflexive, transitive, and total on `A`.

## See also

* [`Principles.KleeneBrouwer`](##ReverseMath.Principles.KleeneBrouwer): the Kleene–Brouwer
  ordering, the reverse of the lexicographic ordering for `>`.
* [`Principles.OmegaPower`](##ReverseMath.Principles.OmegaPower): the ordering `ω^X`.

## References

* [Simpson2009], §V.1
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `σ` is lexicographically below `τ`, for a strict ordering `r` of the entries: `τ` properly
extends `σ`, or `r (σ i) (τ i)` at the first place `i` where they differ. -/
def SeqLT (r : V → V → Prop) (σ τ : V) : Prop :=
  (lh σ < lh τ ∧ ∀ i < lh σ, znth σ i = znth τ i) ∨
    ∃ i < lh σ, i < lh τ ∧ (∀ j < i, znth σ j = znth τ j) ∧ r (znth σ i) (znth τ i)

variable {r : V → V → Prop} {σ τ ρ : V}

/-- **Comparison of finite sequences**: two sequences are equal, or one properly extends the other,
or there is a first place where they differ. Take the least `i` where `σ` or `τ` ends or they
differ (`Σ⁰₀` least number principle): if one ends there, the other extends it. -/
theorem seq_compare (hσ : Seq σ) (hτ : Seq τ) : σ = τ ∨
    (lh σ < lh τ ∧ ∀ i < lh σ, znth σ i = znth τ i) ∨
    (lh τ < lh σ ∧ ∀ i < lh τ, znth σ i = znth τ i) ∨
    ∃ i < lh σ, i < lh τ ∧ (∀ j < i, znth σ j = znth τ j) ∧ znth σ i ≠ znth τ i := by
  obtain ⟨i, hi, hmin⟩ :=
    InductionOnHierarchy.least_number 𝚺 1
      (P := fun i ↦ lh σ ≤ i ∨ lh τ ≤ i ∨ znth σ i ≠ znth τ i) (by definability)
      (x := lh σ) (.inl le_rfl)
  have hag (j : V) (hj : j < i) : j < lh σ ∧ j < lh τ ∧ znth σ j = znth τ j := by
    simpa only [not_or, not_le, not_not] using hmin j hj
  by_cases h₁ : i < lh σ <;> by_cases h₂ : i < lh τ
  · have hne : znth σ i ≠ znth τ i := (hi.resolve_left h₁.not_ge).resolve_left h₂.not_ge
    exact .inr (.inr (.inr ⟨i, h₁, h₂, fun j hj ↦ (hag j hj).2.2, hne⟩))
  · have hle : lh τ ≤ i := not_lt.1 h₂
    exact .inr (.inr (.inl ⟨hle.trans_lt h₁, fun j hj ↦ (hag j (hj.trans_le hle)).2.2⟩))
  · have hle : lh σ ≤ i := not_lt.1 h₁
    exact .inr (.inl ⟨hle.trans_lt h₂, fun j hj ↦ (hag j (hj.trans_le hle)).2.2⟩)
  · have hle : lh σ ≤ i := not_lt.1 h₁
    have hle' : lh τ ≤ i := not_lt.1 h₂
    have heq : lh σ = lh τ := by
      refine le_antisymm (not_lt.1 fun h ↦ ?_) (not_lt.1 fun h ↦ ?_)
      · exact _root_.lt_irrefl _ (hag _ (h.trans_le hle)).2.1
      · exact _root_.lt_irrefl _ (hag _ (h.trans_le hle')).1
    exact .inl (hσ.ext_znth hτ heq fun j hj ↦ (hag j (hj.trans_le hle)).2.2)

namespace SeqLT

/-- No sequence is lexicographically below itself. -/
lemma irrefl (hr : ∀ x, ¬r x x) (σ : V) : ¬SeqLT r σ σ := by
  rintro (⟨h, -⟩ | ⟨i, -, -, -, h⟩)
  · exact _root_.lt_irrefl _ h
  · exact hr _ h

/-- The lexicographic ordering is transitive: a case analysis on whether each step extends or
differs, comparing the first places `i`, `i'` of difference. -/
lemma trans (hr : ∀ x y z, r x y → r y z → r x z) (h₁ : SeqLT r σ τ) (h₂ : SeqLT r τ ρ) :
    SeqLT r σ ρ := by
  rcases h₁ with ⟨hl₁, he₁⟩ | ⟨i, hiσ, hiτ, hag, hlt⟩ <;>
    rcases h₂ with ⟨hl₂, he₂⟩ | ⟨i', hi'τ, hi'ρ, hag', hlt'⟩
  · exact .inl ⟨hl₁.trans hl₂, fun i hi ↦ (he₁ i hi).trans (he₂ i (hi.trans hl₁))⟩
  · by_cases hiσ : i' < lh σ
    · refine .inr ⟨i', hiσ, hi'ρ, fun j hj ↦ (he₁ j (hj.trans hiσ)).trans (hag' j hj), ?_⟩
      rwa [he₁ i' hiσ]
    · rw [not_lt] at hiσ
      exact .inl ⟨hiσ.trans_lt hi'ρ, fun j hj ↦
        (he₁ j hj).trans (hag' j (hj.trans_le hiσ))⟩
  · refine .inr ⟨i, hiσ, hiτ.trans hl₂, fun j hj ↦ (hag j hj).trans (he₂ j (hj.trans hiτ)), ?_⟩
    rwa [← he₂ i hiτ]
  · rcases lt_trichotomy i i' with h | rfl | h
    · exact .inr ⟨i, hiσ, h.trans hi'ρ, fun j hj ↦ (hag j hj).trans (hag' j (hj.trans h)),
        (hag' i h) ▸ hlt⟩
    · exact .inr ⟨i, hiσ, hi'ρ, fun j hj ↦ (hag j hj).trans (hag' j hj), hr _ _ _ hlt hlt'⟩
    · exact .inr ⟨i', h.trans hiσ, hi'ρ, fun j hj ↦ (hag j (hj.trans h)).trans (hag' j hj),
        (hag i' h) ▸ hlt'⟩

/-- Two sequences with entries in `A` are equal or comparable in the lexicographic ordering, if any
two different elements of `A` are comparable. -/
lemma total {A : V → Prop} (hr : ∀ x y, A x → A y → x ≠ y → r x y ∨ r y x) (hσ : Seq σ)
    (hτ : Seq τ) (hσA : ∀ i < lh σ, A (znth σ i)) (hτA : ∀ i < lh τ, A (znth τ i)) :
    σ = τ ∨ SeqLT r σ τ ∨ SeqLT r τ σ := by
  rcases seq_compare hσ hτ with h | h | ⟨h, h'⟩ | ⟨i, hiσ, hiτ, hag, hne⟩
  · exact .inl h
  · exact .inr (.inl (.inl h))
  · exact .inr (.inr (.inl ⟨h, fun i hi ↦ (h' i hi).symm⟩))
  · rcases hr _ _ (hσA i hiσ) (hτA i hiτ) hne with h | h
    · exact .inr (.inl (.inr ⟨i, hiσ, hiτ, hag, h⟩))
    · exact .inr (.inr (.inr ⟨i, hiτ, hiσ, fun j hj ↦ (hag j hj).symm, h⟩))

end SeqLT

end ReverseMath
