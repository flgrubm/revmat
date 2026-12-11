module

public import ReverseMath.Principles.Ordering
public import ReverseMath.Principles.Trees

/-!
# The Kleene–Brouwer ordering

The Kleene–Brouwer ordering `KB(T)` of a tree `T` of finite sequences, as a countable ordering in
the format of [`Principles.Ordering`](##ReverseMath.Principles.Ordering). A tree has no path iff its
Kleene–Brouwer ordering is a well-ordering, over [`ACA₀`](##ReverseMath.ACA₀) ([Simpson2009], Lemma
V.1.3).

## Main definitions

* `KBLT σ τ`: `σ <_KB τ`: `σ` properly extends `τ`, or `σ` is to the left of `τ`, that is
  `σ i < τ i` at the first place `i` where they differ.
* `kleeneBrouwer T`: the ordering `KB(T)`, the set of pairs `⟪σ, τ⟫` with `σ, τ ∈ T` and
  `σ = τ` or `σ <_KB τ`.

## Main results

* `Model.lo_kleeneBrouwer`: `KB(T)` is a linear ordering with field `T`, in `𝗜𝚺₁`.
* `RCA₀.kleeneBrouwer_mem`: `KB(T)` is a set of the model if `T` is.
* `RCA₀.not_wf_kleeneBrouwer_of_isFunPath`: a path through `T` gives a descending sequence in
  `KB(T)`, so if `KB(T)` is well-founded, `T` has no path.
* `ACA₀.exists_isFunPath_of_not_wf_kleeneBrouwer`: a descending sequence in `KB(T)` gives a path
  through `T`.
* `ACA₀.wo_kleeneBrouwer_iff`: in `ACA₀`, `KB(T)` is a well-ordering iff `T` has no path
  ([Simpson2009], Lemma V.1.3).

## Implementation notes

A path `f` gives the descending sequence `f ↾ 0 >_KB f ↾ 1 >_KB ⋯`, built by primitive recursion
([`RCA₀.exists_primrecPath`](##ReverseMath.RCA₀.exists_primrecPath)).

Conversely, let `σ₀ >_KB σ₁ >_KB ⋯` be a descending sequence in `KB(T)`. Let `E` be the set of
nodes `ρ` that are initial segments of `σᵢ` for infinitely many `i`; it exists by arithmetical
comprehension. Every `ρ ∈ E` has a child in `E`: infinitely many `σᵢ` properly extend `ρ`, since a
node occurs at most once in a descending sequence, and their entries at `lh ρ` are bounded by that
of the first one, so by arithmetical bounding one value occurs for infinitely many `i`. Then
[`RCA₀.exists_isFunPath`](##ReverseMath.RCA₀.exists_isFunPath) gives a path through `E ⊆ T`.

## See also

* [`Principles.Ordering`](##ReverseMath.Principles.Ordering): countable orderings.
* [`Principles.Trees`](##ReverseMath.Principles.Trees): trees and paths.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

section Definitions

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `σ <_KB τ`, the strict Kleene–Brouwer ordering of finite sequences: `σ` properly extends `τ`,
or `σ` is to the left of `τ`, that is `σ i < τ i` at the first place `i` where they differ. -/
def KBLT (σ τ : V) : Prop :=
  (lh τ < lh σ ∧ ∀ i < lh τ, znth σ i = znth τ i) ∨
    ∃ i < lh σ, i < lh τ ∧ (∀ j < i, znth σ j = znth τ j) ∧ znth σ i < znth τ i

/-- The Kleene–Brouwer ordering `KB(T)` of a tree `T`, as a set of pairs: `⟪σ, τ⟫ ∈ KB(T)` iff
`σ, τ ∈ T` and `σ = τ` or `σ <_KB τ`. -/
def kleeneBrouwer (T : Set V) : Set V :=
  {p | π₁ p ∈ T ∧ π₂ p ∈ T ∧ (π₁ p = π₂ p ∨ KBLT (π₁ p) (π₂ p))}

end Definitions

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {T : Set V} {σ τ ρ : V}

/-! ### The strict order of sequences -/

/-- Membership in `KB(T)`. -/
lemma pair_mem_kleeneBrouwer :
    ⟪σ, τ⟫ ∈ kleeneBrouwer T ↔ σ ∈ T ∧ τ ∈ T ∧ (σ = τ ∨ KBLT σ τ) := by
  simp [kleeneBrouwer]

namespace KBLT

/-- No sequence is below itself. -/
lemma irrefl (σ : V) : ¬KBLT σ σ := by
  rintro (⟨h, -⟩ | ⟨i, -, -, -, h⟩)
  · exact _root_.lt_irrefl _ h
  · exact _root_.lt_irrefl _ h

/-- `<_KB` is asymmetric. -/
lemma asymm (h : KBLT σ τ) : ¬KBLT τ σ := by
  rcases h with ⟨h₁, h₂⟩ | ⟨i, hiσ, hiτ, hag, hlt⟩ <;>
    rintro (⟨h₃, h₄⟩ | ⟨i', hi'τ, hi'σ, hag', hlt'⟩)
  · exact lt_asymm h₁ h₃
  · exact _root_.lt_irrefl _ ((h₂ i' hi'τ) ▸ hlt')
  · exact _root_.lt_irrefl _ ((h₄ i hiσ) ▸ hlt)
  · rcases lt_trichotomy i i' with h | rfl | h
    · exact _root_.lt_irrefl _ ((hag' i h) ▸ hlt)
    · exact lt_asymm hlt hlt'
    · exact _root_.lt_irrefl _ ((hag i' h) ▸ hlt')

/-- `<_KB` is transitive: a case analysis on whether each step extends or differs, at the first
places `i`, `i'` of difference, comparing `i` with `i'`. -/
lemma trans (h₁ : KBLT σ τ) (h₂ : KBLT τ ρ) : KBLT σ ρ := by
  rcases h₁ with ⟨hl₁, he₁⟩ | ⟨i, hiσ, hiτ, hag, hlt⟩ <;>
    rcases h₂ with ⟨hl₂, he₂⟩ | ⟨i', hi'τ, hi'ρ, hag', hlt'⟩
  · exact .inl ⟨hl₂.trans hl₁, fun i hi ↦ (he₁ i (hi.trans hl₂)).trans (he₂ i hi)⟩
  · refine .inr ⟨i', hi'τ.trans hl₁, hi'ρ, fun j hj ↦ ?_, ?_⟩
    · exact (he₁ j (hj.trans hi'τ)).trans (hag' j hj)
    · exact (he₁ i' hi'τ) ▸ hlt'
  · by_cases hiρ : i < lh ρ
    · refine .inr ⟨i, hiσ, hiρ, fun j hj ↦ (hag j hj).trans (he₂ j (hj.trans hiρ)), ?_⟩
      exact (he₂ i hiρ) ▸ hlt
    · rw [not_lt] at hiρ
      exact .inl ⟨hiρ.trans_lt hiσ, fun j hj ↦
        (hag j (hj.trans_le hiρ)).trans (he₂ j hj)⟩
  · rcases lt_trichotomy i i' with h | rfl | h
    · exact .inr ⟨i, hiσ, h.trans hi'ρ, fun j hj ↦ (hag j hj).trans (hag' j (hj.trans h)),
        (hag' i h) ▸ hlt⟩
    · exact .inr ⟨i, hiσ, hi'ρ, fun j hj ↦ (hag j hj).trans (hag' j hj), hlt.trans hlt'⟩
    · exact .inr ⟨i', h.trans hiσ, hi'ρ, fun j hj ↦ (hag j (hj.trans h)).trans (hag' j hj),
        (hag i' h) ▸ hlt'⟩

/-- Two sequences are equal or `<_KB`-comparable. Take the least `i` where `σ` or `τ` ends or
they differ (`Σ⁰₀` least number principle): if one ends there, it properly extends the other,
and otherwise `σ i < τ i` or `τ i < σ i`. -/
lemma total (hσ : Seq σ) (hτ : Seq τ) : σ = τ ∨ KBLT σ τ ∨ KBLT τ σ := by
  by_cases hne : σ = τ
  · exact .inl hne
  refine .inr ?_
  -- the first place `i₀` where `σ`, `τ` differ or one of them ends
  obtain ⟨i₀, hi₀, hmin⟩ :=
    InductionOnHierarchy.least_number 𝚺 1
      (P := fun i ↦ lh σ ≤ i ∨ lh τ ≤ i ∨ znth σ i ≠ znth τ i) (by definability)
      (x := lh σ) (.inl le_rfl)
  have hag (j : V) (hj : j < i₀) : j < lh σ ∧ j < lh τ ∧ znth σ j = znth τ j := by
    have := hmin j hj
    push Not at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  by_cases h₁ : lh σ ≤ i₀
  · -- `σ` ends at `i₀ = lh σ`, and `τ` extends it properly
    have hi₀eq : i₀ = lh σ :=
      le_antisymm (not_lt.1 fun hlt ↦ (hmin _ hlt).elim (by simp)) h₁
    have hlτ : lh σ ≤ lh τ := not_lt.1 fun hlt ↦
      _root_.lt_irrefl _ (hag (lh τ) (hi₀eq ▸ hlt)).2.1
    rcases hlτ.lt_or_eq with hlt | heq
    · exact .inr (.inl ⟨hlt, fun i hi ↦ ((hag i (hi₀eq ▸ hi)).2.2).symm⟩)
    · exact absurd (hσ.ext_znth hτ heq fun i hi ↦ (hag i (hi₀eq ▸ hi)).2.2) hne
  by_cases h₂ : lh τ ≤ i₀
  · have hi₀eq : i₀ = lh τ :=
      le_antisymm (not_lt.1 fun hlt ↦ (hmin _ hlt).elim (by simp)) h₂
    have hlσ : lh τ ≤ lh σ := not_lt.1 fun hlt ↦
      _root_.lt_irrefl _ (hag (lh σ) (hi₀eq ▸ hlt)).1
    rcases hlσ.lt_or_eq with hlt | heq
    · exact .inl (.inl ⟨hlt, fun i hi ↦ (hag i (hi₀eq ▸ hi)).2.2⟩)
    · exact absurd (hσ.ext_znth hτ heq.symm fun i hi ↦
        (hag i (hi₀eq ▸ heq ▸ hi)).2.2) hne
  have hne' : znth σ i₀ ≠ znth τ i₀ := (hi₀.resolve_left h₁).resolve_left h₂
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact .inl (.inr ⟨i₀, not_le.1 h₁, not_le.1 h₂, fun j hj ↦ (hag j hj).2.2, hlt⟩)
  · exact .inr (.inr ⟨i₀, not_le.1 h₂, not_le.1 h₁, fun j hj ↦ (hag j hj).2.2.symm, hlt⟩)

end KBLT

/-! ### `KB(T)` is a linear ordering -/

/-- The field of `KB(T)` is `T`. -/
lemma Model.field_kleeneBrouwer {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {T : Set 𝔐.N} :
    Model.field (kleeneBrouwer T) = T := by
  ext σ
  simp [pair_mem_kleeneBrouwer]

/-- The children of a node of a tree come before it in the Kleene–Brouwer ordering. -/
lemma Model.ordLT_kleeneBrouwer_seqCons {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {T : Set 𝔐.N}
    {σ x : 𝔐.N} (hσ : Seq σ) (h : σ ⁀' x ∈ T) (h' : σ ∈ T) :
    Model.OrdLT (kleeneBrouwer T) (σ ⁀' x) σ := by
  have : KBLT (σ ⁀' x) σ :=
    .inl ⟨by rw [hσ.lh_seqCons]; exact lt_add_one _, fun i hi ↦ hσ.znth_seqCons_of_lt hi⟩
  exact ⟨pair_mem_kleeneBrouwer.2 ⟨h, h', .inr this⟩, fun he ↦ KBLT.irrefl σ (by rwa [he] at this)⟩

/-- **`KB(T)` is a linear ordering** of `T` ([Simpson2009], Definition V.1.2), for every tree `T`,
in `𝗜𝚺₁`: `<_KB` is asymmetric and transitive, and any two sequences are comparable. -/
theorem Model.lo_kleeneBrouwer {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {T : Set 𝔐.N}
    (hT : IsTree T) : Model.LO (kleeneBrouwer T) where
  left_mem_field h := by
    rw [Model.mem_field, pair_mem_kleeneBrouwer]
    exact ⟨(pair_mem_kleeneBrouwer.1 h).1, (pair_mem_kleeneBrouwer.1 h).1, .inl rfl⟩
  right_mem_field h := by
    rw [Model.mem_field, pair_mem_kleeneBrouwer]
    exact ⟨(pair_mem_kleeneBrouwer.1 h).2.1, (pair_mem_kleeneBrouwer.1 h).2.1, .inl rfl⟩
  antisymm h h' := by
    obtain ⟨-, -, h | h⟩ := pair_mem_kleeneBrouwer.1 h
    · exact h
    · obtain ⟨-, -, h' | h'⟩ := pair_mem_kleeneBrouwer.1 h'
      · exact h'.symm
      · exact absurd h' h.asymm
  trans h h' := by
    obtain ⟨hi, hj, h₁⟩ := pair_mem_kleeneBrouwer.1 h
    obtain ⟨-, hk, h₂⟩ := pair_mem_kleeneBrouwer.1 h'
    refine pair_mem_kleeneBrouwer.2 ⟨hi, hk, ?_⟩
    rcases h₁ with rfl | h₁
    · exact h₂
    · rcases h₂ with rfl | h₂
      · exact .inr h₁
      · exact .inr (h₁.trans h₂)
  total hi hj := by
    rw [Model.mem_field, pair_mem_kleeneBrouwer] at hi hj
    simp only [pair_mem_kleeneBrouwer, hi.1, hj.1, true_and]
    rcases KBLT.total (hT.seq hi.1) (hT.seq hj.1) with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)

/-- In `RCA₀`, `KB(T)` is a set of the model if `T` is. -/
theorem RCA₀.kleeneBrouwer_mem {𝔐 : Model.{u}} [RCA₀ 𝔐] {T : Set 𝔐.N} (hT : T ∈ 𝔐.sets) :
    kleeneBrouwer T ∈ 𝔐.sets := by
  unfold kleeneBrouwer KBLT
  exact RCA₀.setOf_mem

/-! ### A path gives a descending sequence -/

/-- **A path through `T` gives a descending sequence in `KB(T)`** in `RCA₀`: the initial segments
`f ↾ n` of the path `f`, each properly extending the previous one. So if `KB(T)` is
well-founded, `T` has no path. -/
theorem RCA₀.not_wf_kleeneBrouwer_of_isFunPath {𝔐 : Model.{u}} [RCA₀ 𝔐] {T : Set 𝔐.N}
    (hT : IsTree T) {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (hp : IsFunPath T f) :
    ¬Model.WF (kleeneBrouwer T) := by
  have := Model.DefinableFn.of_mem_funs hf
  obtain ⟨q, hq, -, -, hql, hqz⟩ := RCA₀.exists_primrecPath fun s ↦ f (lh s)
  have hqf (n i : 𝔐.N) (hi : i < n) : znth (q n) i = f i := by rw [hqz n i hi, (hql i).2]
  have hqT (n : 𝔐.N) : q n ∈ T := by
    obtain ⟨s, hs, hl, hz⟩ := hp n
    rwa [← (hT.seq hs).ext_znth (hql n).1 (hl.trans (hql n).2.symm) fun i hi ↦
      (hz i (hl ▸ hi)).trans (hqf n i (hl ▸ hi)).symm]
  refine fun h ↦ h ⟨q, hq, fun n ↦ ⟨pair_mem_kleeneBrouwer.2 ⟨hqT _, hqT _, .inr (.inl ?_)⟩, ?_⟩⟩
  · refine ⟨by rw [(hql n).2, (hql (n + 1)).2]; exact lt_add_one n, fun i hi ↦ ?_⟩
    rw [(hql n).2] at hi
    rw [hqf n i hi, hqf (n + 1) i (hi.trans (lt_add_one n))]
  · intro heq
    have := congrArg lh heq
    rw [(hql n).2, (hql (n + 1)).2] at this
    exact _root_.lt_irrefl _ (this ▸ lt_add_one n)

/-! ### A descending sequence gives a path -/

section Descending

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {T : Set V} {ρ σ : V}

/-- `ρ` is an initial segment of `σ`, for sequences `ρ ⊆ σ`. -/
private def InitSeg (ρ σ : V) : Prop := lh ρ ≤ lh σ ∧ ∀ k < lh ρ, znth ρ k = znth σ k

private lemma InitSeg.iff_subset (hρ : Seq ρ) (hσ : Seq σ) : InitSeg ρ σ ↔ ρ ⊆ σ :=
  (hρ.subset_iff hσ).symm

/-- The nodes of `T` that are initial segments of `h i` for infinitely many `i`. -/
private def InfOften (T : Set V) (h : V → V) : Set V :=
  {ρ | ρ ∈ T ∧ ∀ m, ∃ i, m ≤ i ∧ InitSeg ρ (h i)}

end Descending

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {T : Set 𝔐.N} {h : 𝔐.N → 𝔐.N} {ρ : 𝔐.N}

/-- A descending sequence `h` in `KB(T)`: the hypotheses of the following lemmas. -/
private structure DescSeq (T : Set 𝔐.N) (h : 𝔐.N → 𝔐.N) : Prop where
  /-- `T` is a tree. -/
  tree : IsTree T
  /-- `T` is a set of the model. -/
  mem_sets : T ∈ 𝔐.sets
  /-- `h` is a function of the model. -/
  mem_funs : h ∈ 𝔐.funs
  /-- `h` is descending in `KB(T)`. -/
  desc : ∀ n, Model.OrdLT (kleeneBrouwer T) (h (n + 1)) (h n)

namespace DescSeq

private lemma mem (H : DescSeq T h) (n : 𝔐.N) : h n ∈ T :=
  (pair_mem_kleeneBrouwer.1 (H.desc n).mem).2.1

/-- The terms of a descending sequence are strictly decreasing for `<_KB`. -/
private lemma kblt (H : DescSeq T h) {i j : 𝔐.N} (hij : i < j) : KBLT (h j) (h i) := by
  have := RCA₀.ordLT_of_lt_of_descending (RCA₀.kleeneBrouwer_mem H.mem_sets)
    (Model.lo_kleeneBrouwer H.tree) H.mem_funs H.desc hij
  obtain ⟨-, -, he | hk⟩ := pair_mem_kleeneBrouwer.1 this.mem
  · exact absurd he this.ne
  · exact hk

/-- If `ρ` is an initial segment of infinitely many terms, then it is a proper initial segment of
infinitely many: a node occurs at most once in a descending sequence. -/
private lemma exists_proper (H : DescSeq T h) (hρ : ρ ∈ InfOften T h) (m : 𝔐.N) :
    ∃ i, m ≤ i ∧ lh ρ < lh (h i) ∧ InitSeg ρ (h i) := by
  obtain ⟨hρT, hρ⟩ := hρ
  obtain ⟨i, hi, hiI⟩ := hρ m
  obtain ⟨j, hj, hjI⟩ := hρ (i + 1)
  by_cases h₁ : lh ρ < lh (h i)
  · exact ⟨i, hi, h₁, hiI⟩
  by_cases h₂ : lh ρ < lh (h j)
  · exact ⟨j, hi.trans (le_self_add.trans hj), h₂, hjI⟩
  have e (k : 𝔐.N) (hk : InitSeg ρ (h k)) (hn : ¬lh ρ < lh (h k)) : h k = ρ :=
    (H.tree.seq (H.mem k)).ext_znth (H.tree.seq hρT) (le_antisymm (not_lt.1 hn) hk.1)
      fun l hl ↦ (hk.2 l (le_antisymm (not_lt.1 hn) hk.1 ▸ hl)).symm
  have := H.kblt (show i < j from lt_of_lt_of_le (lt_add_one i) hj)
  rw [e i hiI h₁, e j hjI h₂] at this
  exact (KBLT.irrefl _ this).elim

/-- Among the terms properly extending `ρ`, the entry at `lh ρ` does not grow along the
sequence. -/
private lemma entry_le (H : DescSeq T h) {i₀ i : 𝔐.N} (hi : i₀ ≤ i)
    (hρ : lh ρ < lh (h i₀) ∧ InitSeg ρ (h i₀))
    (hρ' : lh ρ < lh (h i) ∧ InitSeg ρ (h i)) :
    znth (h i) (lh ρ) ≤ znth (h i₀) (lh ρ) := by
  rcases hi.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases H.kblt hlt with ⟨-, he⟩ | ⟨p, -, -, hag, hlt'⟩
  · exact (he (lh ρ) hρ.1).le
  · rcases lt_trichotomy p (lh ρ) with hp | rfl | hp
    · exact absurd ((hρ'.2.2 p hp).symm.trans (hρ.2.2 p hp)) hlt'.ne
    · exact hlt'.le
    · exact (hag _ hp).le

/-- A node in `InfOften` has a child in `InfOften`: the entries at `lh ρ` of the terms properly
extending `ρ` are bounded, so by arithmetical bounding one value occurs infinitely often. -/
private lemma exists_child (H : DescSeq T h) (hρ : ρ ∈ InfOften T h) :
    ∃ x, ρ ⁀' x ∈ InfOften T h := by
  have hh : h ∈ 𝔐.funs := H.mem_funs
  have hρs := H.tree.seq hρ.1
  obtain ⟨i₀, -, hl₀, hI₀⟩ := H.exists_proper hρ 0
  by_contra! hne
  have hm (x : 𝔐.N) (_ : x < znth (h i₀) (lh ρ) + 1) :
      ∃ m, ∀ i, m ≤ i → ¬InitSeg (ρ ⁀' x) (h i) := by
    by_cases hx : ρ ⁀' x ∈ T
    · have := hne x
      simp only [InfOften, Set.mem_ofPred_eq, hx, true_and, not_forall, not_exists, not_and] at this
      exact this
    · exact ⟨0, fun i _ hI ↦ hx (H.tree.mem_of_subset (H.mem i) (hρs.seqCons x)
        ((InitSeg.iff_subset (hρs.seqCons x) (H.tree.seq (H.mem i))).1 hI))⟩
  obtain ⟨M, hM⟩ := ACA₀.bounding hm
  obtain ⟨i, hiM, hl, hI⟩ := H.exists_proper hρ (M + i₀)
  have hle := H.entry_le (le_add_self.trans hiM) ⟨hl₀, hI₀⟩ ⟨hl, hI⟩
  obtain ⟨m, hmM, hmx⟩ := hM (znth (h i) (lh ρ)) (lt_succ_iff_le.2 hle)
  refine hmx i (hmM.le.trans (le_self_add.trans hiM)) ?_
  have hsub := (H.tree.seq (H.mem i)).seqCons_znth_subset
    ((InitSeg.iff_subset hρs (H.tree.seq (H.mem i))).1 hI) hl
  exact (InitSeg.iff_subset (hρs.seqCons _) (H.tree.seq (H.mem i))).2 hsub

end DescSeq

/-- **A descending sequence in `KB(T)` gives a path through `T`** in `ACA₀` ([Simpson2009], Lemma
V.1.3). -/
theorem exists_isFunPath_of_not_wf_kleeneBrouwer (hTs : T ∈ 𝔐.sets) (hT : IsTree T)
    (hwf : ¬Model.WF (kleeneBrouwer T)) : ∃ f ∈ 𝔐.funs, IsFunPath T f := by
  obtain ⟨h, hh, hdesc⟩ := not_not.1 hwf
  have H : DescSeq T h := ⟨hT, hTs, hh, hdesc⟩
  have hEs : InfOften T h ∈ 𝔐.sets :=
    ACA₀.setOf_mem (P := fun ρ ↦ ρ ∈ T ∧ ∀ m, ∃ i, m ≤ i ∧ InitSeg ρ (h i))
      (by unfold InitSeg; rm_definability)
  have hroot : ∅ ∈ InfOften T h :=
    ⟨hT.mem_of_subset (H.mem 0) seq_empty (empty_subset _), fun m ↦ ⟨m, le_rfl,
      by simp [lh_empty], fun k hk ↦ absurd hk (by simp [lh_empty])⟩⟩
  obtain ⟨f, hf, hp⟩ := RCA₀.exists_isFunPath hEs hroot fun ρ hρ ↦ H.exists_child hρ
  exact ⟨f, hf, hp.mono fun ρ hρ ↦ hρ.1⟩

/-- In `ACA₀`, `KB(T)` is well-founded iff `T` has no path. -/
theorem wf_kleeneBrouwer_iff (hTs : T ∈ 𝔐.sets) (hT : IsTree T) :
    Model.WF (kleeneBrouwer T) ↔ ¬∃ f ∈ 𝔐.funs, IsFunPath T f :=
  ⟨fun hwf ⟨_, hf, hp⟩ ↦ RCA₀.not_wf_kleeneBrouwer_of_isFunPath hT hf hp hwf,
    fun hnp ↦ by_contra fun hwf ↦ hnp (exists_isFunPath_of_not_wf_kleeneBrouwer hTs hT hwf)⟩

/-- **The Kleene–Brouwer ordering** ([Simpson2009], Lemma V.1.3): in `ACA₀`, `KB(T)` is a
well-ordering iff the tree `T` has no path. -/
theorem wo_kleeneBrouwer_iff (hTs : T ∈ 𝔐.sets) (hT : IsTree T) :
    Model.WO (kleeneBrouwer T) ↔ ¬∃ f ∈ 𝔐.funs, IsFunPath T f :=
  ⟨fun h ↦ (wf_kleeneBrouwer_iff hTs hT).1 h.wf,
    fun h ↦ ⟨Model.lo_kleeneBrouwer hT, (wf_kleeneBrouwer_iff hTs hT).2 h⟩⟩

end ACA₀

end ReverseMath
