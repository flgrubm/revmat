module

public import ReverseMath.Principles.OmegaPowerJump
public import ReverseMath.Principles.OrderingSum

/-!
# Better quasi-orderings and the generalized Higman lemma

A *quasi-ordering* is a reflexive and transitive relation. A quasi-ordering `Q` is a *well
quasi-ordering* if every infinite sequence `x₀, x₁, …` in `Q` has `xᵢ ≤ xⱼ` for some `i < j`. For
example, every well-ordering is one. Let `Q^{<ω}` be the ordering of the finite sequences in `Q`,
where `σ ≤ τ` if the entries of `σ` can be mapped to different entries of `τ` in the same order,
such that every entry is `≤_Q` its image. For example, `⟨1, 3⟩ ≤ ⟨0, 2, 1, 3⟩` for `Q = ℕ`, because
`1 ≤ 2` and `3 ≤ 3`. *Higman's lemma* says that `Q^{<ω}` is a well quasi-ordering if `Q` is one.

For infinite sequences instead of finite ones, the corresponding statement is false ([Marcone2005],
§2). For this reason, Nash-Williams introduced a stronger property, which constructions with
infinite sequences preserve as well. It replaces the index set `ℕ` of the sequences `x₀, x₁, …` by
sets `B` of finite subsets of `ℕ`, written as increasing sequences.

Such a set `B` is a *barrier* if the set of all numbers in elements of `B`, its *base*, is infinite,
every infinite subset of the base has an initial segment in `B`, and no element of `B` is a proper
subset of another one. For example, the set `[ℕ]ᵏ` of the sets with `k` elements is a barrier for
`k > 0`. Write `s ◁ t` if `t` continues `s` after its first entry, as in `⟨0, 3, 5⟩ ◁ ⟨3, 5, 7⟩`. A
quasi-ordering `Q` is a *better quasi-ordering* if for every barrier `B` and every map `f : B → Q`
there are `s ◁ t` in `B` with `f s ≤ f t`. For the barrier `[ℕ]¹`, this is the definition of a well
quasi-ordering. So every better quasi-ordering is a well quasi-ordering.

The *generalized Higman lemma* says that `Q^{<ω}` is a better quasi-ordering if `Q` is one. Compared
with Higman's lemma, both the hypothesis and the conclusion are stronger, so neither statement is a
special case of the other one. Over [`RCA₀`](##ReverseMath.RCA₀), Higman's lemma is equivalent to
`ACA` ([Simpson2009], Theorem X.3.22). [`Principles.Higman`](##ReverseMath.Principles.Higman) proves
that it implies `ACA`; the converse is not formalized. This file proves that the generalized lemma
is stronger: it implies Ramsey's theorem for all exponents ([`RTAll`](##ReverseMath.RTAll)), and
hence [`ACA₀`](##ReverseMath.ACA₀) does not prove it
([`Zoo.not_aca₀_entails_generalizedHigman`](##ReverseMath.Zoo.not_aca₀_entails_generalizedHigman)).
This is a theorem of Freund ([Freund2024], Corollary 7).

## Main definitions

* `Model.QO Q`: `Q` is a quasi-ordering.
* `Model.IsBarrier B`: `B` is a barrier.
* `Model.BQO Q`: `Q` is a better quasi-ordering.
* `Model.higman Q`: the ordering `Q^{<ω}`.
* `GeneralizedHigman`: the generalized Higman lemma.

## Main results

* `RCA₀.higman_mem`, `RCA₀.qo_higman`: `Q^{<ω}` exists, and it is a quasi-ordering.
* `RCA₀.isBarrier_isIncTuple`: `[ℕ]ᵏ` is a barrier for `k > 0`.
* `RCA₀.bqo_of_wo`: every well-ordering is a better quasi-ordering.
* `RCA₀.rtAll_of_generalizedHigman`: the generalized Higman lemma implies Ramsey's theorem for all
  exponents.
* `RCA₀.rtAll_of_bqo`: Ramsey's theorem for all exponents also follows if `ℕⁿ × X` is a better
  quasi-ordering for every well-ordering `X` and every `n`.

## Implementation notes

**The proof.** Let `X` be a well-ordering and `n` a number. By
[`RCA₀.goodArrays_iff_rtAll`](##ReverseMath.RCA₀.goodArrays_iff_rtAll), Ramsey's theorem for all
exponents follows if all arrays `F : [ℕ]ⁿ⁺¹ → ℕⁿ × X` are good, that is, `F s ≤ F t` for some
`s ◁ t`.

The sum `ω + X`, which consists of a copy of `ℕ` followed by a copy of `X`, is a well-ordering,
hence a better quasi-ordering. By the generalized Higman lemma, so is the ordering of the finite
sequences in `ω + X`. An element `⟨v, x⟩` of `ℕⁿ × X` is written as the sequence `⟨v₀, …, vₙ₋₁, x⟩`
in `ω + X`. All of these sequences have the length `n + 1`. So if one of them is `≤` another one,
then every entry is mapped to the entry at the same place, and the two sequences are ordered as in
`ℕⁿ × X`. Since `[ℕ]ⁿ⁺¹` is a barrier, all arrays `F` are good.

**Barriers.** The definition is [Marcone2005], Definition 1.5. Finite subsets of `ℕ` are coded as
increasing sequences, and infinite subsets are given by strictly increasing functions. The base of
`B` is defined by a `Σ⁰₁` formula, as the set of the entries of elements of `B`. The definition of a
barrier does not require that it is a set of the model. (For a barrier, `RCA₀` proves that it is
one, by [Marcone2005], Lemma 1.6. This is not needed here.)

## References

* [Freund2024]
* [Marcone2005]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {B Q X : Set 𝔐.N} {k n s t σ τ : 𝔐.N}

/-- `QO Q`: `Q` is a quasi-ordering, that is, a reflexive and transitive relation on its field. -/
structure QO (Q : Set 𝔐.N) : Prop where
  /-- If `i ≤_Q j` then `i` is in the field of `Q`. -/
  left_mem_field {i j : 𝔐.N} : ⟪i, j⟫ ∈ Q → i ∈ field Q
  /-- If `i ≤_Q j` then `j` is in the field of `Q`. -/
  right_mem_field {i j : 𝔐.N} : ⟪i, j⟫ ∈ Q → j ∈ field Q
  /-- Transitivity of `≤_Q`. -/
  trans {i j k : 𝔐.N} : ⟪i, j⟫ ∈ Q → ⟪j, k⟫ ∈ Q → ⟪i, k⟫ ∈ Q

/-- Every partial ordering is a quasi-ordering. -/
lemma PO.qo (h : PO X) : QO X := ⟨h.left_mem_field, h.right_mem_field, h.trans⟩

/-- The base of a set `B` of finite sequences: the numbers that occur as entries of its elements. -/
def base (B : Set 𝔐.N) : Set 𝔐.N := {n | ∃ s ∈ B, ∃ i < lh s, znth s i = n}

/-- `B` is a **barrier** ([Marcone2005], Definition 1.5): a set of finite subsets of `ℕ`, coded as
increasing sequences, whose base is infinite, such that every infinite subset of the base has an
initial segment in `B`, and no element of `B` is a proper subset of another one. An infinite subset
of the base is given by its increasing enumeration `g`. -/
structure IsBarrier (B : Set 𝔐.N) : Prop where
  /-- The elements of `B` are increasing sequences. -/
  isIncTuple {s : 𝔐.N} : s ∈ B → IsIncTuple (lh s) Set.univ s
  /-- The base of `B` is infinite. -/
  base_infinite : IsInfinite (base B)
  /-- Every infinite subset of the base has an initial segment in `B`. -/
  exists_initialSegment {g : 𝔐.N → 𝔐.N} : g ∈ 𝔐.funs → StrictMono g → (∀ i, g i ∈ base B) →
    ∃ s ∈ B, ∀ i < lh s, znth s i = g i
  /-- No element of `B` is a proper subset of another one. -/
  eq_of_subset {s t : 𝔐.N} : s ∈ B → t ∈ B → (∀ i < lh s, ∃ j < lh t, znth s i = znth t j) → s = t

/-- `Q` is a **better quasi-ordering** ([Marcone2005], Definition 1.10): for every barrier `B`,
every map `f : B → Q` of the model is good, that is, `f s ≤ f t` for some `s ◁ t` in `B`. -/
structure BQO (Q : Set 𝔐.N) : Prop where
  /-- `Q` is a quasi-ordering. -/
  qo : QO Q
  /-- Every map from a barrier to `Q` is good. -/
  good {B : Set 𝔐.N} {f : 𝔐.N → 𝔐.N} : B ∈ 𝔐.sets → IsBarrier B → f ∈ 𝔐.funs →
    (∀ s ∈ B, f s ∈ field Q) → ∃ s ∈ B, ∃ t ∈ B, ShiftLT s t ∧ ⟪f s, f t⟫ ∈ Q

/-- Higman's ordering `Q^{<ω}` of the finite sequences of elements of `Q`, as a set of pairs:
`σ ≤ τ` iff there is a strictly increasing map `h` of the places of `σ` to places of `τ` with
`σ i ≤_Q τ (h i)` for all `i < lh σ`. The map `h` is coded as a finite sequence. -/
def higman (Q : Set 𝔐.N) : Set 𝔐.N :=
  {p | (Seq (π₁ p) ∧ ∀ i < lh (π₁ p), znth (π₁ p) i ∈ field Q) ∧
    (Seq (π₂ p) ∧ ∀ i < lh (π₂ p), znth (π₂ p) i ∈ field Q) ∧
    ∃ h, IsIncTuple (lh (π₁ p)) {j | j < lh (π₂ p)} h ∧
      ∀ i < lh (π₁ p), ⟪znth (π₁ p) i, znth (π₂ p) (znth h i)⟫ ∈ Q}

/-- The definition of `σ ≤ τ` in `Q^{<ω}`. -/
lemma pair_mem_higman : ⟪σ, τ⟫ ∈ higman Q ↔
    (Seq σ ∧ ∀ i < lh σ, znth σ i ∈ field Q) ∧ (Seq τ ∧ ∀ i < lh τ, znth τ i ∈ field Q) ∧
    ∃ h, IsIncTuple (lh σ) {j | j < lh τ} h ∧
      ∀ i < lh σ, ⟪znth σ i, znth τ (znth h i)⟫ ∈ Q := by
  simp [higman]

end Model

open Model

/-- The **generalized Higman lemma**: if `Q` is a better quasi-ordering, then so is the ordering
`Q^{<ω}` of the finite sequences of elements of `Q`. -/
def GeneralizedHigman (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ Q ∈ 𝔐.sets, BQO Q → BQO (higman Q)

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {B Q X : Set 𝔐.N} {k n s t σ τ : 𝔐.N}

/-! ### Higman's ordering -/

/-- The identity embedding: the sequence `⟨0, 1, …, l - 1⟩`. -/
private lemma exists_id (l : 𝔐.N) :
    ∃ h, IsIncTuple l {j | j < l} h ∧ ∀ i < l, znth h i = i := by
  obtain ⟨h, hs, hl, hh⟩ := exists_seq (𝔐 := 𝔐) (f := fun i ↦ i) l
  exact ⟨h, ⟨hs, hl, fun i hi ↦ by simpa [hh i hi] using hi, fun i hi j hj ↦ by
    rwa [hh i hi, hh j (hj.trans hi)]⟩, hh⟩

/-- The elements of `Q^{<ω}` are the finite sequences of elements of `Q`. -/
lemma mem_field_higman : σ ∈ field (higman Q) ↔ Seq σ ∧ ∀ i < lh σ, znth σ i ∈ field Q := by
  rw [mem_field, pair_mem_higman]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, h, ?_⟩⟩
  obtain ⟨e, he, hei⟩ := exists_id (lh σ)
  exact ⟨e, he, fun i hi ↦ by simpa [hei i hi] using h.2 i hi⟩

/-- `Q^{<ω}` exists in `RCA₀`. An embedding of `σ` into `τ` is a sequence of length `lh σ` with
entries below `lh τ`, so its code is below `2 ^ ⟪lh σ, lh τ⟫`. So the search for an embedding is
bounded, and `σ ≤ τ` is a `Δ⁰₁` property. -/
theorem higman_mem (hQ : Q ∈ 𝔐.sets) : higman Q ∈ 𝔐.sets := by
  have h : higman Q = {p | (Seq (π₁ p) ∧ ∀ i < lh (π₁ p), znth (π₁ p) i ∈ field Q) ∧
      (Seq (π₂ p) ∧ ∀ i < lh (π₂ p), znth (π₂ p) i ∈ field Q) ∧
      ∃ h < Exp.exp ⟪lh (π₁ p), lh (π₂ p)⟫, (Seq h ∧ lh h = lh (π₁ p) ∧
        (∀ i < lh (π₁ p), znth h i < lh (π₂ p)) ∧
          ∀ i < lh (π₁ p), ∀ j < i, znth h j < znth h i) ∧
        ∀ i < lh (π₁ p), ⟪znth (π₁ p) i, znth (π₂ p) (znth h i)⟫ ∈ Q} := by
    ext p
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨h, hh, hle⟩ ↦ ?_,
      fun ⟨h, _, hh, hle⟩ ↦ ⟨h, hh, hle⟩⟩
    refine ⟨h, lt_exp_iff.2 fun u hu ↦ ?_, hh, hle⟩
    obtain ⟨i, y, rfl⟩ : ∃ i y, u = ⟪i, y⟫ := ⟨π₁ u, π₂ u, (pair_unpair u).symm⟩
    have hi : i < lh (π₁ p) := hh.2.1 ▸ hh.1.lt_lh_of_mem hu
    exact pair_lt_pair hi (hh.1.znth_eq_of_mem hu ▸ hh.2.2.1 i hi)
  rw [h]
  simp only [mem_field]
  exact setOf_mem

/-- If `Q` is a quasi-ordering, then so is `Q^{<ω}`: embeddings can be composed. -/
theorem qo_higman (hQ : QO Q) : QO (higman Q) where
  left_mem_field h := mem_field_higman.2 (pair_mem_higman.1 h).1
  right_mem_field h := mem_field_higman.2 (pair_mem_higman.1 h).2.1
  trans {σ τ ρ} h h' := by
    obtain ⟨hσ, -, a, ha, hai⟩ := pair_mem_higman.1 h
    obtain ⟨-, hρ, b, hb, hbi⟩ := pair_mem_higman.1 h'
    obtain ⟨c, hcs, hcl, hc⟩ := exists_seq (𝔐 := 𝔐) (f := fun i ↦ znth b (znth a i)) (lh σ)
    refine pair_mem_higman.2 ⟨hσ, hρ, c, ⟨hcs, hcl, fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩,
      fun i hi ↦ ?_⟩
    · rw [hc i hi]
      exact hb.2.2.1 _ (ha.2.2.1 i hi)
    · rw [hc i hi, hc j (hj.trans hi)]
      exact hb.2.2.2 _ (ha.2.2.1 i hi) _ (ha.2.2.2 i hi j hj)
    · rw [hc i hi]
      exact hQ.trans (hai i hi) (hbi _ (ha.2.2.1 i hi))

/-! ### The barriers `[ℕ]ᵏ` -/

/-- An increasing sequence of length `k` whose entries all occur in another increasing sequence of
length `k` is equal to it: by induction from the left, `t i ≤ s i`, and by induction from the
right, `s i ≤ t i`. -/
private lemma eq_of_subset {H H' : Set 𝔐.N} (hs : IsIncTuple k H s) (ht : IsIncTuple k H' t)
    (hsub : ∀ i < k, ∃ j < k, znth s i = znth t j) : s = t := by
  have hmono {i j : 𝔐.N} (hj : j < k) (hij : i ≤ j) : znth t i ≤ znth t j := by
    rcases hij.lt_or_eq with h | rfl
    exacts [(ht.2.2.2 j hj i h).le, le_rfl]
  have hge (i : 𝔐.N) : i < k → znth t i ≤ znth s i := by
    refine induction (P := fun i ↦ i < k → znth t i ≤ znth s i) (fun h0 ↦ ?_)
      (fun i ih hi ↦ ?_) i
    · obtain ⟨j, hj, h⟩ := hsub 0 h0
      exact h ▸ hmono hj zero_le
    · obtain ⟨j, hj, h⟩ := hsub (i + 1) hi
      have hi' : i < k := (lt_add_one i).trans hi
      have hlt := (ih hi').trans_lt (hs.2.2.2 _ hi i (lt_add_one i))
      rw [h] at hlt ⊢
      exact hmono hj (succ_le_iff_lt.2 (not_le.1 fun hji ↦ not_lt.2 (hmono hi' hji) hlt))
  have hle (d : 𝔐.N) : ∀ a < k, a + 1 + d = k → znth s a ≤ znth t a := by
    refine induction (P := fun d ↦ ∀ a < k, a + 1 + d = k → znth s a ≤ znth t a)
      (fun a ha hd ↦ ?_) (fun d ih a ha hd ↦ ?_) d
    · obtain ⟨j, hj, h⟩ := hsub a ha
      rw [h]
      exact hmono ha (lt_succ_iff_le.1 (by rwa [← hd, add_zero] at hj))
    · have ha' : a + 1 < k := by
        rw [← hd]
        exact lt_add_of_pos_right _ (by simp)
      have h₁ := ih (a + 1) ha' (by rw [← hd, add_right_comm, add_assoc])
      obtain ⟨j, hj, h⟩ := hsub a ha
      have hlt := (hs.2.2.2 _ ha' a (lt_add_one a)).trans_le h₁
      rw [h] at hlt ⊢
      exact hmono ha (lt_succ_iff_le.1 (not_le.1 fun hji ↦ not_lt.2 (hmono hj hji) hlt))
  refine hs.1.ext_znth ht.1 (hs.2.1.trans ht.2.1.symm) fun i hi ↦ ?_
  rw [hs.2.1] at hi
  obtain ⟨d, hd⟩ := exists_add_of_le (succ_le_iff_lt.2 hi)
  exact le_antisymm (hle d i hi hd.symm) (hge i hi)

/-- The set `[ℕ]ᵏ` of the increasing sequences of length `k` is a barrier, for `k > 0`. -/
theorem isBarrier_isIncTuple (hk : 0 < k) :
    IsBarrier {s : 𝔐.N | IsIncTuple k Set.univ s} where
  isIncTuple {s} hs := by
    obtain rfl := hs.2.1
    exact hs
  base_infinite m := by
    obtain ⟨s, hs, hl, h⟩ := exists_seq (𝔐 := 𝔐) (f := fun i ↦ m + 1 + i) k
    refine ⟨m + 1, ⟨s, ⟨hs, hl, fun _ _ ↦ trivial, fun i hi j hj ↦ ?_⟩, 0, hl ▸ hk, ?_⟩,
      lt_add_one m⟩
    · rw [h i hi, h j (hj.trans hi)]
      exact add_lt_add_right hj _
    · rw [h 0 hk, add_zero]
  exists_initialSegment {g} hg hmono _ := by
    have := Model.DefinableFn.of_mem_funs hg
    obtain ⟨s, hs, hl, h⟩ := exists_seq (𝔐 := 𝔐) (f := g) k
    exact ⟨s, ⟨hs, hl, fun _ _ ↦ trivial, fun i hi j hj ↦ by
      rw [h i hi, h j (hj.trans hi)]
      exact hmono hj⟩, hl ▸ h⟩
  eq_of_subset {s t} hs ht h := by
    rw [hs.2.1, ht.2.1] at h
    exact eq_of_subset hs ht h

/-- The set `[ℕ]ᵏ` exists in `RCA₀`. -/
lemma isIncTuple_mem (k : 𝔐.N) : {s : 𝔐.N | IsIncTuple k Set.univ s} ∈ 𝔐.sets := by
  simp only [IsIncTuple, Set.mem_univ, implies_true, true_and]
  exact setOf_mem

/-! ### Well-orderings are better quasi-orderings -/

/-- If the base of `B` is infinite, then it contains the values of a strictly increasing function of
the model. -/
private lemma exists_strictMono_base (hB : B ∈ 𝔐.sets) (hinf : IsInfinite (base B)) :
    ∃ g ∈ 𝔐.funs, StrictMono g ∧ ∀ i, g i ∈ base B := by
  -- `G x = ⟪s, i⟫` is the least pair with `s ∈ B` and `s i > x`
  have hex (x : 𝔐.N) : ∃ q, (π₁ q ∈ B ∧ π₂ q < lh (π₁ q) ∧ x < znth (π₁ q) (π₂ q)) ∧
      ∀ r < q, ¬(π₁ r ∈ B ∧ π₂ r < lh (π₁ r) ∧ x < znth (π₁ r) (π₂ r)) := by
    obtain ⟨_, ⟨s, hs, i, hi, rfl⟩, hx⟩ := hinf x
    exact least_number (P := fun q ↦ π₁ q ∈ B ∧ π₂ q < lh (π₁ q) ∧ x < znth (π₁ q) (π₂ q))
      (a := ⟪s, i⟫) (by simpa using ⟨hs, hi, hx⟩)
  choose G hG hmin using hex
  have hGd : Model.DefinableFn (k := 1) fun v ↦ G (v 0) := definableFn_of_least hG hmin
  obtain ⟨p, hp, -, hps⟩ := primrec (G 0) (g := fun _ q ↦ G (znth (π₁ q) (π₂ q)))
  have := Model.DefinableFn.of_mem_funs hp
  -- shifted by one, so that every value of `p` is a value of `G`
  refine ⟨fun i ↦ znth (π₁ (p (i + 1))) (π₂ (p (i + 1))), fun_mem,
    strictMono_of_lt_succ fun_mem fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hps (i + 1)]
    exact (hG _).2.2
  · have h := hG (znth (π₁ (p i)) (π₂ (p i)))
    rw [← hps i] at h
    exact ⟨_, h.1, _, h.2.1, rfl⟩

/-- **Every well-ordering is a better quasi-ordering** ([Marcone2005], Lemma 3.1).

Proof: let `f` be a map from a barrier `B` to the well-ordering. Let `g 0 < g 1 < ⋯` be elements of
the base of `B`, and let `s k ∈ B` be an initial segment of `⟨g k, g (k + 1), …⟩`. Then
`s k ◁ s (k + 1)`. So `f (s k) ≤ f (s (k + 1))` for some `k`, since otherwise the values `f (s k)`
descend. -/
theorem bqo_of_wo (h : WO X) : BQO X where
  qo := h.lo.toPO.qo
  good {B f} hB hBar hf hfX := by
    obtain ⟨g, hg, hmono, hgB⟩ := exists_strictMono_base hB hBar.base_infinite
    have := Model.DefinableFn.of_mem_funs hg
    have hex (k : 𝔐.N) : ∃ s, (s ∈ B ∧ ∀ i < lh s, znth s i = g (k + i)) ∧
        ∀ r < s, ¬(r ∈ B ∧ ∀ i < lh r, znth r i = g (k + i)) := by
      obtain ⟨s, hs⟩ := hBar.exists_initialSegment (g := fun i ↦ g (k + i)) fun_mem
        (fun i j hij ↦ hmono (add_lt_add_right hij k)) fun i ↦ hgB _
      exact least_number (P := fun s ↦ s ∈ B ∧ ∀ i < lh s, znth s i = g (k + i)) (a := s) hs
    choose s hs hmin using hex
    have hsd : Model.DefinableFn (k := 1) fun v ↦ s (v 0) := definableFn_of_least hs hmin
    have := Model.DefinableFn.of_mem_funs hf
    have hlt (k : 𝔐.N) : ShiftLT (s k) (s (k + 1)) := by
      obtain ⟨u, hu, hl, hui⟩ := exists_seq (𝔐 := 𝔐) (f := fun i ↦ g (k + i))
        (max (lh (s k)) (lh (s (k + 1)) + 1))
      refine ⟨u, ⟨hu, rfl, fun _ _ ↦ trivial, fun i hi j hj ↦ ?_⟩,
        ⟨hl ▸ le_max_left _ _, fun i hi ↦ ?_⟩, hl ▸ le_max_right _ _, fun i hi ↦ ?_⟩
      · rw [hl] at hi
        rw [hui i hi, hui j (hj.trans hi)]
        exact hmono (add_lt_add_right hj k)
      · rw [(hs k).2 i hi, hui i (hi.trans_le (le_max_left _ _))]
      · rw [(hs _).2 i hi, hui _ ((by simpa using hi : i + 1 < _).trans_le (le_max_right _ _)),
          add_right_comm, add_assoc]
    by_contra! hbad
    refine h.wf ⟨fun k ↦ f (s k), fun_mem, fun k ↦ ?_⟩
    have hn := hbad _ (hs k).1 _ (hs (k + 1)).1 (hlt k)
    have hle := (h.lo.total (hfX _ (hs k).1) (hfX _ (hs (k + 1)).1)).resolve_left hn
    refine ⟨hle, fun he ↦ hn ?_⟩
    have he : f (s (k + 1)) = f (s k) := he
    rw [he] at hle ⊢
    exact hle

/-! ### The generalized Higman lemma and Ramsey's theorem -/

/-- If the products `ℕⁿ × X` are better quasi-orderings, for well-orderings `X`, then all arrays
are good, because `[ℕ]ⁿ⁺¹` is a barrier. -/
theorem goodArrays_of_bqo (h : ∀ X ∈ 𝔐.sets, WO X → ∀ n, BQO (natPowProd n X)) :
    GoodArrays 𝔐 := fun X hX hwo n F hF hFX ↦ by
  obtain ⟨s, hs, t, ht, hst, hle⟩ := (h X hX hwo n).good (isIncTuple_mem (n + 1))
    (isBarrier_isIncTuple (by simp)) hF hFX
  exact ⟨s, t, hs, ht, hst, hle⟩

/-- For a well-ordering `X`, the sum `ω + X` is a well-ordering `Y`. It contains a copy of `ℕ`, the
elements `⟪0, m⟫` for numbers `m`, and a copy of `X`, the elements `⟪1, x⟫` for `x` in `X`. -/
private lemma exists_omega_add (hX : X ∈ 𝔐.sets) (hwo : WO X) : ∃ Y ∈ 𝔐.sets, WO Y ∧
    (∀ a b, ⟪⟪0, a⟫, ⟪0, b⟫⟫ ∈ Y ↔ a ≤ b) ∧ ∀ x y, ⟪⟪1, x⟫, ⟪1, y⟫⟫ ∈ Y ↔ ⟪x, y⟫ ∈ X := by
  let L : Set 𝔐.N := {p | π₁ p = 0 ∧ π₁ (π₂ p) ≤ π₂ (π₂ p) ∨ π₁ p = 1 ∧ π₂ p ∈ X}
  have hL : L ∈ 𝔐.sets := setOf_mem
  have h0 : column L 0 = leSet := by
    ext
    simp [L, leSet]
  have h1 : column L 1 = X := by
    ext
    simp [L]
  have h2 {i : 𝔐.N} (hi : i ≠ 0) (hi' : i ≠ 1) (p : 𝔐.N) : p ∉ column L i := by
    simp [L, hi, hi']
  refine ⟨ordSum L, ordSum_mem hL, wo_ordSum fun i ↦ ?_, fun a b ↦ ?_, fun x y ↦ ?_⟩
  · by_cases hi : i = 0
    · exact hi ▸ h0 ▸ wo_leSet
    by_cases hi' : i = 1
    · exact hi' ▸ h1.symm ▸ hwo
    exact
      { lo :=
          { left_mem_field := fun h ↦ absurd h (h2 hi hi' _)
            right_mem_field := fun h ↦ absurd h (h2 hi hi' _)
            antisymm := fun h _ ↦ absurd h (h2 hi hi' _)
            trans := fun h _ ↦ absurd h (h2 hi hi' _)
            total := fun h _ ↦ absurd h (h2 hi hi' _) }
        wf := fun ⟨_, _, h⟩ ↦ h2 hi hi' _ (h 0).mem }
  · simp [pair_mem_ordSum, h0, leSet]
  · simp [pair_mem_ordSum, h1]

/-- **The generalized Higman lemma implies that all arrays are good** ([Freund2024], Corollary 7).
Let `Y` be the sum `ω + X`, which is a better quasi-ordering by `RCA₀.bqo_of_wo`. The pair `⟪v, x⟫`
in `ℕⁿ × X` is represented by the sequence `⟨v₀, …, vₙ₋₁, x⟩` in `Y`. An embedding between two
sequences of the same length `n + 1` is the identity, so it compares the sequences component by
component. -/
theorem goodArrays_of_generalizedHigman (h : GeneralizedHigman 𝔐) : GoodArrays 𝔐 := by
  classical
  intro X hX hwo n F hF hFX
  obtain ⟨Y, hY, hYwo, hY0, hY1⟩ := exists_omega_add hX hwo
  have := Model.DefinableFn.of_mem_funs hF
  obtain ⟨G, hG, hGs⟩ := exists_seq_fun (𝔐 := 𝔐) (l := fun _ ↦ n + 1)
    (g := fun s i ↦ if i < n then ⟪0, znth (π₁ (F s)) i⟫ else ⟪1, π₂ (F s)⟫) (by rm_definability)
    (DefinableFn.ite ⟨by rm_definability, by rm_definability⟩ (by rm_definability)
      (by rm_definability))
  have hlast (s : 𝔐.N) : znth (G s) n = ⟪1, π₂ (F s)⟫ := by
    rw [(hGs s).2.2 n (lt_add_one n), ite_eq_right (_root_.lt_irrefl n)]
  have hinit (s : 𝔐.N) {i : 𝔐.N} (hi : i < n) : znth (G s) i = ⟪0, znth (π₁ (F s)) i⟫ := by
    rw [(hGs s).2.2 i (hi.trans (lt_add_one n)), ite_eq_left hi]
  have hFX' {s : 𝔐.N} (hs : IsIncTuple (n + 1) Set.univ s) :=
    pair_mem_field_natPowProd.1 ((pair_unpair (F s)).symm ▸ hFX s hs)
  obtain ⟨s, hs, t, ht, hst, hle⟩ := (h Y hY (bqo_of_wo hYwo)).good (isIncTuple_mem (n + 1))
    (isBarrier_isIncTuple (by simp)) hG fun s hs ↦ by
      refine mem_field_higman.2 ⟨(hGs s).1, fun i hi ↦ ?_⟩
      rw [(hGs s).2.1] at hi
      rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
      · rw [hinit s hi]
        exact (hY0 _ _).2 le_rfl
      · rw [hlast]
        exact (hY1 _ _).2 (hFX' hs).2
  obtain ⟨-, -, e, he, hei⟩ := pair_mem_higman.1 hle
  rw [(hGs s).2.1, (hGs t).2.1] at he
  rw [(hGs s).2.1] at hei
  -- the embedding `e` is the identity
  have hid {i : 𝔐.N} (hi : i < n + 1) : znth e i = i := by
    obtain ⟨d, hd, hdi⟩ := exists_id (n + 1)
    rw [eq_of_subset he hd fun j hj ↦ ⟨_, he.2.2.1 j hj, (hdi _ (he.2.2.1 j hj)).symm⟩, hdi i hi]
  refine ⟨s, t, hs, ht, hst, ?_⟩
  rw [← pair_unpair (F s), ← pair_unpair (F t)]
  refine pair_mem_natPowProd.2 ⟨(hFX' hs).1, (hFX' ht).1, fun i hi ↦ ?_, ?_⟩
  · have hi' := hi.trans (lt_add_one n)
    have := hei i hi'
    rwa [hid hi', hinit s hi, hinit t hi, hY0] at this
  · have := hei n (lt_add_one n)
    rwa [hid (lt_add_one n), hlast, hlast, hY1] at this

/-- **Over `RCA₀`, the generalized Higman lemma implies Ramsey's theorem for all exponents**
([Freund2024], Corollary 7). -/
theorem rtAll_of_generalizedHigman (h : GeneralizedHigman 𝔐) : RTAll 𝔐 :=
  goodArrays_iff_rtAll.1 (goodArrays_of_generalizedHigman h)

/-- **Over `RCA₀`, Ramsey's theorem for all exponents follows from the statement that `ℕⁿ × X` is a
better quasi-ordering for every well-ordering `X` and every `n`** ([Freund2024], Corollary 7). -/
theorem rtAll_of_bqo (h : ∀ X ∈ 𝔐.sets, WO X → ∀ n, BQO (natPowProd n X)) : RTAll 𝔐 :=
  goodArrays_iff_rtAll.1 (goodArrays_of_bqo h)

end RCA₀

/-- The generalized Higman lemma implies `ACA₀′`, as a `⊨ₛ` statement. -/
theorem generalizedHigman_entails_aca₀Prime :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, GeneralizedHigman 𝔐) ⊨ₛ ACA₀Prime :=
  fun _ ⟨_, h⟩ ↦ RCA₀.rtAll_iff_aca₀Prime.1 (RCA₀.rtAll_of_generalizedHigman h)

end ReverseMath
