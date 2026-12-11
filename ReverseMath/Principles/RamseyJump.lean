module

public import ReverseMath.Principles.RamseyAll

/-!
# Ramsey's theorem for all exponents gives the iterated jumps: `RT ↔ ACA₀′`

Over [`RCA₀`](##ReverseMath.RCA₀), Ramsey's theorem for all exponents `n` of the model
([`RTAll`](##ReverseMath.RTAll)) is equivalent to the system [`ACA₀′`](##ReverseMath.ACA₀Prime): for
every set `X` and every number `n` of the model, the first `n` Turing jumps of `X` exist
([Hirschfeldt2014], Theorem 6.27, where it is attributed to McAloon and to Friedman, McAloon and
Simpson). `ACA₀′` proves `RT` by [`ACA₀Prime.rtAll`](##ReverseMath.ACA₀Prime.rtAll). This file
proves the converse: for every `X` and `n` there is a coloring of `(2n + 1)`-tuples such that each
infinite homogeneous set gives the first `n` jumps of `X`.

The proof is the one in [Hirschfeldt2014], due to Dzhafarov. It works in `ACA₀`, because `RT`
implies arithmetical comprehension ([`RTAll.aca`](##ReverseMath.RTAll.aca)).

1. **Bounded searches.** A number `p` is in the jump `Z′` iff some finite initial segment of `Z`
   shows it. The search for this initial segment has no bound given in advance, and a search up to a
   bound `b` finds only a part of `Z′`. But for every `x` there is a `b` that is large enough for
   all `p < x`, because there are only finitely many. The proof takes its bounds from an infinite
   homogeneous set `H`.
2. **Approximations.** An increasing sequence `⟨s₀, …, s_k⟩` gives a finite set of numbers below
   `s₀`, which approximates the `k`-th jump of `X` (`Approx`). Call it an approximation of order
   `k`. It is computed from the last entry to the first. For example, `⟨s₀, s₁, s₂⟩` approximates
   `X″`:
   * `⟨s₂⟩` gives the elements of `X` below `s₂`;
   * `⟨s₁, s₂⟩` gives the `p < s₁` that a search up to `s₂` in this set puts into its jump;
   * `⟨s₀, s₁, s₂⟩` gives the `p < s₀` that a search up to `s₁` in the previous set puts into its
     jump.
3. **The coloring** compares two approximations with the same first entry. A tuple
   `⟨s₀, s₁, …, sₙ, t₁, …, tₙ⟩` gets as color the least `k ≤ n` for which `⟨s₀, s₁, …, s_k⟩` and
   `⟨s₀, t₁, …, t_k⟩` give different sets, and the color `n + 1` if there is no such `k`.
4. **On a homogeneous set the approximations are stable.** Let `H` be an infinite homogeneous set.
   For every `k ≤ n`, the approximations of order `k` from sequences in `H` depend only on `s₀`
   (`Stable`). For `k = 0` this is clear. Suppose that it holds for all orders up to some `k < n`.
   * The approximations of order `k` are then the parts below `s₀` of one set `Z`, their union.
     Hence, for fixed `s₀`, all approximations of order `k + 1` with `s₁` large enough are equal:
     they consist of the elements of `Z′` below `s₀` (`exists_approx_eq_jump`).
   * So a tuple from `H` in which `s₁` and `t₁` are large does not have color `k + 1`. As `H` is
     homogeneous, no tuple from `H` has color `k + 1`. None has a smaller color either, by the
     induction hypothesis. So in every tuple from `H` the two approximations of order `k + 1` agree.
   * Every sequence `⟨s₀, …, s_{k+1}⟩` in `H` is the beginning of such a tuple with `t₁` large. So
     its approximation, too, consists of the elements of `Z′` below `s₀`, and depends only on `s₀`.
5. **The jumps.** For `k ≤ n`, let `limitSet X H k` be the union of the approximations of order `k`
   from sequences in `H`. By step 4, `limitSet X H 0 = X`, and `limitSet X H (k + 1)` is the jump of
   `limitSet X H k` for `k < n`. These unions are the first `n` jumps of `X`.

## Main results

* `RTAll.exists_isJumpSeq`: in `ACA₀`, `RT` gives the first `n` jumps of every set, for every `n`.
* `RCA₀.rtAll_iff_aca₀Prime`: `RT ↔ ACA₀′` over `RCA₀`.
* `rtAll_entails_aca₀Prime`: `RT` implies `ACA₀′`, as a `⊨ₛ` statement.

## Implementation notes

* **Colors.** The coloring uses the `n + 2` colors `0, …, n + 1`. Color `0` does not occur, because
  approximations of order `0` with the same first entry are equal. [Hirschfeldt2014] compares only
  the orders `1, …, n` and uses `0` as the color of the tuples for which all approximations agree.
* **Approximations.** `k` may be nonstandard, so the recursion that computes an approximation takes
  place in the model: `IsApproxSeq X t r` says that the sequence `r` codes all its stages.

## See also

* [`Principles.RamseyAll`](##ReverseMath.Principles.RamseyAll): the statement of `RT`, and its proof
  in `ACA₀′`.
* [`Principles.IteratedJump`](##ReverseMath.Principles.IteratedJump): the system `ACA₀′`.
* [`Principles.TuringJump`](##ReverseMath.Principles.TuringJump): the jump.

## References

* [Hirschfeldt2014]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

open Model

variable {𝔐 : Model.{u}}

/-! ## Finite approximations to the iterated jumps -/

section Definitions

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X Z Z' : Set 𝔐.N} {b b' p : 𝔐.N}

/-- `p ∈ Z′` is *witnessed below* `b`: a search up to `b` shows that `p` is in the jump of `Z`. The
number `p` is a pair of an index `e` and a number `m`, and `p ∈ Z′` means that some initial segment
`a` of `Z` makes the universal `Σ⁰₁` formula with index `e` true at `m`. Here the code of `a` must
be below `b`, and its length at most `b`. -/
private def WitnessedBelow (Z : Set 𝔐.N) (b p : 𝔐.N) : Prop :=
  ∃ a < b, lh a ≤ b ∧ IsInitialSegment a Z ∧
    PrenexSatisfied 𝚺 1 (π₂ p ∷ a ∷ π₂ (π₁ p)) (π₁ (π₁ p))

/-- Every element of `Z′` is witnessed below some number. -/
private lemma mem_jump_iff_witnessedBelow : p ∈ jump Z ↔ ∃ b, WitnessedBelow Z b p :=
  ⟨fun ⟨a, h, h'⟩ ↦ ⟨max (a + 1) (lh a), a, (lt_add_one a).trans_le (le_max_left _ _),
    le_max_right _ _, h, h'⟩, fun ⟨_, a, _, _, h, h'⟩ ↦ ⟨a, h, h'⟩⟩

private lemma WitnessedBelow.mono (h : WitnessedBelow Z b p) (hb : b ≤ b') :
    WitnessedBelow Z b' p :=
  let ⟨a, hab, hl, h⟩ := h
  ⟨a, hab.trans_le hb, hl.trans hb, h⟩

/-- `WitnessedBelow Z b p` depends only on the elements of `Z` below `b`. -/
private lemma WitnessedBelow.congr (h : ∀ i < b, i ∈ Z ↔ i ∈ Z') :
    WitnessedBelow Z b p ↔ WitnessedBelow Z' b p :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hb ↦ and_congr_left fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ iff_congr Iff.rfl (h i (hi.trans_le hb))

/-- `r` is the sequence of approximations for `t = ⟨t₀, …, t_k⟩`: entry `i` of `r` codes the finite
set `Approx X ⟨tᵢ, …, t_k⟩`. The recursion starts at the last entry, which codes the elements of `X`
below `t_k`. Entry `i` codes the `p < tᵢ` whose membership in the jump of entry `i + 1` is witnessed
below `tᵢ₊₁`. -/
private def IsApproxSeq (X : Set 𝔐.N) (t r : 𝔐.N) : Prop :=
  Seq r ∧ lh r = lh t ∧ (∀ i, i + 1 = lh t → ∀ p, p ∈ znth r i ↔ p < znth t i ∧ p ∈ X) ∧
    ∀ i, i + 1 < lh t → ∀ p, p ∈ znth r i ↔
      p < znth t i ∧ WitnessedBelow {q | q ∈ znth r (i + 1)} (znth t (i + 1)) p

/-- The approximation of order `k` from `t = ⟨t₀, …, t_k⟩`: a finite set of numbers below `t₀`,
which approximates the `k`-th jump of `X`. -/
private def Approx (X : Set 𝔐.N) (t : 𝔐.N) : Set 𝔐.N := {p | ∃ r, IsApproxSeq X t r ∧ p ∈ znth r 0}

/-- The approximations of order `k` from sequences in `H` are *stable*: they depend only on the
first entry of the sequence. -/
private def Stable (X H : Set 𝔐.N) (k : 𝔐.N) : Prop :=
  ∀ t t', IsIncTuple (k + 1) H t → IsIncTuple (k + 1) H t' → znth t 0 = znth t' 0 →
    ∀ p, p ∈ Approx X t ↔ p ∈ Approx X t'

/-- The union of the approximations of order `k` from sequences in `H`. If `H` is infinite and these
approximations are stable for all orders up to `k`, it is the `k`-th jump of `X` (`limitSet_zero`,
`limitSet_succ`). -/
private def limitSet (X H : Set 𝔐.N) (k : 𝔐.N) : Set 𝔐.N :=
  {p | ∃ t, IsIncTuple (k + 1) H t ∧ p ∈ Approx X t}

end Definitions

section Approx

variable [ACA₀ 𝔐] {X Z : Set 𝔐.N} {l p t t' r r' : 𝔐.N}

private lemma isApproxSeq_definable (hX : X ∈ 𝔐.sets) : 𝔐.DefinableRel .arith (IsApproxSeq X) := by
  have := prenexSatisfied_definable (𝔐 := 𝔐)
  have := adjoin_definableFn (𝔐 := 𝔐)
  unfold IsApproxSeq WitnessedBelow IsInitialSegment IsBinarySeq AgreesWith
  simp only [Set.mem_ofPred_eq]
  rm_definability

private lemma approx_definable (hX : X ∈ 𝔐.sets) :
    𝔐.DefinableRel .arith fun t p ↦ p ∈ Approx X t := by
  have := isApproxSeq_definable hX
  unfold Approx
  simp only [Set.mem_ofPred_eq]
  rm_definability

private lemma witnessedBelow_definable (hZ : Z ∈ 𝔐.sets) :
    𝔐.DefinableRel .arith (WitnessedBelow Z) := by
  have := prenexSatisfied_definable (𝔐 := 𝔐)
  have := adjoin_definableFn (𝔐 := 𝔐)
  unfold WitnessedBelow IsInitialSegment IsBinarySeq AgreesWith
  rm_definability

/-- The sequence `⟨t₁, …, t_l⟩` without the first entry. -/
private lemma exists_seq_tail (t l : 𝔐.N) : ∃ s, Seq s ∧ lh s = l ∧
    ∀ i < l, znth s i = znth t (i + 1) := RCA₀.exists_seq l

/-- The sequence of approximations for `t` exists, by induction on the length of `t`: put the
approximation from `t` in front of the sequence for `t` without its first entry. -/
private lemma exists_isApproxSeq (hX : X ∈ 𝔐.sets) (hl : lh t = l + 1) :
    ∃ r, IsApproxSeq X t r := by
  refine ACA₀.induction (P := fun l ↦ ∀ t, lh t = l + 1 → ∃ r, IsApproxSeq X t r)
    (fun t ht ↦ ?_) (fun l ih t ht ↦ ?_) l
    (by have := isApproxSeq_definable hX; rm_definability) t hl
  · obtain ⟨v, hv⟩ := RCA₀.exists_code_of_sigma01 (φ := (· ∈ X)) (znth t 0)
    obtain ⟨r, hr, hrl, hrz⟩ := RCA₀.exists_seq (f := fun _ ↦ v) (lh t)
    refine ⟨r, hr, hrl, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · obtain rfl : i = 0 := by simpa [ht] using hi
      rw [hrz 0 (by simp [ht])]
      exact hv
    · simp [ht] at hi
  · obtain ⟨t', ht', htl, htz⟩ := exists_seq_tail t (l + 1)
    obtain ⟨r, hr, hrl, hr1, hr2⟩ := ih t' htl
    have hd := witnessedBelow_definable (𝔐 := 𝔐) (Z := {q | q ∈ znth r 0}) RCA₀.setOf_mem
    have hd : 𝔐.DefinablePred .arith (WitnessedBelow {q | q ∈ znth r 0} (znth t 1)) := by
      rm_definability
    obtain ⟨v, hv⟩ := RCA₀.exists_code_of_sigma01 (znth t 0) (ACA₀.deltaDefinable hd).1
    obtain ⟨s, hs, hsl, hs0, hsz⟩ := RCA₀.exists_seq_prepend v r
    have hrl' : lh r = l + 1 := hrl.trans htl
    refine ⟨s, hs, by rw [hsl, hrl', ht], fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · obtain rfl : i = l + 1 := by simpa [ht] using hi
      rw [hsz l (by simp [hrl']), ← htz l (by simp)]
      exact hr1 l htl.symm
    · rcases eq_zero_or_pos i with rfl | h0
      · rw [hs0, zero_add, ← zero_add 1, hsz 0 (by simp [hrl'])]
        simpa using hv
      · obtain ⟨i, rfl⟩ := eq_succ_of_pos h0
        have hi' : i + 1 < l + 1 := by simpa [ht] using hi
        rw [hsz i (by rw [hrl']; exact (lt_add_one i).trans hi'), hsz (i + 1) (hrl' ▸ hi'),
          ← htz i ((lt_add_one i).trans hi'), ← htz (i + 1) hi']
        exact hr2 i (htl ▸ hi')

/-- The sequence of approximations is unique, by induction from the last entry to the first. -/
private lemma IsApproxSeq.unique (h : IsApproxSeq X t r) (h' : IsApproxSeq X t r') : r = r' := by
  have key : ∀ j i, i + j + 1 = lh t → znth r i = znth r' i := fun j ↦ by
    refine ACA₀.induction (P := fun j ↦ ∀ i, i + j + 1 = lh t → znth r i = znth r' i)
      (fun i hi ↦ ?_) (fun j ih i hi ↦ ?_) j
    · exact mem_ext fun p ↦ (h.2.2.1 i (by simpa using hi) p).trans
        (h'.2.2.1 i (by simpa using hi) p).symm
    · have hi' : i + 1 < lh t := by
        rw [← hi, ← add_assoc, add_right_comm i j 1]
        exact lt_succ_iff_le.2 (le_add_right le_rfl)
      have := ih (i + 1) (by rw [← hi, ← add_assoc, add_right_comm i j 1])
      exact mem_ext fun p ↦ (h.2.2.2 i hi' p).trans (this ▸ (h'.2.2.2 i hi' p).symm)
  refine h.1.ext_znth h'.1 (h.2.1.trans h'.2.1.symm) fun i hi ↦ ?_
  obtain ⟨j, hj⟩ := le_iff_exists_add.1 (succ_le_iff_lt.2 (h.2.1 ▸ hi))
  exact key j i (by rw [hj, add_right_comm])

/-- **The approximation of order `0`**: the elements of `X` below `t₀`. -/
private lemma mem_approx_single (hX : X ∈ 𝔐.sets) (ht : lh t = 1) :
    p ∈ Approx X t ↔ p < znth t 0 ∧ p ∈ X := by
  constructor
  · rintro ⟨r, hr, hp⟩
    exact (hr.2.2.1 0 (by simp [ht]) p).1 hp
  · intro h
    obtain ⟨r, hr⟩ := exists_isApproxSeq hX (t := t) (l := 0) (by simpa using ht)
    exact ⟨r, hr, (hr.2.2.1 0 (by simp [ht]) p).2 h⟩

/-- **The approximation of order `l + 1`** from `t = ⟨t₀, …, t_{l+1}⟩`: the `p < t₀` whose
membership in the jump of `Z` is witnessed below `t₁`, where `Z` is the approximation of order `l`
from `t' = ⟨t₁, …, t_{l+1}⟩`. -/
private lemma mem_approx_succ (hX : X ∈ 𝔐.sets) (ht : lh t = l + 1 + 1)
    (ht' : lh t' = l + 1) (htz : ∀ i < l + 1, znth t' i = znth t (i + 1)) :
    p ∈ Approx X t ↔ p < znth t 0 ∧ WitnessedBelow (Approx X t') (znth t 1) p := by
  have h01 : (0 : 𝔐.N) + 1 < lh t := by simp [ht]
  -- without its first entry, the sequence of approximations for `t` is the one for `t'`
  have key {r r' : 𝔐.N} (hr : IsApproxSeq X t r) (hr' : IsApproxSeq X t' r') :
      znth r 1 = znth r' 0 := by
    obtain ⟨s, hs, hsl, hsz⟩ := exists_seq_tail r (l + 1)
    have : IsApproxSeq X t' s := by
      refine ⟨hs, hsl.trans ht'.symm, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · obtain rfl : i = l := by simpa [ht'] using hi
        rw [hsz i (by simp), htz i (by simp)]
        exact hr.2.2.1 _ ht.symm
      · rw [ht'] at hi
        rw [hsz i ((lt_add_one i).trans hi), hsz _ hi, htz i ((lt_add_one i).trans hi), htz _ hi]
        exact hr.2.2.2 _ (by simpa [ht] using hi)
    rw [this.unique hr'] at hsz
    simpa using (hsz 0 (by simp)).symm
  obtain ⟨r', hr'⟩ := exists_isApproxSeq hX ht'
  have hA : Approx X t' = {q | q ∈ znth r' 0} := by
    ext q
    exact ⟨fun ⟨r, hr, hq⟩ ↦ hr.unique hr' ▸ hq, fun h ↦ ⟨r', hr', h⟩⟩
  rw [hA]
  constructor
  · rintro ⟨r, hr, hp⟩
    simpa [key hr hr'] using (hr.2.2.2 0 h01 p).1 hp
  · intro h
    obtain ⟨r, hr⟩ := exists_isApproxSeq hX ht
    exact ⟨r, hr, (hr.2.2.2 0 h01 p).2 (by simpa [key hr hr'] using h)⟩

end Approx

/-! ## The limit of stable approximations -/

section Limit

variable [ACA₀ 𝔐] {X H : Set 𝔐.N} {k p t : 𝔐.N}

private lemma isIncTuple_singleton {x : 𝔐.N} (hx : x ∈ H) :
    IsIncTuple 1 H (∅ ⁀' x) ∧ znth (∅ ⁀' x) 0 = x := by
  have h0 : znth (∅ ⁀' x) 0 = x := by simpa using seq_empty.znth_seqCons_lh (x := x)
  refine ⟨⟨seq_empty.seqCons x, by simp [seq_empty.lh_seqCons], fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩,
    h0⟩ <;> obtain rfl : i = 0 := by simpa using hi
  · rwa [h0]
  · simp at hj

/-- Replacing the first entry of `t` by a smaller `x` only cuts the approximation off at `x`: below
`x`, the old and the new approximation have the same elements. -/
private lemma exists_replace_head (hX : X ∈ 𝔐.sets) (ht : IsIncTuple (k + 1) H t) {x : 𝔐.N}
    (hx : x ∈ H) (hxt : x ≤ znth t 0) :
    ∃ t', IsIncTuple (k + 1) H t' ∧ znth t' 0 = x ∧ ∀ p < x, p ∈ Approx X t' ↔ p ∈ Approx X t := by
  obtain ⟨u, hu, hul, huz⟩ := exists_seq_tail t k
  obtain ⟨t', ht', htl, ht0, htz⟩ := RCA₀.exists_seq_prepend x u
  have htz' (i) (hi : i < k) : znth t' (i + 1) = znth t (i + 1) :=
    (htz i (hul ▸ hi)).trans (huz i hi)
  rw [hul] at htl
  refine ⟨t', ⟨ht', htl, fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩, ht0, fun p hp ↦ ?_⟩
  · rcases eq_zero_or_pos i with rfl | hi0
    · rwa [ht0]
    · obtain ⟨i, rfl⟩ := eq_succ_of_pos hi0
      rw [htz' i (lt_of_add_lt_add_right hi)]; exact ht.2.2.1 _ hi
  · obtain ⟨i, rfl⟩ := eq_succ_of_pos (zero_le.trans_lt hj)
    rw [htz' i (lt_of_add_lt_add_right hi)]
    rcases eq_zero_or_pos j with rfl | hj0
    · rw [ht0]; exact hxt.trans_lt (ht.2.2.2 _ hi 0 (by simp))
    · obtain ⟨j, rfl⟩ := eq_succ_of_pos hj0
      rw [htz' j (lt_of_add_lt_add_right (hj.trans hi))]; exact ht.2.2.2 _ hi _ hj
  · rcases eq_zero_or_pos k with rfl | hk
    · rw [mem_approx_single hX (by simpa using htl), mem_approx_single hX (by simpa using ht.2.1),
        ht0]
      simp [hp, hp.trans_le hxt]
    · obtain ⟨k, rfl⟩ := eq_succ_of_pos hk
      rw [mem_approx_succ hX htl hul fun i hi ↦ (huz i hi).trans (htz' i hi).symm,
        mem_approx_succ hX ht.2.1 hul huz, ht0, ← zero_add (1 : 𝔐.N), htz' 0 (by simp)]
      simp [hp, hp.trans_le hxt]

/-- An approximation contains only numbers below the first entry. -/
private lemma lt_of_mem_approx (hX : X ∈ 𝔐.sets) (ht : lh t = k + 1) (hp : p ∈ Approx X t) :
    p < znth t 0 := by
  rcases eq_zero_or_pos k with rfl | hk
  · exact ((mem_approx_single hX (by simpa using ht)).1 hp).1
  · obtain ⟨k, rfl⟩ := eq_succ_of_pos hk
    obtain ⟨u, -, hul, huz⟩ := exists_seq_tail t (k + 1)
    exact ((mem_approx_succ hX ht hul huz).1 hp).1

/-- If the approximations of order `k` are stable, the one from `t` is the part below `t₀` of their
union `limitSet X H k`.

Proof: stability compares sequences with the same first entry. To compare two sequences with
different first entries, replace the larger first entry by the smaller one
(`exists_replace_head`). -/
private lemma mem_limitSet_iff (hX : X ∈ 𝔐.sets) (h : Stable X H k) (ht : IsIncTuple (k + 1) H t)
    (hp : p < znth t 0) : p ∈ limitSet X H k ↔ p ∈ Approx X t := by
  refine ⟨fun ⟨t', ht', hpt'⟩ ↦ ?_, fun h ↦ ⟨t, ht, h⟩⟩
  have hp' := lt_of_mem_approx hX ht'.2.1 hpt'
  rcases le_total (znth t 0) (znth t' 0) with hle | hle
  · obtain ⟨s, hs, hs0, hsp⟩ := exists_replace_head hX ht' (ht.2.2.1 0 (by simp)) hle
    exact (h s t hs ht hs0 p).1 ((hsp p hp).2 hpt')
  · obtain ⟨s, hs, hs0, hsp⟩ := exists_replace_head hX ht (ht'.2.2.1 0 (by simp)) hle
    exact (hsp p hp').1 ((h s t' hs ht' hs0 p).2 hpt')

/-- If the approximations of order `k` are stable with union `Z`, the approximation of order `k + 1`
from `t` consists of the `p < t₀` whose membership in `Z′` is witnessed below `t₁`. -/
private lemma mem_approx_iff_witnessedBelow (hX : X ∈ 𝔐.sets) (h : Stable X H k)
    (ht : IsIncTuple (k + 1 + 1) H t) :
    p ∈ Approx X t ↔ p < znth t 0 ∧ WitnessedBelow (limitSet X H k) (znth t 1) p := by
  obtain ⟨u, hu, hul, huz⟩ := exists_seq_tail t (k + 1)
  have hu' : IsIncTuple (k + 1) H u := ⟨hu, hul, fun i hi ↦ by
    rw [huz i hi]; exact ht.2.2.1 _ (by simpa using hi), fun i hi j hj ↦ by
    rw [huz i hi, huz j (hj.trans hi)]
    exact ht.2.2.2 _ (by simpa using hi) _ (by simpa using hj)⟩
  have hu0 : znth u 0 = znth t 1 := by simpa using huz 0 (by simp)
  rw [mem_approx_succ hX ht.2.1 hul huz]
  exact and_congr_right fun _ ↦ WitnessedBelow.congr fun i hi ↦
    (mem_limitSet_iff hX h hu' (hu0 ▸ hi)).symm

/-- **Approximations with a large second entry are correct.** If the approximations of order `k` are
stable with union `Z`, then for every `x` there is a bound `u` such that the approximation from
every sequence `⟨x, t₁, …, t_{k+1}⟩` in `H` with `t₁ > u` consists of the elements of `Z′` below
`x`.

Proof: for every `p ∈ Z′`, the membership of `p` in `Z′` is witnessed below some number. By
bounding, one number `u` suffices for all `p < x`. -/
private lemma exists_approx_eq_jump (hX : X ∈ 𝔐.sets) (hH : H ∈ 𝔐.sets) (h : Stable X H k)
    (x : 𝔐.N) : ∃ u, ∀ t, IsIncTuple (k + 1 + 1) H t → znth t 0 = x → u < znth t 1 →
      ∀ p, p ∈ Approx X t ↔ p < x ∧ p ∈ jump (limitSet X H k) := by
  have hL : limitSet X H k ∈ 𝔐.sets := by
    have := approx_definable hX
    unfold limitSet IsIncTuple
    exact ACA₀.setOf_mem
  have := witnessedBelow_definable hL
  have := jump_definable hL
  obtain ⟨u, hu⟩ := ACA₀.bounding (a := x)
    (R := fun p b ↦ p ∈ jump (limitSet X H k) → WitnessedBelow (limitSet X H k) b p) fun p _ ↦ by
      by_cases hp : p ∈ jump (limitSet X H k)
      · exact (mem_jump_iff_witnessedBelow.1 hp).imp fun b hb _ ↦ hb
      · exact ⟨0, fun h ↦ (hp h).elim⟩
  refine ⟨u, fun t ht ht0 ht1 p ↦ ?_⟩
  rw [mem_approx_iff_witnessedBelow hX h ht, ht0]
  refine and_congr_right fun hp ↦ ⟨fun h ↦ mem_jump_iff_witnessedBelow.2 ⟨_, h⟩, fun hj ↦ ?_⟩
  obtain ⟨b, hbu, hb⟩ := hu p hp
  exact (hb hj).mono (hbu.trans ht1).le

/-- The union of the approximations of order `0` is `X`. -/
private lemma limitSet_zero (hX : X ∈ 𝔐.sets) (hinf : IsInfinite H) : limitSet X H 0 = X := by
  ext p
  constructor
  · rintro ⟨t, ht, hp⟩
    exact ((mem_approx_single hX (by simpa using ht.2.1)).1 hp).2
  · intro hp
    obtain ⟨x, hx, hpx⟩ := hinf p
    obtain ⟨ht, h0⟩ := isIncTuple_singleton hx
    exact ⟨_, by simpa using ht, (mem_approx_single hX ht.2.1).2 ⟨by rwa [h0], hp⟩⟩

/-- **The limits are the iterated jumps**: if the approximations of order `k` are stable, the union
of those of order `k + 1` is the jump of the union of those of order `k`. -/
private lemma limitSet_succ (hX : X ∈ 𝔐.sets) (hH : H ∈ 𝔐.sets) (hinf : IsInfinite H)
    (h : Stable X H k) : limitSet X H (k + 1) = jump (limitSet X H k) := by
  ext p
  constructor
  · rintro ⟨t, ht, hp⟩
    exact mem_jump_iff_witnessedBelow.2 ⟨_, ((mem_approx_iff_witnessedBelow hX h ht).1 hp).2⟩
  · intro hp
    obtain ⟨x, hx, hpx⟩ := hinf p
    obtain ⟨u, hu⟩ := exists_approx_eq_jump hX hH h x
    obtain ⟨hx1, hx0⟩ := isIncTuple_singleton hx
    obtain ⟨t, ht, ht0, htu⟩ := ACA₀.exists_isIncTuple_extend hH hinf hx1 (n := k + 1 + 1)
      (by simp) u
    exact ⟨t, ht, (hu t ht ((ht0 0 (by simp)).trans hx0) (htu 1 (by simp) le_rfl) p).2 ⟨hpx, hp⟩⟩

end Limit

/-! ## The coloring -/

section Coloring

section Definitions

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `t` is the subsequence `⟨s₀, s_{o+1}, …, s_{o+k}⟩` of `s`. The coloring uses it for `o = 0` and
for `o = n`. -/
private def IsPick (o k s t : 𝔐.N) : Prop :=
  Seq t ∧ lh t = k + 1 ∧ znth t 0 = znth s 0 ∧ ∀ i < k, znth t (i + 1) = znth s (o + i + 1)

/-- The tuple `s = ⟨s₀, s₁, …, sₙ, t₁, …, tₙ⟩` *agrees at order `k`*: the sequences
`⟨s₀, s₁, …, s_k⟩` and `⟨s₀, t₁, …, t_k⟩` give the same approximation. -/
private def Agree (X : Set 𝔐.N) (n k s : 𝔐.N) : Prop :=
  ∀ t t', IsPick 0 k s t → IsPick n k s t' → ∀ p, p ∈ Approx X t ↔ p ∈ Approx X t'

/-- A subsequence of an increasing sequence in `H` is an increasing sequence in `H`. -/
private lemma IsPick.isIncTuple {H : Set 𝔐.N} {N o k s t : 𝔐.N} (h : IsPick o k s t)
    (hs : IsIncTuple N H s) (hN : o + k + 1 ≤ N) : IsIncTuple (k + 1) H t := by
  have hlt {i} (hi : i < k) : o + i + 1 < N :=
    (add_lt_add_left (add_lt_add_right hi o) 1).trans_le hN
  have h0 : 0 < N := (by simp : (0 : 𝔐.N) < o + k + 1).trans_le hN
  refine ⟨h.1, h.2.1, fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
  · rcases eq_zero_or_pos i with rfl | hi0
    · rw [h.2.2.1]; exact hs.2.2.1 0 h0
    · obtain ⟨i, rfl⟩ := eq_succ_of_pos hi0
      have hi := lt_of_add_lt_add_right hi
      rw [h.2.2.2 i hi]; exact hs.2.2.1 _ (hlt hi)
  · obtain ⟨i, rfl⟩ := eq_succ_of_pos (zero_le.trans_lt hj)
    have hi := lt_of_add_lt_add_right hi
    rw [h.2.2.2 i hi]
    rcases eq_zero_or_pos j with rfl | hj0
    · rw [h.2.2.1]; exact hs.2.2.2 _ (hlt hi) 0 (by simp)
    · obtain ⟨j, rfl⟩ := eq_succ_of_pos hj0
      have hj := lt_of_add_lt_add_right hj
      rw [h.2.2.2 j (hj.trans hi)]
      exact hs.2.2.2 _ (hlt hi) _ (add_lt_add_left (add_lt_add_right hj o) 1)

end Definitions

variable [ACA₀ 𝔐] {X H : Set 𝔐.N} {n k : 𝔐.N}

private lemma exists_isPick (o k s : 𝔐.N) : ∃ t, IsPick o k s t := by
  obtain ⟨u, -, hul, huz⟩ := RCA₀.exists_seq (f := fun i ↦ znth s (o + i + 1)) k
  obtain ⟨t, ht, htl, ht0, htz⟩ := RCA₀.exists_seq_prepend (znth s 0) u
  exact ⟨t, ht, by rw [htl, hul], ht0, fun i hi ↦ (htz i (hul ▸ hi)).trans (huz i hi)⟩

/-- **The coloring**: `c s` is the least `k ≤ n` such that `s` does not agree at order `k`, and
`n + 1` if there is none. -/
private lemma exists_agree_coloring (hX : X ∈ 𝔐.sets) (n : 𝔐.N) :
    ∃ c ∈ 𝔐.funs, (∀ s, c s < n + 1 + 1) ∧ (∀ s, ∀ j < c s, Agree X n j s) ∧
      ∀ s, c s ≤ n → ¬Agree X n (c s) s := by
  have hAd : 𝔐.DefinableRel .arith (Agree X n) := by
    have := approx_definable hX
    unfold Agree IsPick
    rm_definability
  have hex (s : 𝔐.N) : ∃ k, (k = n + 1 ∨ ¬Agree X n k s) ∧
      ∀ j < k, ¬(j = n + 1 ∨ ¬Agree X n j s) :=
    ACA₀.least_number (P := fun k ↦ k = n + 1 ∨ ¬Agree X n k s) (.inl rfl) (by rm_definability)
  choose c hc hcmin using hex
  refine ⟨c, RCA₀.fun_mem (RCA₀.definableFn_of_least hc hcmin
      (ACA₀.deltaDefinable (by rm_definability)).1),
    fun s ↦ lt_succ_iff_le.2 (not_lt.1 fun h ↦ hcmin s _ h (.inl rfl)),
    fun s j hj ↦ not_not.1 fun h ↦ hcmin s j hj (.inr h), fun s hs ↦ (hc s).resolve_left fun h ↦ ?_⟩
  exact absurd hs (by rw [h]; simp)

/-- Let the approximations of order `k` be stable with union `Z`, and let `x` be a number. There is
a bound `u` such that for every sequence `s = ⟨x, s₁, …, sₙ, t₁, …, tₙ⟩` in `H`:

* if `t₁ > u`, the approximation from `⟨x, t₁, …, t_{k+1}⟩` consists of the elements of `Z′` below
  `x`;
* if `s₁ > u`, then `s` agrees at order `k + 1`, because `t₁ > s₁` and the approximation from
  `⟨x, s₁, …, s_{k+1}⟩` is the same set. -/
private lemma exists_agree (hX : X ∈ 𝔐.sets) (hH : H ∈ 𝔐.sets) (h : Stable X H k)
    (hk : k + 1 ≤ n) (x : 𝔐.N) : ∃ u, ∀ s, IsIncTuple (n + n + 1) H s → znth s 0 = x →
      (u < znth s 1 → Agree X n (k + 1) s) ∧ (u < znth s (n + 1) → ∀ t, IsPick n (k + 1) s t →
        ∀ p, p ∈ Approx X t ↔ p < x ∧ p ∈ jump (limitSet X H k)) := by
  obtain ⟨u, hu⟩ := exists_approx_eq_jump hX hH h x
  have hn : 0 < n := (by simp : (0 : 𝔐.N) < k + 1).trans_le hk
  refine ⟨u, fun s hs hs0 ↦ ?_⟩
  have h1 {o : 𝔐.N} (ho : o ≤ n) {t} (ht : IsPick o (k + 1) s t) (hus : u < znth s (o + 1)) (p) :
      p ∈ Approx X t ↔ p < x ∧ p ∈ jump (limitSet X H k) :=
    hu t (ht.isIncTuple hs (add_le_add_left (add_le_add ho hk) 1)) (ht.2.2.1.trans hs0) (by
      have := ht.2.2.2 0 (by simp)
      simp only [zero_add, add_zero] at this
      rwa [this]) p
  refine ⟨fun hus t t' ht ht' p ↦ ?_, fun hus t ht ↦ h1 le_rfl ht hus⟩
  have : znth s 1 < znth s (n + 1) := hs.2.2.2 _ (by simpa using hn) 1 (by simpa using hn)
  rw [h1 zero_le ht (by simpa using hus), h1 le_rfl ht' (hus.trans this)]

/-- If the approximations of order `k` are stable and all `(2n + 1)`-tuples from `H` agree at order
`k + 1`, then the approximations of order `k + 1` are stable.

Proof: each sequence `⟨x, s₁, …, s_{k+1}⟩` in `H` extends to a tuple `⟨x, s₁, …, sₙ, t₁, …, tₙ⟩`
from `H` with `t₁` large. The tuple agrees at order `k + 1`, so the sequence gives the same
approximation as `⟨x, t₁, …, t_{k+1}⟩`. By `exists_agree`, this set depends only on `x`. -/
private lemma stable_succ (hX : X ∈ 𝔐.sets) (hH : H ∈ 𝔐.sets) (hinf : IsInfinite H)
    (h : Stable X H k) (hk : k + 1 ≤ n)
    (hA : ∀ s, IsIncTuple (n + n + 1) H s → Agree X n (k + 1) s) : Stable X H (k + 1) := by
  have hn : 0 < n := (by simp : (0 : 𝔐.N) < k + 1).trans_le hk
  have key {t : 𝔐.N} (ht : IsIncTuple (k + 1 + 1) H t) (p) :
      p ∈ Approx X t ↔ p < znth t 0 ∧ p ∈ jump (limitSet X H k) := by
    obtain ⟨u, hu⟩ := exists_agree hX hH h hk (znth t 0)
    have hkn : k + 1 + 1 ≤ n + 1 := by simpa using hk
    obtain ⟨s, hs, hst, hsu⟩ := ACA₀.exists_isIncTuple_extend hH hinf ht
      (n := n + n + 1) (hkn.trans (by simp)) u
    obtain ⟨t', ht'⟩ := exists_isPick n (k + 1) s
    have hpick : IsPick 0 (k + 1) s t := ⟨ht.1, ht.2.1, (hst 0 (by simp)).symm, fun i hi ↦ by
      rw [zero_add]; exact (hst _ (by simpa using hi)).symm⟩
    exact (hA s hs t t' hpick ht' p).trans
      ((hu s hs (hst 0 (by simp))).2 (hsu _ (by simpa using hn) hkn) t' ht' p)
  intro t t' ht ht' h0 p
  rw [key ht, key ht', h0]

/-- **Stability on a homogeneous set**: if the infinite set `H` is homogeneous for the coloring of
`exists_agree_coloring`, then the approximations of every order `k ≤ n` from sequences in `H` are
stable.

Proof: let `a` be the color of `H`. By induction on `k ≤ n`, the approximations of order `k` are
stable and `k < a`. For `k = 0`, the approximations consist of the elements of `X` below the first
entry, so they are stable and all tuples agree at order `0`. Suppose the claim for `k < n`. By
`exists_agree`, some tuple from `H` agrees at order `k + 1`, so `a ≠ k + 1`. Hence `k + 1 < a`,
which means that all tuples from `H` agree at order `k + 1`, and `stable_succ` applies. -/
private lemma stable_of_homogeneous (hX : X ∈ 𝔐.sets) (hH : H ∈ 𝔐.sets) (hinf : IsInfinite H)
    {c : 𝔐.N → 𝔐.N} (hc : ∀ s, ∀ j < c s, Agree X n j s) (hc' : ∀ s, c s ≤ n → ¬Agree X n (c s) s)
    (hhom : HomogeneousForSeqs (n + n + 1) c H) (hk : k ≤ n) : Stable X H k := by
  obtain ⟨a, ha⟩ := hhom
  obtain ⟨x, hx, -⟩ := hinf 0
  obtain ⟨hx1, hx0⟩ := isIncTuple_singleton hx
  refine (ACA₀.induction (P := fun k ↦ k ≤ n → k < a ∧ Stable X H k) (fun _ ↦ ?_)
    (fun k ih hk ↦ ?_) k (by
      have := approx_definable hX
      unfold Stable IsIncTuple
      rm_definability) hk).2
  · refine ⟨pos_iff_ne_zero.2 ?_, fun t t' ht ht' h p ↦ by
      rw [mem_approx_single hX (by simpa using ht.2.1),
        mem_approx_single hX (by simpa using ht'.2.1), h]⟩
    rintro rfl
    obtain ⟨s, hs, -⟩ := ACA₀.exists_isIncTuple_extend hH hinf hx1 (n := n + n + 1) (by simp) 0
    refine hc' s (by simp [ha s hs]) ?_
    rw [ha s hs]
    intro t t' ht ht' p
    rw [mem_approx_single hX (by simpa using ht.2.1),
      mem_approx_single hX (by simpa using ht'.2.1), ht.2.2.1, ht'.2.2.1]
  · obtain ⟨hka, hS⟩ := ih (succ_le_iff_lt.1 hk).le
    have hka' : k + 1 < a := by
      refine (succ_le_iff_lt.2 hka).lt_of_ne fun h ↦ ?_
      obtain ⟨u, hu⟩ := exists_agree hX hH hS hk x
      obtain ⟨s, hs, hs0, hsu⟩ := ACA₀.exists_isIncTuple_extend hH hinf hx1 (n := n + n + 1)
        (by simp) u
      have hn : 0 < n := (by simp : (0 : 𝔐.N) < k + 1).trans_le hk
      have := (hu s hs ((hs0 0 (by simp)).trans hx0)).1 (hsu 1 (by simpa using hn) le_rfl)
      rw [h, ← ha s hs] at this
      exact hc' s (by rwa [ha s hs, ← h]) this
    exact ⟨hka', stable_succ hX hH hinf hS hk fun s hs ↦ hc s _ (ha s hs ▸ hka')⟩

end Coloring

/-! ## The equivalence -/

/-- **`RT` gives the iterated jumps**, in `ACA₀` ([Hirschfeldt2014], Theorem 6.27, one direction):
for every set `X` and every number `n` of the model, some set has the columns `X, X′, …, X⁽ⁿ⁾`.

Proof: an increasing sequence `⟨s₀, …, s_k⟩` gives an approximation to the `k`-th jump of `X` below
`s₀`. A coloring of `(2n + 1)`-tuples compares, for `k ≤ n`, two such approximations with the same
first entry (`exists_agree_coloring`). Let `H` be an infinite homogeneous set. The approximations
from sequences in `H` depend only on `s₀` (`stable_of_homogeneous`), so their unions for
`k = 0, …, n` are the jumps `X, X′, …, X⁽ⁿ⁾` (`limitSet_zero`, `limitSet_succ`). -/
theorem RTAll.exists_isJumpSeq [ACA₀ 𝔐] (hRT : RTAll 𝔐) {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets)
    (n : 𝔐.N) : ∃ Y ∈ 𝔐.sets, IsJumpSeq n X Y := by
  obtain ⟨c, hc, hcn, hcA, hcA'⟩ := exists_agree_coloring hX n
  obtain ⟨H, hH, hinf, hhom⟩ := hRT (n + n + 1) (n + 1 + 1) c hc fun s _ ↦ hcn s
  refine ⟨{q | π₂ q ∈ limitSet X H (π₁ q)}, ?_, ?_, fun k hk ↦ ?_⟩
  · have := approx_definable hX
    unfold limitSet IsIncTuple
    simp only [Set.mem_ofPred_eq]
    exact ACA₀.setOf_mem
  · ext p
    simp [limitSet_zero hX hinf]
  · have hcol (j) : column {q | π₂ q ∈ limitSet X H (π₁ q)} j = limitSet X H j := by ext p; simp
    rw [hcol, hcol]
    exact limitSet_succ hX hH hinf (stable_of_homogeneous hX hH hinf hcA hcA' hhom hk.le)

/-- **`RT ↔ ACA₀′` over `RCA₀`** ([Hirschfeldt2014], Theorem 6.27): Ramsey's theorem for all
exponents and all numbers of colors of the model holds iff the first `n` Turing jumps of every set
exist, for every number `n` of the model. -/
theorem RCA₀.rtAll_iff_aca₀Prime [RCA₀ 𝔐] : RTAll 𝔐 ↔ ACA₀Prime 𝔐 := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ACA₀Prime.rtAll⟩
  have : ACA₀ 𝔐 := (aca₀_iff 𝔐).2 ⟨inferInstance, h.aca⟩
  exact ⟨fun X hX n ↦ h.exists_isJumpSeq hX n⟩

/-- `RT` implies `ACA₀′`, as a `⊨ₛ` statement. -/
theorem rtAll_entails_aca₀Prime : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RTAll 𝔐) ⊨ₛ ACA₀Prime :=
  fun _ ⟨_, h⟩ ↦ RCA₀.rtAll_iff_aca₀Prime.1 h

end ReverseMath
