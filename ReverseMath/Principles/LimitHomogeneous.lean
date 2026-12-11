module

public import ReverseMath.Principles.LimitHomogeneousBounding

/-!
# Limit-homogeneous sets

Over [`RCA₀`](##ReverseMath.RCA₀), the principles `SRT²₂` and `D²₂` are equivalent
([CholakJockuschSlaman2001], Lemma 7.10; [ChongLemppYang2010]).

Both principles are about *stable* colorings `c` of pairs with two colors: for each `i`, the color
`c ⟪i, j⟫` is the same for all large `j`. This color is the limit color `lim_j c ⟪i, j⟫` of `i`.

* `SRT²₂` gives an infinite *homogeneous* set: all its pairs have the same color.
* `D²₂` gives an infinite *limit-homogeneous* set: all its elements have the same limit color.

A homogeneous set for a stable coloring is limit-homogeneous, so `SRT²₂` implies `D²₂`. The proof
of the converse uses the bounding scheme `BΣ⁰₂`, which `D²₂` implies.

## Main results

* `SRT2.d2`: over `RCA₀`, `SRT²_k` implies `D²_k`.
* `D2.srt2`: over `RCA₀ + BΣ⁰₂`, `D²_k` implies `SRT²_k`.
* `RCA₀.srt2_iff_d2`: over `RCA₀`, `SRT²₂ ↔ D²₂`.

## Implementation notes

* **`D²_k + BΣ⁰₂ → SRT²_k`.** A homogeneous set is built inside a limit-homogeneous set `G` of color
  `a`, one element at a time. The next element `y` must have `c ⟪x, y⟫ = a` for all earlier elements
  `x`. Each single `x` allows all large `y`. That some `y` suits all earlier `x` at once needs a
  common bound, which `BΠ⁰₁`, equivalent to `BΣ⁰₂`, gives.
* **`BΣ⁰₂` from `D²₂`.** [CholakJockuschSlaman2001], Lemma 7.10, states `SRT²₂ ↔ D²₂` over `RCA₀`.
  Its proof uses `BΣ⁰₂` without saying so ([CholakJockuschSlaman2009]). The lemma holds as stated,
  because `D²₂` implies `BΣ⁰₂` over `RCA₀` ([ChongLemppYang2010]), proved in
  [`Principles.LimitHomogeneousBounding`](##ReverseMath.Principles.LimitHomogeneousBounding).

## See also

* [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey): `D2` and `SRT2`.
* [`Principles.LimitHomogeneousBounding`](##ReverseMath.Principles.LimitHomogeneousBounding):
  `D²₂` implies `BΣ⁰₂`.

## References

* [CholakJockuschSlaman2001]
* [CholakJockuschSlaman2009]
* [ChongLemppYang2010]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- **`SRT²_k` implies `D²_k` over `RCA₀`** ([CholakJockuschSlaman2001], Lemmas 7.10
and 7.12): a set `H` homogeneous for a stable coloring is limit-homogeneous. Every `i ∈ H` has
elements `j ∈ H` beyond the place where the color of `⟪i, j⟫` settles, so its limit color is the
color of `H`. -/
theorem SRT2.d2 {k : 𝔐.N} (h : SRT2 𝔐 k) : D2 𝔐 k := by
  intro c hc hck hst
  obtain ⟨H, hH, hinf, a, ha⟩ := h c hc hck hst
  refine ⟨H, hH, hinf, a, fun i hi ↦ ?_⟩
  obtain ⟨s, his, hs⟩ := hst i
  obtain ⟨j, hj, hsj⟩ := hinf s
  exact ⟨s, fun l hl ↦ (hs l hl).trans ((hs j hsj).symm.trans (ha i hi j hj (his.trans hsj)))⟩

/-- **The next element.** Let every element of the infinite set `G` have limit color `a`. By
`BΣ⁰₂`, for every finite sequence `t` of elements of `G` some `y ∈ G` is above all entries `x` of
`t` and has `c ⟪x, y⟫ = a`. The least such `y` is a definable function of `t`. -/
private lemma exists_next (hB : BSigma0 2 𝔐) {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) {G : Set 𝔐.N}
    (hG : G ∈ 𝔐.sets) (hinf : IsInfinite G) {a : 𝔐.N}
    (ha : ∀ i ∈ G, ∃ s, ∀ j, s < j → c ⟪i, j⟫ = a) :
    ∃ μ ∈ 𝔐.funs, ∀ t, (∀ b < lh t, znth t b ∈ G) →
      μ t ∈ G ∧ ∀ b < lh t, znth t b < μ t ∧ c ⟪znth t b, μ t⟫ = a := by
  have hex (t : 𝔐.N) : ∃ y, (∀ b < lh t, znth t b ∈ G) →
      y ∈ G ∧ ∀ b < lh t, znth t b < y ∧ c ⟪znth t b, y⟫ = a := by
    by_cases ht : ∀ b < lh t, znth t b ∈ G
    · obtain ⟨m, hm⟩ := bSigma0_succ_iff_bPi0.1 hB
        (fun b s ↦ znth t b < s ∧ ∀ j, s < j → c ⟪znth t b, j⟫ = a) (by rm_definability) (lh t)
        fun b hb ↦ by
          obtain ⟨s, hs⟩ := ha _ (ht b hb)
          exact ⟨s + znth t b + 1, lt_succ_iff_le.2 le_add_self, fun j hj ↦
            hs j ((le_self_add.trans_lt (lt_add_one _)).trans hj)⟩
      obtain ⟨y, hy, hmy⟩ := hinf m
      refine ⟨y, fun _ ↦ ⟨hy, fun b hb ↦ ?_⟩⟩
      obtain ⟨s, hs, hbs, hsc⟩ := hm b hb
      exact ⟨hbs.trans (hs.trans hmy), hsc y (hs.trans hmy)⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  have hleast (t : 𝔐.N) := RCA₀.least_number (P := fun y ↦ (∀ b < lh t, znth t b ∈ G) →
    y ∈ G ∧ ∀ b < lh t, znth t b < y ∧ c ⟪znth t b, y⟫ = a) (hex t).choose_spec
  choose μ hμ hμmin using hleast
  exact ⟨μ, RCA₀.fun_mem (RCA₀.definableFn_of_least (P := fun t y ↦
    (∀ b < lh t, znth t b ∈ G) → y ∈ G ∧ ∀ b < lh t, znth t b < y ∧ c ⟪znth t b, y⟫ = a)
      hμ hμmin), hμ⟩

/-- **The homogeneous sequence.** Primitive recursion on the function `μ` of `exists_next` gives a
function `f` of the model with `f m < f n` and `c ⟪f m, f n⟫ = a` for all `m < n`. The recursion
builds the sequences `S n = ⟨f 0, …, f (n - 1)⟩`, with `f n = μ (S n)`. -/
private lemma exists_homogeneous_seq {c μ : 𝔐.N → 𝔐.N} (hμ : μ ∈ 𝔐.funs) {G : Set 𝔐.N}
    (hG : G ∈ 𝔐.sets) {a : 𝔐.N} (hμG : ∀ t, (∀ b < lh t, znth t b ∈ G) →
      μ t ∈ G ∧ ∀ b < lh t, znth t b < μ t ∧ c ⟪znth t b, μ t⟫ = a) :
    ∃ f ∈ 𝔐.funs, ∀ m n, m < n → f m < f n ∧ c ⟪f m, f n⟫ = a := by
  obtain ⟨S, hS, hS0, hSs⟩ := RCA₀.primrec (∅ : 𝔐.N) (g := fun _ t ↦ t ⁀' μ t)
  -- the entries of `S n` are elements of `G`
  have hgood (n : 𝔐.N) : (Seq (S n) ∧ lh (S n) = n) ∧ ∀ b < lh (S n), znth (S n) b ∈ G := by
    refine RCA₀.induction (P := fun n ↦ (Seq (S n) ∧ lh (S n) = n) ∧
      ∀ b < lh (S n), znth (S n) b ∈ G) ?_ (fun n ⟨⟨hseq, hl⟩, hn⟩ ↦ ?_) n
    · rw [hS0]
      exact ⟨⟨seq_empty, lh_empty⟩, fun b hb ↦ absurd (lh_empty (V := 𝔐.N) ▸ hb) (not_neg b)⟩
    · rw [hSs]
      refine ⟨⟨hseq.seqCons _, by rw [hseq.lh_seqCons, hl]⟩, fun b hb ↦ ?_⟩
      rw [hseq.lh_seqCons] at hb
      rcases (lt_succ_iff_le.1 hb).lt_or_eq with hb | rfl
      · rw [hseq.znth_seqCons_of_lt hb]
        exact hn b hb
      · rw [hseq.znth_seqCons_lh]
        exact (hμG _ hn).1
  -- the `m`-th entry of `S n` is `μ (S m)`
  have hentry (n : 𝔐.N) : ∀ m < n, znth (S n) m = μ (S m) := by
    refine RCA₀.induction (P := fun n ↦ ∀ m < n, znth (S n) m = μ (S m))
      (fun m hm ↦ absurd hm (not_neg m)) (fun n ih m hm ↦ ?_) n
    obtain ⟨⟨hseq, hl⟩, -⟩ := hgood n
    rw [hSs]
    rcases (lt_succ_iff_le.1 hm).lt_or_eq with hm | rfl
    · rw [hseq.znth_seqCons_of_lt (hl.symm ▸ hm), ih m hm]
    · have := hseq.znth_seqCons_lh (x := μ (S m))
      rwa [hl] at this
  refine ⟨fun n ↦ μ (S n), RCA₀.fun_mem, fun m n hmn ↦ ?_⟩
  have := (hμG _ (hgood n).2).2 m ((hgood n).1.2.symm ▸ hmn)
  rwa [hentry n m hmn] at this

/-- **`D²_k` and `BΣ⁰₂` imply `SRT²_k` over `RCA₀`** ([CholakJockuschSlaman2001], Lemma 7.10, with
the correction of [CholakJockuschSlaman2009]). Inside a limit-homogeneous set `G` of color `a`,
choose `x₀ < x₁ < ⋯` by primitive recursion, each `xₙ` with `c ⟪xₘ, xₙ⟫ = a` for all `m < n`
(`exists_next`, `exists_homogeneous_seq`). -/
theorem D2.srt2 (hB : BSigma0 2 𝔐) {k : 𝔐.N} (h : D2 𝔐 k) : SRT2 𝔐 k := by
  intro c hc hck hst
  obtain ⟨G, hG, hinf, a, ha⟩ := h c hc hck hst
  obtain ⟨μ, hμ, hμG⟩ := exists_next hB hc hG hinf ha
  obtain ⟨f, hf, hpair⟩ := exists_homogeneous_seq hμ hG hμG
  have hmono : StrictMono f := fun _ _ hmn ↦ (hpair _ _ hmn).1
  obtain ⟨H, hH, hHinf, hmem⟩ := RCA₀.exists_image_set hf hmono RCA₀.univ_mem
    fun n ↦ ⟨n + 1, trivial, lt_add_one n⟩
  refine ⟨H, hH, hHinf, a, fun u hu v hv huv ↦ ?_⟩
  obtain ⟨m, -, rfl⟩ := (hmem u).1 hu
  obtain ⟨n, -, rfl⟩ := (hmem v).1 hv
  exact (hpair m n (hmono.lt_iff_lt.1 huv)).2

namespace RCA₀

/-- **`SRT²₂ ↔ D²₂` over `RCA₀`** ([CholakJockuschSlaman2001], Lemma 7.10; [ChongLemppYang2010]).
From right to left, `D²₂` gives the bounding scheme `BΣ⁰₂` (`D2.bSigma0_two`) that the construction
of a homogeneous set needs (`D2.srt2`). -/
theorem srt2_iff_d2 : SRT2 𝔐 2 ↔ D2 𝔐 2 := ⟨fun h ↦ h.d2, fun h ↦ h.srt2 h.bSigma0_two⟩

end RCA₀

/-- `RCA₀ + D²₂` proves `SRT²₂` (`RCA₀.srt2_iff_d2`). -/
theorem d2_entails_srt2 :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, D2 𝔐 2) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SRT2 𝔐 2 :=
  fun _ ⟨h, hd⟩ ↦ ⟨h, RCA₀.srt2_iff_d2.2 hd⟩

end ReverseMath
