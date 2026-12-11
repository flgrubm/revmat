module

public import ReverseMath.Numbers.SlowRealSup
public import ReverseMath.Principles.Cohesiveness
public import ReverseMath.Principles.RamseyBounding
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Bolzano–Weierstrass theorem for reals without a rate

For reals **without a rate** ([`Numbers.SlowReal`](##ReverseMath.Numbers.SlowReal)), the
Bolzano–Weierstrass theorem, every bounded sequence of reals has a convergent subsequence, is
equivalent over [`RCA₀`](##ReverseMath.RCA₀) to the conjunction of the cohesive principle
[`COH`](##ReverseMath.COH) and the bounding scheme `BΣ⁰₂` ([Kreuzer2011];
[FreundPischkeUftring2026], Theorem 7.9). For the reals **with a rate** it is equivalent to
arithmetical comprehension ([`Principles.Analysis`](##ReverseMath.Principles.Analysis)).

* `COH` says that every sequence of sets `R₀, R₁, …` has an infinite *cohesive* set `C`: for each
  `i`, all but finitely many elements of `C` are in `Rᵢ`, or all but finitely many are outside `Rᵢ`.
* `BΣ⁰₂` says that if every `j < a` has an `m` with `θ(j, m)`, for a `Σ⁰₂` formula `θ`, then one
  bound on `m` works for all `j < a`.

The theorem is weaker without a rate. Ramsey's theorem for pairs `RT²₂` implies it
(`RT2.slowBolzanoWeierstrass`), and by a theorem of Seetapun `RT²₂` does not imply `ACA` over `RCA₀`
([Hirschfeldt2014], Corollary 6.54); Seetapun's theorem is not formalized here. Unlike monotone
convergence ([`Numbers.SlowRealSup`](##ReverseMath.Numbers.SlowRealSup)), the theorem is still not
provable in `RCA₀`: even `WKL₀` does not prove `COH`
([`not_wkl₀_entails_coh`](##ReverseMath.not_wkl₀_entails_coh)).

## Main definitions

* `SlowBolzanoWeierstrass 𝔐`: the theorem for sequences of reals without a rate.
* `RatCauchySubsequence 𝔐`: every bounded sequence of rationals has a Cauchy subsequence.

## Main results

* `RCA₀.slowBolzanoWeierstrass_iff`: `SlowBolzanoWeierstrass` is equivalent to `COH` and `BΣ⁰₂`.
* `RCA₀.ratCauchySubsequence_iff`: so is `RatCauchySubsequence` ([FreundPischkeUftring2026], Lemma
  5.13).
* `RT2.slowBolzanoWeierstrass`: Ramsey's theorem for pairs and two colors implies
  `SlowBolzanoWeierstrass`.
* `RCA₀.exists_cauchy_of_accumulation`: a sequence of rationals with an accumulation point has a
  Cauchy subsequence.

## Implementation notes

The proof goes through `RatCauchySubsequence`, the statement about rationals.

* **Reals to rationals.** Let `x_(n,i)` be the `i`-th rational of `x_n`. The rows of a sequence of
  reals are uniformly Cauchy, so `x_(n,n)` is close to `x_n` for large `n`. A Cauchy subsequence of
  the rationals `x_(n,n)` is a real without a rate, and the same subsequence of the `x_n` converges
  to it.
* **`COH` and `BΣ⁰₂` to Cauchy subsequences.** Let `|q_n| ≤ B`. For each `k`, the levels
  `-B + j 2⁻ᵏ` divide the interval from `-B` to `B` into finitely many pieces of length at most
  `2⁻ᵏ`. A set that is cohesive for the sets `{n | q_n ≥ -B + j 2⁻ᵏ}` gives a subsequence that
  eventually stays on one side of each level. The index from which on it does so depends on the
  level; `BΣ⁰₂` provides one index for the finitely many levels with a given `k`. From there on the
  subsequence stays in one piece, so it varies by less than `2⁻ᵏ`.
* **Cauchy subsequences to `COH`.** For sets `R₀, R₁, …` let `q_n = ∑_{i ≤ n, n ∈ R_i} 4⁻ⁱ`. In base
  `4`, the digits of `q_n` are `0` and `1`, and for `i ≤ n` the `i`-th one says whether `n ∈ R_i`.
  Since the digits `2` and `3` do not occur, two such numbers that are close have the same first
  digits. So along a Cauchy subsequence every digit is eventually constant, and the indices `n` of
  the subsequence form a cohesive set.
* **Cauchy subsequences to `BΣ⁰₂`.** A coloring of the numbers with `k` colors is a bounded sequence
  of natural numbers. A Cauchy subsequence of it is eventually constant, since different natural
  numbers are at least `1` apart. So every such coloring has an infinite set of one color, and for
  all `k` together this is equivalent to `BΣ⁰₂` (Hirst's theorem,
  [`RCA₀.rt1_all_iff_bSigma0_two`](##ReverseMath.RCA₀.rt1_all_iff_bSigma0_two)).

## See also

* [`Principles.BolzanoWeierstrass`](##ReverseMath.Principles.BolzanoWeierstrass): the theorem for
  reals with a rate.
* [`Principles.Cohesiveness`](##ReverseMath.Principles.Cohesiveness): `COH` from Ramsey's theorem
  for pairs.

## References

* [FreundPischkeUftring2026]
* [Hirschfeldt2014]
* [Kreuzer2011]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

section Principles

variable (𝔐 : Model.{u}) [RCA₀ 𝔐]

/-- The Bolzano–Weierstrass theorem for reals **without a rate**: every bounded sequence of reals of
the model has a convergent subsequence, given by a strictly increasing function of the model. -/
def SlowBolzanoWeierstrass : Prop := ∀ x : SlowRealSeq 𝔐, x.Bounded →
  ∃ g : 𝔐.N → 𝔐.N, ∃ hg : g ∈ 𝔐.funs, StrictMono g ∧ ∃ L, (x.comp g hg).Converges L

/-- Every bounded sequence of rationals of the model has a Cauchy subsequence, given by a strictly
increasing function of the model. No rate of convergence is asked for. -/
def RatCauchySubsequence : Prop := ∀ q ∈ 𝔐.funs, ∀ hv : ∀ n, qValid (q n),
  SeqBdd (fun n ↦ QCode.mk (q n) (hv n)) →
  ∃ g ∈ 𝔐.funs, StrictMono g ∧ SeqCauchy fun n ↦ QCode.mk (q (g n)) (hv (g n))

end Principles

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### From reals to rationals and back -/

/-- The rationals `x_(n,n)` of a bounded sequence of reals are bounded: from some `N` on they are
within `1` of the reals `x_n`, and the finitely many rationals before `N` have a bound. -/
lemma SlowRealSeq.Bounded.seqBdd_diag {x : SlowRealSeq 𝔐} (h : x.Bounded) :
    SeqBdd fun n ↦ x.val n n := by
  obtain ⟨b, hb⟩ := SlowRealSeq.bounded_iff.1 h
  obtain ⟨N, hN⟩ := x.exists_abs_row_sub_le (ε := 1) one_pos
  obtain ⟨B, hB⟩ : ∃ B : 𝔐.N, ∀ n < N, |x.val n n| ≤ QCode.ofV B := by
    have := x.mem_funs
    exact RCA₀.exists_forall_lt_abs_le (f := fun n ↦ x.seq ⟪n, n⟫) RCA₀.fun_mem
      (fun n ↦ x.valid n n) N
  refine ⟨max (QCode.ofV B) (QCode.ofV b + 1), fun n ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hB n hn).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have h₁ := abs_le.1 (hN n n hn)
    have h₂ := abs_le.1 (hb n)
    rw [SlowRealQuot.ofV_apply] at h₂
    rw [abs_le, ← SlowRealQuot.ofQ_le_ofQ (𝔐 := 𝔐), ← SlowRealQuot.ofQ_le_ofQ (𝔐 := 𝔐), map_neg,
      map_add]
    exact ⟨by linarith [h₁.2, h₂.1], by linarith [h₁.1, h₂.2]⟩

/-- Bolzano–Weierstrass for reals follows from the statement for rationals: if `x_(g n, g n)` is a
Cauchy subsequence of the rationals `x_(n,n)`, then it represents the limit of `x_(g n)`
(`SlowRealSeq.converges_of_val_eq`). -/
theorem RatCauchySubsequence.slowBolzanoWeierstrass (h : RatCauchySubsequence 𝔐) :
    SlowBolzanoWeierstrass 𝔐 := by
  intro x hb
  have := x.mem_funs
  obtain ⟨g, hg, hmono, hC⟩ := h (fun n ↦ x.seq ⟪n, n⟫) RCA₀.fun_mem (fun n ↦ x.valid n n)
    hb.seqBdd_diag
  let L : SlowReal 𝔐 :=
    { seq := fun n ↦ x.seq ⟪g n, g n⟫
      valid := fun n ↦ x.valid _ _
      mem_funs := by
        have := hg
        exact RCA₀.fun_mem
      cauchy := hC }
  refine ⟨g, hg, hmono, L, SlowRealSeq.converges_of_val_eq (f := g)
    (fun M ↦ ⟨M, fun n hn ↦ hn.trans (RCA₀.le_apply_of_strictMono hg hmono n)⟩) fun n ↦ ?_⟩
  rw [SlowRealSeq.val_comp]
  rfl

/-- The statement for rationals follows from Bolzano–Weierstrass for reals, applied to constant
reals: a convergent sequence is Cauchy. -/
theorem SlowBolzanoWeierstrass.ratCauchySubsequence (h : SlowBolzanoWeierstrass 𝔐) :
    RatCauchySubsequence 𝔐 := by
  intro q hq hv hb
  obtain ⟨B, hB⟩ := hb
  obtain ⟨b, hb⟩ := QCode.exists_ofV_lt B
  obtain ⟨g, hg, hmono, L, hL⟩ := h (SlowRealSeq.ofRat q hq hv) <| SlowRealSeq.bounded_iff.2
    ⟨b, fun n ↦ by
      rw [SlowRealSeq.mk_row_ofRat, ← SlowRealQuot.mk_ofQ, ← SlowRealQuot.mk_abs]
      exact SlowRealQuot.mk_le_ofQ_of_eventually 0 fun i _ ↦ by simpa using (hB n).trans hb.le⟩
  refine ⟨g, hg, hmono, ?_⟩
  simpa only [SlowRealSeq.val_comp, SlowRealSeq.val_ofRat] using hL.cauchy.seqCauchy_diag

/-- It is enough to find Cauchy subsequences of sequences of rationals in `[0, 1]`: if `|q_n| ≤ b`,
with `b > 0`, apply this to the rationals `(q_n + b) / (2 b)`. -/
theorem RatCauchySubsequence.of_unit (h : ∀ q ∈ 𝔐.funs, ∀ hv : ∀ n, qValid (q n),
    (∀ n, 0 ≤ QCode.mk (q n) (hv n) ∧ QCode.mk (q n) (hv n) ≤ 1) →
    ∃ g ∈ 𝔐.funs, StrictMono g ∧ SeqCauchy fun n ↦ QCode.mk (q (g n)) (hv (g n))) :
    RatCauchySubsequence 𝔐 := by
  intro q hq hv ⟨B, hB⟩
  set b : QCode 𝔐.N := max B 1
  have hb : 0 < b := one_pos.trans_le (le_max_right _ _)
  set c : QCode 𝔐.N := (2 * b)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hcb : c * (2 * b) = 1 := _root_.inv_mul_cancel₀ (by positivity)
  have hv' (n : 𝔐.N) : qValid (qMul c.rep (qAdd (q n) b.rep)) :=
    qValid_qMul c.valid_rep (qValid_qAdd (hv n) b.valid_rep)
  have hval (n : 𝔐.N) : QCode.mk _ (hv' n) = c * (QCode.mk (q n) (hv n) + b) := by
    rw [QCode.mk_qMul c.valid_rep (qValid_qAdd (hv n) b.valid_rep),
      QCode.mk_qAdd (hv n) b.valid_rep, QCode.mk_rep, QCode.mk_rep]
  obtain ⟨g, hg, hmono, hC⟩ := h (fun n ↦ qMul c.rep (qAdd (q n) b.rep)) RCA₀.fun_mem hv'
    fun n ↦ by
      have hn := abs_le.1 ((hB n).trans (le_max_left B 1))
      rw [hval]
      refine ⟨mul_nonneg hc0.le (by linarith [hn.1]), hcb ▸ ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith [hn.2]) hc0.le
  refine ⟨g, hg, hmono, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hC (c * ε) (by positivity)
  refine ⟨N, fun i j hi hj ↦ ?_⟩
  have := hN i j hi hj
  beta_reduce at this
  rw [hval, hval, ← _root_.mul_sub, add_sub_add_right_eq_sub, abs_mul, abs_of_pos hc0] at this
  exact lt_of_mul_lt_mul_left this hc0.le

/-- The code `⟪k, n⟫` of a pair with `|q_n - x_j| < 2⁻ᵏ` for some `j` with `k ≤ j ≤ n`. -/
private def NearSeq (q x : 𝔐.N → 𝔐.N) (p : 𝔐.N) : Prop :=
  ∃ j ≤ π₂ p, π₁ p ≤ j ∧ qLt (qAbs (qSub (q (π₂ p)) (x j))) (qInvPow2 (π₁ p))

private lemma nearSeq_pair {q x : 𝔐.N → 𝔐.N} (hq : ∀ n, qValid (q n)) (hx : ∀ n, qValid (x n))
    {k n : 𝔐.N} : NearSeq q x ⟪k, n⟫ ↔
      ∃ j ≤ n, k ≤ j ∧ |QCode.mk (q n) (hq n) - QCode.mk (x j) (hx j)| < QCode.twoInvPow k := by
  unfold NearSeq
  simp only [pi₁_pair, pi₂_pair]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← QCode.mk_qSub (hq n) (hx j), ← QCode.mk_qAbs (qValid_qSub (hq n) (hx j)),
    QCode.twoInvPow, QCode.mk_lt_mk]

/-- **Accumulation points give Cauchy subsequences.** Let `q_i` be rationals and `x` a real such
that for every `N`, every ball with rational center and radius that contains `x` contains some `q_i`
with `i ≥ N`. Then some subsequence of the `q_i` is Cauchy.

For every `k` and `s` there are `i > s` and `j` with `k ≤ j ≤ i` and `|q_i - x_j| < 2⁻ᵏ`: first take
`j` such that `x_j` is close to `x`, then a ball around `x_j` that contains `x`, then `i`. The
search for these numbers gives the subsequence. -/
theorem RCA₀.exists_cauchy_of_accumulation {q : 𝔐.N → 𝔐.N} (hq : q ∈ 𝔐.funs)
    (hv : ∀ n, qValid (q n)) (x : SlowReal 𝔐)
    (hacc : ∀ N, ∀ a r : QCode 𝔐.N, |SlowRealQuot.mk x - SlowRealQuot.ofQ a| < SlowRealQuot.ofQ r →
      ∃ i, N ≤ i ∧ |QCode.mk (q i) (hv i) - a| < r) :
    ∃ g ∈ 𝔐.funs, StrictMono g ∧ SeqCauchy fun n ↦ QCode.mk (q (g n)) (hv (g n)) := by
  have := x.mem_funs
  obtain ⟨g, hg, hmono, hgW⟩ := RCA₀.exists_strictMono_mem (W := {p | NearSeq q x.seq p})
    (RCA₀.setOf_mem (by unfold NearSeq; rm_definability) (by unfold NearSeq; rm_definability))
    fun k s ↦ by
      obtain ⟨M, hM⟩ := x.exists_abs_mk_sub_ofQ_val_le (half_pos (QCode.twoInvPow_pos k))
      have hj := hM (max M k) (le_max_left _ _)
      obtain ⟨i, hi, hball⟩ := hacc (max (s + 1) (max M k)) _ (QCode.twoInvPow k)
        (hj.trans_lt (SlowRealQuot.ofQ_lt_ofQ.2 (half_lt_self (QCode.twoInvPow_pos k))))
      exact ⟨i, succ_le_iff_lt.1 ((le_max_left _ _).trans hi), (nearSeq_pair hv x.valid).2
        ⟨max M k, (le_max_right _ _).trans hi, le_max_right _ _, hball⟩⟩
  refine ⟨g, hg, hmono, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := x.cauchy_val (ε / 3) (by positivity)
  obtain ⟨k, hk⟩ := QCode.exists_twoInvPow_lt (ε := ε / 3) (by positivity)
  refine ⟨max N k, fun m n hm hn ↦ ?_⟩
  -- `q_(g m)` is close to some `x_j`, and `q_(g n)` to some `x_j'`
  obtain ⟨j, -, hj, h₁⟩ := (nearSeq_pair hv x.valid).1 (hgW m)
  obtain ⟨j', -, hj', h₂⟩ := (nearSeq_pair hv x.valid).1 (hgW n)
  have h₃ := abs_lt.1 (hN j j' (((le_max_left _ _).trans hm).trans hj)
    (((le_max_left _ _).trans hn).trans hj'))
  have h₄ := QCode.twoInvPow_antitone ((le_max_right _ _).trans hm)
  have h₅ := QCode.twoInvPow_antitone ((le_max_right _ _).trans hn)
  have h₁ := abs_lt.1 h₁
  have h₂ := abs_lt.1 h₂
  change -(ε / 3) < QCode.mk _ _ - QCode.mk _ _ ∧ QCode.mk _ _ - QCode.mk _ _ < ε / 3 at h₃
  rw [abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

/-! ### Cauchy subsequences from cohesive sets and bounding -/

/-- **A cohesive set whose elements have close values.** Let `|q_n| ≤ B`, and let `C` be an infinite
set that is cohesive for the sets `R_(k,j) = {n | q_n ≥ -B + j 2⁻ᵏ}`. Fix `k`. For every `j`, all
large elements of `C` agree on membership in `R_(k,j)`. Only the `j` up to some `J` matter, since
`-B + J 2⁻ᵏ > B`. By `BΣ⁰₂` one number `m` bounds the exceptions for all `j < J`. Two elements
`n, n' > m` of `C` are then in the same sets `R_(k,j)`, so `q_n < q_n' + 2⁻ᵏ`. -/
private lemma COH.exists_close (hcoh : COH 𝔐) (hB : BSigma0 2 𝔐) {q : 𝔐.N → 𝔐.N} (hq : q ∈ 𝔐.funs)
    (hv : ∀ n, qValid (q n)) {B : QCode 𝔐.N} (hbd : ∀ n, |QCode.mk (q n) (hv n)| ≤ B) :
    ∃ C ∈ 𝔐.sets, IsInfinite C ∧ ∀ k, ∃ m, ∀ n ∈ C, ∀ n' ∈ C, m < n → m < n' →
      QCode.mk (q n) (hv n) < QCode.mk (q n') (hv n') + QCode.twoInvPow k := by
  set a : 𝔐.N → QCode 𝔐.N := fun n ↦ QCode.mk (q n) (hv n) with ha
  -- `q_n ≥ -B + j 2⁻ᵏ`, and its code
  let R (k j n : 𝔐.N) : Prop :=
    qLe (qAdd (-B).rep (qMul (qOfZ (zNat j)) (qInvPow2 k))) (q n)
  have hR (k j n : 𝔐.N) : R k j n ↔ -B + QCode.ofV j * QCode.twoInvPow k ≤ a n := by
    have hjk := qValid_qMul (qValid_qOfZ (zNat j)) (qValid_qInvPow2 k)
    rw [show R k j n ↔ _ from (QCode.mk_le_mk
      (hx := qValid_qAdd (-B).valid_rep hjk) (hy := hv n)).symm, QCode.mk_qAdd (-B).valid_rep hjk,
      QCode.mk_qMul (qValid_qOfZ _) (qValid_qInvPow2 k), QCode.mk_qOfZ_zNat, QCode.mk_rep]
    rfl
  obtain ⟨C, hC, hinf, hcohC⟩ := hcoh {p | R (π₁ (π₁ p)) (π₂ (π₁ p)) (π₂ p)} RCA₀.setOf_mem
  have hcol (k j : 𝔐.N) : ∃ m, ∀ n n', n ∈ C → n' ∈ C → m < n → m < n' → R k j n → R k j n' := by
    rcases hcohC ⟪k, j⟫ with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨m, fun n n' _ hn' _ hmn' _ ↦ ?_⟩
      simpa [Model.column] using hm n' hn' hmn'
    · refine ⟨m, fun n n' hn _ hmn _ h ↦ absurd h ?_⟩
      simpa [Model.column] using hm n hn hmn
  refine ⟨C, hC, hinf, fun k ↦ ?_⟩
  have hp := QCode.twoInvPow_pos k
  obtain ⟨J, hJ⟩ := QCode.exists_ofV_lt (2 * B / QCode.twoInvPow k)
  rw [div_lt_iff₀ hp] at hJ
  obtain ⟨m, hm⟩ := (bSigma0_succ_iff_bPi0.1 hB)
    (fun j m ↦ ∀ n n', n ∈ C → n' ∈ C → m < n → m < n' → R k j n → R k j n')
    (by rm_definability) J fun j _ ↦ hcol k j
  refine ⟨m, fun n hn n' hn' hmn hmn' ↦ ?_⟩
  have hJ' (n j : 𝔐.N) (h : R k j n) : j < J := by
    have h₁ := (hR k j n).1 h
    have h₂ := (abs_le.1 (hbd n)).2
    exact QCode.ofV_lt_ofV.1 (lt_of_mul_lt_mul_right (by linarith) hp.le)
  obtain ⟨j, hj, hjmax⟩ := RCA₀.exists_greatest (φ := fun j ↦ R k j n) (n := J)
    ⟨0, (hR k 0 n).2 (by simpa using (abs_le.1 (hbd n)).1)⟩ (hJ' n)
  obtain ⟨m', hm', hag⟩ := hm j (hJ' n j hj)
  have h₁ := (hR k j n').1 (hag n n' hn hn' (hm'.trans hmn) (hm'.trans hmn') hj)
  have h₂ : ¬R k (j + 1) n := fun h ↦ absurd (hjmax _ h) (not_le.2 (lt_add_one j))
  rw [hR, _root_.not_le, map_add, map_one] at h₂
  linarith

/-- **`COH` and `BΣ⁰₂` give Cauchy subsequences**: the elements of the set `C` of `COH.exists_close`
in increasing order give the subsequence. -/
theorem COH.ratCauchySubsequence (hcoh : COH 𝔐) (hB : BSigma0 2 𝔐) : RatCauchySubsequence 𝔐 := by
  intro q hq hv ⟨B, hbd⟩
  obtain ⟨C, hC, hinf, hclose⟩ := hcoh.exists_close hB hq hv hbd
  obtain ⟨g, hg, hmono, hgC⟩ := RCA₀.exists_strictMono_mem (W := {p | π₂ p ∈ C}) RCA₀.setOf_mem
    fun k s ↦ by
      obtain ⟨n, hn, hsn⟩ := hinf s
      exact ⟨n, hsn, by simpa using hn⟩
  refine ⟨g, hg, hmono, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := QCode.exists_twoInvPow_lt hε
  obtain ⟨m, hm⟩ := hclose k
  have hgC (i : 𝔐.N) : g i ∈ C := by simpa using hgC i
  have hlt {i : 𝔐.N} (hi : m + 1 ≤ i) : m < g i :=
    (succ_le_iff_lt.1 hi).trans_le (RCA₀.le_apply_of_strictMono hg hmono i)
  refine ⟨m + 1, fun i j hi hj ↦ abs_lt.2 ?_⟩
  have h₁ := hm _ (hgC i) _ (hgC j) (hlt hi) (hlt hj)
  have h₂ := hm _ (hgC j) _ (hgC i) (hlt hj) (hlt hi)
  constructor <;> linarith

/-! ### The pigeonhole principle from Cauchy subsequences -/

/-- Cauchy subsequences of bounded sequences of rationals give the infinite pigeonhole principle
`RT¹_k` for every number `k` of the model: a coloring with colors below `k` is a bounded sequence of
rationals, and a Cauchy subsequence of it is eventually constant. -/
theorem RatCauchySubsequence.rt1 (h : RatCauchySubsequence 𝔐) (k : 𝔐.N) : RT1 𝔐 k := by
  intro c hc hck
  obtain ⟨g, hg, hmono, hC⟩ := h (fun n ↦ qOfZ (zNat (c n))) RCA₀.fun_mem (fun _ ↦ qValid_qOfZ _)
    ⟨QCode.ofV k, fun n ↦ by
      have h0 : (0 : QCode 𝔐.N) ≤ QCode.ofV (c n) := by
        rw [← map_zero QCode.ofV]; exact QCode.ofV_le_ofV.2 zero_le
      beta_reduce
      rw [QCode.mk_qOfZ_zNat, abs_of_nonneg h0]
      exact QCode.ofV_le_ofV.2 (hck n).le⟩
  obtain ⟨N, hN⟩ := hC 1 one_pos
  simp only [QCode.mk_qOfZ_zNat] at hN
  -- natural numbers at distance less than `1` are equal
  have hle {i j : 𝔐.N} (hi : N ≤ i) (hj : N ≤ j) : c (g i) ≤ c (g j) := by
    have h₁ := (abs_lt.1 (hN i j hi hj)).2
    refine lt_succ_iff_le.1 (QCode.ofV_lt_ofV.1 ?_)
    rw [map_add, map_one]
    linarith
  refine ⟨{n | ∃ i ≤ n, N ≤ i ∧ g i = n}, RCA₀.setOf_mem, fun m ↦ ?_, c (g N), ?_⟩
  · have hm : max N (m + 1) ≤ g (max N (m + 1)) := RCA₀.le_apply_of_strictMono hg hmono _
    exact ⟨g (max N (m + 1)), ⟨_, hm, le_max_left _ _, rfl⟩,
      (succ_le_iff_lt.1 (le_max_right N (m + 1))).trans_le hm⟩
  · rintro n ⟨i, -, hi, rfl⟩
    exact le_antisymm (hle hi le_rfl) (hle le_rfl hi)

/-! ### Cohesive sets from Cauchy subsequences -/

/-- The weights `4⁻ⁱ` satisfy `4⁻⁽ⁱ⁺¹⁾ = 4⁻ⁱ / 4`. -/
private lemma twoInvPow_double_succ (i : 𝔐.N) :
    QCode.twoInvPow (i + 1 + (i + 1)) = QCode.twoInvPow (i + i) / 4 := by
  rw [show i + 1 + (i + 1) = i + i + 1 + 1 by ring, QCode.twoInvPow_succ, QCode.twoInvPow_succ]
  ring

/-- **Digit sums** of a sequence of sets `R_i`: a function `S` of the model whose values are codes
of rationals such that `S ⟪n, l⟫` codes `∑_{i < l, n ∈ R_i} 4⁻ⁱ`. If `n ∉ R_l`, then `S ⟪n, l + 1⟫`
is the same code as `S ⟪n, l⟫`, not just the same rational. -/
private structure DigitSum (R : Set 𝔐.N) where
  /-- The codes of the sums. -/
  S : 𝔐.N → 𝔐.N
  mem : S ∈ 𝔐.funs
  valid : ∀ n l, qValid (S ⟪n, l⟫)
  zero : ∀ n, S ⟪n, 0⟫ = qOfZ (zNat 0)
  succ_of_mem : ∀ n l, ⟪l, n⟫ ∈ R → S ⟪n, l + 1⟫ = qAdd (S ⟪n, l⟫) (qInvPow2 (l + l))
  succ_of_notMem : ∀ n l, ⟪l, n⟫ ∉ R → S ⟪n, l + 1⟫ = S ⟪n, l⟫

/-- Digit sums exist, by recursion on the number of digits. -/
private lemma exists_digitSum {R : Set 𝔐.N} (hR : R ∈ 𝔐.sets) : Nonempty (DigitSum R) := by
  classical
  obtain ⟨S, hS, hS0, hSs⟩ := RCA₀.exists_rec₂ (fun _ ↦ qOfZ (zNat (0 : 𝔐.N)))
    (g := fun n l s ↦ if ⟪l, n⟫ ∈ R then qAdd s (qInvPow2 (l + l)) else s)
  refine ⟨S, hS, fun n l ↦ ?_, hS0, fun n l h ↦ by rw [hSs, ite_eq_left h],
    fun n l h ↦ by rw [hSs, ite_eq_right h]⟩
  refine RCA₀.induction (P := fun l ↦ qValid (S ⟪n, l⟫)) ?_ (fun l ih ↦ ?_) l
  · rw [hS0]; exact qValid_qOfZ _
  · rw [hSs]
    split_ifs
    · exact qValid_qAdd ih (qValid_qInvPow2 _)
    · exact ih

namespace DigitSum

variable {R : Set 𝔐.N}

/-- The rational `∑_{i < l, n ∈ R_i} 4⁻ⁱ`. -/
private noncomputable def val (D : DigitSum R) (n l : 𝔐.N) : QCode 𝔐.N :=
  QCode.mk (D.S ⟪n, l⟫) (D.valid n l)

private lemma val_zero (D : DigitSum R) (n : 𝔐.N) : D.val n 0 = 0 := by
  simp only [val, D.zero]; exact QCode.mk_qOfZ_zero

private lemma val_succ_of_mem (D : DigitSum R) {n l : 𝔐.N} (h : ⟪l, n⟫ ∈ R) :
    D.val n (l + 1) = D.val n l + QCode.twoInvPow (l + l) := by
  simp only [val, D.succ_of_mem n l h]
  exact QCode.mk_qAdd (D.valid n l) (qValid_qInvPow2 _)

private lemma val_succ_of_notMem (D : DigitSum R) {n l : 𝔐.N} (h : ⟪l, n⟫ ∉ R) :
    D.val n (l + 1) = D.val n l := by
  simp only [val, D.succ_of_notMem n l h]

/-- **The tail of a digit sum**: the digits from the `l`-th on add between `0` and `2 · 4⁻ˡ`. By
induction on their number `j`, the sum increases with `j`, and the sum plus `2 · 4⁻⁽ˡ⁺ʲ⁾`
decreases. -/
private lemma tail (D : DigitSum R) (n l j : 𝔐.N) : D.val n l ≤ D.val n (l + j) ∧
    D.val n (l + j) + 2 * QCode.twoInvPow (l + j + (l + j)) ≤
      D.val n l + 2 * QCode.twoInvPow (l + l) := by
  have hstep (m : 𝔐.N) : D.val n m ≤ D.val n (m + 1) ∧
      D.val n (m + 1) + 2 * QCode.twoInvPow (m + 1 + (m + 1)) ≤
        D.val n m + 2 * QCode.twoInvPow (m + m) := by
    have hp := QCode.twoInvPow_pos (m + m)
    rw [twoInvPow_double_succ]
    by_cases hm : ⟪m, n⟫ ∈ R
    · rw [D.val_succ_of_mem hm]; constructor <;> linarith
    · rw [D.val_succ_of_notMem hm]; constructor <;> linarith
  have := D.mem
  have hcode (j : 𝔐.N) : (D.val n l ≤ D.val n (l + j) ∧
      D.val n (l + j) + 2 * QCode.twoInvPow (l + j + (l + j)) ≤
        D.val n l + 2 * QCode.twoInvPow (l + l)) ↔
      qLe (D.S ⟪n, l⟫) (D.S ⟪n, l + j⟫) ∧
      qLe (qAdd (D.S ⟪n, l + j⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 (l + j + (l + j)))))
        (qAdd (D.S ⟪n, l⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 (l + l)))) := by
    have h2 (m : 𝔐.N) := qValid_qMul (qValid_qOfZ (zNat (2 : 𝔐.N))) (qValid_qInvPow2 (m + m))
    rw [← QCode.mk_le_mk (hx := D.valid _ _) (hy := D.valid _ _),
      ← QCode.mk_le_mk (hx := qValid_qAdd (D.valid _ _) (h2 _))
        (hy := qValid_qAdd (D.valid _ _) (h2 _)),
      QCode.mk_add_two_mul_twoInvPow, QCode.mk_add_two_mul_twoInvPow]
    rfl
  rw [hcode]
  refine RCA₀.induction (P := fun j ↦ qLe (D.S ⟪n, l⟫) (D.S ⟪n, l + j⟫) ∧
    qLe (qAdd (D.S ⟪n, l + j⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 (l + j + (l + j)))))
      (qAdd (D.S ⟪n, l⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 (l + l))))) ?_ (fun j ih ↦ ?_) j
  · rw [← hcode]; simp
  · rw [← hcode] at ih ⊢
    rw [← _root_.add_assoc]
    exact ⟨ih.1.trans (hstep _).1, (hstep _).2.trans ih.2⟩

/-- **Comparing one digit.** Let the sums of `n` and `n'` agree before the `l`-th digit. If
`n ∈ R_l` and `n' ∉ R_l`, then every longer sum of `n` exceeds every longer sum of `n'` by at least
`4⁻ˡ - 2 · 4⁻⁽ˡ⁺¹⁾ = 4⁻ˡ / 2`. -/
private lemma mem_of_lt (D : DigitSum R) {n n' l : 𝔐.N} (hn : l ≤ n) (hn' : l ≤ n')
    (heq : D.S ⟪n, l⟫ = D.S ⟪n', l⟫)
    (hlt : D.val n (n + 1) < D.val n' (n' + 1) + QCode.twoInvPow (l + l) / 2)
    (h : ⟪l, n⟫ ∈ R) : ⟪l, n'⟫ ∈ R := by
  by_contra h'
  obtain ⟨j, hj⟩ := le_iff_exists_add.1 hn
  obtain ⟨j', hj'⟩ := le_iff_exists_add.1 hn'
  have h₁ := (D.tail n (l + 1) j).1
  have h₂ := (D.tail n' (l + 1) j').2
  have h₃ := QCode.twoInvPow_pos (l + 1 + j' + (l + 1 + j'))
  have e : D.val n l = D.val n' l := by simp only [val, heq]
  rw [D.val_succ_of_mem h, _root_.add_right_comm l 1 j, ← hj] at h₁
  rw [D.val_succ_of_notMem h', twoInvPow_double_succ] at h₂
  rw [_root_.add_right_comm l 1 j', ← hj'] at h₂ h₃
  linarith

/-- **Close digit sums have the same first digits**: if `n, n' ≥ i` and the sums of the digits up to
the `n`-th and the `n'`-th differ by less than `4⁻ⁱ / 2`, then `n ∈ R_i` iff `n' ∈ R_i`. By
induction on `l ≤ i`, the sums agree before the `l`-th digit, so by `mem_of_lt` the `l`-th digits
agree. -/
private lemma mem_iff_of_abs_lt (D : DigitSum R) {n n' i : 𝔐.N} (hn : i ≤ n) (hn' : i ≤ n')
    (hlt : |D.val n (n + 1) - D.val n' (n' + 1)| < QCode.twoInvPow (i + i) / 2) :
    ⟪i, n⟫ ∈ R ↔ ⟪i, n'⟫ ∈ R := by
  have hlt := abs_lt.1 hlt
  have hdigit {l : 𝔐.N} (hl : l ≤ i) (heq : D.S ⟪n, l⟫ = D.S ⟪n', l⟫) :
      ⟪l, n⟫ ∈ R ↔ ⟪l, n'⟫ ∈ R := by
    have := QCode.twoInvPow_antitone (add_le_add hl hl)
    exact ⟨D.mem_of_lt (hl.trans hn) (hl.trans hn') heq (by linarith [hlt.2]),
      D.mem_of_lt (hl.trans hn') (hl.trans hn) heq.symm (by linarith [hlt.1])⟩
  have := D.mem
  have heq : ∀ l, l ≤ i → D.S ⟪n, l⟫ = D.S ⟪n', l⟫ := by
    refine RCA₀.induction (P := fun l ↦ l ≤ i → D.S ⟪n, l⟫ = D.S ⟪n', l⟫)
      (fun _ ↦ by rw [D.zero, D.zero]) fun l ih hl ↦ ?_
    have hl' : l ≤ i := (lt_add_one l).le.trans hl
    by_cases h : ⟪l, n⟫ ∈ R
    · rw [D.succ_of_mem n l h, D.succ_of_mem n' l ((hdigit hl' (ih hl')).1 h), ih hl']
    · rw [D.succ_of_notMem n l h, D.succ_of_notMem n' l (fun h' ↦ h ((hdigit hl' (ih hl')).2 h')),
        ih hl']
  exact hdigit le_rfl (heq i le_rfl)

/-- The digit sums lie between `0` and `2`. -/
private lemma abs_val_le (D : DigitSum R) (n l : 𝔐.N) : |D.val n l| ≤ 2 := by
  have h₁ := D.tail n 0 l
  have h₂ := QCode.twoInvPow_pos (0 + l + (0 + l))
  simp only [_root_.zero_add, QCode.twoInvPow_zero, D.val_zero] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

end DigitSum

/-- **Cauchy subsequences of bounded sequences of rationals give `COH`.** For a sequence of sets
`R_i` let `q_n = ∑_{i ≤ n, n ∈ R_i} 4⁻ⁱ`, a number between `0` and `2`. If `q_n` and `q_n'` differ
by less than `4⁻ⁱ / 2`, and `n, n' ≥ i`, then `n ∈ R_i` iff `n' ∈ R_i`
(`DigitSum.mem_iff_of_abs_lt`). For a Cauchy subsequence `q_(g m)` this holds for all large elements
of the range of `g`, which is therefore cohesive. -/
theorem RatCauchySubsequence.coh (h : RatCauchySubsequence 𝔐) : COH 𝔐 := by
  intro R hR
  obtain ⟨D⟩ := exists_digitSum hR
  have := D.mem
  obtain ⟨g, hg, hmono, hC⟩ := h (fun n ↦ D.S ⟪n, n + 1⟫) RCA₀.fun_mem (fun n ↦ D.valid _ _)
    ⟨2, fun n ↦ D.abs_val_le n (n + 1)⟩
  have hge := RCA₀.le_apply_of_strictMono hg hmono
  refine ⟨{n | ∃ m ≤ n, g m = n}, RCA₀.setOf_mem, fun m ↦ ⟨g (m + 1), ⟨m + 1, hge _, rfl⟩,
    (lt_add_one m).trans_le (hge _)⟩, fun i ↦ ?_⟩
  obtain ⟨N, hN⟩ := hC (QCode.twoInvPow (i + i) / 2)
    (by have := QCode.twoInvPow_pos (i + i); positivity)
  -- beyond `g M`, all elements of the range agree with `g M` on membership in `R_i`
  set M := max N i with hM
  have hall (n : 𝔐.N) (hn : ∃ m ≤ n, g m = n) (hlt : g M < n) : ⟪i, n⟫ ∈ R ↔ ⟪i, g M⟫ ∈ R := by
    obtain ⟨m, -, rfl⟩ := hn
    have hm : M ≤ m := (hmono.lt_iff_lt.1 hlt).le
    exact D.mem_iff_of_abs_lt ((le_max_right N i).trans (hm.trans (hge m)))
      ((le_max_right N i).trans (hge M)) (hN m M ((le_max_left N i).trans hm) (le_max_left N i))
  by_cases hi : ⟪i, g M⟫ ∈ R
  · exact .inl ⟨g M, fun n hn hlt ↦ (hall n hn hlt).2 hi⟩
  · exact .inr ⟨g M, fun n hn hlt h' ↦ hi ((hall n hn hlt).1 h')⟩

/-! ### The equivalences -/

namespace RCA₀

/-- **Every bounded sequence of rationals has a Cauchy subsequence iff `COH` and `BΣ⁰₂` hold**, over
`RCA₀` ([Kreuzer2011]; [FreundPischkeUftring2026], Lemma 5.13). -/
theorem ratCauchySubsequence_iff : RatCauchySubsequence 𝔐 ↔ COH 𝔐 ∧ BSigma0 2 𝔐 :=
  ⟨fun h ↦ ⟨h.coh, RT1.bSigma0_two h.rt1⟩, fun h ↦ h.1.ratCauchySubsequence h.2⟩

/-- **The Bolzano–Weierstrass theorem for reals without a rate is equivalent to `COH` and `BΣ⁰₂`**,
over `RCA₀` ([Kreuzer2011]; [FreundPischkeUftring2026], Theorem 7.9). -/
theorem slowBolzanoWeierstrass_iff : SlowBolzanoWeierstrass 𝔐 ↔ COH 𝔐 ∧ BSigma0 2 𝔐 :=
  ⟨fun h ↦ ratCauchySubsequence_iff.1 h.ratCauchySubsequence,
    fun h ↦ (ratCauchySubsequence_iff.2 h).slowBolzanoWeierstrass⟩

end RCA₀

/-- Ramsey's theorem for pairs and two colors implies the Bolzano–Weierstrass theorem for reals
without a rate, as it implies `COH` and `BΣ⁰₂`. -/
theorem RT2.slowBolzanoWeierstrass (h : RT2 𝔐 2) : SlowBolzanoWeierstrass 𝔐 :=
  RCA₀.slowBolzanoWeierstrass_iff.2 ⟨h.coh, h.bSigma0_two⟩

end ReverseMath
