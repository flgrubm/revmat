module

public import ReverseMath.Numbers.SlowRealQuot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sequences of reals without a rate

Sequences of reals without a rate ([`Numbers.SlowReal`](##ReverseMath.Numbers.SlowReal)) and their
limits, in a model of [`RCA₀`](##ReverseMath.RCA₀). The reals without a rate are complete already in
`RCA₀`: every Cauchy sequence of them converges. For the reals with a rate, the same statement
([`CauchyComplete`](##ReverseMath.CauchyComplete)) is equivalent to `ACA`.

A sequence `n ↦ x_n` is a double sequence of rationals, with `x_(n,i)` the `i`-th rational of `x_n`.
Its rows are Cauchy **uniformly in `n`**: for every `ε > 0` one `N` works for all rows
([FreundPischkeUftring2026], Definition 7.1). The limit of a Cauchy sequence is then represented by
the diagonal `x_(n,n)`. For large `n` the rational `x_(n,n)` is close to `x_n`, by uniformity, and
the `x_n` are close to each other, so the diagonal is a Cauchy sequence of rationals. A real without
a rate needs no more than that. A limit with a rate also needs, for every `k`, an index from which
on the diagonal varies by at most `2⁻ᵏ`, and the model need not contain a function that gives it.

## Main definitions

* `SlowRealSeq 𝔐`: the sequences of reals without a rate; `SlowRealSeq.row x n` is the real `x_n`.
* `SlowRealSeq.Converges x L`: `x_n → L`.
* `SlowRealSeq.Cauchy`, `Bounded`, `BoundedAbove`, `Increasing`, `Decreasing`, `IsSup`.
* `SlowRealSeq.comp x g`, `SlowRealSeq.neg x`, `SlowRealSeq.ofRat q`: the sequences `n ↦ x_(g n)`,
  `n ↦ -x_n` and `n ↦ q_n`, for a function `g` of the model and a sequence `q` of rationals.

## Main results

* `SlowRealSeq.Cauchy.exists_converges`: in `RCA₀`, every Cauchy sequence of reals converges.
* `SlowRealSeq.converges_of_val_eq`: if `f n → ∞` and the rationals `x_(n, f n)` represent a real
  `L`, then `x_n → L`.
* `SlowRealSeq.Converges.unique`: limits are unique up to equality of reals.

## Implementation notes

* Completeness in `RCA₀` depends on the uniformity. Without it, `x_(n,n)` need not be close to
  `x_n`, however large `n` is. To replace an arbitrary family of reals by equal reals that are
  uniformly Cauchy takes arithmetical comprehension ([FreundPischkeUftring2026], Remark 7.2).
  Families without the uniformity are in
  [`Principles.SlowRealBounding`](##ReverseMath.Principles.SlowRealBounding).
* The lemmas `converges_iff`, `cauchy_iff` and `bounded_iff` restate the definitions in the ordered
  field `SlowRealQuot 𝔐`, where `linarith` applies.

## See also

* [`Numbers.SlowRealSup`](##ReverseMath.Numbers.SlowRealSup): suprema and monotone convergence.
* [`Numbers.RealSeq`](##ReverseMath.Numbers.RealSeq): sequences of reals with a rate.

## References

* [FreundPischkeUftring2026]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### Sequences of reals -/

/-- A sequence `n ↦ x_n` of reals without a rate: one function `seq` of the model with `seq ⟪n, i⟫`
the `i`-th rational `x_(n,i)` of the `n`-th real. The rows are **uniformly Cauchy**: for every
rational `ε > 0` there is one `N` with `|x_(n,i) - x_(n,j)| < ε` for all `n` and all `i, j ≥ N`
([FreundPischkeUftring2026], Definition 7.1). -/
structure SlowRealSeq (𝔐 : Model.{u}) [RCA₀ 𝔐] where
  /-- The codes: `seq ⟪n, i⟫` is the code of the `i`-th rational of the `n`-th real. -/
  seq : 𝔐.N → 𝔐.N
  /-- Each code is a valid rational code. -/
  valid : ∀ n i, qValid (seq ⟪n, i⟫)
  /-- The sequence is a function of the model. -/
  mem_funs : seq ∈ 𝔐.funs
  /-- The rows are uniformly Cauchy. -/
  cauchy : ∀ ε > 0, ∃ N, ∀ n i j, N ≤ i → N ≤ j →
    |QCode.mk (seq ⟪n, i⟫) (valid n i) - QCode.mk (seq ⟪n, j⟫) (valid n j)| < ε

namespace SlowRealSeq

variable (x : SlowRealSeq 𝔐)

/-- The `n`-th real of the sequence. -/
noncomputable def row (n : 𝔐.N) : SlowReal 𝔐 where
  seq i := x.seq ⟪n, i⟫
  valid i := x.valid n i
  mem_funs := by
    have := x.mem_funs
    exact RCA₀.fun_mem
  cauchy ε hε := by
    obtain ⟨N, hN⟩ := x.cauchy ε hε
    exact ⟨N, hN n⟩

/-- The `i`-th rational of the `n`-th real. -/
noncomputable def val (n i : 𝔐.N) : QCode 𝔐.N := (x.row n).val i

/-- The rationals of the `n`-th real are those of the row. -/
@[simp] lemma row_val (n i : 𝔐.N) : (x.row n).val i = x.val n i := rfl

/-- The rows of a sequence are uniformly Cauchy. -/
lemma cauchy_val {ε : QCode 𝔐.N} (hε : 0 < ε) :
    ∃ N, ∀ n i j, N ≤ i → N ≤ j → |x.val n i - x.val n j| < ε := x.cauchy ε hε

/-- **Uniform approximation**: for a rational `ε > 0` there is one `N` such that `x_(n,i)` is within
`ε` of `x_n` for all `n` and all `i ≥ N`. -/
lemma exists_abs_row_sub_le {ε : QCode 𝔐.N} (hε : 0 < ε) : ∃ N, ∀ n i, N ≤ i →
    |SlowRealQuot.mk (x.row n) - SlowRealQuot.ofQ (x.val n i)| ≤ SlowRealQuot.ofQ ε := by
  obtain ⟨N, hN⟩ := x.cauchy_val hε
  exact ⟨N, fun n i hi ↦
    SlowRealQuot.abs_mk_sub_ofQ_le_of_eventually N fun j hj ↦ (hN n j i hj hi).le⟩

/-- The sequence `n ↦ x_(g n)` for a function `g` of the model. -/
noncomputable def comp (g : 𝔐.N → 𝔐.N) (hg : g ∈ 𝔐.funs) : SlowRealSeq 𝔐 where
  seq p := x.seq ⟪g (π₁ p), π₂ p⟫
  valid n i := by simpa using x.valid (g n) i
  mem_funs := by
    have := x.mem_funs
    have := hg
    exact RCA₀.fun_mem
  cauchy ε hε := by
    obtain ⟨N, hN⟩ := x.cauchy ε hε
    exact ⟨N, fun n i j hi hj ↦ by simpa using hN (g n) i j hi hj⟩

/-- The `n`-th real of `x.comp g hg` is `x_(g n)`. -/
@[simp] lemma row_comp (g : 𝔐.N → 𝔐.N) (hg : g ∈ 𝔐.funs) (n : 𝔐.N) :
    (x.comp g hg).row n = x.row (g n) := by
  simp only [row, comp, pi₁_pair, pi₂_pair]

/-- The rationals of `x.comp g hg`. -/
@[simp] lemma val_comp (g : 𝔐.N → 𝔐.N) (hg : g ∈ 𝔐.funs) (n i : 𝔐.N) :
    (x.comp g hg).val n i = x.val (g n) i := by
  rw [val, row_comp, row_val]

/-- The sequence `n ↦ -x_n`. -/
noncomputable def neg : SlowRealSeq 𝔐 where
  seq p := qNeg (x.seq p)
  valid n i := qValid_qNeg (x.valid n i)
  mem_funs := by
    have := x.mem_funs
    exact RCA₀.fun_mem
  cauchy ε hε := by
    obtain ⟨N, hN⟩ := x.cauchy ε hε
    refine ⟨N, fun n i j hi hj ↦ ?_⟩
    rw [QCode.mk_qNeg, QCode.mk_qNeg, neg_sub_neg, abs_sub_comm]
    exact hN n i j hi hj

/-- The `n`-th real of `x.neg` is `-x_n`. -/
@[simp] lemma row_neg (n : 𝔐.N) : x.neg.row n = -x.row n := rfl

/-- The sequence of constant reals `n ↦ q_n`, for a function `q` of the model with valid
rational codes as values. -/
noncomputable def ofRat (q : 𝔐.N → 𝔐.N) (hq : q ∈ 𝔐.funs) (hv : ∀ n, qValid (q n)) :
    SlowRealSeq 𝔐 where
  seq p := q (π₁ p)
  valid n i := by simpa using hv n
  mem_funs := by
    have := hq
    exact RCA₀.fun_mem
  cauchy ε hε := ⟨0, fun n i j _ _ ↦ by simpa only [pi₁_pair, _root_.sub_self, abs_zero] using hε⟩

/-- Every rational of the `n`-th real of `ofRat q` is `q n`. -/
@[simp] lemma val_ofRat (q : 𝔐.N → 𝔐.N) (hq : q ∈ 𝔐.funs) (hv : ∀ n, qValid (q n))
    (n i : 𝔐.N) : (ofRat q hq hv).val n i = QCode.mk (q n) (hv n) := by
  simp only [val, row, SlowReal.val, ofRat, pi₁_pair]

/-- The `n`-th real of `ofRat q` is the rational `q n`. -/
lemma mk_row_ofRat (q : 𝔐.N → 𝔐.N) (hq : q ∈ 𝔐.funs) (hv : ∀ n, qValid (q n)) (n : 𝔐.N) :
    SlowRealQuot.mk ((ofRat q hq hv).row n) = SlowRealQuot.ofQ (QCode.mk (q n) (hv n)) :=
  SlowRealQuot.mk_eq_of_val_eq fun i ↦ by simp

/-! ### Convergence and related notions -/

/-- `x_n → L`: for every rational `ε > 0` there is `N` with `|x_n - L| ≤ ε` for all `n ≥ N`. -/
def Converges (L : SlowReal 𝔐) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n, N ≤ n → (x.row n - L).abs ≤ SlowReal.ofQ ε

/-- `x` is a Cauchy sequence of reals: for every rational `ε > 0` there is `N` with
`|x_m - x_n| ≤ ε` for all `m, n ≥ N`. -/
def Cauchy : Prop :=
  ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n → (x.row m - x.row n).abs ≤ SlowReal.ofQ ε

/-- `x` is bounded above by a natural number `b` of the model: `x_n ≤ b` for all `n`. -/
def BoundedAbove : Prop := ∃ b : 𝔐.N, ∀ n, x.row n ≤ SlowReal.ofQ (QCode.ofV b)

/-- `x` is bounded by a natural number `b` of the model: `|x_n| ≤ b` for all `n`. -/
def Bounded : Prop := ∃ b : 𝔐.N, ∀ n, (x.row n).abs ≤ SlowReal.ofQ (QCode.ofV b)

/-- `x` is increasing: `x_n ≤ x_(n+1)` for all `n`. -/
def Increasing : Prop := ∀ n, x.row n ≤ x.row (n + 1)

/-- `x` is decreasing: `x_(n+1) ≤ x_n` for all `n`. -/
def Decreasing : Prop := ∀ n, x.row (n + 1) ≤ x.row n

/-- `s` is a least upper bound of the sequence `x`: `x_n ≤ s` for all `n`, and `s ≤ b` for every
real `b` with `x_n ≤ b` for all `n`. -/
def IsSup (s : SlowReal 𝔐) : Prop :=
  (∀ n, x.row n ≤ s) ∧ ∀ b : SlowReal 𝔐, (∀ n, x.row n ≤ b) → s ≤ b

variable {x} {L L' s : SlowReal 𝔐}

/-- `x_n → L` in terms of the ordered field of reals. -/
lemma converges_iff : x.Converges L ↔ ∀ ε > 0, ∃ N, ∀ n, N ≤ n →
    |SlowRealQuot.mk (x.row n) - SlowRealQuot.mk L| ≤ SlowRealQuot.ofQ ε := by
  simp only [← SlowRealQuot.mk_sub, ← SlowRealQuot.mk_abs, ← SlowRealQuot.mk_ofQ,
    SlowRealQuot.mk_le_mk]
  rfl

/-- The Cauchy condition in terms of the ordered field of reals. -/
lemma cauchy_iff : x.Cauchy ↔ ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n →
    |SlowRealQuot.mk (x.row m) - SlowRealQuot.mk (x.row n)| ≤ SlowRealQuot.ofQ ε := by
  simp only [← SlowRealQuot.mk_sub, ← SlowRealQuot.mk_abs, ← SlowRealQuot.mk_ofQ,
    SlowRealQuot.mk_le_mk]
  rfl

/-- Boundedness in terms of the ordered field of reals. -/
lemma bounded_iff :
    x.Bounded ↔ ∃ b : 𝔐.N, ∀ n, |SlowRealQuot.mk (x.row n)| ≤ SlowRealQuot.ofV b := by
  simp only [← SlowRealQuot.mk_abs, SlowRealQuot.ofV_apply, ← SlowRealQuot.mk_ofQ,
    SlowRealQuot.mk_le_mk]
  rfl

/-- A bounded sequence is bounded above. -/
lemma Bounded.boundedAbove (h : x.Bounded) : x.BoundedAbove := by
  obtain ⟨b, hb⟩ := bounded_iff.1 h
  exact ⟨b, fun n ↦ SlowRealQuot.mk_le_mk.1 ((le_abs_self _).trans (hb n))⟩

/-- The negative of a bounded sequence is bounded. -/
lemma Bounded.neg (h : x.Bounded) : x.neg.Bounded := by
  obtain ⟨b, hb⟩ := bounded_iff.1 h
  exact bounded_iff.2 ⟨b, fun n ↦ by simpa using hb n⟩

/-- The negative of a decreasing sequence is increasing. -/
lemma Decreasing.neg (h : x.Decreasing) : x.neg.Increasing := fun n ↦ by
  rw [← SlowRealQuot.mk_le_mk]
  simpa using SlowRealQuot.mk_le_mk.2 (h n)

/-- If `x_n → L` then `-x_n → -L`. -/
lemma Converges.neg (h : x.Converges L) : x.neg.Converges (-L) := converges_iff.2 fun ε hε ↦ by
  obtain ⟨N, hN⟩ := converges_iff.1 h ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [row_neg, SlowRealQuot.mk_neg, SlowRealQuot.mk_neg, neg_sub_neg, abs_sub_comm]
  exact hN n hn

/-- If `-x_n → L` then `x_n → -L`. -/
lemma Converges.of_neg (h : x.neg.Converges L) : x.Converges (-L) := converges_iff.2 fun ε hε ↦ by
  obtain ⟨N, hN⟩ := converges_iff.1 h ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have := hN n hn
  rw [row_neg, SlowRealQuot.mk_neg] at this
  rwa [SlowRealQuot.mk_neg, ← abs_neg, neg_sub, _root_.sub_eq_add_neg, _root_.add_comm]

/-- Limits are unique up to equality of reals. -/
lemma Converges.unique (h : x.Converges L) (h' : x.Converges L') : SlowReal.REq L L' := by
  have key {L L' : SlowReal 𝔐} (h : x.Converges L) (h' : x.Converges L') : L ≤ L' := by
    refine SlowRealQuot.mk_le_mk.1 (SlowRealQuot.le_of_forall_le_add_ofQ fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := converges_iff.1 h (ε / 2) (by positivity)
    obtain ⟨N', hN'⟩ := converges_iff.1 h' (ε / 2) (by positivity)
    have h₁ := abs_le.1 (hN (max N N') (le_max_left _ _))
    have h₂ := abs_le.1 (hN' (max N N') (le_max_right _ _))
    rw [map_div₀, map_ofNat] at h₁ h₂
    linarith [h₁.1, h₂.2]
  exact ⟨key h h', key h' h⟩

/-- A limit of reals `x_n ≤ b` is at most `b`. -/
lemma Converges.le_of_forall_le (h : x.Converges L) {b : SlowReal 𝔐} (hb : ∀ n, x.row n ≤ b) :
    L ≤ b := by
  refine SlowRealQuot.mk_le_mk.1 (SlowRealQuot.le_of_forall_le_add_ofQ fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := converges_iff.1 h ε hε
  linarith [(abs_le.1 (hN N le_rfl)).1, SlowRealQuot.mk_le_mk.2 (hb N)]

/-! ### Completeness -/

/-- **Limits along the rationals** ([FreundPischkeUftring2026], Lemma 7.3). Let `f n → ∞`. If
`n ↦ x_(n, f n)` is the sequence of rationals of a real `L`, then `x_n → L`: for large `n`,
`x_(n, f n)` is close to `x_n`, since the rows are uniformly Cauchy, and close to `L`. -/
lemma converges_of_val_eq {f : 𝔐.N → 𝔐.N} (hf : ∀ M, ∃ I, ∀ n, I ≤ n → M ≤ f n)
    (hL : ∀ n, L.val n = x.val n (f n)) : x.Converges L := converges_iff.2 fun ε hε ↦ by
  obtain ⟨M, hM⟩ := x.exists_abs_row_sub_le (ε := ε / 2) (by positivity)
  obtain ⟨I, hI⟩ := hf M
  obtain ⟨N, hN⟩ := L.cauchy_val (ε / 2) (by positivity)
  refine ⟨max I N, fun n hn ↦ ?_⟩
  have h₁ := abs_le.1 (hM n (f n) (hI n ((le_max_left _ _).trans hn)))
  have h₂ := abs_le.1 (SlowRealQuot.abs_mk_sub_ofQ_le_of_eventually N
    fun j hj ↦ (hN j n hj ((le_max_right _ _).trans hn)).le)
  rw [hL] at h₂
  rw [map_div₀, map_ofNat] at h₁ h₂
  exact abs_le.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

/-- The rationals `x_(n,n)` of a Cauchy sequence of reals form a Cauchy sequence: `x_(n,n)` is close
to `x_n` for large `n`, since the rows are uniformly Cauchy. -/
lemma Cauchy.seqCauchy_diag (h : x.Cauchy) : SeqCauchy fun n ↦ x.val n n := fun ε hε ↦ by
  obtain ⟨M, hM⟩ := x.exists_abs_row_sub_le (ε := ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := cauchy_iff.1 h (ε / 4) (by positivity)
  refine ⟨max M N, fun i j hi hj ↦ ?_⟩
  have h₁ := abs_le.1 (hM i i ((le_max_left _ _).trans hi))
  have h₂ := abs_le.1 (hM j j ((le_max_left _ _).trans hj))
  have h₃ := abs_le.1 (hN i j ((le_max_right _ _).trans hi) ((le_max_right _ _).trans hj))
  have hε' : (0 : SlowRealQuot 𝔐) < SlowRealQuot.ofQ ε := SlowRealQuot.ofQ_pos.2 hε
  rw [map_div₀, map_ofNat] at h₁ h₂ h₃
  rw [abs_lt, ← SlowRealQuot.ofQ_lt_ofQ (𝔐 := 𝔐), ← SlowRealQuot.ofQ_lt_ofQ (𝔐 := 𝔐),
    map_neg, map_sub]
  exact ⟨by linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1], by linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.2]⟩

/-- **The reals without a rate are complete, over `RCA₀`** ([FreundPischkeUftring2026], Proposition
7.4): every Cauchy sequence of reals converges. The rationals `x_(n,n)` are a Cauchy sequence
(`SlowRealSeq.Cauchy.seqCauchy_diag`) and represent the limit
(`SlowRealSeq.converges_of_val_eq`). -/
theorem Cauchy.exists_converges (h : x.Cauchy) : ∃ L, x.Converges L := by
  let L : SlowReal 𝔐 :=
    { seq := fun n ↦ x.seq ⟪n, n⟫
      valid := fun n ↦ x.valid n n
      mem_funs := by
        have := x.mem_funs
        exact RCA₀.fun_mem
      cauchy := h.seqCauchy_diag }
  exact ⟨L, converges_of_val_eq (f := id) (fun M ↦ ⟨M, fun _ ↦ id⟩) fun _ ↦ rfl⟩

/-- A convergent sequence of reals is Cauchy. -/
theorem Converges.cauchy (h : x.Converges L) : x.Cauchy := cauchy_iff.2 fun ε hε ↦ by
  obtain ⟨N, hN⟩ := converges_iff.1 h (ε / 2) (by positivity)
  refine ⟨N, fun m n hm hn ↦ ?_⟩
  have h₁ := abs_le.1 (hN m hm)
  have h₂ := abs_le.1 (hN n hn)
  rw [map_div₀, map_ofNat] at h₁ h₂
  exact abs_le.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

end SlowRealSeq

end ReverseMath
