module

public import ReverseMath.Numbers.SlowRealSeq
public import ReverseMath.RCA0.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Suprema and monotone convergence for reals without a rate

[`RCA₀`](##ReverseMath.RCA₀) proves that every sequence of reals **without a rate** that is bounded
above has a least upper bound, and that every bounded monotone sequence of such reals converges
([FreundPischkeUftring2026], Proposition 7.5 and Corollary 7.6). For the reals **with a rate** both
statements are equivalent to arithmetical comprehension
([`Principles.Analysis`](##ReverseMath.Principles.Analysis)). The difference lies in what counts as
a limit. Without a rate, a Cauchy sequence of rationals that approaches it is enough, and `RCA₀`
finds one. With a rate, the limit also has to say how fast its rationals approach it.

## Main results

* `SlowRealSeq.BoundedAbove.exists_isSup`: sequences bounded above have a least upper bound.
* `SlowRealSeq.Increasing.exists_converges`, `SlowRealSeq.Bounded.exists_converges_of_monotone`:
  monotone convergence.
* `RCA₀.exists_argmax`: the greatest of finitely many rationals, as a function of a parameter.
* `RCA₀.seqCauchy_of_almost_increasing`: a bounded sequence of rationals that is increasing up to
  every `ε > 0` is Cauchy.

## Implementation notes

* **Suprema.** Let `x_(n,i)` be the `i`-th rational of `x_n`. The supremum of a sequence bounded
  above is represented by the rationals `s_i = max_{n ≤ i} x_(n,i)`. They are bounded above, and for
  every `ε > 0` they increase up to an error of `ε` from some index on.
* **Why the `s_i` are Cauchy, and why no rate comes out.** Measure in steps of size `ε` how far the
  sequence climbs above its term at that index. The number of steps is bounded, so `Σ⁰₁` induction
  gives the greatest number that is reached, and from then on the sequence varies by less than
  `2 ε`. The induction proves that a greatest number exists but does not compute it from `ε`.
* **Monotone convergence.** An increasing sequence converges to its supremum, and a decreasing one
  is the negative of an increasing one.

## See also

* [`Numbers.SlowRealSeq`](##ReverseMath.Numbers.SlowRealSeq): the definitions and completeness.
* [`Principles.SlowBolzanoWeierstrass`](##ReverseMath.Principles.SlowBolzanoWeierstrass): sequences
  that are bounded but not monotone.

## References

* [FreundPischkeUftring2026]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

namespace RCA₀

/-! ### Two lemmas on sequences of rationals -/

/-- **Maxima of finitely many rationals**: for a double sequence `q_(n,i)` of rationals and a
function `b` of the model there is a function `c` of the model such that `c i ≤ b i` and
`q_(c i, i)` is the greatest of the rationals `q_(n,i)` with `n ≤ b i`. For each `i` such an index
exists by induction on the bound, and `c i` is the least one. -/
theorem exists_argmax {f b : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (hb : b ∈ 𝔐.funs)
    (hv : ∀ n i, qValid (f ⟪n, i⟫)) : ∃ c ∈ 𝔐.funs, ∀ i, c i ≤ b i ∧ ∀ n ≤ b i,
      QCode.mk (f ⟪n, i⟫) (hv n i) ≤ QCode.mk (f ⟪c i, i⟫) (hv (c i) i) := by
  simp only [QCode.mk_le_mk]
  have hmax (i m : 𝔐.N) : ∃ c ≤ m, ∀ n ≤ m, qLe (f ⟪n, i⟫) (f ⟪c, i⟫) := by
    refine RCA₀.induction (P := fun m ↦ ∃ c ≤ m, ∀ n ≤ m, qLe (f ⟪n, i⟫) (f ⟪c, i⟫))
      ⟨0, le_rfl, fun n hn ↦ ?_⟩ (fun m ⟨c, hc, h⟩ ↦ ?_) m
    · rw [nonpos_iff_eq_zero.1 hn, ← QCode.mk_le_mk (hx := hv _ _) (hy := hv _ _)]
    · have hcases {n : 𝔐.N} (hn : n ≤ m + 1) : n ≤ m ∨ n = m + 1 :=
        hn.lt_or_eq.imp_left lt_succ_iff_le.1
      simp only [← QCode.mk_le_mk (hx := hv _ _) (hy := hv _ _)] at h ⊢
      rcases le_total (QCode.mk _ (hv (m + 1) i)) (QCode.mk _ (hv c i)) with hle | hle
      · refine ⟨c, hc.trans (by simp), fun n hn ↦ ?_⟩
        rcases hcases hn with hn | rfl
        exacts [h n hn, hle]
      · refine ⟨m + 1, le_rfl, fun n hn ↦ ?_⟩
        rcases hcases hn with hn | rfl
        exacts [(h n hn).trans hle, le_rfl]
  have hleast (i : 𝔐.N) : ∃ c, (c ≤ b i ∧ ∀ n ≤ b i, qLe (f ⟪n, i⟫) (f ⟪c, i⟫)) ∧
      ∀ c' < c, ¬(c' ≤ b i ∧ ∀ n ≤ b i, qLe (f ⟪n, i⟫) (f ⟪c', i⟫)) := by
    obtain ⟨c, hc⟩ := hmax i (b i)
    exact least_number (P := fun c ↦ c ≤ b i ∧ ∀ n ≤ b i, qLe (f ⟪n, i⟫) (f ⟪c, i⟫)) hc
  choose c hc hcmin using hleast
  exact ⟨c, fun_mem (hf := definableFn_of_least
    (P := fun i c ↦ c ≤ b i ∧ ∀ n ≤ b i, qLe (f ⟪n, i⟫) (f ⟪c, i⟫)) hc hcmin), hc⟩

/-- **Bounded almost increasing sequences of rationals are Cauchy.** Let `q` be a function of the
model with `q_i ≤ B` for all large `i`, and suppose that for every `ε > 0` there is `I` with
`q_i ≤ q_j + ε` for `I ≤ i ≤ j`. Given `ε`, let `δ = ε / 3` and take `I` for `δ`. The numbers `k`
such that some `q_n`, `n ≥ I`, is at least `q_I + k δ` are bounded, so there is a greatest one, by
`Σ⁰₁` induction. Let `n` be its witness. From `n` on the sequence stays below `q_n + δ`, since `k`
is greatest, and at or above `q_n - δ`, by the choice of `I`, so it varies by less than `ε`. -/
theorem seqCauchy_of_almost_increasing {q : 𝔐.N → 𝔐.N} (hq : q ∈ 𝔐.funs)
    (hv : ∀ i, qValid (q i)) {B : QCode 𝔐.N} {M : 𝔐.N}
    (hB : ∀ i, M ≤ i → QCode.mk (q i) (hv i) ≤ B)
    (hinc : ∀ ε > 0, ∃ I, ∀ i j, I ≤ i → i ≤ j →
      QCode.mk (q i) (hv i) ≤ QCode.mk (q j) (hv j) + ε) :
    SeqCauchy fun i ↦ QCode.mk (q i) (hv i) := by
  intro ε hε
  set a : 𝔐.N → QCode 𝔐.N := fun i ↦ QCode.mk (q i) (hv i) with ha
  set δ := ε / 3 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨I, hI⟩ := hinc δ hδ
  -- `φ k`: some `q_n` with `n ≥ I` is at least `q_I + k δ`
  have hcode (n k : 𝔐.N) : a I + QCode.ofV k * δ ≤ a n ↔
      qLe (qAdd (q I) (qMul (qOfZ (zNat k)) δ.rep)) (q n) := by
    have hkδ := qValid_qMul (qValid_qOfZ (zNat k)) δ.valid_rep
    rw [← QCode.mk_le_mk (hx := qValid_qAdd (hv I) hkδ) (hy := hv n), QCode.mk_qAdd (hv I) hkδ,
      QCode.mk_qMul (qValid_qOfZ _) δ.valid_rep, QCode.mk_qOfZ_zNat, QCode.mk_rep]
  obtain ⟨K, hK⟩ := QCode.exists_ofV_lt ((B + δ - a I) / δ)
  rw [div_lt_iff₀ hδ] at hK
  obtain ⟨k, ⟨n, hIn, hn⟩, hmax⟩ : ∃ k, (∃ n, I ≤ n ∧ a I + QCode.ofV k * δ ≤ a n) ∧
      ∀ k', (∃ n, I ≤ n ∧ a I + QCode.ofV k' * δ ≤ a n) → k' ≤ k := by
    simp only [hcode]
    refine exists_greatest (n := K) (φ := fun k ↦
      ∃ n, I ≤ n ∧ qLe (qAdd (q I) (qMul (qOfZ (zNat k)) δ.rep)) (q n))
      ⟨0, I, le_rfl, (hcode I 0).1 (by simp)⟩ (fun k ⟨n, hIn, hn⟩ ↦ ?_)
    have h₁ := (hcode n k).2 hn
    have h₂ := hI n (max n M) hIn (le_max_left _ _)
    have h₃ := hB (max n M) (le_max_right _ _)
    refine QCode.ofV_lt_ofV.1 (lt_of_mul_lt_mul_right ?_ hδ.le)
    change a n ≤ a (max n M) + δ at h₂
    change a (max n M) ≤ B at h₃
    linarith
  -- from `n` on, `q` stays within `δ` below and above `q_n`
  have hup (i : 𝔐.N) (hi : n ≤ i) : a i < a n + δ := by
    by_contra! h
    have := hmax (k + 1) ⟨i, hIn.trans hi, by rw [map_add, map_one]; linarith⟩
    exact absurd this (not_le.2 (lt_add_one k))
  refine ⟨n, fun i j hi hj ↦ abs_lt.2 ?_⟩
  have h₁ := hup i hi
  have h₂ := hup j hj
  have h₃ : a n ≤ a i + δ := hI n i hIn hi
  have h₄ : a n ≤ a j + δ := hI n j hIn hj
  change -ε < a i - a j ∧ a i - a j < ε
  constructor <;> linarith

end RCA₀

namespace SlowRealSeq

variable {x : SlowRealSeq 𝔐} {s : SlowReal 𝔐}

/-! ### Suprema -/

/-- **Bounded sequences of reals without a rate have a supremum, over `RCA₀`**
([FreundPischkeUftring2026], Proposition 7.5). The rationals `s_i = max_{n ≤ i} x_(n,i)` are bounded
and almost increasing: if `s_i = x_(n,i)` with `n ≤ i ≤ j`, then `s_i ≤ x_(n,j) + ε ≤ s_j + ε` for
large `i`, since the rows are uniformly Cauchy. So they are a Cauchy sequence
(`RCA₀.seqCauchy_of_almost_increasing`) and represent a real `s`. It is an upper bound, since
`x_(n,i) ≤ s_i` for `i ≥ n`. It is the least one: if `s_i = x_(c i, i)`, then `x_(c i) → s`, so `s`
is at most every upper bound of the `x_n`. -/
theorem BoundedAbove.exists_isSup (hb : x.BoundedAbove) : ∃ s, x.IsSup s := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc, hcmax⟩ := RCA₀.exists_argmax (b := fun i ↦ i) x.mem_funs RCA₀.fun_mem x.valid
  have hcle (i : 𝔐.N) : c i ≤ i := (hcmax i).1
  have hmax {i n : 𝔐.N} (hn : n ≤ i) : x.val n i ≤ x.val (c i) i := (hcmax i).2 n hn
  -- the `s_i` are bounded from some index on
  obtain ⟨M, hM⟩ := x.exists_abs_row_sub_le (ε := 1) one_pos
  have hbd (i : 𝔐.N) (hi : M ≤ i) : x.val (c i) i ≤ QCode.ofV b + 1 := by
    have h₁ := (abs_le.1 (hM (c i) i hi)).1
    have h₂ := SlowRealQuot.mk_le_mk.2 (hb (c i))
    rw [SlowRealQuot.mk_ofQ] at h₂
    rw [← SlowRealQuot.ofQ_le_ofQ (𝔐 := 𝔐), map_add]
    linarith
  have := x.mem_funs
  let s : SlowReal 𝔐 :=
    { seq := fun i ↦ x.seq ⟪c i, i⟫
      valid := fun i ↦ x.valid _ _
      mem_funs := RCA₀.fun_mem
      cauchy := by
        refine RCA₀.seqCauchy_of_almost_increasing RCA₀.fun_mem _ hbd fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := x.cauchy_val hε
        refine ⟨N, fun i j hi hij ↦ ?_⟩
        have h₁ := (abs_lt.1 (hN (c i) i j hi (hi.trans hij))).2
        have h₂ := hmax ((hcle i).trans hij)
        change x.val (c i) i ≤ x.val (c j) j + ε
        linarith }
  have hs : (x.comp c hc).Converges s :=
    converges_of_val_eq (f := id) (fun M ↦ ⟨M, fun _ ↦ id⟩) fun i ↦ by rw [val_comp]; rfl
  exact ⟨s, fun n ↦ SlowReal.le_of_eventually n fun i hi ↦ hmax hi,
    fun b' hb' ↦ hs.le_of_forall_le fun n ↦ by rw [row_comp]; exact hb' _⟩

/-! ### Monotone convergence -/

/-- **An increasing sequence satisfies `x_n ≤ x_(n+k)`.** The relation `x ≤ y` on reals without a
rate is `Π⁰₂`, so `RCA₀` has no induction on `k` for it. Instead, fix `n`, `k` and `ε`, and let
`δ = ε / (2 k + 2)`. Since the rows are uniformly Cauchy, there is one `N` such that `x_(m,N)` is
within `δ` of `x_m` for all `m`. Then `x_(m,N) ≤ x_(m+1,N) + 2 δ`. Induction on `k` gives
`x_(n,N) ≤ x_(n+k,N) + 2 k δ`, and `RCA₀` has this induction because the inequality compares two
rationals. -/
lemma Increasing.le_row_add (h : x.Increasing) (n k : 𝔐.N) : x.row n ≤ x.row (n + k) := by
  refine SlowRealQuot.mk_le_mk.1 (SlowRealQuot.le_of_forall_le_add_ofQ fun ε hε ↦ ?_)
  have hk : (0 : QCode 𝔐.N) ≤ QCode.ofV k := by
    rw [← map_zero QCode.ofV]; exact QCode.ofV_le_ofV.2 zero_le
  set δ := ε / (2 * QCode.ofV k + 2) with hδdef
  have hδ : 0 < δ := by positivity
  have hδε : QCode.ofV k * (2 * δ) + 2 * δ = ε := by
    rw [hδdef]; field_simp
  obtain ⟨N, hN⟩ := x.exists_abs_row_sub_le hδ
  have hstep (m : 𝔐.N) : x.val m N ≤ x.val (m + 1) N + 2 * δ := by
    have h₁ := abs_le.1 (hN m N le_rfl)
    have h₂ := abs_le.1 (hN (m + 1) N le_rfl)
    have h₃ := SlowRealQuot.mk_le_mk.2 (h m)
    rw [← SlowRealQuot.ofQ_le_ofQ (𝔐 := 𝔐), map_add, map_mul, map_ofNat]
    linarith [h₁.1, h₂.2]
  have hcode (j : 𝔐.N) : x.val n N ≤ x.val (n + j) N + QCode.ofV j * (2 * δ) ↔
      qLe (x.seq ⟪n, N⟫) (qAdd (x.seq ⟪n + j, N⟫) (qMul (qOfZ (zNat j)) (2 * δ).rep)) := by
    have hjδ := qValid_qMul (qValid_qOfZ (zNat j)) (2 * δ).valid_rep
    rw [← QCode.mk_le_mk (hx := x.valid n N) (hy := qValid_qAdd (x.valid _ _) hjδ),
      QCode.mk_qAdd (x.valid _ _) hjδ, QCode.mk_qMul (qValid_qOfZ _) (2 * δ).valid_rep,
      QCode.mk_qOfZ_zNat, QCode.mk_rep]
    rfl
  have hind : x.val n N ≤ x.val (n + k) N + QCode.ofV k * (2 * δ) := by
    have := x.mem_funs
    rw [hcode]
    generalize (2 * δ).rep = e at hcode
    refine RCA₀.induction (P := fun j ↦ qLe (x.seq ⟪n, N⟫)
      (qAdd (x.seq ⟪n + j, N⟫) (qMul (qOfZ (zNat j)) e))) ?_ (fun j ih ↦ ?_) k
    · rw [← hcode]; simp
    · rw [← hcode] at ih ⊢
      have := hstep (n + j)
      rw [← _root_.add_assoc, map_add, map_one]
      linarith
  have h₁ := (abs_le.1 (hN n N le_rfl)).2
  have h₂ := (abs_le.1 (hN (n + k) N le_rfl)).1
  have h₃ := SlowRealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 hind
  rw [← hδε]
  simp only [map_add, map_mul, map_ofNat] at h₃ ⊢
  linarith

/-- The supremum of an increasing sequence is its limit. -/
lemma Increasing.converges_of_isSup (h : x.Increasing) (hs : x.IsSup s) : x.Converges s := by
  refine converges_iff.2 fun ε hε ↦ ?_
  have hε' := (SlowRealQuot.ofQ_pos (𝔐 := 𝔐)).2 hε
  -- `s - ε` is not an upper bound
  obtain ⟨N, hN⟩ : ∃ N, ¬x.row N ≤ s - SlowReal.ofQ ε := by
    by_contra! hcon
    have := SlowRealQuot.mk_le_mk.2 (hs.2 _ hcon)
    rw [SlowRealQuot.mk_sub, SlowRealQuot.mk_ofQ] at this
    linarith
  rw [← SlowRealQuot.mk_le_mk, SlowRealQuot.mk_sub, SlowRealQuot.mk_ofQ, _root_.not_le] at hN
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := le_iff_exists_add.1 hn
  have h₁ := SlowRealQuot.mk_le_mk.2 (h.le_row_add N k)
  have h₂ := SlowRealQuot.mk_le_mk.2 (hs.1 (N + k))
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- An increasing sequence of reals without a rate that is bounded above converges, over `RCA₀`. -/
theorem Increasing.exists_converges (h : x.Increasing) (hb : x.BoundedAbove) :
    ∃ L, x.Converges L :=
  let ⟨s, hs⟩ := hb.exists_isSup
  ⟨s, h.converges_of_isSup hs⟩

/-- **Monotone convergence for reals without a rate, over `RCA₀`** ([FreundPischkeUftring2026],
Corollary 7.6): every bounded sequence of reals that is increasing or decreasing converges. -/
theorem Bounded.exists_converges_of_monotone (hb : x.Bounded) (h : x.Increasing ∨ x.Decreasing) :
    ∃ L, x.Converges L := by
  rcases h with h | h
  · exact h.exists_converges hb.boundedAbove
  · obtain ⟨L, hL⟩ := h.neg.exists_converges hb.neg.boundedAbove
    exact ⟨-L, hL.of_neg⟩

end SlowRealSeq

end ReverseMath
