module

public import ReverseMath.Numbers.SlowRealQuot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous functions on the reals without a rate

This file defines continuous functions on the reals without a rate
([`Numbers.SlowReal`](##ReverseMath.Numbers.SlowReal)), in a model of [`RCA₀`](##ReverseMath.RCA₀),
and proves that they respect equality of reals and are continuous in the usual sense.

A model of `RCA₀` contains functions from numbers to numbers, but no functions from reals to reals.
So a continuous function `f` is coded by approximations to its values at the rationals. The code is
any function of the model that gives a sequence `f(q)_0, f(q)_1, …` of rationals for every rational
`q` ([FreundPischkeUftring2026], Definition 3.1). If `q` is in the domain of `f`, defined next, this
sequence represents the real `f(q)`; otherwise it need not converge. For example, the constant
function with the value `y` has the code `f(q)_i = y_i`, where `y_i` is the `i`-th rational of the
real `y`.

A real `x` is in the domain of `f` if for every `ε > 0` the rationals `f(q)_i` and `f(r)_j` differ
by less than `ε` for all rationals `q`, `r` close to `x` and all large `i`, `j`. Then `f(x)` is the
real with the rationals `f(x_i)_i`. This one condition contains both the convergence of the
approximations at `x` and the continuity of `f` at `x`. How close `q` and `r` have to be, and how
large `i` and `j`, depends on `ε`. So the condition for `x` does not make the sequence `f(q)`
converge for any fixed `q` other than `x`. It also does not ask for a rate, neither for the
convergence nor for the continuity.

## Main definitions

* `SlowRealFun 𝔐`: a function of the model that gives a sequence of rationals for every rational.
* `SlowRealFun.InDom f x`: the real `x` is in the domain of `f`.
* `SlowRealFun.eval f x h`: the real `f(x)`, for `h : f.InDom x`.
* `SlowRealFun.ContinuousOnUnit f`: the interval `[0, 1]` is contained in the domain of `f`.
* `SlowRealFun.neg`, `SlowRealFun.id`, `SlowRealFun.const`: the functions `-f`, `x ↦ x` and `x ↦ y`.

## Main results

* `SlowRealFun.eval_rEq_eval`: equal reals have equal values.
* `SlowRealFun.InDom.exists_abs_eval_sub_lt`: `f` is continuous at every point of its domain.
* `SlowRealFun.InDom.exists_abs_eval_sub_le`: near `x`, all `f(q)_i` with large `i` are close to
  `f(x)`.

## Implementation notes

* The classical codes of continuous functions ([Simpson2009], Definition II.6.1; for the reals with
  a rate, [`Metric.RealFunction`](##ReverseMath.Metric.RealFunction)) consist of pairs of balls. To
  compute `f(x)` from such a code, one searches for a ball that contains `x`. This does not suit
  reals without a rate: that `x` is in a ball is a condition of the form `x < y`, which is `Σ⁰₂`
  here, not `Σ⁰₁`, so no search can confirm it.
* The rationals `q` are given by codes, and two codes of the same rational may have different
  sequences. If the rational is in the domain of `f`, these sequences represent the same real.

## References

* [FreundPischkeUftring2026], §3
* [Simpson2009], §II.6
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- A function from rationals to sequences of rationals, the code of a partial continuous function
on the reals without a rate ([FreundPischkeUftring2026], Definition 3.1): one function `seq` of the
model, with `seq ⟪q, i⟫` the code of the rational `f(q)_i` for a code `q` of a rational. If `q` is
not the code of a rational, `seq ⟪q, i⟫` has no meaning. -/
structure SlowRealFun (𝔐 : Model.{u}) [RCA₀ 𝔐] where
  /-- The codes: `seq ⟪q, i⟫` is the code of `f(q)_i`. -/
  seq : 𝔐.N → 𝔐.N
  /-- Each code is a valid rational code. -/
  valid : ∀ q i, qValid (seq ⟪q, i⟫)
  /-- The function is a function of the model. -/
  mem_funs : seq ∈ 𝔐.funs

namespace SlowRealFun

variable (f : SlowRealFun 𝔐)

/-- The rational `f(q)_i`, for the code `q` of a rational. -/
noncomputable def val (q i : 𝔐.N) : QCode 𝔐.N := QCode.mk (f.seq ⟪q, i⟫) (f.valid q i)

/-- The real `x` is in the domain of `f`: for every rational `ε > 0` there are a rational `δ > 0`
and `N` with `|f(q)_i - f(r)_j| < ε` for all rationals `q`, `r` at distance less than `δ` from `x`
and all `i, j ≥ N` ([FreundPischkeUftring2026], Definition 3.1). -/
def InDom (x : SlowReal 𝔐) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ N, ∀ q r, ∀ hq : qValid q, ∀ hr : qValid r,
    |SlowRealQuot.mk x - SlowRealQuot.ofQ (QCode.mk q hq)| < SlowRealQuot.ofQ δ →
    |SlowRealQuot.mk x - SlowRealQuot.ofQ (QCode.mk r hr)| < SlowRealQuot.ofQ δ →
    ∀ i j, N ≤ i → N ≤ j → |f.val q i - f.val r j| < ε

/-- `f` is a continuous function on `[0, 1]`: every real `x` with `0 ≤ x ≤ 1` is in its domain. -/
def ContinuousOnUnit : Prop := ∀ x : SlowReal 𝔐, 0 ≤ x → x ≤ 1 → f.InDom x

variable {f}

/-- `0` is in the domain of a continuous function on `[0, 1]`. -/
lemma ContinuousOnUnit.inDom_zero (h : f.ContinuousOnUnit) : f.InDom 0 :=
  h 0 le_rfl (SlowReal.ofQ_le_ofQ.2 zero_le_one)

/-- `1` is in the domain of a continuous function on `[0, 1]`. -/
lemma ContinuousOnUnit.inDom_one (h : f.ContinuousOnUnit) : f.InDom 1 :=
  h 1 (SlowReal.ofQ_le_ofQ.2 zero_le_one) le_rfl

/-- If `x` is in the domain of `f` and `x'` is equal to `x`, the rationals `f(x_i)_i` and
`f(x'_j)_j` are close for all large `i`, `j`. -/
lemma InDom.exists_abs_val_sub_lt {x x' : SlowReal 𝔐} (h : f.InDom x)
    (hx : SlowReal.REq x x') {ε : QCode 𝔐.N} (hε : 0 < ε) :
    ∃ N, ∀ i j, N ≤ i → N ≤ j → |f.val (x.seq i) i - f.val (x'.seq j) j| < ε := by
  obtain ⟨δ, hδ, N, hN⟩ := h ε hε
  obtain ⟨M, hM⟩ := x.exists_abs_mk_sub_ofQ_val_le (half_pos hδ)
  obtain ⟨M', hM'⟩ := x'.exists_abs_mk_sub_ofQ_val_le (half_pos hδ)
  rw [← SlowRealQuot.mk_eq_mk.2 hx] at hM'
  have hlt : (SlowRealQuot.ofQ (δ / 2) : SlowRealQuot 𝔐) < SlowRealQuot.ofQ δ :=
    SlowRealQuot.ofQ_lt_ofQ.2 (half_lt_self hδ)
  refine ⟨max N (max M M'), fun i j hi hj ↦ hN _ _ (x.valid i) (x'.valid j) ?_ ?_ i j
    ((le_max_left _ _).trans hi) ((le_max_left _ _).trans hj)⟩
  · exact (hM i (((le_max_left _ _).trans (le_max_right _ _)).trans hi)).trans_lt hlt
  · exact (hM' j (((le_max_right _ _).trans (le_max_right _ _)).trans hj)).trans_lt hlt

/-- The value `f(x)` at a real `x` in the domain of `f`: its `i`-th rational is `f(x_i)_i`. They
form a Cauchy sequence ([FreundPischkeUftring2026], Lemma 3.2 (a)). -/
noncomputable def eval (f : SlowRealFun 𝔐) (x : SlowReal 𝔐) (h : f.InDom x) : SlowReal 𝔐 where
  seq i := f.seq ⟪x.seq i, i⟫
  valid i := f.valid _ _
  mem_funs := by
    have := f.mem_funs
    have := x.mem_funs
    exact RCA₀.fun_mem
  cauchy _ hε := InDom.exists_abs_val_sub_lt h (SlowReal.REq.refl x) hε

/-- The `i`-th rational of `f(x)` is `f(x_i)_i`. -/
lemma val_eval {x : SlowReal 𝔐} (h : f.InDom x) (i : 𝔐.N) :
    (f.eval x h).val i = f.val (x.seq i) i := rfl

/-- **Equal reals have equal values** ([FreundPischkeUftring2026], Lemma 3.2 (b)). -/
theorem eval_rEq_eval {x x' : SlowReal 𝔐} (h : f.InDom x) (h' : f.InDom x')
    (hx : SlowReal.REq x x') : SlowReal.REq (f.eval x h) (f.eval x' h') :=
  SlowReal.rEq_iff_near.2 fun _ hε ↦
    (h.exists_abs_val_sub_lt hx hε).imp fun _ hN n hn ↦ hN n n hn hn

/-- The domain of `f` respects equality of reals. -/
lemma InDom.congr {x x' : SlowReal 𝔐} (h : f.InDom x) (hx : SlowReal.REq x x') : f.InDom x' := by
  unfold InDom at h ⊢
  rwa [← SlowRealQuot.mk_eq_mk.2 hx]

/-- Near a point `x` of the domain, the rationals `f(q)_i` with large `i` are close to `f(x)`. -/
lemma InDom.exists_abs_eval_sub_le {x : SlowReal 𝔐} (h : f.InDom x) {ε : QCode 𝔐.N} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N, ∀ q, ∀ hq : qValid q,
      |SlowRealQuot.mk x - SlowRealQuot.ofQ (QCode.mk q hq)| < SlowRealQuot.ofQ δ →
      ∀ i, N ≤ i → |SlowRealQuot.mk (f.eval x h) - SlowRealQuot.ofQ (f.val q i)| ≤
        SlowRealQuot.ofQ ε := by
  obtain ⟨δ, hδ, N, hN⟩ := h ε hε
  obtain ⟨M, hM⟩ := x.exists_abs_mk_sub_ofQ_val_le (half_pos hδ)
  have hlt : (SlowRealQuot.ofQ (δ / 2) : SlowRealQuot 𝔐) < SlowRealQuot.ofQ δ :=
    SlowRealQuot.ofQ_lt_ofQ.2 (half_lt_self hδ)
  refine ⟨δ, hδ, N, fun q hq hxq i hi ↦ SlowRealQuot.abs_mk_sub_ofQ_le_of_eventually (max N M)
    fun n hn ↦ (hN _ _ (x.valid n) hq ?_ hxq n i ((le_max_left _ _).trans hn) hi).le⟩
  exact (hM n ((le_max_right _ _).trans hn)).trans_lt hlt

/-- **Functions are continuous on their domain** ([FreundPischkeUftring2026], Lemma 3.3): for `x` in
the domain of `f` and every rational `ε > 0` there is a rational `δ > 0` with `|f(x) - f(y)| < ε`
for all `y` in the domain with `|x - y| < δ`. -/
theorem InDom.exists_abs_eval_sub_lt {x : SlowReal 𝔐} (h : f.InDom x) {ε : QCode 𝔐.N}
    (hε : 0 < ε) : ∃ δ > 0, ∀ y, ∀ hy : f.InDom y,
      |SlowRealQuot.mk x - SlowRealQuot.mk y| < SlowRealQuot.ofQ δ →
      |SlowRealQuot.mk (f.eval x h) - SlowRealQuot.mk (f.eval y hy)| < SlowRealQuot.ofQ ε := by
  obtain ⟨δ, hδ, N, hN⟩ := h.exists_abs_eval_sub_le (ε := ε / 3) (by positivity)
  refine ⟨δ / 2, half_pos hδ, fun y hy hxy ↦ ?_⟩
  obtain ⟨M, hM⟩ := y.exists_abs_mk_sub_ofQ_val_le (half_pos hδ)
  obtain ⟨M', hM'⟩ := (f.eval y hy).exists_abs_mk_sub_ofQ_val_le (ε := ε / 3) (by positivity)
  set n := max N (max M M')
  have h₁ := hM n ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ := hM' n ((le_max_right _ _).trans (le_max_right _ _))
  have e : (SlowRealQuot.ofQ δ : SlowRealQuot 𝔐) =
      SlowRealQuot.ofQ (δ / 2) + SlowRealQuot.ofQ (δ / 2) := by rw [← map_add, add_halves]
  have e' : (SlowRealQuot.ofQ ε : SlowRealQuot 𝔐) =
      SlowRealQuot.ofQ (ε / 3) + SlowRealQuot.ofQ (ε / 3) + SlowRealQuot.ofQ (ε / 3) := by
    rw [← map_add, ← map_add]; congr 1; ring
  have hε' : (0 : SlowRealQuot 𝔐) < SlowRealQuot.ofQ (ε / 3) :=
    SlowRealQuot.ofQ_pos.2 (by positivity)
  have h₃ := hN _ (y.valid n) (by
    rw [e]
    refine (abs_sub_le _ (SlowRealQuot.mk y) _).trans_lt ?_
    exact add_lt_add_of_lt_of_le hxy h₁) n (le_max_left _ _)
  rw [val_eval] at h₂
  have h₄ := abs_sub_le (SlowRealQuot.mk (f.eval x h)) (SlowRealQuot.ofQ (f.val (y.seq n) n))
    (SlowRealQuot.mk (f.eval y hy))
  rw [abs_sub_comm (SlowRealQuot.ofQ _) (SlowRealQuot.mk _)] at h₄
  rw [e']
  linarith

/-! ### Examples -/

/-- The function `-f`, with `(-f)(q)_i = -f(q)_i`. -/
noncomputable def neg (f : SlowRealFun 𝔐) : SlowRealFun 𝔐 where
  seq p := qNeg (f.seq p)
  valid q i := qValid_qNeg (f.valid q i)
  mem_funs := by
    have := f.mem_funs
    exact RCA₀.fun_mem

/-- The rationals of `-f`. -/
lemma val_neg (q i : 𝔐.N) : f.neg.val q i = -f.val q i := rfl

/-- The domain of `-f` contains the domain of `f`. -/
lemma InDom.neg {x : SlowReal 𝔐} (h : f.InDom x) : f.neg.InDom x := by
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ := h ε hε
  refine ⟨δ, hδ, N, fun q r hq hr hxq hxr i j hi hj ↦ ?_⟩
  rw [val_neg, val_neg, neg_sub_neg, abs_sub_comm]
  exact hN q r hq hr hxq hxr i j hi hj

/-- The value of `-f` at `x` is `-f(x)`. -/
lemma eval_neg {x : SlowReal 𝔐} (h : f.InDom x) : f.neg.eval x h.neg = -f.eval x h := rfl

open Classical in
/-- The identity `x ↦ x`, with `f(q)_i = q`. -/
protected noncomputable def id : SlowRealFun 𝔐 where
  seq p := if qValid (π₁ p) then π₁ p else qOfZ (zNat 0)
  valid q i := by
    simp only [pi₁_pair]
    split_ifs with h
    · exact h
    · exact qValid_qOfZ _
  mem_funs := RCA₀.fun_mem

/-- The rationals of the identity. -/
lemma val_id {q : 𝔐.N} (hq : qValid q) (i : 𝔐.N) : SlowRealFun.id.val q i = QCode.mk q hq := by
  simp [SlowRealFun.val, SlowRealFun.id, hq]

/-- Every real is in the domain of the identity. -/
lemma inDom_id (x : SlowReal 𝔐) : SlowRealFun.id.InDom x := by
  intro ε hε
  refine ⟨ε / 2, half_pos hε, 0, fun q r hq hr hxq hxr i j _ _ ↦ ?_⟩
  have e : (SlowRealQuot.ofQ ε : SlowRealQuot 𝔐) =
      SlowRealQuot.ofQ (ε / 2) + SlowRealQuot.ofQ (ε / 2) := by rw [← map_add, add_halves]
  have h₁ := abs_lt.1 hxq
  have h₂ := abs_lt.1 hxr
  rw [val_id hq, val_id hr, abs_lt, ← SlowRealQuot.ofQ_lt_ofQ (𝔐 := 𝔐),
    ← SlowRealQuot.ofQ_lt_ofQ (𝔐 := 𝔐), map_neg, map_sub, e]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The value of the identity at `x` is `x`. -/
lemma eval_id (x : SlowReal 𝔐) : SlowReal.REq (SlowRealFun.id.eval x (inDom_id x)) x :=
  SlowReal.rEq_of_val_eq fun n ↦
    (val_eval _ n).trans (val_id (x.valid n) n)

/-- The constant function `x ↦ y`, with `f(q)_i = y_i`. Here `y` need not have a rate. -/
noncomputable def const (y : SlowReal 𝔐) : SlowRealFun 𝔐 where
  seq p := y.seq (π₂ p)
  valid q i := y.valid _
  mem_funs := by
    have := y.mem_funs
    exact RCA₀.fun_mem

/-- The rationals of a constant function. -/
lemma val_const (y : SlowReal 𝔐) (q i : 𝔐.N) : (const y).val q i = y.val i := by
  simp [SlowRealFun.val, const, SlowReal.val]

/-- Every real is in the domain of a constant function. -/
lemma inDom_const (x y : SlowReal 𝔐) : (const y).InDom x := by
  intro ε hε
  obtain ⟨N, hN⟩ := y.cauchy_val ε hε
  refine ⟨1, one_pos, N, fun q r _ _ _ _ i j hi hj ↦ ?_⟩
  simpa only [val_const] using hN i j hi hj

/-- The value of the constant function `x ↦ y` is `y`. -/
lemma eval_const (x y : SlowReal 𝔐) : SlowReal.REq ((const y).eval x (inDom_const x y)) y :=
  SlowReal.rEq_of_val_eq fun n ↦ (val_eval _ n).trans (val_const y _ n)

end SlowRealFun

end ReverseMath
