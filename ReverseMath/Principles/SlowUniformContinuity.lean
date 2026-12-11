module

public import ReverseMath.Numbers.SlowRealFunction
public import ReverseMath.Principles.SlowBolzanoWeierstrass
import ReverseMath.Principles.SlowHeineBorel
import ReverseMath.Metric.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous functions on `[0, 1]` for reals without a rate

Over [`RCA₀`](##ReverseMath.RCA₀), each of the following statements about functions that are
continuous on `[0, 1]`, for reals **without a rate**
([`Numbers.SlowRealFunction`](##ReverseMath.Numbers.SlowRealFunction)), is equivalent to the
conjunction of the cohesive principle [`COH`](##ReverseMath.COH) and the bounding scheme `BΣ⁰₂`
([FreundPischkeUftring2026], Theorem 6.1):

* every such function is uniformly continuous;
* every such function has a maximum and a minimum;
* every such function is bounded.

For the reals **with a rate** the corresponding statements are equivalent to weak König's lemma
([Simpson2009], Theorem IV.2.3;
[`Principles.ContinuousReversals`](##ReverseMath.Principles.ContinuousReversals)). They do not
become weaker without a rate, because weak König's lemma does not imply `COH`
([`not_wkl₀_entails_coh`](##ReverseMath.not_wkl₀_entails_coh)). What `COH` and `BΣ⁰₂` say is
explained in [`Principles.SlowBolzanoWeierstrass`](##ReverseMath.Principles.SlowBolzanoWeierstrass):
together they are equivalent to the Bolzano–Weierstrass theorem for reals without a rate. The proofs
from `COH` and `BΣ⁰₂` are those of an analysis course, which take convergent subsequences.

## Main definitions

* `SlowUniformContinuity 𝔐`, `SlowExtremeValue 𝔐`, `SlowBoundedness 𝔐`: the three statements.

## Main results

* `RCA₀.slowUniformContinuity_iff`, `RCA₀.slowExtremeValue_iff`, `RCA₀.slowBoundedness_iff`: each
  of them is equivalent to `COH` and `BΣ⁰₂`.

## Implementation notes

All proofs go through the statement that bounded sequences of rationals have Cauchy subsequences
([`RatCauchySubsequence`](##ReverseMath.RatCauchySubsequence)), which is equivalent to `COH` and
`BΣ⁰₂`.

* **Uniform continuity.** Suppose that `f` is not uniformly continuous, for some `ε`. Then for every
  `N` there are rationals `p_N`, `q_N` in `[0, 1]` at distance at most `2⁻ᴺ` and indices `i, j ≥ N`
  such that `f(p_N)_i` and `f(q_N)_j` differ by at least `ε`. A subsequence of the `p_N` converges
  to a real `x`, and the same subsequence of the `q_N` converges to `x` too. So `f` is not
  continuous at `x`.
* **Maximum and minimum.** Let `x_n` be the point of the form `j 2⁻ⁿ` in `[0, 1]` for which the
  rational `f(x_n)_n` is greatest. A subsequence of the `x_n` converges to a real `x`. By uniform
  continuity `f(x)` is the maximum. The minimum of `f` is the maximum of `-f`, and a function with a
  maximum and a minimum is bounded.
* **Reversals: a function with ever higher hats.** Suppose that the rationals `q_n` in `[0, 1]` have
  no Cauchy subsequence. Let `f` be the maximum of hats, one for each `n`: the `n`-th hat has height
  `2ⁿ` at `q_n` and falls linearly to `0` at distance `2⁻ⁿ` on both sides. Near a real `x` only
  finitely many hats are not `0`, since otherwise a subsequence of the `q_n` would converge to `x`.
  So `f` is continuous. It is not bounded, since it is at least `2ⁿ` at `q_n`.
* **The same function is not uniformly continuous.** For arbitrarily large `n`, no later `q_m` is
  within `2⁻ⁿ` of `q_n`. Otherwise one could pass from term to term in ever smaller steps and would
  get a Cauchy subsequence. For such an `n`, at distance `2⁻ⁿ / 2` from `q_n` the `n`-th hat has
  fallen to `2ⁿ⁻¹`, the earlier hats are never higher than that, and the later ones are `0`. So `f`
  falls from at least `2ⁿ` to at most `2ⁿ⁻¹` within this short distance.

## References

* [FreundPischkeUftring2026], §6
* [Simpson2009], §IV.2
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

section Principles

variable (𝔐 : Model.{u}) [RCA₀ 𝔐]

/-- Every function that is continuous on `[0, 1]` is uniformly continuous there: for every rational
`ε > 0` there is a rational `δ > 0` with `|f(x) - f(y)| < ε` for all `x`, `y` in `[0, 1]` with
`|x - y| < δ`. The reals have no rate of convergence. -/
def SlowUniformContinuity : Prop := ∀ f : SlowRealFun 𝔐, f.ContinuousOnUnit →
  ∀ ε > 0, ∃ δ > 0, ∀ x y, ∀ hx : f.InDom x, ∀ hy : f.InDom y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    |SlowRealQuot.mk x - SlowRealQuot.mk y| < SlowRealQuot.ofQ δ →
    |SlowRealQuot.mk (f.eval x hx) - SlowRealQuot.mk (f.eval y hy)| < SlowRealQuot.ofQ ε

/-- Every function that is continuous on `[0, 1]` has a maximum and a minimum there. The reals have
no rate of convergence. -/
def SlowExtremeValue : Prop := ∀ f : SlowRealFun 𝔐, f.ContinuousOnUnit →
  (∃ x, ∃ hx : f.InDom x, 0 ≤ x ∧ x ≤ 1 ∧
    ∀ y, ∀ hy : f.InDom y, 0 ≤ y → y ≤ 1 → f.eval y hy ≤ f.eval x hx) ∧
  ∃ x, ∃ hx : f.InDom x, 0 ≤ x ∧ x ≤ 1 ∧
    ∀ y, ∀ hy : f.InDom y, 0 ≤ y → y ≤ 1 → f.eval x hx ≤ f.eval y hy

/-- Every function that is continuous on `[0, 1]` is bounded there: there is a number `b` with
`|f(x)| ≤ b` for all `x` in `[0, 1]`. The reals have no rate of convergence. -/
def SlowBoundedness : Prop := ∀ f : SlowRealFun 𝔐, f.ContinuousOnUnit →
  ∃ b : 𝔐.N, ∀ x, ∀ hx : f.InDom x, 0 ≤ x → x ≤ 1 →
    (f.eval x hx).abs ≤ SlowReal.ofQ (QCode.ofV b)

end Principles

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### Uniform continuity and extreme values -/

/-- `|p - q| ≤ r` for rationals, as a statement about codes. -/
private lemma qLe_qAbs_qSub_iff {p q r : 𝔐.N} (hp : qValid p) (hq : qValid q) (hr : qValid r) :
    qLe (qAbs (qSub p q)) r ↔ |QCode.mk p hp - QCode.mk q hq| ≤ QCode.mk r hr := by
  rw [← QCode.mk_qSub hp hq, ← QCode.mk_qAbs (qValid_qSub hp hq), QCode.mk_le_mk]

/-- `r ≤ |p - q|` for rationals, as a statement about codes. -/
private lemma qLe_qAbs_qSub_iff' {p q r : 𝔐.N} (hp : qValid p) (hq : qValid q) (hr : qValid r) :
    qLe r (qAbs (qSub p q)) ↔ QCode.mk r hr ≤ |QCode.mk p hp - QCode.mk q hq| := by
  rw [← QCode.mk_qSub hp hq, ← QCode.mk_qAbs (qValid_qSub hp hq), QCode.mk_le_mk]

/-- The number `v` codes a counterexample `p = v_00`, `q = v_01`, `i = v_10`, `j = v_11` to the
uniform condition of `RatCauchySubsequence.exists_uniform`, with `|f(p)_i - f(q)_j| ≥ ε`. -/
private def IsCounterexample (f : SlowRealFun 𝔐) (ε : QCode 𝔐.N) (N v : 𝔐.N) : Prop :=
  qValid (π₁ (π₁ v)) ∧ qValid (π₂ (π₁ v)) ∧
    qLe (qOfZ (zNat 0)) (π₁ (π₁ v)) ∧ qLe (π₁ (π₁ v)) (qOfZ (zNat 1)) ∧
    qLe (qAbs (qSub (π₁ (π₁ v)) (π₂ (π₁ v)))) (qInvPow2 N) ∧ N ≤ π₁ (π₂ v) ∧ N ≤ π₂ (π₂ v) ∧
    qLe ε.rep (qAbs (qSub (f.seq ⟪π₁ (π₁ v), π₁ (π₂ v)⟫) (f.seq ⟪π₂ (π₁ v), π₂ (π₂ v)⟫)))

/-- **A sequence of counterexamples**: if for every `N` there are rationals `p`, `q` in `[0, 1]` at
distance at most `2⁻ᴺ` and `i, j ≥ N` with `|f(p)_i - f(q)_j| ≥ ε`, then the model has a function
that gives such `p`, `q`, `i`, `j` for each `N`. -/
private lemma exists_counterexamples {f : SlowRealFun 𝔐} {ε : QCode 𝔐.N}
    (hno : ∀ N, ∃ p q, ∃ hp : qValid p, ∃ hq : qValid q, 0 ≤ QCode.mk p hp ∧ QCode.mk p hp ≤ 1 ∧
      |QCode.mk p hp - QCode.mk q hq| ≤ QCode.twoInvPow N ∧
      ∃ i j, N ≤ i ∧ N ≤ j ∧ ε ≤ |f.val p i - f.val q j|) :
    ∃ F ∈ 𝔐.funs, ∀ N, IsCounterexample f ε N (F N) := by
  have := f.mem_funs
  refine RCA₀.exists_fun_of_sigma01 (fun N ↦ ?_) (by unfold IsCounterexample; rm_definability)
  obtain ⟨p, q, hp, hq, hp0, hp1, hpq, i, j, hi, hj, hε⟩ := hno N
  refine ⟨⟪⟪p, q⟫, ⟪i, j⟫⟫, ?_⟩
  simp only [IsCounterexample, pi₁_pair, pi₂_pair]
  refine ⟨hp, hq, (QCode.mk_le_mk (hx := qValid_qOfZ _)).1 hp0,
    (QCode.mk_le_mk (hy := qValid_qOfZ _)).1 hp1,
    (qLe_qAbs_qSub_iff hp hq (qValid_qInvPow2 N)).2 hpq, hi, hj,
    (qLe_qAbs_qSub_iff' (f.valid p i) (f.valid q j) ε.valid_rep).2 ?_⟩
  rwa [QCode.mk_rep]

/-- **A uniform form of the condition on codes** ([FreundPischkeUftring2026], (6.1)). Let `f` be
continuous on `[0, 1]`. If bounded sequences of rationals have Cauchy subsequences, then for every
`ε > 0` there is `N` with `|f(p)_i - f(q)_j| < ε` for all rationals `p`, `q` in `[0, 1]` at distance
at most `2⁻ᴺ` and all `i, j ≥ N`. Otherwise the model finds a counterexample `(p_N, q_N, i, j)` for
each `N`. A subsequence of the `p_N` converges to a real `x`, and the condition for `x` to be in the
domain of `f` fails. -/
private lemma RatCauchySubsequence.exists_uniform (h : RatCauchySubsequence 𝔐) {f : SlowRealFun 𝔐}
    (hf : f.ContinuousOnUnit) {ε : QCode 𝔐.N} (hε : 0 < ε) :
    ∃ N, ∀ p q, ∀ hp : qValid p, ∀ hq : qValid q, 0 ≤ QCode.mk p hp → QCode.mk p hp ≤ 1 →
      0 ≤ QCode.mk q hq → QCode.mk q hq ≤ 1 →
      |QCode.mk p hp - QCode.mk q hq| ≤ QCode.twoInvPow N →
      ∀ i j, N ≤ i → N ≤ j → |f.val p i - f.val q j| < ε := by
  by_contra! hno
  obtain ⟨F, hF, hFR⟩ := exists_counterexamples (f := f) (ε := ε) fun N ↦
    let ⟨p, q, hp, hq, hp0, hp1, _, _, h⟩ := hno N
    ⟨p, q, hp, hq, hp0, hp1, h⟩
  have hp (N : 𝔐.N) := (hFR N).1
  have hq (N : 𝔐.N) := (hFR N).2.1
  have h0 (N : 𝔐.N) : 0 ≤ QCode.mk _ (hp N) :=
    (QCode.mk_le_mk (hx := qValid_qOfZ _)).2 (hFR N).2.2.1
  have h1 (N : 𝔐.N) : QCode.mk _ (hp N) ≤ 1 :=
    (QCode.mk_le_mk (hy := qValid_qOfZ _)).2 (hFR N).2.2.2.1
  obtain ⟨g, hg, hmono, hC⟩ := h (fun N ↦ π₁ (π₁ (F N))) RCA₀.fun_mem hp
    ⟨1, fun N ↦ abs_le.2 ⟨by linarith [h0 N], h1 N⟩⟩
  have hge := RCA₀.le_apply_of_strictMono hg hmono
  let x : SlowReal 𝔐 := ⟨fun n ↦ π₁ (π₁ (F (g n))), fun n ↦ hp _, RCA₀.fun_mem, hC⟩
  obtain ⟨δ, hδ, N, hN⟩ := hf x
    (SlowReal.le_of_eventually 0 fun n _ ↦ (SlowReal.val_zero n).trans_le (h0 _))
    (SlowReal.le_of_eventually 0 fun n _ ↦ (h1 _).trans_eq (SlowReal.val_one n).symm) ε hε
  obtain ⟨M, hM⟩ := x.exists_abs_mk_sub_ofQ_val_le (half_pos hδ)
  obtain ⟨k, hk⟩ := QCode.exists_twoInvPow_lt (half_pos hδ)
  set n := N + M + k
  have hNn : N ≤ g n := (le_self_add.trans le_self_add).trans (hge n)
  have hxp := hM n (le_add_self.trans le_self_add)
  obtain ⟨-, -, -, -, hpq, hi, hj, hfar⟩ := hFR (g n)
  rw [qLe_qAbs_qSub_iff (hp _) (hq _) (qValid_qInvPow2 _)] at hpq
  rw [qLe_qAbs_qSub_iff' (f.valid _ _) (f.valid _ _) ε.valid_rep, QCode.mk_rep] at hfar
  have hpq : |QCode.mk _ (hp (g n)) - QCode.mk _ (hq (g n))| < δ / 2 :=
    (hpq.trans (QCode.twoInvPow_antitone (le_add_self.trans (hge n)))).trans_lt hk
  have e : (SlowRealQuot.ofQ δ : SlowRealQuot 𝔐) =
      SlowRealQuot.ofQ (δ / 2) + SlowRealQuot.ofQ (δ / 2) := by rw [← map_add, add_halves]
  have hδ2 : (0 : SlowRealQuot 𝔐) < SlowRealQuot.ofQ (δ / 2) := SlowRealQuot.ofQ_pos.2 (half_pos hδ)
  have hpq' := (SlowRealQuot.abs_ofQ_sub_ofQ_lt (𝔐 := 𝔐)).2 hpq
  refine absurd hfar (_root_.not_le.2 (hN _ _ (hp (g n)) (hq (g n)) ?_ ?_ _ _ (hNn.trans hi)
    (hNn.trans hj)))
  · exact hxp.trans_lt (by rw [e]; linarith)
  · rw [e]
    exact (abs_sub_le _ (SlowRealQuot.ofQ (QCode.mk _ (hp (g n)))) _).trans_lt
      (add_lt_add_of_le_of_lt hxp hpq')

/-- **Cauchy subsequences give uniform continuity** ([FreundPischkeUftring2026], Theorem 6.1). Two
reals at distance less than `2⁻ᴺ / 3` have rationals in `[0, 1]` that are eventually at distance at
most `2⁻ᴺ`, so `RatCauchySubsequence.exists_uniform` applies to them. -/
theorem RatCauchySubsequence.slowUniformContinuity (h : RatCauchySubsequence 𝔐) :
    SlowUniformContinuity 𝔐 := by
  intro f hf ε hε
  obtain ⟨N, hN⟩ := h.exists_uniform hf (half_pos hε)
  have hp := QCode.twoInvPow_pos N
  refine ⟨QCode.twoInvPow N / 3, by positivity, fun x y hx hy hx0 hx1 hy0 hy1 hxy ↦ ?_⟩
  obtain ⟨x', hxx, hx'⟩ := SlowReal.exists_rEq_mem_unit hx0 hx1
  obtain ⟨y', hyy, hy'⟩ := SlowReal.exists_rEq_mem_unit hy0 hy1
  rw [SlowRealQuot.mk_eq_mk.2 (SlowRealFun.eval_rEq_eval hx (hx.congr hxx) hxx),
    SlowRealQuot.mk_eq_mk.2 (SlowRealFun.eval_rEq_eval hy (hy.congr hyy) hyy)]
  rw [SlowRealQuot.mk_eq_mk.2 hxx, SlowRealQuot.mk_eq_mk.2 hyy] at hxy
  obtain ⟨M, hM⟩ := x'.exists_abs_mk_sub_ofQ_val_le (ε := QCode.twoInvPow N / 3) (by positivity)
  obtain ⟨M', hM'⟩ := y'.exists_abs_mk_sub_ofQ_val_le (ε := QCode.twoInvPow N / 3) (by positivity)
  have hlt : (SlowRealQuot.ofQ (ε / 2) : SlowRealQuot 𝔐) < SlowRealQuot.ofQ ε :=
    SlowRealQuot.ofQ_lt_ofQ.2 (half_lt_self hε)
  refine lt_of_le_of_lt ?_ hlt
  rw [← SlowRealQuot.mk_sub, ← SlowRealQuot.mk_abs]
  refine SlowRealQuot.mk_le_ofQ_of_eventually (max N (max M M')) fun n hn ↦ ?_
  have hnN := (le_max_left _ _).trans hn
  rw [SlowReal.val_abs, SlowReal.val_sub, SlowRealFun.val_eval, SlowRealFun.val_eval]
  refine (hN _ _ (x'.valid n) (y'.valid n) (hx' n).1 (hx' n).2 (hy' n).1 (hy' n).2 ?_ n n hnN
    hnN).le
  have h₁ := abs_le.1 (hM n (((le_max_left _ _).trans (le_max_right _ _)).trans hn))
  have h₂ := abs_le.1 (hM' n (((le_max_right _ _).trans (le_max_right _ _)).trans hn))
  have h₃ := abs_lt.1 hxy
  have e : (SlowRealQuot.ofQ (QCode.twoInvPow N) : SlowRealQuot 𝔐) =
      SlowRealQuot.ofQ (QCode.twoInvPow N / 3) + SlowRealQuot.ofQ (QCode.twoInvPow N / 3) +
        SlowRealQuot.ofQ (QCode.twoInvPow N / 3) := by
    rw [← map_add, ← map_add]; congr 1; ring
  change |x'.val n - y'.val n| ≤ _
  rw [abs_le, ← SlowRealQuot.ofQ_le_ofQ (𝔐 := 𝔐), ← SlowRealQuot.ofQ_le_ofQ (𝔐 := 𝔐), map_neg,
    map_sub, e]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

open MetricCode in
/-- **Cauchy subsequences give a maximum** ([FreundPischkeUftring2026], Theorem 6.1). Let `x_n` be
the point `j 2⁻ⁿ` of `[0, 1]` for which `f(x_n)_n` is greatest, and let a subsequence `x_(g n)`
converge to `x`. Given `y` in `[0, 1]` and `ε > 0`, let `N` be as in
`RatCauchySubsequence.exists_uniform` for `ε / 2`, and `n ≥ N`. The rational `y_n` is within
`2^(-g n)` of some point `q = j 2^(-g n)`, so `f(y)_n = f(y_n)_n` is less than
`f(q)_(g n) + ε / 2 ≤ f(x_(g n))_(g n) + ε / 2 < f(x_(g n))_n + ε = f(x)_n + ε`. -/
private lemma RatCauchySubsequence.exists_max (h : RatCauchySubsequence 𝔐) {f : SlowRealFun 𝔐}
    (hf : f.ContinuousOnUnit) : ∃ x, ∃ hx : f.InDom x, 0 ≤ x ∧ x ≤ 1 ∧
      ∀ y, ∀ hy : f.InDom y, 0 ≤ y → y ≤ 1 → f.eval y hy ≤ f.eval x hx := by
  have := f.mem_funs
  obtain ⟨c, hc, hcmax⟩ := RCA₀.exists_argmax (b := fun n ↦ Exp.exp n)
    (f := fun p ↦ f.seq ⟪gridCode 0 1 (π₁ p) (π₂ p), π₂ p⟫)
    (RCA₀.fun_mem (by unfold gridCode; rm_definability)) RCA₀.fun_mem fun _ _ ↦ f.valid _ _
  have hmem (n : 𝔐.N) := gridCode_mem (𝔐 := 𝔐) zero_le_one (hcmax n).1
  obtain ⟨g, hg, hmono, hC⟩ := h (fun n ↦ gridCode 0 1 (c n) n)
    (RCA₀.fun_mem (by unfold gridCode; rm_definability)) (fun n ↦ qValid_gridCode 0 1 _ _)
    ⟨1, fun n ↦ abs_le.2 ⟨by linarith [(hmem n).1], (hmem n).2⟩⟩
  have hge := RCA₀.le_apply_of_strictMono hg hmono
  let x : SlowReal 𝔐 := ⟨fun n ↦ gridCode 0 1 (c (g n)) (g n), fun n ↦ qValid_gridCode 0 1 _ _,
    RCA₀.fun_mem (by unfold gridCode; rm_definability), hC⟩
  have hx0 : 0 ≤ x :=
    SlowReal.le_of_eventually 0 fun n _ ↦ (SlowReal.val_zero n).trans_le (hmem _).1
  have hx1 : x ≤ 1 :=
    SlowReal.le_of_eventually 0 fun n _ ↦ (hmem _).2.trans_eq (SlowReal.val_one n).symm
  refine ⟨x, hf x hx0 hx1, hx0, hx1, fun y hy hy0 hy1 ↦ ?_⟩
  obtain ⟨y', hyy, hy'⟩ := SlowReal.exists_rEq_mem_unit hy0 hy1
  refine (SlowRealFun.eval_rEq_eval hy (hy.congr hyy) hyy).1.trans fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := h.exists_uniform hf (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hNg : N ≤ g n := hn.trans (hge n)
  obtain ⟨j, hj, hjn⟩ := exists_grid_near (hy' n).1 (hy' n).2 (g n)
  have hgrid := gridCode_mem (𝔐 := 𝔐) zero_le_one hj
  have h₁ := abs_lt.1 (hN _ _ (y'.valid n) (qValid_gridCode 0 1 j (g n)) (hy' n).1 (hy' n).2
    hgrid.1 hgrid.2 (by
      rw [abs_sub_comm, mk_gridCode]
      refine hjn.trans ?_
      rw [_root_.sub_zero, _root_.mul_one]
      exact QCode.twoInvPow_antitone hNg) n (g n) hn hNg)
  have h₂ := (hcmax (g n)).2 j hj
  simp only [pi₁_pair, pi₂_pair] at h₂
  have h₃ := abs_lt.1 (hN _ _ (qValid_gridCode 0 1 (c (g n)) (g n))
    (qValid_gridCode 0 1 (c (g n)) (g n)) (hmem _).1 (hmem _).2 (hmem _).1 (hmem _).2 (by
      rw [_root_.sub_self, abs_zero]; exact (QCode.twoInvPow_pos N).le) (g n) n hNg hn)
  change f.val (y'.seq n) n ≤ f.val (gridCode 0 1 (c (g n)) (g n)) n + ε
  change f.val (gridCode 0 1 j (g n)) (g n) ≤ f.val (gridCode 0 1 (c (g n)) (g n)) (g n) at h₂
  linarith [h₁.2, h₃.2]

/-- **Cauchy subsequences give maxima and minima**: the minimum of `f` is the maximum of `-f`. -/
theorem RatCauchySubsequence.slowExtremeValue (h : RatCauchySubsequence 𝔐) :
    SlowExtremeValue 𝔐 := by
  refine fun f hf ↦ ⟨h.exists_max hf, ?_⟩
  obtain ⟨x, _, hx0, hx1, hmax⟩ := h.exists_max (f := f.neg) fun x h0 h1 ↦ (hf x h0 h1).neg
  refine ⟨x, hf x hx0 hx1, hx0, hx1, fun y hy hy0 hy1 ↦ ?_⟩
  have := SlowRealQuot.mk_le_mk.2 (hmax y hy.neg hy0 hy1)
  rw [SlowRealFun.eval_neg hy, SlowRealFun.eval_neg (hf x hx0 hx1), SlowRealQuot.mk_neg,
    SlowRealQuot.mk_neg, neg_le_neg_iff] at this
  exact SlowRealQuot.mk_le_mk.1 this

/-- Functions with a maximum and a minimum are bounded, since every real is below some number of the
model (the Archimedean property). -/
theorem SlowExtremeValue.slowBoundedness (h : SlowExtremeValue 𝔐) : SlowBoundedness 𝔐 := by
  intro f hf
  obtain ⟨⟨x, hx, -, -, hmax⟩, x', hx', -, -, hmin⟩ := h f hf
  obtain ⟨b, hb⟩ := SlowRealQuot.exists_lt_ofV (SlowRealQuot.mk (f.eval x hx))
  obtain ⟨b', hb'⟩ := SlowRealQuot.exists_lt_ofV (-SlowRealQuot.mk (f.eval x' hx'))
  have h₀ (a : 𝔐.N) : (0 : SlowRealQuot 𝔐) ≤ SlowRealQuot.ofV a := by
    rw [SlowRealQuot.ofV_apply, ← map_zero SlowRealQuot.ofQ, SlowRealQuot.ofQ_le_ofQ,
      ← map_zero QCode.ofV]
    exact QCode.ofV_le_ofV.2 zero_le
  refine ⟨b + b', fun y hy hy0 hy1 ↦ SlowRealQuot.mk_le_mk.1 ?_⟩
  rw [SlowRealQuot.mk_abs, SlowRealQuot.mk_ofQ, ← SlowRealQuot.ofV_apply, map_add]
  have h₁ := SlowRealQuot.mk_le_mk.2 (hmax y hy hy0 hy1)
  have h₂ := SlowRealQuot.mk_le_mk.2 (hmin y hy hy0 hy1)
  exact abs_le.2 ⟨by linarith [h₀ b], by linarith [h₀ b']⟩

/-! ### A function with ever higher hats -/

/-- The number `2ⁿ` as a rational. -/
private noncomputable def height (n : 𝔐.N) : QCode 𝔐.N := QCode.ofV (Exp.exp n)

private lemma height_pos (n : 𝔐.N) : 0 < height n := by
  rw [height, ← map_zero QCode.ofV]; exact QCode.ofV_lt_ofV.2 (exp_pos n)

private lemma height_mul (n : 𝔐.N) : height n * QCode.twoInvPow n = 1 := by
  rw [QCode.twoInvPow_eq_inv]; exact _root_.mul_inv_cancel₀ (height_pos n).ne'

private lemma height_mono {m n : 𝔐.N} (h : m ≤ n) : height m ≤ height n :=
  QCode.ofV_le_ofV.2 (exp_monotone_le.2 h)

private lemma height_succ (n : 𝔐.N) : height (n + 1) = 2 * height n := by
  rw [height, exp_succ, map_mul, map_ofNat]; rfl

/-- The `n`-th hat over the point `q`, as a function of `r`: it has the value `2ⁿ` at `q`, is
linear on both sides of `q`, and is `0` at distance `2⁻ⁿ` or more from `q`. -/
private noncomputable def hat (q : QCode 𝔐.N) (n : 𝔐.N) (r : QCode 𝔐.N) : QCode 𝔐.N :=
  max 0 (height n - height n * height n * |q - r|)

private lemma hat_nonneg (q : QCode 𝔐.N) (n : 𝔐.N) (r : QCode 𝔐.N) : 0 ≤ hat q n r :=
  le_max_left _ _

private lemma hat_self (q : QCode 𝔐.N) (n : 𝔐.N) : hat q n q = height n := by
  rw [hat, _root_.sub_self, abs_zero, MulZeroClass.mul_zero, _root_.sub_zero,
    max_eq_right (height_pos n).le]

private lemma hat_le (q : QCode 𝔐.N) (n : 𝔐.N) (r : QCode 𝔐.N) : hat q n r ≤ height n :=
  max_le (height_pos n).le (sub_le_self _ (by have := height_pos n; positivity))

private lemma hat_eq_zero {q r : QCode 𝔐.N} {n : 𝔐.N} (h : QCode.twoInvPow n ≤ |q - r|) :
    hat q n r = 0 := by
  refine max_eq_left ?_
  have h₁ := mul_le_mul_of_nonneg_left h (mul_pos (height_pos n) (height_pos n)).le
  rw [_root_.mul_assoc, height_mul, _root_.mul_one] at h₁
  linarith

/-- The `n`-th hat is Lipschitz with constant `4ⁿ`. -/
private lemma hat_le_add (q : QCode 𝔐.N) (n : 𝔐.N) (r r' : QCode 𝔐.N) :
    hat q n r ≤ hat q n r' + height n * height n * |r - r'| := by
  have hp := mul_pos (height_pos n) (height_pos n)
  refine max_le (add_nonneg (hat_nonneg _ _ _) (by positivity)) ?_
  have h₁ : |q - r'| ≤ |q - r| + |r - r'| := abs_sub_le _ _ _
  have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
  have h₃ : height n - height n * height n * |q - r'| ≤ hat q n r' := le_max_right _ _
  rw [mul_add] at h₂
  linarith

open Classical in
/-- The code `r`, replaced by a code of `0` if `r` is not the code of a rational. -/
private noncomputable def toRat (r : 𝔐.N) : 𝔐.N := if qValid r then r else qOfZ (zNat 0)

private lemma qValid_toRat (r : 𝔐.N) : qValid (toRat r) := by
  unfold toRat
  split_ifs with h
  exacts [h, qValid_qOfZ _]

/-- The code of `2ⁿ - 4ⁿ · |q - r|`, for codes of `q` and `r`. -/
private noncomputable def slopeCode (q n r : 𝔐.N) : 𝔐.N :=
  qSub (qOfZ (zNat (Exp.exp n))) (qMul (qOfZ (zNat (Exp.exp n * Exp.exp n))) (qAbs (qSub q r)))

private lemma qValid_slopeCode {q r : 𝔐.N} (hq : qValid q) (hr : qValid r) (n : 𝔐.N) :
    qValid (slopeCode q n r) :=
  qValid_qSub (qValid_qOfZ _) (qValid_qMul (qValid_qOfZ _) (qValid_qAbs (qValid_qSub hq hr)))

private lemma mk_slopeCode {q r : 𝔐.N} (hq : qValid q) (hr : qValid r) (n : 𝔐.N) :
    QCode.mk (slopeCode q n r) (qValid_slopeCode hq hr n) =
      height n - height n * height n * |QCode.mk q hq - QCode.mk r hr| := by
  have hd := qValid_qSub hq hr
  simp only [slopeCode]
  rw [QCode.mk_qSub (qValid_qOfZ _) (qValid_qMul (qValid_qOfZ _) (qValid_qAbs hd)),
    QCode.mk_qMul (qValid_qOfZ _) (qValid_qAbs hd), QCode.mk_qAbs hd, QCode.mk_qSub hq hr,
    QCode.mk_qOfZ_zNat, QCode.mk_qOfZ_zNat, map_mul]
  rfl

open Classical in
/-- The code of the rational `hat q n r`, for codes of `q` and `r`. For a number `r` that is not the
code of a rational it is the code of `hat q n 0`. -/
private noncomputable def hatCode (q n r : 𝔐.N) : 𝔐.N :=
  if qLe (qOfZ (zNat 0)) (slopeCode q n (toRat r)) then slopeCode q n (toRat r)
  else qOfZ (zNat 0)

private lemma qValid_hatCode {q : 𝔐.N} (hq : qValid q) (n r : 𝔐.N) : qValid (hatCode q n r) := by
  unfold hatCode
  split_ifs
  exacts [qValid_slopeCode hq (qValid_toRat r) n, qValid_qOfZ _]

private lemma mk_hatCode {q r : 𝔐.N} (hq : qValid q) (hr : qValid r) (n : 𝔐.N) :
    QCode.mk (hatCode q n r) (qValid_hatCode hq n r) = hat (QCode.mk q hq) n (QCode.mk r hr) := by
  have e : toRat r = r := by simp only [toRat, hr, ↓reduceIte]
  have h0 : qLe (qOfZ (zNat 0)) (slopeCode q n r) ↔
      0 ≤ height n - height n * height n * |QCode.mk q hq - QCode.mk r hr| := by
    rw [← mk_slopeCode hq hr]
    exact (QCode.mk_le_mk (hx := qValid_qOfZ _)).symm
  unfold hat
  by_cases h : qLe (qOfZ (zNat 0)) (slopeCode q n r)
  · simp only [hatCode, e, h, ↓reduceIte]
    rw [max_eq_right (h0.1 h)]
    exact mk_slopeCode hq hr n
  · simp only [hatCode, e, h, ↓reduceIte]
    rw [h0, _root_.not_le] at h
    rw [max_eq_left h.le]; rfl

/-- **The maximum of the hats**: for rationals `q_n` there is a function `f` such that `f(r)_i` is
the greatest of the values at `r` of the hats over `q_0, …, q_i`. -/
private lemma exists_hatFun {q : 𝔐.N → 𝔐.N} (hq : q ∈ 𝔐.funs) (hv : ∀ n, qValid (q n)) :
    ∃ f : SlowRealFun 𝔐, ∀ r, ∀ hr : qValid r, ∀ i,
      (∀ n ≤ i, hat (QCode.mk (q n) (hv n)) n (QCode.mk r hr) ≤ f.val r i) ∧
      ∃ n ≤ i, f.val r i = hat (QCode.mk (q n) (hv n)) n (QCode.mk r hr) := by
  have hG : (fun p ↦ hatCode (q (π₁ p)) (π₁ p) (π₁ (π₂ p))) ∈ 𝔐.funs := by
    unfold hatCode slopeCode toRat
    exact RCA₀.fun_mem
  have hGv (n p : 𝔐.N) : qValid (hatCode (q (π₁ ⟪n, p⟫)) (π₁ ⟪n, p⟫) (π₁ (π₂ ⟪n, p⟫))) :=
    qValid_hatCode (hv _) _ _
  obtain ⟨c, hc, hcmax⟩ := RCA₀.exists_argmax (b := fun p ↦ π₂ p) hG RCA₀.fun_mem hGv
  simp only [pi₁_pair, pi₂_pair] at hcmax
  let f : SlowRealFun 𝔐 :=
    { seq := fun p ↦ hatCode (q (c p)) (c p) (π₁ p)
      valid := fun _ _ ↦ qValid_hatCode (hv _) _ _
      mem_funs := by
        unfold hatCode slopeCode toRat
        exact RCA₀.fun_mem }
  have hf (r : 𝔐.N) (hr : qValid r) (i : 𝔐.N) :
      f.val r i = hat (QCode.mk _ (hv (c ⟪r, i⟫))) (c ⟪r, i⟫) (QCode.mk r hr) := by
    simp only [SlowRealFun.val, f, pi₁_pair]
    exact mk_hatCode (hv _) hr _
  refine ⟨f, fun r hr i ↦ ⟨fun n hn ↦ ?_, c ⟪r, i⟫, ?_, hf r hr i⟩⟩
  · have := (hcmax ⟪r, i⟫).2 n (by simpa using hn)
    simp only [pi₁_pair] at this
    rwa [mk_hatCode (hv _) hr, mk_hatCode (hv _) hr, ← hf r hr i] at this
  · simpa using (hcmax ⟪r, i⟫).1

/-- **Near every real, only finitely many hats matter**, if no subsequence of the `q_n` is Cauchy.
The real `x` is in a ball `B_r(a)` that contains none of the `q_n` with `n ≥ N`. So these `q_n` have
some positive distance from all rationals close to `x`, and for large `n` this distance is greater
than `2⁻ⁿ`. -/
private lemma exists_hat_eq_zero {q : 𝔐.N → 𝔐.N} (hq : q ∈ 𝔐.funs) (hv : ∀ n, qValid (q n))
    (hno : ¬∃ g ∈ 𝔐.funs, StrictMono g ∧ SeqCauchy fun n ↦ QCode.mk (q (g n)) (hv (g n)))
    (x : SlowReal 𝔐) : ∃ δ > 0, ∃ K, ∀ p : QCode 𝔐.N,
      |SlowRealQuot.mk x - SlowRealQuot.ofQ p| < SlowRealQuot.ofQ δ →
      ∀ n, K ≤ n → hat (QCode.mk (q n) (hv n)) n p = 0 := by
  obtain ⟨N, a, r, hball, hout⟩ : ∃ N, ∃ a r : QCode 𝔐.N,
      |SlowRealQuot.mk x - SlowRealQuot.ofQ a| < SlowRealQuot.ofQ r ∧
      ∀ i, N ≤ i → r ≤ |QCode.mk (q i) (hv i) - a| := by
    by_contra! h
    exact hno (RCA₀.exists_cauchy_of_accumulation hq hv x h)
  obtain ⟨η, hη, hlt⟩ := SlowRealQuot.exists_ofQ_lt (_root_.sub_pos.2 hball)
  obtain ⟨k, hk⟩ := QCode.exists_twoInvPow_lt (half_pos hη)
  refine ⟨η / 2, half_pos hη, max N k, fun p hp n hn ↦ hat_eq_zero ?_⟩
  refine ((QCode.twoInvPow_antitone ((le_max_right _ _).trans hn)).trans hk.le).trans ?_
  have hpa : |p - a| < r - η / 2 := by
    have h₁ := abs_sub_le (SlowRealQuot.ofQ p) (SlowRealQuot.mk x) (SlowRealQuot.ofQ a)
    rw [abs_sub_comm (SlowRealQuot.ofQ p) (SlowRealQuot.mk x)] at h₁
    have e : (SlowRealQuot.ofQ η : SlowRealQuot 𝔐) =
        SlowRealQuot.ofQ (η / 2) + SlowRealQuot.ofQ (η / 2) := by rw [← map_add, add_halves]
    have h₂ : |(SlowRealQuot.ofQ p : SlowRealQuot 𝔐) - SlowRealQuot.ofQ a| <
        SlowRealQuot.ofQ (r - η / 2) := by rw [map_sub]; linarith
    rwa [SlowRealQuot.abs_ofQ_sub_ofQ_lt] at h₂
  linarith [hout n ((le_max_left _ _).trans hn), abs_sub_le (QCode.mk (q n) (hv n)) p a]

/-- **The maximum of the hats is continuous** if no subsequence of the `q_n` is Cauchy. Near `x` the
hats with index `n ≥ K` are `0` by `exists_hat_eq_zero`. The others are Lipschitz with constant
`4ᴷ`. So for `i, j ≥ K` the values `f(p)_i` and `f(p')_j` are close if `p` and `p'` are. -/
private lemma hatFun_inDom {q : 𝔐.N → 𝔐.N} (hq : q ∈ 𝔐.funs) (hv : ∀ n, qValid (q n))
    (hno : ¬∃ g ∈ 𝔐.funs, StrictMono g ∧ SeqCauchy fun n ↦ QCode.mk (q (g n)) (hv (g n)))
    {f : SlowRealFun 𝔐} (hf : ∀ r, ∀ hr : qValid r, ∀ i,
      (∀ n ≤ i, hat (QCode.mk (q n) (hv n)) n (QCode.mk r hr) ≤ f.val r i) ∧
      ∃ n ≤ i, f.val r i = hat (QCode.mk (q n) (hv n)) n (QCode.mk r hr)) (x : SlowReal 𝔐) :
    f.InDom x := by
  intro ε hε
  obtain ⟨δ, hδ, K, hK⟩ := exists_hat_eq_zero hq hv hno x
  have hH := mul_pos (height_pos K) (height_pos K)
  set H := height K * height K with hHdef
  set η := min δ (ε / H / 2) with hηdef
  have hη : 0 < η := lt_min hδ (by positivity)
  have hHη : H * (η + η) ≤ ε := by
    have h₁ : η + η ≤ ε / H := by linarith [min_le_right δ (ε / H / 2)]
    calc H * (η + η) ≤ H * (ε / H) := mul_le_mul_of_nonneg_left h₁ hH.le
      _ = ε := mul_div_cancel₀ ε hH.ne'
  have hηδ : (SlowRealQuot.ofQ η : SlowRealQuot 𝔐) ≤ SlowRealQuot.ofQ δ :=
    SlowRealQuot.ofQ_le_ofQ.2 (min_le_left _ _)
  -- one of the two inequalities; the other one follows by symmetry
  have key (p p' : 𝔐.N) (hp : qValid p) (hp' : qValid p')
      (h : |SlowRealQuot.mk x - SlowRealQuot.ofQ (QCode.mk p hp)| < SlowRealQuot.ofQ η)
      (h' : |SlowRealQuot.mk x - SlowRealQuot.ofQ (QCode.mk p' hp')| < SlowRealQuot.ofQ η)
      (i j : 𝔐.N) (hj : K ≤ j) : f.val p i < f.val p' j + ε := by
    obtain ⟨n, -, hn⟩ := (hf p hp i).2
    rw [hn]
    rcases le_or_gt K n with hKn | hnK
    · rw [hK _ (h.trans_le hηδ) n hKn]
      linarith [(hat_nonneg _ _ _).trans ((hf p' hp' j).1 0 zero_le)]
    · have hpp := SlowRealQuot.abs_sub_lt_add_of_near h h'
      have h₁ := hat_le_add (QCode.mk (q n) (hv n)) n (QCode.mk p hp) (QCode.mk p' hp')
      have h₂ : height n * height n * |QCode.mk p hp - QCode.mk p' hp'| < ε := by
        have hn' := height_mono hnK.le
        calc height n * height n * |QCode.mk p hp - QCode.mk p' hp'|
            ≤ H * |QCode.mk p hp - QCode.mk p' hp'| := mul_le_mul_of_nonneg_right
              (mul_le_mul hn' hn' (height_pos n).le (height_pos K).le) (abs_nonneg _)
          _ < H * (η + η) := mul_lt_mul_of_pos_left hpp hH
          _ ≤ ε := hHη
      linarith [(hf p' hp' j).1 n (hnK.le.trans hj)]
  refine ⟨η, hη, K, fun p p' hp hp' h h' i j hi hj ↦ abs_lt.2 ⟨?_, ?_⟩⟩
  · linarith [key p' p hp' hp h' h j i hi]
  · linarith [key p p' hp hp' h h' i j hj]

/-- The maximum of the hats is at least `2ⁿ` at `q_n`. -/
private lemma height_le_eval {q : 𝔐.N → 𝔐.N} (hv : ∀ n, qValid (q n)) {f : SlowRealFun 𝔐}
    (hf : ∀ r, ∀ hr : qValid r, ∀ i,
      (∀ n ≤ i, hat (QCode.mk (q n) (hv n)) n (QCode.mk r hr) ≤ f.val r i) ∧
      ∃ n ≤ i, f.val r i = hat (QCode.mk (q n) (hv n)) n (QCode.mk r hr)) (n : 𝔐.N)
    (hdom : f.InDom (SlowReal.ofQ (QCode.mk (q n) (hv n)))) :
    SlowRealQuot.ofQ (height n) ≤ SlowRealQuot.mk (f.eval _ hdom) := by
  rw [← SlowRealQuot.mk_ofQ, SlowRealQuot.mk_le_mk]
  refine SlowReal.le_of_eventually n fun m hm ↦ ?_
  rw [SlowReal.val_ofQ, SlowRealFun.val_eval]
  have h := (hf _ ((SlowReal.ofQ (QCode.mk (q n) (hv n))).valid m) m).1 n hm
  rwa [show QCode.mk _ ((SlowReal.ofQ (QCode.mk (q n) (hv n))).valid m) = QCode.mk (q n) (hv n) from
    SlowReal.val_ofQ _ m, hat_self] at h

/-- **Boundedness gives Cauchy subsequences** ([FreundPischkeUftring2026], Theorem 6.1): if no
subsequence of the `q_n` is Cauchy, the maximum of the hats is continuous, and it is at least `2ⁿ`
at `q_n` for every `n`. -/
theorem SlowBoundedness.ratCauchySubsequence (h : SlowBoundedness 𝔐) :
    RatCauchySubsequence 𝔐 := by
  refine RatCauchySubsequence.of_unit fun q hq hv hq0 ↦ ?_
  by_contra hno
  obtain ⟨f, hf⟩ := exists_hatFun hq hv
  have hdom := hatFun_inDom hq hv hno hf
  obtain ⟨b, hb⟩ := h f fun x _ _ ↦ hdom x
  have h₁ := SlowRealQuot.mk_le_mk.2 (hb _ (hdom (SlowReal.ofQ (QCode.mk (q b) (hv b))))
    (SlowReal.ofQ_le_ofQ.2 (hq0 b).1) (SlowReal.ofQ_le_ofQ.2 (hq0 b).2))
  rw [SlowRealQuot.mk_abs, SlowRealQuot.mk_ofQ] at h₁
  have h₂ := SlowRealQuot.ofQ_le_ofQ.1
    ((height_le_eval hv hf b (hdom _)).trans ((le_abs_self _).trans h₁))
  exact (QCode.ofV_lt_ofV.2 (lt_exp b)).not_ge h₂

/-- **A step below `2^(-g k)` from each term to the next gives a Cauchy sequence**: if `g` is
strictly increasing and `|q_(g (k+1)) - q_(g k)| < 2^(-g k)` for all `k`, then
`|q_(g (i+k)) - q_(g i)| ≤ 2 · (2^(-g i) - 2^(-g (i+k)))` by induction on `k`. -/
private lemma seqCauchy_of_steps {q g : 𝔐.N → 𝔐.N} (hq : q ∈ 𝔐.funs) (hg : g ∈ 𝔐.funs)
    (hv : ∀ n, qValid (q n)) (hmono : StrictMono g)
    (hstep : ∀ k, |QCode.mk (q (g (k + 1))) (hv _) - QCode.mk (q (g k)) (hv _)| <
      QCode.twoInvPow (g k)) : SeqCauchy fun n ↦ QCode.mk (q (g n)) (hv (g n)) := by
  have hdv (a b : 𝔐.N) : qValid (qMul (qOfZ (zNat 2)) (qSub (qInvPow2 a) (qInvPow2 b))) :=
    qValid_qMul (qValid_qOfZ _) (qValid_qSub (qValid_qInvPow2 a) (qValid_qInvPow2 b))
  have hdval (a b : 𝔐.N) : QCode.mk _ (hdv a b) = 2 * (QCode.twoInvPow a - QCode.twoInvPow b) := by
    rw [QCode.mk_qMul (qValid_qOfZ _) (qValid_qSub (qValid_qInvPow2 a) (qValid_qInvPow2 b)),
      QCode.mk_qSub (qValid_qInvPow2 a) (qValid_qInvPow2 b), QCode.mk_qOfZ_two]
    rfl
  have hsum (i k : 𝔐.N) : |QCode.mk (q (g (i + k))) (hv _) - QCode.mk (q (g i)) (hv _)| ≤
      2 * (QCode.twoInvPow (g i) - QCode.twoInvPow (g (i + k))) := by
    rw [← hdval, ← qLe_qAbs_qSub_iff]
    refine RCA₀.induction (P := fun k ↦ qLe (qAbs (qSub (q (g (i + k))) (q (g i))))
      (qMul (qOfZ (zNat 2)) (qSub (qInvPow2 (g i)) (qInvPow2 (g (i + k)))))) ?_ (fun k ih ↦ ?_) k
    · rw [qLe_qAbs_qSub_iff (hv _) (hv _) (hdv _ _), hdval]
      simp
    · rw [qLe_qAbs_qSub_iff (hv _) (hv _) (hdv _ _), hdval] at ih ⊢
      have h₁ := hstep (i + k)
      have h₂ := QCode.twoInvPow_antitone (succ_le_iff_lt.2 (hmono (lt_add_one (i + k))))
      rw [QCode.twoInvPow_succ] at h₂
      have h₃ := abs_sub_le (QCode.mk (q (g (i + k + 1))) (hv _)) (QCode.mk (q (g (i + k))) (hv _))
        (QCode.mk (q (g i)) (hv _))
      simp only [← _root_.add_assoc]
      linarith
  intro ε hε
  obtain ⟨N, hN⟩ := QCode.exists_twoInvPow_lt (ε := ε / 4) (by positivity)
  have hclose (n : 𝔐.N) (hn : N ≤ n) :
      |QCode.mk (q (g n)) (hv _) - QCode.mk (q (g N)) (hv _)| < ε / 2 := by
    obtain ⟨k, rfl⟩ := exists_add_of_le hn
    have h₁ := QCode.twoInvPow_antitone (RCA₀.le_apply_of_strictMono hg hmono N)
    linarith [hsum N k, QCode.twoInvPow_pos (g (N + k))]
  refine ⟨N, fun m n hm hn ↦ ?_⟩
  have h₁ := abs_lt.1 (hclose m hm)
  have h₂ := abs_lt.1 (hclose n hn)
  exact abs_lt.2 ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

/-- **Isolated terms.** If no subsequence of the `q_n` is Cauchy, there are infinitely many `n` such
that no later `q_m` is closer to `q_n` than `2⁻ⁿ`. Otherwise one could pass from every `n ≥ N` to
some `m > n` with `|q_m - q_n| < 2⁻ⁿ`, and repeating this would give a Cauchy subsequence. -/
private lemma exists_isolated {q : 𝔐.N → 𝔐.N} (hq : q ∈ 𝔐.funs) (hv : ∀ n, qValid (q n))
    (hno : ¬∃ g ∈ 𝔐.funs, StrictMono g ∧ SeqCauchy fun n ↦ QCode.mk (q (g n)) (hv (g n)))
    (N : 𝔐.N) : ∃ n, N ≤ n ∧ ∀ m, n < m →
      QCode.twoInvPow n ≤ |QCode.mk (q m) (hv m) - QCode.mk (q n) (hv n)| := by
  by_contra! h
  have hlt (m n : 𝔐.N) : qLt (qAbs (qSub (q m) (q n))) (qInvPow2 n) ↔
      |QCode.mk (q m) (hv m) - QCode.mk (q n) (hv n)| < QCode.twoInvPow n := by
    rw [← QCode.mk_qSub (hv m) (hv n), ← QCode.mk_qAbs (qValid_qSub (hv m) (hv n)),
      QCode.twoInvPow, QCode.mk_lt_mk]
  obtain ⟨F, hF, hFR⟩ := RCA₀.exists_fun_of_sigma01
    (R := fun n m ↦ N ≤ n → n < m ∧ qLt (qAbs (qSub (q m) (q n))) (qInvPow2 n)) fun n ↦ by
      by_cases hn : N ≤ n
      · obtain ⟨m, hm, hmn⟩ := h n hn
        exact ⟨m, fun _ ↦ ⟨hm, (hlt m n).2 hmn⟩⟩
      · exact ⟨0, fun h ↦ absurd h hn⟩
  obtain ⟨g, hg, hg0, hgS⟩ := RCA₀.primrec N (g := fun _ v ↦ F v)
  have hgN (k : 𝔐.N) : N ≤ g k := by
    refine RCA₀.induction (P := fun k ↦ N ≤ g k) hg0.ge (fun k ih ↦ ?_) k
    rw [hgS]
    exact ih.trans (hFR _ ih).1.le
  have hmono : StrictMono g := RCA₀.strictMono_of_lt_succ hg fun k ↦ by
    rw [hgS]; exact (hFR _ (hgN k)).1
  refine hno ⟨g, hg, hmono, seqCauchy_of_steps hq hg hv hmono fun k ↦ ?_⟩
  have := (hFR _ (hgN k)).2
  rw [← hgS, hlt] at this
  exact this

/-- **The maximum of the hats drops near an isolated term**: if `n = k + 1` is as in
`exists_isolated`, all hats are at most `2ᵏ` at a point `p` with `|q_n - p| = 2⁻ⁿ / 2`. The hats
with smaller index are nowhere higher than `2ᵏ`, the `n`-th hat has dropped to half its height, and
the later hats are `0` at `p`. -/
private lemma hat_le_of_isolated {Q : 𝔐.N → QCode 𝔐.N} {k : 𝔐.N} {p : QCode 𝔐.N}
    (hiso : ∀ m, k + 1 < m → QCode.twoInvPow (k + 1) ≤ |Q m - Q (k + 1)|)
    (hp : |Q (k + 1) - p| = QCode.twoInvPow (k + 1) / 2) (m : 𝔐.N) : hat (Q m) m p ≤ height k := by
  rcases lt_trichotomy m (k + 1) with h | rfl | h
  · exact (hat_le _ _ _).trans (height_mono (lt_succ_iff_le.1 h))
  · refine max_le (height_pos k).le ?_
    have h₁ := height_mul (𝔐 := 𝔐) (k + 1)
    have h₂ := height_succ (𝔐 := 𝔐) k
    rw [hp, show height (k + 1) * height (k + 1) * (QCode.twoInvPow (k + 1) / 2) =
      height (k + 1) * (height (k + 1) * QCode.twoInvPow (k + 1)) / 2 by ring, h₁]
    linarith
  · refine (hat_eq_zero ?_).trans_le (height_pos k).le
    have h₁ := QCode.twoInvPow_antitone (succ_le_iff_lt.2 h)
    rw [QCode.twoInvPow_succ] at h₁
    have h₂ := abs_sub_le (Q m) p (Q (k + 1))
    rw [abs_sub_comm p (Q (k + 1)), hp] at h₂
    linarith [hiso m h]

/-- A rational in `[0, 1]` has a rational in `[0, 1]` at each distance `d` with `0 ≤ d ≤ 1 / 2`. -/
private lemma exists_mem_unit_abs_sub_eq {a d : QCode 𝔐.N} (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d)
    (hd' : d ≤ 1 / 2) : ∃ p, (0 ≤ p ∧ p ≤ 1) ∧ |a - p| = d := by
  rcases le_total a (1 / 2) with h | h
  · refine ⟨a + d, ⟨by linarith [ha.1], by linarith⟩, ?_⟩
    rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hd]
  · refine ⟨a - d, ⟨by linarith, by linarith [ha.2]⟩, ?_⟩
    rw [sub_sub_cancel, abs_of_nonneg hd]

/-- **Uniform continuity gives Cauchy subsequences** ([FreundPischkeUftring2026], Theorem 6.1). If
no subsequence of the `q_n` is Cauchy, the maximum `f` of the hats is continuous. For infinitely
many `n` it drops from at least `2ⁿ` at `q_n` to at most `2ⁿ⁻¹` at distance `2⁻ⁿ / 2` from `q_n`. So
`f` is not uniformly continuous. -/
theorem SlowUniformContinuity.ratCauchySubsequence (h : SlowUniformContinuity 𝔐) :
    RatCauchySubsequence 𝔐 := by
  refine RatCauchySubsequence.of_unit fun q hq hv hq0 ↦ ?_
  by_contra hno
  obtain ⟨f, hf⟩ := exists_hatFun hq hv
  have hdom := hatFun_inDom hq hv hno hf
  obtain ⟨δ, hδ, hunif⟩ := h f (fun x _ _ ↦ hdom x) 1 one_pos
  obtain ⟨N, hN⟩ := QCode.exists_twoInvPow_lt hδ
  obtain ⟨n, hn, hiso⟩ := exists_isolated hq hv hno (N + 1)
  obtain ⟨k, rfl⟩ := eq_succ_of_pos (lt_of_lt_of_le (by simp) hn)
  have hd := QCode.twoInvPow_pos (V := 𝔐.N) (k + 1)
  have hd1 : QCode.twoInvPow (k + 1) ≤ (1 : QCode 𝔐.N) :=
    (QCode.twoInvPow_antitone zero_le).trans_eq QCode.twoInvPow_zero
  obtain ⟨p, hp0, hp⟩ := exists_mem_unit_abs_sub_eq (hq0 (k + 1))
    (d := QCode.twoInvPow (k + 1) / 2) (by linarith) (by linarith)
  set a := QCode.mk (q (k + 1)) (hv (k + 1))
  have hlt := hunif (SlowReal.ofQ a) (SlowReal.ofQ p) (hdom _) (hdom _)
    (SlowReal.ofQ_le_ofQ.2 (hq0 _).1) (SlowReal.ofQ_le_ofQ.2 (hq0 _).2)
    (SlowReal.ofQ_le_ofQ.2 hp0.1) (SlowReal.ofQ_le_ofQ.2 hp0.2) (by
      have h₁ : |a - p| < δ := by
        rw [hp]
        have := QCode.twoInvPow_antitone ((le_self_add (a := N) (b := 1)).trans hn)
        linarith
      rwa [SlowRealQuot.mk_ofQ, SlowRealQuot.mk_ofQ, SlowRealQuot.abs_ofQ_sub_ofQ_lt])
  -- `f` is at least `2ᵏ⁺¹` at `q_(k+1)` and at most `2ᵏ` at `p`
  have h₁ := height_le_eval hv hf (k + 1) (hdom _)
  have h₂ : f.eval _ (hdom (SlowReal.ofQ p)) ≤ SlowReal.ofQ (height k) :=
    SlowReal.le_of_eventually 0 fun m _ ↦ by
      rw [SlowReal.val_ofQ, SlowRealFun.val_eval]
      obtain ⟨j, -, hj⟩ := (hf _ ((SlowReal.ofQ p).valid m) m).2
      rw [hj, show QCode.mk _ ((SlowReal.ofQ p).valid m) = p from SlowReal.val_ofQ _ m]
      exact hat_le_of_isolated (Q := fun n ↦ QCode.mk (q n) (hv n)) hiso hp j
  have h₂ := SlowRealQuot.mk_le_mk.2 h₂
  have h₃ : (SlowRealQuot.ofQ 1 : SlowRealQuot 𝔐) ≤ SlowRealQuot.ofQ (height k) :=
    SlowRealQuot.ofQ_le_ofQ.2 (by
      rw [height, ← map_one QCode.ofV]
      exact QCode.ofV_le_ofV.2 (succ_le_iff_lt.2 (exp_pos k) |>.trans' (by simp)))
  rw [height_succ, two_mul, map_add] at h₁
  rw [SlowRealQuot.mk_ofQ] at h₂
  linarith [(abs_lt.1 hlt).2]

/-! ### The equivalences -/

/-- **Uniform continuity of continuous functions on `[0, 1]` is equivalent to `COH` and `BΣ⁰₂`**
over `RCA₀`, for reals without a rate ([FreundPischkeUftring2026], Theorem 6.1). -/
theorem RCA₀.slowUniformContinuity_iff : SlowUniformContinuity 𝔐 ↔ COH 𝔐 ∧ BSigma0 2 𝔐 :=
  ⟨fun h ↦ ratCauchySubsequence_iff.1 h.ratCauchySubsequence,
    fun h ↦ (ratCauchySubsequence_iff.2 h).slowUniformContinuity⟩

/-- **The extreme value theorem on `[0, 1]` is equivalent to `COH` and `BΣ⁰₂`** over `RCA₀`, for
reals without a rate ([FreundPischkeUftring2026], Theorem 6.1). -/
theorem RCA₀.slowExtremeValue_iff : SlowExtremeValue 𝔐 ↔ COH 𝔐 ∧ BSigma0 2 𝔐 :=
  ⟨fun h ↦ ratCauchySubsequence_iff.1 h.slowBoundedness.ratCauchySubsequence,
    fun h ↦ (ratCauchySubsequence_iff.2 h).slowExtremeValue⟩

/-- **Boundedness of continuous functions on `[0, 1]` is equivalent to `COH` and `BΣ⁰₂`** over
`RCA₀`, for reals without a rate ([FreundPischkeUftring2026], Theorem 6.1). -/
theorem RCA₀.slowBoundedness_iff : SlowBoundedness 𝔐 ↔ COH 𝔐 ∧ BSigma0 2 𝔐 :=
  ⟨fun h ↦ ratCauchySubsequence_iff.1 h.ratCauchySubsequence,
    fun h ↦ (ratCauchySubsequence_iff.2 h).slowExtremeValue.slowBoundedness⟩

end ReverseMath
