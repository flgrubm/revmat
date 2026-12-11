module

public import ReverseMath.Metric.LevelSet
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Tietze extension theorem

In a complete separable metric space `X`, every continuous function on a closed set `C` extends to a
continuous function on `X`. [`RCA₀`](##ReverseMath.RCA₀) proves this for functions with values in an
interval `[p, q]` ([Simpson2009], Theorem II.7.5, for `[-1, 1]`) and for functions with values in
`ℝ`.

A closed set is given by a code of its complement, an open set `U`. A continuous function on `C` is
a continuous partial function `f` on `X` that is defined at every point of `C`
([`ContCode`](##ReverseMath.MetricCode.ContCode)).

## The proof

The extension `g` is defined in one step: `g(x)` is the place where a function `q ↦ D(x, q)` of the
rationals changes its sign from negative to positive. For `x ∈ C` this place has to be `f(x)`; for
`x ∈ U` any place will do, as long as it depends continuously on `x`.

The function `D` is made from three open sets. One is `U`. The other two, `{f < q}` and `{f > q}`,
are given for every rational `q` ([`ContCode.below`](##ReverseMath.MetricCode.ContCode.below),
[`ContCode.above`](##ReverseMath.MetricCode.ContCode.above)); a point `x ∈ C` is in them iff
`f(x) < q`, or `f(x) > q`. The [depth](##ReverseMath.MetricCode.OpenCode.depth) of `x` in an open
set is a real between `0` and `1` that is positive iff `x` is in the set. It replaces the distance
to the complement, which `RCA₀` does not prove to exist. Let

`D(x, q) = depth(x, {f < q}) - depth(x, {f > q}) + q · depth(x, U)`.

* **On `C`** the first two terms decide. The third is `0`, so `D(x, q)` is negative for `q < f(x)`
  and positive for `q > f(x)`. Its sign changes at `f(x)`, and `g(x) = f(x)`.
* **On `U`** the third term decides. It is strictly increasing in `q`, and the difference of the
  first two never decreases and stays between `-1` and `1`. So `D(x, q)` is strictly increasing,
  negative for small `q` and positive for large `q`, and its sign changes at one place.

The function `g` is continuous by
[`ChangesSign.exists_contFun`](##ReverseMath.MetricCode.ChangesSign.exists_contFun). If `f` has
values in `[p, q]`, then so does the extension `max(p, min(g, q))`.

[Simpson2009] builds the extension in infinitely many steps, as a series `g₀ + g₁ + ⋯` in which `gₙ`
approximates what the first `n` functions leave of `f`; one such step is
[`RCA₀.approximateExtension`](##ReverseMath.RCA₀.approximateExtension). That proof has to show that
every `gₙ` is defined at every point. This property is not obviously `Σ⁰₁` or `Π⁰₁`, so it is not
obvious that `RCA₀` proves it by induction on `n`; the proof finds a `Σ⁰₁` property to use instead.
With `g` defined in one step there is no such induction.

## Main definitions

* `TietzeExtension`: the statement for functions with values in an interval `[p, q]`.
* `RealTietzeExtension`: the statement for functions with values in `ℝ`, bounded or not.

## Main results

* `RCA₀.tietzeExtension`, `RCA₀.realTietzeExtension`: `RCA₀` proves both.

## See also

* [`RCA₀.urysohnLemma`](##ReverseMath.RCA₀.urysohnLemma): Urysohn's lemma, proved with the same
  method.
* [`RCA₀.approximateExtension`](##ReverseMath.RCA₀.approximateExtension): the lemma that the proof
  of [Simpson2009] repeats; the proof here does not use it.

## References

* [Simpson2009], §II.7
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open MetricCode

/-- **The Tietze extension theorem** for functions with values in an interval `[p, q]` with rational
endpoints ([Simpson2009], Theorem II.7.5, for `[-1, 1]`): every continuous function `f : C → [p, q]`
on a closed set `C` of `X` has a continuous extension `g : X → [p, q]`. The closed set is the
complement of the open set `U`, and `f` is a continuous partial function that is defined at every
point of `C`. In the formal statement, `f.HasValue x (g x)` says that `f(x) = g(x)`. -/
def TietzeExtension (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ (X : MetricCode 𝔐) (U : OpenCode X) (p q : QCode 𝔐.N) (h : p ≤ q)
    (f : ContCode X (interval p q h)), (∀ x, x ∉ U → f.Defined x) →
      ∃ g : ContFun X (interval p q h), ∀ x, x ∉ U → f.HasValue x (g x)

/-- **The Tietze extension theorem** for functions with values in `ℝ`: every continuous function
`f : C → ℝ` on a closed set `C` of `X`, bounded or not, has a continuous extension `g : X → ℝ`. The
closed set is the complement of the open set `U`, and `f` is a continuous partial function that is
defined at every point of `C`. -/
def RealTietzeExtension (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ (X : MetricCode 𝔐) (U : OpenCode X) (f : ContCode X (real 𝔐)), (∀ x, x ∉ U → f.Defined x) →
    ∃ g : ContFun X (real 𝔐), ∀ x, x ∉ U → f.HasValue x (g x)

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : MetricCode 𝔐} {U : OpenCode X} {f : ContCode X (real 𝔐)}

/-- The function `D(x, q) = depth(x, {f < q}) - depth(x, {f > q}) + q · depth(x, U)`, whose sign
determines the extension. It is written with differences only, because
[`RealSeq.exists_sub`](##ReverseMath.RealSeq.exists_sub) gives sequences of these. -/
private noncomputable def extVal (f : ContCode X (real 𝔐)) (U : OpenCode X) (x : X.Point)
    (q : QCode 𝔐.N) : RealQuot 𝔐 :=
  (f.below.row q.rep).depth x -
    ((f.above.row q.rep).depth x - RealQuot.ofQ q * U.depth x)

/-- For `x ∉ U` the sign of `D(x, q)` is that of `q - f(x)`. -/
private lemma extVal_of_notMem {x : X.Point} (hx : x ∉ U) {y : (real 𝔐).Point}
    (hy : f.HasValue x y) (q : QCode 𝔐.N) :
    (RealQuot.ofQ q < RealQuot.mk y.toReal → extVal f U x q < 0) ∧
      (RealQuot.mk y.toReal < RealQuot.ofQ q → 0 < extVal f U x q) := by
  have hb := hy.mem_below_iff q.valid_rep
  have ha := hy.mem_above_iff q.valid_rep
  rw [QCode.mk_rep] at hb ha
  unfold extVal
  rw [OpenCode.notMem_iff_depth_eq_zero.1 hx, MulZeroClass.mul_zero, _root_.sub_zero]
  constructor <;> intro h
  · rw [OpenCode.notMem_iff_depth_eq_zero.1 (hb.not.2 h.le.not_gt), _root_.zero_sub, neg_lt_zero]
    exact OpenCode.mem_iff_depth_pos.1 (ha.2 h)
  · rw [OpenCode.notMem_iff_depth_eq_zero.1 (ha.not.2 h.le.not_gt), _root_.sub_zero]
    exact OpenCode.mem_iff_depth_pos.1 (hb.2 h)

/-- The values `D(a, q)`, for `a` in the dense set and `q` rational, form a sequence of reals of the
model. -/
private lemma extVal_seq : ∃ E : RealSeq 𝔐, ∀ (a : X.Dense) (c : 𝔐.N) (hc : qValid c),
    RealQuot.mk (E.row ⟪(a : 𝔐.N), c⟫) = extVal f U (ofDense a) (QCode.mk c hc) := by
  obtain ⟨y, hy⟩ := (OpenSeq.const U).exists_depthSeq_dense
  obtain ⟨z, hz⟩ := y.exists_ofQ_mul_pair
  obtain ⟨b, hb⟩ := f.below.exists_depthSeq_dense
  obtain ⟨a', ha⟩ := f.above.exists_depthSeq_dense
  obtain ⟨w, hw⟩ := a'.exists_sub z
  obtain ⟨E, hE⟩ := b.exists_sub w
  refine ⟨E, fun a c hc ↦ ?_⟩
  -- the depths depend only on the rational with the code `c`
  have e : QCode.mk _ (QCode.mk c hc).valid_rep = QCode.mk c hc := QCode.mk_rep _
  have h1 : (f.below.row c).depth (ofDense a) =
      (f.below.row (QCode.mk c hc).rep).depth (ofDense a) :=
    le_antisymm (OpenCode.depth_mono (ContCode.below_mono hc (QCode.valid_rep _) e.ge) _)
      (OpenCode.depth_mono (ContCode.below_mono (QCode.valid_rep _) hc e.le) _)
  have h2 : (f.above.row c).depth (ofDense a) =
      (f.above.row (QCode.mk c hc).rep).depth (ofDense a) :=
    le_antisymm (OpenCode.depth_mono (ContCode.above_anti (QCode.valid_rep _) hc e.le) _)
      (OpenCode.depth_mono (ContCode.above_anti hc (QCode.valid_rep _) e.ge) _)
  rw [hE, hw, hz _ _ hc, hy, hb, ha, OpenSeq.row_const, h1, h2]
  rfl

/-- From `x'` to `x` the value `D(x, q)` grows by at most `(2 + |q|) · d(x, x')`, since each depth
changes by at most `d(x, x')`. -/
private lemma extVal_lipschitz (x x' : X.Point) (q : QCode 𝔐.N) : extVal f U x q ≤
    extVal f U x' q + RealQuot.ofQ (signSlope q) * RealQuot.mk (x.dist x') := by
  have h0 := abs_le.1 ((f.below.row q.rep).abs_depth_sub_le x x')
  have h1 := abs_le.1 ((f.above.row q.rep).abs_depth_sub_le x x')
  have h2 := U.abs_depth_sub_le x x'
  have h3 := (le_abs_self _).trans_eq (abs_mul (RealQuot.ofQ q) (U.depth x - U.depth x'))
  have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (RealQuot.ofQ (𝔐 := 𝔐) q))
  have h5 := mul_nonneg (abs_nonneg (RealQuot.ofQ (𝔐 := 𝔐) q)) (mk_dist_nonneg x x')
  unfold extVal signSlope
  rw [map_add, map_mul, map_ofNat, RealQuot.ofQ_abs]
  linarith

/-- From `p` to `q ≥ p` the value `D(x, ·)` grows by at least `(q - p) · depth(x, U)`, since the set
`{f < q}` grows with `q` and the set `{f > q}` shrinks. -/
private lemma extVal_add_le (x : X.Point) {p q : QCode 𝔐.N} (h : p ≤ q) :
    extVal f U x p + (RealQuot.ofQ q - RealQuot.ofQ p) * U.depth x ≤ extVal f U x q := by
  have h' : QCode.mk _ p.valid_rep ≤ QCode.mk _ q.valid_rep := by rwa [QCode.mk_rep, QCode.mk_rep]
  have h1 := OpenCode.depth_mono (ContCode.below_mono (F := f) _ _ h') x
  have h2 := OpenCode.depth_mono (ContCode.above_anti (F := f) _ _ h') x
  unfold extVal
  linarith

/-- For `x ∈ U` some rational `q` has `q · depth(x, U) > 1`. -/
private lemma exists_one_lt_mul {x : X.Point} (hx : x ∈ U) :
    ∃ q : QCode 𝔐.N, 1 < RealQuot.ofQ q * U.depth x := by
  have hpos := OpenCode.mem_iff_depth_pos.1 hx
  obtain ⟨q, hq, -⟩ := RealQuot.exists_ofQ_between (lt_add_one (1 / U.depth x))
  exact ⟨q, (div_lt_iff₀ hpos).1 hq⟩

/-- If `f` is defined outside `U`, then `D` satisfies the hypotheses of
[`ChangesSign.exists_contFun`](##ReverseMath.MetricCode.ChangesSign.exists_contFun). -/
private lemma changesSign (hf : ∀ x, x ∉ U → f.Defined x) : ChangesSign (extVal f U) where
  seq := extVal_seq
  lipschitz := extVal_lipschitz
  mono x p q h := by
    have := mul_nonneg (sub_nonneg.2 (RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 h)) (U.depth_nonneg x)
    linarith [extVal_add_le (f := f) (U := U) x h]
  located x p q h := by
    have hpq := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 h
    by_cases hx : x ∈ U
    · have := mul_pos (sub_pos.2 hpq) (OpenCode.mem_iff_depth_pos.1 hx)
      rcases lt_or_ge (extVal f U x p) 0 with h' | h'
      · exact .inl h'
      · exact .inr (by linarith [extVal_add_le (f := f) (U := U) x h.le])
    · obtain ⟨y, hy⟩ := (hf x hx).exists_hasValue
      rcases lt_or_ge (RealQuot.ofQ p) (RealQuot.mk y.toReal) with h' | h'
      · exact .inl ((extVal_of_notMem hx hy p).1 h')
      · exact .inr ((extVal_of_notMem hx hy q).2 (h'.trans_lt hpq))
  lower x := by
    by_cases hx : x ∈ U
    · obtain ⟨q, hq⟩ := exists_one_lt_mul hx
      refine ⟨-q, ?_⟩
      unfold extVal
      rw [map_neg]
      linarith [(f.below.row (-q).rep).depth_le_one x, (f.above.row (-q).rep).depth_nonneg x]
    · obtain ⟨y, hy⟩ := (hf x hx).exists_hasValue
      obtain ⟨q, -, hq⟩ := RealQuot.exists_ofQ_between (sub_one_lt (RealQuot.mk y.toReal))
      exact ⟨q, (extVal_of_notMem hx hy q).1 hq⟩
  upper x := by
    by_cases hx : x ∈ U
    · obtain ⟨q, hq⟩ := exists_one_lt_mul hx
      refine ⟨q, ?_⟩
      unfold extVal
      linarith [(f.below.row q.rep).depth_nonneg x, (f.above.row q.rep).depth_le_one x]
    · obtain ⟨y, hy⟩ := (hf x hx).exists_hasValue
      obtain ⟨q, hq, -⟩ := RealQuot.exists_ofQ_between (lt_add_one (RealQuot.mk y.toReal))
      exact ⟨q, (extVal_of_notMem hx hy q).2 hq⟩

/-- **`RCA₀` proves the Tietze extension theorem** for functions with values in `ℝ`.

Proof: the extension `g(x)` is the place where `q ↦ D(x, q)` changes its sign. For `x ∉ U` this
place is `f(x)`. -/
theorem RCA₀.realTietzeExtension (𝔐 : Model.{u}) [RCA₀ 𝔐] : RealTietzeExtension 𝔐 := by
  intro X U f hf
  obtain ⟨g, hg⟩ := (changesSign hf).exists_contFun
  refine ⟨g, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := (hf x hx).exists_hasValue
  refine hy.congr_value (equiv_real_iff.2 (le_antisymm ?_ ?_))
  · exact RealQuot.le_of_forall_ofQ_lt fun q hq ↦ (hg x q).2 ((extVal_of_notMem hx hy q).1 hq)
  · exact RealQuot.le_of_forall_lt_ofQ fun q hq ↦ (hg x q).1 ((extVal_of_notMem hx hy q).2 hq)

/-- **`RCA₀` proves the Tietze extension theorem** for functions with values in `[p, q]`
([Simpson2009], Theorem II.7.5).

Proof: extend `f` as a function with values in `ℝ` to a function `g'` on `X`, and take
`max(p, min(g', q))`. -/
theorem RCA₀.tietzeExtension (𝔐 : Model.{u}) [RCA₀ 𝔐] : TietzeExtension 𝔐 := by
  intro X U p q h f hf
  obtain ⟨f', hf'⟩ := f.exists_toReal
  have hv (x : X.Point) (hx : x ∉ U) := (hf x hx).exists_hasValue
  obtain ⟨g', hg'⟩ := RCA₀.realTietzeExtension 𝔐 X U f' fun x hx ↦
    let ⟨y, hy⟩ := hv x hx
    (hf' x y hy).1
  obtain ⟨g, hg⟩ := g'.exists_clamp h
  refine ⟨g, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hv x hx
  have e : RealQuot.mk (intervalReal y) = RealQuot.mk (g'.re x) :=
    equiv_real_iff.1 ((hf' x y hy).unique (hg' x hx))
  have hy' := intervalReal_mem y
  rw [← RealQuot.mk_le_mk, ← RealQuot.mk_le_mk, e] at hy'
  change RealQuot.ofQ p ≤ _ ∧ _ ≤ RealQuot.ofQ q at hy'
  refine hy.congr_value (Setoid.trans ?_ (Setoid.symm (hg x)))
  rw [equiv_iff, mk_dist_interval, mk_clampPt, e, min_eq_left hy'.2, max_eq_right hy'.1,
    _root_.sub_self, abs_zero]

end ReverseMath
