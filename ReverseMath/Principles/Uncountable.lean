module

public import ReverseMath.Principles.BaireCategory
public import ReverseMath.Metric.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The real numbers are uncountable, in `RCA₀`

[`RCA₀`](##ReverseMath.RCA₀) proves Cantor's theorem that the reals are uncountable: for every
sequence of reals there is a real different from all of them ([Simpson2009], Theorem II.4.9). More
generally, no sequence lists all points of a complete separable metric space without isolated points
([Simpson2009], Corollary II.5.9).

In a model of `RCA₀`, these are statements about the points and the sequences of the model. Seen
from outside, the model may have only countably many reals; then the theorem says that no
enumeration of them is in the model. For example, in the model whose sets are the computable sets,
the reals are the computable reals, and the theorem says that no computable sequence lists all of
them.

## Main definitions

* `MetricCode.NoIsolatedPoints X`: the space `X` has no isolated points, that is, every ball around
  a point contains a different point.
* `PerfectUncountable`: no sequence lists all points of a space without isolated points (a *perfect*
  space).
* `RealUncountable`: no sequence of reals lists all reals.

## Main results

* `RCA₀.isDense_ne`: in a space without isolated points, the points different from all points of a
  given sequence are dense.
* `RCA₀.perfectUncountable`, `RCA₀.realUncountable`: `PerfectUncountable` and `RealUncountable` hold
  in every model of `RCA₀`.

## Implementation notes

As in [Simpson2009], Corollary II.5.9 follows from the Baire category theorem, that the intersection
of a sequence of dense open sets is dense
([`RCA₀.baireCategory`](##ReverseMath.RCA₀.baireCategory)): the points different from `xₖ` form an
open set, which is dense because `xₖ` is not isolated. For the reals, [Simpson2009] gives a direct
proof with nested intervals, before metric spaces are introduced. Here the theorem about the reals
is the case of the space `ℝ`, which has no isolated points.

## References

* [Simpson2009], §§II.4, II.5
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open MetricCode

/-- The space `X` has no isolated points: for every point `x` and every rational `ε > 0` there is a
point `y` different from `x` with `d(x, y) < ε`. Equality of points, `x ≈ y`, means `d(x, y) = 0`,
because different sequences can represent the same point. -/
def MetricCode.NoIsolatedPoints {𝔐 : Model.{u}} [RCA₀ 𝔐] (X : MetricCode 𝔐) : Prop :=
  ∀ (x : X.Point) (ε : QCode 𝔐.N), 0 < ε → ∃ y, ¬x ≈ y ∧ x.dist y < ModelReal.ofQ ε

/-- A complete separable metric space without isolated points is uncountable: for every sequence
`x₀, x₁, …` of points there is a point `y` different from all `xₖ` ([Simpson2009], Corollary
II.5.9). -/
def PerfectUncountable (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ X : MetricCode 𝔐, X.NoIsolatedPoints → ∀ x : PointSeq X, ∃ y : X.Point, ∀ k, ¬x.row k ≈ y

/-- The reals are uncountable: for every sequence `x₀, x₁, …` of reals there is a real `y` different
from all `xₖ` ([Simpson2009], Theorem II.4.9). -/
def RealUncountable (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ x : RealSeq 𝔐, ∃ y : ModelReal 𝔐, ∀ k, ¬(x.row k).REq y

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : MetricCode 𝔐}

/-- For a sequence of points `x₀, x₁, …` there is a sequence of open sets `U₀, U₁, …` such that `Uₖ`
consists of the points different from `xₖ`. The balls of `Uₖ` are the balls `B(a, r)` with
`r < d(xₖ, a)`. Proof: none of them contains `xₖ`. If `y` is different from `xₖ`, then a small ball
around an element of the dense set near `y` contains `y` and is one of them. The sequence has a code
in the model because `r < d(xₖ, a)` is `Σ⁰₁`. -/
private lemma exists_openSeq_ne (x : PointSeq X) :
    ∃ U : OpenSeq X, ∀ k y, y ∈ U.row k ↔ ¬x.row k ≈ y := by
  have hx := x.mem_funs
  have hd := X.distSeq.mem_funs
  have hA := X.carrier_mem
  -- `⟪k, ⟪m, ⟪a, r⟫⟫⟫` is in the code if `m` witnesses the `Σ⁰₁` condition `r < d(xₖ, a)`
  let P (k m a c : 𝔐.N) : Prop := a ∈ X.carrier ∧ qValid c ∧
    qLt (qAdd c (qMul (qOfZ (zNat 2)) (qInvPow2 m)))
      (X.distSeq.seq ⟪⟪x.seq ⟪k, m + 1 + 1⟫, a⟫, m + 1 + 1⟫)
  have hP (k : 𝔐.N) (a : X.Dense) {c : 𝔐.N} (hc : qValid c) : (∃ m, P k m a c) ↔
      ModelReal.ofQ (QCode.mk c hc) < (x.row k).dist a := by
    rw [lt_dist_iff_code _ _ hc]
    exact exists_congr fun m ↦ ⟨fun h ↦ h.2.2, fun h ↦ ⟨a.2, hc, h⟩⟩
  let U : OpenSeq X :=
    { code := {w | P (π₁ w) (π₁ (π₂ w)) (π₁ (π₂ (π₂ w))) (π₂ (π₂ (π₂ w)))}
      code_mem := RCA₀.setOf_mem }
  refine ⟨U, fun k y ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · rintro ⟨a, r, ⟨-, n, c, hc, hp, rfl⟩, hy⟩ h
    have hp' : P k n a c := by simpa [U, OpenSeq.mem_row_code] using hp
    have h1 := RealQuot.mk_lt_mk.2 ((hP k a hc).1 ⟨n, hp'⟩)
    rw [mk_dist_congr_left h] at h1
    exact lt_asymm h1 (RealQuot.mk_lt_mk.2 hy)
  · -- the ball of radius `2 · 2⁻ᵐ` around the term `yₘ` of `y` contains `y`; for large `m` it is a
    -- ball of `Uₖ`
    have hpos := lt_of_le_of_ne (mk_dist_nonneg (x.row k) y) (Ne.symm (equiv_iff.not.1 h))
    obtain ⟨m, hm⟩ := RealQuot.exists_twoInvPow_lt (ε := RealQuot.mk ((x.row k).dist y) / 4)
      (by positivity)
    have hm0 := QCode.twoInvPow_pos m
    have h0 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) m
    have h1 := mk_dist_term_le y m
    have h2 := mk_dist_triangle (x.row k) (y.term m) y
    rw [mk_dist_comm (ofDense (y.term m)) y] at h2
    have e : RealQuot.ofQ (𝔐 := 𝔐) (2 * QCode.twoInvPow m) =
        2 * RealQuot.ofQ (QCode.twoInvPow m) := by
      rw [map_mul, map_ofNat]
    obtain ⟨n, hn⟩ := (hP k (y.term m) (2 * QCode.twoInvPow m).valid_rep).2
      (RealQuot.mk_lt_mk.1 (by
        rw [QCode.mk_rep]
        change RealQuot.ofQ _ < _
        linarith))
    refine ⟨y.term m, 2 * QCode.twoInvPow m, ⟨by positivity, n, _, _, ?_, QCode.mk_rep _⟩,
      RealQuot.mk_lt_mk.1 ?_⟩
    · simpa [U, OpenSeq.mem_row_code] using hn
    · change _ < RealQuot.ofQ _
      linarith

/-- In a space without isolated points, the points different from all points `xₖ` of a sequence
are dense. Proof: for every `k`, the points different from `xₖ` form an open set. It is dense,
because `xₖ` is not isolated. So the Baire category theorem applies. -/
theorem RCA₀.isDense_ne (hX : X.NoIsolatedPoints) (x : PointSeq X) :
    IsDense {y : X.Point | ∀ k, ¬x.row k ≈ y} := by
  obtain ⟨U, hU⟩ := exists_openSeq_ne x
  have hdense (k : 𝔐.N) : IsDense {y | y ∈ U.row k} := by
    intro z ε hε
    by_cases hz : x.row k ≈ z
    · obtain ⟨y, hy, hd⟩ := hX z ε hε
      exact ⟨y, (hU k y).2 fun h ↦ hy (Setoid.trans (Setoid.symm hz) h), hd⟩
    · refine ⟨z, (hU k z).2 hz, RealQuot.mk_lt_mk.1 ?_⟩
      rw [mk_dist_self]
      exact RealQuot.ofQ_pos.2 hε
  intro z ε hε
  obtain ⟨y, hy, hd⟩ := RCA₀.baireCategory X U hdense z ε hε
  exact ⟨y, fun k ↦ (hU k y).1 (hy k), hd⟩

/-- **Uncountability of spaces without isolated points** is provable in `RCA₀` ([Simpson2009],
Corollary II.5.9): by `RCA₀.isDense_ne`, the points different from all `xₖ` are dense, so there is
one. -/
theorem RCA₀.perfectUncountable : PerfectUncountable 𝔐 := by
  intro X hX x
  obtain ⟨a, ha⟩ := X.carrier_nonempty
  obtain ⟨y, hy, -⟩ := RCA₀.isDense_ne hX x (ofDense ⟨a, ha⟩) 1 one_pos
  exact ⟨y, hy⟩

/-- The real line has no isolated points: `x + ε / 2` is different from `x`, and its distance to `x`
is less than `ε`. -/
lemma MetricCode.noIsolatedPoints_real : (real 𝔐).NoIsolatedPoints := by
  intro x ε hε
  refine ⟨Point.ofReal (x.toReal + ModelReal.ofQ (ε / 2)), fun h ↦ ?_, RealQuot.mk_lt_mk.1 ?_⟩
  all_goals
    have hε' : (0 : RealQuot 𝔐) < RealQuot.ofQ (ε / 2) := RealQuot.ofQ_pos.2 (by positivity)
  · rw [equiv_real_iff, toReal_ofReal, RealQuot.mk_add] at h
    change _ = _ + RealQuot.ofQ _ at h
    linarith
  · rw [mk_dist_real, toReal_ofReal, RealQuot.mk_add]
    change |_ - (_ + RealQuot.ofQ _)| < RealQuot.ofQ ε
    rw [sub_add_cancel_left, abs_neg, abs_of_pos hε', RealQuot.ofQ_lt_ofQ]
    exact half_lt_self hε

/-- **The reals are uncountable**, provably in `RCA₀` ([Simpson2009], Theorem II.4.9): the real line
is a space without isolated points, so `RCA₀.perfectUncountable` applies. -/
theorem RCA₀.realUncountable : RealUncountable 𝔐 := by
  intro x
  obtain ⟨y, hy⟩ := RCA₀.perfectUncountable (real 𝔐) noIsolatedPoints_real (PointSeq.ofRealSeq x)
  exact ⟨y.toReal, fun k h ↦ hy k (equiv_real_iff.2 (RealQuot.mk_eq_mk.2 h))⟩

end ReverseMath
