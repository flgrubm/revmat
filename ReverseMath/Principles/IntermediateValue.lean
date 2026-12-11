module

public import ReverseMath.Metric.RealFunction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The intermediate value theorem in `RCA₀`

[`RCA₀`](##ReverseMath.RCA₀) proves the intermediate value theorem: if `F : [p, q] → ℝ` is
continuous with `F p < 0 < F q`, then `F x = 0` for some `x` ([Simpson2009], Theorem II.6.6). So
this theorem of analysis needs no set existence axiom beyond `Δ⁰₁` comprehension, the existence of
computable sets.

## Main definitions

* `IntermediateValue`: the intermediate value theorem holds in the model.

## Main results

* `RCA₀.intermediateValue`: it holds in every model of `RCA₀`.
* `RCA₀.bisection_nested`, `RCA₀.abs_sub_le_of_nested`: the intervals of a bisection are nested, and
  their left ends are close to each other.

## Implementation notes

The proof is by bisection, as in [Simpson2009]. The *dyadic grid* consists of the points
`p + j · 2⁻ᵏ · (q - p)` for `j ≤ 2ᵏ`. If `F` is `0` at some point of the grid, that point is the
zero. Otherwise every grid point has either `F x < 0` or `F x > 0`. Both conditions are `Σ⁰₁`,
because some rational approximation of `F x` shows that they hold. So the set `N` of the grid points
with `F x < 0` exists by `Δ⁰₁` comprehension. Primitive recursion with `N` as a parameter halves the
interval again and again, keeping `F < 0` at the left end and `F > 0` at the right end. The ends
converge to a zero.

## References

* [Simpson2009], §II.6
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open MetricCode

/-- The intermediate value theorem: if a continuous function `F : [p, q] → ℝ`, for rationals
`p ≤ q`, has `F p < 0 < F q`, then `F x =ℝ 0` for some point `x` of `[p, q]` ([Simpson2009], Theorem
II.6.6, for `[0, 1]`). -/
def IntermediateValue (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ (p q : QCode 𝔐.N) (h : p ≤ q) (F : ContFun (interval p q h) (real 𝔐)),
    F.re (leftPt p q h) < 0 → 0 < F.re (rightPt p q h) → ∃ x, (F.re x).REq 0

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- If no term of a sequence of reals `x₀, x₁, …` is `0`, the numbers `n` with `xₙ < 0` form a set
of the model. Proof: `xₙ < 0` and its negation, `xₙ > 0`, are both `Σ⁰₁`, so `Δ⁰₁` comprehension
applies. -/
lemma setOf_neg_mem (x : RealSeq 𝔐) (h : ∀ n, RealQuot.mk (x.row n) ≠ 0) :
    {n | RealQuot.mk (x.row n) < 0} ∈ 𝔐.sets := by
  have hx := x.mem_funs
  have h1 (n : 𝔐.N) : RealQuot.mk (x.row n) < 0 ↔ ∃ m, qLt (qAdd (x.seq ⟪n, m⟫)
      (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (qOfZ (zNat 0)) :=
    RealQuot.mk_lt_mk.trans (ModelReal.lt_ofQ_mk_iff_code (x := x.row n) (qValid_qOfZ (zNat 0)))
  have h2 (n : 𝔐.N) : 0 < RealQuot.mk (x.row n) ↔ ∃ m, qLt (qAdd (qOfZ (zNat 0))
      (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (x.seq ⟪n, m⟫) :=
    RealQuot.mk_lt_mk.trans (ModelReal.ofQ_mk_lt_iff_code (x := x.row n) (qValid_qOfZ (zNat 0)))
  have h3 (n : 𝔐.N) : RealQuot.mk (x.row n) < 0 ↔ ¬0 < RealQuot.mk (x.row n) :=
    ⟨fun h ↦ h.not_gt, fun h' ↦ lt_of_le_of_ne (not_lt.1 h') (h n)⟩
  refine RCA₀.setOf_mem (P := fun n ↦ RealQuot.mk (x.row n) < 0) ?_ ?_
  · simp only [h1]
    rm_definability
  · simp only [h3, h2]
    rm_definability

/-- **Nested dyadic intervals**: if `J (k + 1)` is `2 J k` or `2 J k + 1` for every `k`, then the
interval `[J (k + i) / 2ᵏ⁺ⁱ, (J (k + i) + 1) / 2ᵏ⁺ⁱ]` is inside `[J k / 2ᵏ, (J k + 1) / 2ᵏ]`. -/
lemma bisection_nested {J : 𝔐.N → 𝔐.N} (hJ : J ∈ 𝔐.funs)
    (hJS : ∀ k, J (k + 1) = 2 * J k ∨ J (k + 1) = 2 * J k + 1) (k i : 𝔐.N) :
    J k * Exp.exp i ≤ J (k + i) ∧ J (k + i) + 1 ≤ (J k + 1) * Exp.exp i := by
  refine RCA₀.induction (P := fun i ↦ J k * Exp.exp i ≤ J (k + i) ∧
    J (k + i) + 1 ≤ (J k + 1) * Exp.exp i) ?_ (fun i ⟨ih1, ih2⟩ ↦ ?_) i
  · simp
  · have h3 : 2 * (J k * Exp.exp i) ≤ 2 * J (k + i) := by gcongr
    have h4 : 2 * (J (k + i) + 1) ≤ 2 * ((J k + 1) * Exp.exp i) := by gcongr
    have e3 : J k * Exp.exp (i + 1) = 2 * (J k * Exp.exp i) := by rw [exp_succ]; ring
    have e4 : (J k + 1) * Exp.exp (i + 1) = 2 * ((J k + 1) * Exp.exp i) := by
      rw [exp_succ]; ring
    have e5 : 2 * (J (k + i) + 1) = 2 * J (k + i) + 1 + 1 := by ring
    rw [← _root_.add_assoc, e3, e4]
    rw [e5] at h4
    rcases hJS (k + i) with h | h <;> rw [h]
    · exact ⟨h3, le_trans (by simp) h4⟩
    · exact ⟨h3.trans (by simp), h4⟩

open Classical in
/-- **Bisection**: let `N` be a set of the model, whose elements `⟪j, k⟫` stand for the points
`j / 2ᵏ`. Suppose that `0` is in `N` and `1` is not (`⟪0, 0⟫ ∈ N`, `⟪1, 0⟫ ∉ N`), and that `N` does
not distinguish `2 j / 2ᵏ⁺¹` from `j / 2ᵏ`. Then there is a function `J` of the model such that the
interval `[J k / 2ᵏ, (J k + 1) / 2ᵏ]` is inside `[0, 1]`, its left end is in `N` and its right end
is not, for every `k`; and these intervals are nested. -/
lemma exists_bisection {N : Set 𝔐.N} (hN : N ∈ 𝔐.sets) (h0 : ⟪0, 0⟫ ∈ N) (h1 : ⟪1, 0⟫ ∉ N)
    (hd : ∀ j k, ⟪2 * j, k + 1⟫ ∈ N ↔ ⟪j, k⟫ ∈ N) :
    ∃ J ∈ 𝔐.funs, (∀ k, J k + 1 ≤ Exp.exp k ∧ ⟪J k, k⟫ ∈ N ∧ ⟪J k + 1, k⟫ ∉ N) ∧
      ∀ k i, J k * Exp.exp i ≤ J (k + i) ∧ J (k + i) + 1 ≤ (J k + 1) * Exp.exp i := by
  obtain ⟨J, hJ, hJ0, hJS⟩ := RCA₀.primrec (0 : 𝔐.N)
    (g := fun k j ↦ if ⟪2 * j + 1, k + 1⟫ ∈ N then 2 * j + 1 else 2 * j)
  refine ⟨J, hJ, fun k ↦ ?_, fun k i ↦ ?_⟩
  · refine RCA₀.induction (P := fun k ↦ J k + 1 ≤ Exp.exp k ∧ ⟪J k, k⟫ ∈ N ∧ ⟪J k + 1, k⟫ ∉ N)
      ?_ (fun k ⟨ih1, ih2, ih3⟩ ↦ ?_) k
    · rw [hJ0, _root_.zero_add, exp_zero]
      exact ⟨le_rfl, h0, h1⟩
    · have e : 2 * J k + 1 + 1 = 2 * (J k + 1) := by ring
      rw [hJS, exp_succ]
      split_ifs with hc
      · exact ⟨e ▸ by gcongr, hc, by rwa [e, hd]⟩
      · exact ⟨le_trans (by rw [← e]; simp) (show 2 * (J k + 1) ≤ 2 * Exp.exp k by gcongr),
          (hd _ _).2 ih2, hc⟩
  · refine bisection_nested hJ (fun k ↦ ?_) k i
    rw [hJS]
    split_ifs
    · exact .inr rfl
    · exact .inl rfl

/-- If the dyadic interval `[b / 2ᵏ⁺ⁱ, (b + 1) / 2ᵏ⁺ⁱ]` is inside `[a / 2ᵏ, (a + 1) / 2ᵏ]`, the left
ends of the corresponding parts of an interval of length `w` are at distance at most `2⁻ᵏ · w`. -/
lemma abs_sub_le_of_nested (p : QCode 𝔐.N) {w : QCode 𝔐.N} (hw : 0 ≤ w) {a b k i : 𝔐.N}
    (h1 : a * Exp.exp i ≤ b) (h2 : b + 1 ≤ (a + 1) * Exp.exp i) :
    |p + QCode.ofV a * QCode.twoInvPow k * w - (p + QCode.ofV b * QCode.twoInvPow (k + i) * w)| ≤
      QCode.twoInvPow k * w := by
  have hki : QCode.twoInvPow (k + i) * QCode.ofV (Exp.exp i) = QCode.twoInvPow k := by
    have he : (0 : QCode 𝔐.N) < QCode.ofV (Exp.exp i) := by
      rw [← map_zero QCode.ofV, QCode.ofV_lt_ofV]; exact exp_pos i
    rw [QCode.twoInvPow_add, QCode.twoInvPow_eq_inv i, _root_.mul_assoc,
      _root_.inv_mul_cancel₀ he.ne', _root_.mul_one]
  have h1' := QCode.ofV_le_ofV.2 h1
  have h2' := QCode.ofV_le_ofV.2 h2
  simp only [map_add, map_mul, map_one] at h1' h2'
  have ht := mul_nonneg (QCode.twoInvPow_pos (k + i)).le hw
  have h3 := mul_le_mul_of_nonneg_right h1' ht
  have h4 := mul_le_mul_of_nonneg_right h2' ht
  have e3 : QCode.ofV a * QCode.ofV (Exp.exp i) * (QCode.twoInvPow (k + i) * w) =
      QCode.ofV a * QCode.twoInvPow k * w := by rw [← hki]; ring
  have e4 : (QCode.ofV a + 1) * QCode.ofV (Exp.exp i) * (QCode.twoInvPow (k + i) * w) =
      QCode.ofV a * QCode.twoInvPow k * w + QCode.twoInvPow k * w := by rw [← hki]; ring
  have e5 : (QCode.ofV b + 1) * (QCode.twoInvPow (k + i) * w) =
      QCode.ofV b * QCode.twoInvPow (k + i) * w + QCode.twoInvPow (k + i) * w := by ring
  rw [e3] at h3
  rw [e4, e5] at h4
  rw [abs_le]
  constructor <;> linarith

/-- **The limit of the bisection**: nested grid intervals `[J k / 2ᵏ, (J k + 1) / 2ᵏ]` of `[p, q]`
have a common point `x`. After a shift by some `c`, the left end of level `k + c` is within `2⁻ᵏ` of
`x`, and the right end is within `2⁻ᵏ` of the left end. Proof: choose `c` with `2⁻ᶜ · (q - p) ≤ 1`;
then the left ends converge fast. -/
private lemma exists_limit_of_nested {p q : QCode 𝔐.N} (h : p ≤ q) {J : 𝔐.N → 𝔐.N}
    (hJ : J ∈ 𝔐.funs) (hJe : ∀ k, J k + 1 ≤ Exp.exp k)
    (hJJ : ∀ k i, J k * Exp.exp i ≤ J (k + i) ∧ J (k + i) + 1 ≤ (J k + 1) * Exp.exp i) :
    ∃ (x : (interval p q h).Point) (c : 𝔐.N), ∀ k,
      RealQuot.mk (x.dist ((grid p q h).row ⟪J (k + c), k + c⟫)) ≤
        RealQuot.ofQ (QCode.twoInvPow k) ∧
      RealQuot.mk (((grid p q h).row ⟪J (k + c), k + c⟫).dist
        ((grid p q h).row ⟪J (k + c) + 1, k + c⟫)) ≤ RealQuot.ofQ (QCode.twoInvPow k) := by
  obtain ⟨c, hc⟩ := exists_twoInvPow_mul_le (sub_nonneg.2 h)
  have hg : (fun k ↦ ⟪J (k + c), k + c⟫) ∈ 𝔐.funs := RCA₀.fun_mem
  have hfast (n m : 𝔐.N) (hnm : n ≤ m) :
      RealQuot.mk ((((grid p q h).comp _ hg).row n).dist (((grid p q h).comp _ hg).row m)) ≤
        RealQuot.ofQ (QCode.twoInvPow n) := by
    obtain ⟨i, rfl⟩ := le_iff_exists_add.1 hnm
    rw [PointSeq.row_comp, PointSeq.row_comp, mk_dist_interval,
      mk_grid (le_self_add.trans (hJe _)), mk_grid (le_self_add.trans (hJe _)), ← map_sub,
      ← RealQuot.ofQ_abs, RealQuot.ofQ_le_ofQ, show n + i + c = n + c + i by ring]
    exact (abs_sub_le_of_nested p (sub_nonneg.2 h) (hJJ (n + c) i).1 (hJJ (n + c) i).2).trans
      (hc n)
  obtain ⟨x, hx⟩ := ((grid p q h).comp _ hg).exists_lim_of_fast hfast
  refine ⟨x, c, fun k ↦ ⟨?_, ?_⟩⟩
  · have := hx k
    rwa [PointSeq.row_comp, mk_dist_comm] at this
  · have hw := mul_nonneg (QCode.twoInvPow_pos (k + c)).le (sub_nonneg.2 h)
    rw [mk_dist_interval, mk_grid (le_self_add.trans (hJe (k + c))),
      mk_grid (hJe (k + c)), ← map_sub, ← RealQuot.ofQ_abs, RealQuot.ofQ_le_ofQ, map_add,
      map_one, abs_sub_comm]
    refine le_trans (le_of_eq ?_) (hc k)
    rw [abs_of_nonneg] <;> linarith

/-- A continuous function on `[p, q]` is `0` at `x` if points with values `< 0` and points with
values `> 0` come arbitrarily near to `x`. -/
private lemma eq_zero_of_near {X : MetricCode 𝔐} (F : ContFun X (real 𝔐)) (x : X.Point)
    (hneg : ∀ δ : RealQuot 𝔐, 0 < δ → ∃ x', RealQuot.mk (x.dist x') < δ ∧
      RealQuot.mk (F.re x') < 0)
    (hpos : ∀ δ : RealQuot 𝔐, 0 < δ → ∃ x', RealQuot.mk (x.dist x') < δ ∧
      0 < RealQuot.mk (F.re x')) : RealQuot.mk (F.re x) = 0 := by
  refine le_antisymm (not_lt.1 fun h ↦ ?_) (not_lt.1 fun h ↦ ?_)
  · obtain ⟨δ, hδ, H⟩ := F.exists_delta_re x h
    obtain ⟨x', hx', hF⟩ := hneg δ hδ
    have := (abs_lt.1 (H x' hx')).2
    linarith
  · obtain ⟨δ, hδ, H⟩ := F.exists_delta_re x (neg_pos.2 h)
    obtain ⟨x', hx', hF⟩ := hpos δ hδ
    have := (abs_lt.1 (H x' hx')).1
    linarith

/-- **The intermediate value theorem** is provable in `RCA₀` ([Simpson2009], Theorem II.6.6). Proof:
if `F` is `0` at a point of the dyadic grid, this point is the zero. Otherwise the grid points with
negative values form a set `N` of the model. Bisection with `N` gives nested intervals with `F < 0`
at the left ends and `F > 0` at the right ends, so `F` is `0` at their common point. -/
theorem intermediateValue : IntermediateValue 𝔐 := by
  intro p q h F hp hq
  have hp' : RealQuot.mk (F.re (leftPt p q h)) < 0 := RealQuot.mk_lt_mk.2 hp
  have hq' : 0 < RealQuot.mk (F.re (rightPt p q h)) := RealQuot.mk_lt_mk.2 hq
  obtain ⟨y, hy⟩ := F.exists_reSeq (grid p q h)
  by_cases hz : ∃ n, RealQuot.mk (y.row n) = 0
  · obtain ⟨n, hn⟩ := hz
    exact ⟨_, RealQuot.mk_eq_mk.1 ((hy n).symm.trans hn)⟩
  -- the values of `F` at two points depend only on the reals of the points
  have hF {x x' : (interval p q h).Point}
      (hxx : RealQuot.mk (intervalReal x) = RealQuot.mk (intervalReal x')) :
      RealQuot.mk (F.re x) = RealQuot.mk (F.re x') := by
    refine F.mk_re_congr (equiv_iff.2 ?_)
    rw [mk_dist_interval, hxx, _root_.sub_self, abs_zero]
  -- the set `N` of the grid points where `F` is negative, and its boundary at every level
  have hN := setOf_neg_mem y fun n hn ↦ hz ⟨n, hn⟩
  set N := {n | RealQuot.mk (y.row n) < 0}
  have hmem (n : 𝔐.N) : n ∈ N ↔ RealQuot.mk (F.re ((grid p q h).row n)) < 0 := by
    rw [← hy n]; rfl
  have hpos {n : 𝔐.N} (hn : n ∉ N) : 0 < RealQuot.mk (F.re ((grid p q h).row n)) :=
    lt_of_le_of_ne (not_lt.1 ((hmem n).not.1 hn)) fun h0 ↦ hz ⟨n, (hy n).trans h0.symm⟩
  have h0 : ⟪0, 0⟫ ∈ N := by
    rw [hmem, hF (x' := leftPt p q h) (by rw [mk_grid zero_le, mk_leftPt]; simp)]
    exact hp'
  have h1 : ⟪1, 0⟫ ∉ N := by
    rw [hmem, hF (x' := rightPt p q h) (by rw [mk_grid (by simp), mk_rightPt]; simp)]
    exact hq'.not_gt
  have hd (j k : 𝔐.N) : ⟪2 * j, k + 1⟫ ∈ N ↔ ⟪j, k⟫ ∈ N := by
    rw [hmem, hmem, hF (mk_grid_double j k)]
  obtain ⟨J, hJ, hJN, hJJ⟩ := exists_bisection hN h0 h1 hd
  obtain ⟨x, c, hx⟩ := exists_limit_of_nested h hJ (fun k ↦ (hJN k).1) hJJ
  refine ⟨x, RealQuot.mk_eq_mk.1 (eq_zero_of_near F x (fun δ hδ ↦ ?_) fun δ hδ ↦ ?_)⟩
  · obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt hδ
    exact ⟨_, (hx k).1.trans_lt hk, (hmem _).1 (hJN (k + c)).2.1⟩
  · obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt (half_pos hδ)
    refine ⟨_, (mk_dist_triangle x ((grid p q h).row ⟪J (k + c), k + c⟫) _).trans_lt ?_,
      hpos (hJN (k + c)).2.2⟩
    linarith [(hx k).1, (hx k).2]

end RCA₀

end ReverseMath
