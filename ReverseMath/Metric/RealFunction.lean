module

public import ReverseMath.Metric.Function
public import ReverseMath.Metric.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real-valued continuous functions

Bounds and suprema of continuous functions `F : X → ℝ` on a complete separable metric space `X`, and
uniform continuity of continuous functions between any two such spaces ([Simpson2009], §§II.6 and
IV.2).

## Main definitions

* `ContFun.re F x`: the value `F x` as a real of the model.
* `ContFun.UniformlyContinuous`: for every `ε > 0` one `δ > 0` works for all points.
* `ContFun.HasModulus`: `F` has a modulus of uniform continuity, one function `h` of the model that
  gives such a `δ` for every `ε = 2⁻ⁿ`: `d(x, x') < 2⁻ʰ⁽ⁿ⁾` implies `d(F x, F x') < 2⁻ⁿ`
  ([Simpson2009], Definition IV.2.1).
* `ContFun.IsBounded F`: some natural number `b` of the model has `|F x| ≤ b` for all `x`.
* `ContFun.IsSup F s`: the real `s` is the supremum, the least upper bound of the values `F x`.

## Main results

* `ContFun.exists_reSeq`: the values of `F` along a sequence of points form a sequence of reals.
* `ContFun.exists_delta_re`: `F` is continuous in the usual sense, with `|F x - F x'|` as the
  distance of the values.
* `ContFun.abs_re_sub_le_of_rel`: a fact `(a, r) Φ (b, s)` of the code of `F` gives `|F x - b| ≤ s`
  for `d(x, a) < r`.
* `MetricCode.ContCode.exists_toReal`: a partial function with values in `[p, q]`, read as a partial
  function with values in `ℝ`.
* `MetricCode.ContCode.exists_clamp`, `ContFun.exists_clamp`: from a partial or total function `φ`
  with values in `ℝ`, the function `max(p, min(φ, q))` with values in `[p, q]`.
* `MetricCode.ContCode.exists_affine`: from a partial function `φ` with values in `ℝ`, the function
  `u · φ + v`, for rationals `u` and `v` with `|u| ≤ 1`.

## References

* [Simpson2009], §§II.6, IV.2
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open MetricCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X Y : MetricCode 𝔐}

namespace ContFun

/-! ### Uniform continuity -/

/-- `F` is uniformly continuous: for every `ε > 0` there is `δ > 0` such that
`d(F x, F x') < ε` whenever `d(x, x') < δ` ([Simpson2009], §IV.2). -/
def UniformlyContinuous (F : ContFun X Y) : Prop :=
  ∀ ε : QCode 𝔐.N, 0 < ε → ∃ δ : QCode 𝔐.N, 0 < δ ∧ ∀ x x' : X.Point,
    x.dist x' < ModelReal.ofQ δ → (F x).dist (F x') < ModelReal.ofQ ε

/-- `F` has a modulus of uniform continuity: a function `h` of the model such that
`d(F x, F x') < 2⁻ⁿ` whenever `d(x, x') < 2⁻ʰ⁽ⁿ⁾` ([Simpson2009], Definition IV.2.1). -/
def HasModulus (F : ContFun X Y) : Prop :=
  ∃ h ∈ 𝔐.funs, ∀ (n : 𝔐.N) (x x' : X.Point),
    x.dist x' < ModelReal.ofQ (QCode.twoInvPow (h n)) →
      (F x).dist (F x') < ModelReal.ofQ (QCode.twoInvPow n)

/-- A function with a modulus of uniform continuity is uniformly continuous. -/
lemma HasModulus.uniformlyContinuous {F : ContFun X Y} (h : F.HasModulus) :
    F.UniformlyContinuous := by
  obtain ⟨h, -, hh⟩ := h
  intro ε hε
  obtain ⟨n, hn⟩ := QCode.exists_twoInvPow_lt hε
  exact ⟨_, QCode.twoInvPow_pos (h n), fun x x' hx ↦
    ModelReal.lt_of_lt_of_le (hh n x x' hx) (ModelReal.ofQ_le_ofQ.2 hn.le)⟩

/-! ### Real values -/

/-- The value `F x` of a real-valued function, as a real of the model. -/
noncomputable def re (F : ContFun X (real 𝔐)) (x : X.Point) : ModelReal 𝔐 := (F x).toReal

/-- `F` is bounded: `|F x| ≤ b` for all `x`, for some natural number `b` of the model. -/
def IsBounded (F : ContFun X (real 𝔐)) : Prop := ∃ b : 𝔐.N, ∀ x, (F.re x).DistLe 0 (QCode.ofV b)

/-- `s` is the supremum of `F`: the least upper bound of the values `F x`. -/
def IsSup (F : ContFun X (real 𝔐)) (s : ModelReal 𝔐) : Prop :=
  (∀ x, F.re x ≤ s) ∧ ∀ b : ModelReal 𝔐, (∀ x, F.re x ≤ b) → s ≤ b

variable {F : ContFun X (real 𝔐)}

/-- The distance of two values is `|F x - F x'|`. -/
lemma mk_dist_eval (F : ContFun X (real 𝔐)) (x x' : X.Point) :
    RealQuot.mk ((F x).dist (F x')) = |RealQuot.mk (F.re x) - RealQuot.mk (F.re x')| :=
  mk_dist_real _ _

/-- Equal points have equal real values. -/
lemma mk_re_congr (F : ContFun X (real 𝔐)) {x x' : X.Point} (h : x ≈ x') :
    RealQuot.mk (F.re x) = RealQuot.mk (F.re x') := equiv_real_iff.1 (F.eval_congr h)

/-- The values of `F` along a sequence of points form a sequence of reals of the model. -/
theorem exists_reSeq (F : ContFun X (real 𝔐)) (x : PointSeq X) :
    ∃ y : RealSeq 𝔐, ∀ n, RealQuot.mk (y.row n) = RealQuot.mk (F.re (x.row n)) := by
  obtain ⟨y, hy⟩ := F.exists_evalSeq x
  exact ⟨y.toRealSeq, fun n ↦ equiv_real_iff.1 (hy n)⟩

/-- **Continuity**: for every `ε > 0` there is `δ > 0` such that `|F x - F x'| < ε` for all `x'`
with `d(x, x') < δ`. -/
theorem exists_delta_re (F : ContFun X (real 𝔐)) (x : X.Point) {ε : RealQuot 𝔐} (hε : 0 < ε) :
    ∃ δ : RealQuot 𝔐, 0 < δ ∧ ∀ x', RealQuot.mk (x.dist x') < δ →
      |RealQuot.mk (F.re x) - RealQuot.mk (F.re x')| < ε := by
  obtain ⟨δ, hδ, H⟩ := F.exists_delta x hε
  exact ⟨δ, hδ, fun x' hx' ↦ by rw [← mk_dist_eval]; exact H x' hx'⟩

/-- A fact `(a, r) Φ (b, s)` of the code of `F` implies `|F x - b| ≤ s` for all `x` with
`d(x, a) < r`. -/
lemma abs_re_sub_le_of_rel {a : X.Dense} {r : QCode 𝔐.N} {b : (real 𝔐).Dense} {s : QCode 𝔐.N}
    (h : F.Rel a r b s) {x : X.Point} (hx : x.dist a < ModelReal.ofQ r) :
    |RealQuot.mk (F.re x) - RealQuot.ofQ (ratOf b)| ≤ RealQuot.ofQ s := by
  have := RealQuot.mk_le_mk.2 ((F.hasValue x).2 a r b s h hx)
  rw [mk_dist_real_dense] at this
  exact this

/-- `F` is bounded iff `|F x| ≤ b` in the field of reals, for some natural number `b` of the
model. -/
lemma isBounded_iff : F.IsBounded ↔ ∃ b : 𝔐.N, ∀ x, |RealQuot.mk (F.re x)| ≤ RealQuot.ofV b := by
  refine exists_congr fun b ↦ forall_congr' fun x ↦ ?_
  have e (q : QCode 𝔐.N) : RealQuot.mk (ModelReal.ofQ q) = RealQuot.ofQ q := rfl
  rw [show (0 : ModelReal 𝔐) = ModelReal.ofQ 0 from rfl, ModelReal.distLe_ofQ_iff,
    ← RealQuot.mk_le_mk, ← RealQuot.mk_le_mk, abs_le, _root_.zero_sub, _root_.zero_add,
    RealQuot.ofV_apply, e, e, map_neg RealQuot.ofQ]

end ContFun

/-! ### Functions to `ℝ` and to an interval -/

namespace MetricCode.ContCode

variable {p q : QCode 𝔐.N} {h : p ≤ q}

/-- A continuous partial function `φ` from `X` to `[p, q]` is also one from `X` to `ℝ`, with the
same values. -/
theorem exists_toReal (F : ContCode X (interval p q h)) :
    ∃ G : ContCode X (real 𝔐), ∀ x y, F.HasValue x y → G.HasValue x y.ofRestrict := by
  obtain ⟨G, hG⟩ := F.exists_comp (Z := real 𝔐) (g := fun c ↦ c) RCA₀.fun_mem (fun _ h ↦ h.1)
    fun _ _ ↦ le_rfl
  exact ⟨G, fun x y hy ↦ hG x y _ hy fun _ ↦ le_rfl⟩

/-- For every continuous partial function `φ` from `X` to `ℝ` there is a continuous partial function
from `X` to `[p, q]` with the values `max(p, min(φ(x), q))`. -/
theorem exists_clamp (F : ContCode X (real 𝔐)) (h : p ≤ q) :
    ∃ G : ContCode X (interval p q h), ∀ x y, F.HasValue x y →
      G.HasValue x (clampPt h y.toReal) := by
  have e (b : (real 𝔐).Dense) : RealQuot.mk (intervalReal (ofDense (intervalPt h b.2))) =
      max (RealQuot.ofQ p) (min (RealQuot.ofQ (ratOf b)) (RealQuot.ofQ (𝔐 := 𝔐) q)) := by
    have hmono : Monotone (RealQuot.ofQ (𝔐 := 𝔐)) := fun _ _ h ↦ RealQuot.ofQ_le_ofQ.2 h
    rw [mk_intervalReal_ofDense, show intervalRat (intervalPt h b.2) = max p (min (ratOf b) q) from
      intervalRat_intervalPt_eq h b.2, hmono.map_max, hmono.map_min]
  obtain ⟨G, hG⟩ := F.exists_comp (Z := interval p q h) (g := clamp p q) RCA₀.fun_mem
    (fun _ hb ↦ clamp_mem h hb) fun b b' ↦ by
      have := mk_dist_interval (ofDense (intervalPt h b.2)) (ofDense (intervalPt h b'.2))
      rw [mk_dist_ofDense, e, e] at this
      rw [mk_d_real]
      exact this.trans_le (abs_clamp_sub_clamp_le _ _ _ _)
  refine ⟨G, fun x y hy ↦ hG x y _ hy fun b ↦ ?_⟩
  have := mk_dist_interval (clampPt h y.toReal) (ofDense (intervalPt h b.2))
  rw [mk_clampPt, e] at this
  rw [mk_dist_real_dense]
  exact this.trans_le (abs_clamp_sub_clamp_le _ _ _ _)

/-- For every continuous partial function `φ` from `X` to `ℝ` and all rationals `u` and `v` with
`|u| ≤ 1` there is a continuous partial function from `X` to `ℝ` with the values `u · φ(x) + v`. The
condition on `u` makes `y ↦ u · y + v` a map that increases no distance. -/
theorem exists_affine (F : ContCode X (real 𝔐)) {u : QCode 𝔐.N} (hu : |u| ≤ 1) (v : QCode 𝔐.N) :
    ∃ G : ContCode X (real 𝔐), ∀ x y z, F.HasValue x y →
      RealQuot.mk z.toReal = RealQuot.ofQ u * RealQuot.mk y.toReal + RealQuot.ofQ v →
        G.HasValue x z := by
  have hg {c : 𝔐.N} (hc : qValid c) : qValid (qAdd (qMul u.rep c) v.rep) :=
    qValid_qAdd (qValid_qMul u.valid_rep hc) v.valid_rep
  have e (b : (real 𝔐).Dense) : ratOf ⟨_, hg b.2⟩ = u * ratOf b + v := by
    change QCode.mk _ _ = _
    rw [QCode.mk_qAdd (qValid_qMul u.valid_rep b.2) v.valid_rep, QCode.mk_qMul u.valid_rep b.2,
      QCode.mk_rep, QCode.mk_rep]
    rfl
  have key (s t : RealQuot 𝔐) : |RealQuot.ofQ u * s + RealQuot.ofQ v -
      (RealQuot.ofQ u * t + RealQuot.ofQ v)| ≤ |s - t| := by
    rw [show RealQuot.ofQ u * s + RealQuot.ofQ v - (RealQuot.ofQ u * t + RealQuot.ofQ v) =
      RealQuot.ofQ u * (s - t) by ring, abs_mul, ← RealQuot.ofQ_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) ((RealQuot.ofQ_le_ofQ.2 hu).trans_eq (map_one _))
  obtain ⟨G, hG⟩ := F.exists_comp (Z := real 𝔐) (g := fun c ↦ qAdd (qMul u.rep c) v.rep)
    RCA₀.fun_mem (fun _ hb ↦ hg hb) fun b b' ↦ by
      rw [mk_d_real, mk_d_real, e, e, map_add, map_add, map_mul, map_mul]
      exact key _ _
  refine ⟨G, fun x y z hy hz ↦ hG x y z hy fun b ↦ ?_⟩
  rw [mk_dist_real_dense, mk_dist_real_dense, e, hz, map_add, map_mul]
  exact key _ _

end MetricCode.ContCode

/-- For every continuous function `φ : X → ℝ` there is a continuous function from `X` to `[p, q]`
with the values `max(p, min(φ(x), q))`. -/
theorem ContFun.exists_clamp (F : ContFun X (real 𝔐)) {p q : QCode 𝔐.N} (h : p ≤ q) :
    ∃ G : ContFun X (interval p q h), ∀ x, G x ≈ clampPt h (F.re x) := by
  obtain ⟨G, hG⟩ := F.toContCode.exists_clamp h
  let G' : ContFun X (interval p q h) := ⟨G, fun x ↦ (hG x _ (F.hasValue x)).1⟩
  exact ⟨G', fun x ↦ (G'.hasValue x).unique (hG x _ (F.hasValue x))⟩

end ReverseMath
