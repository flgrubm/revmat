module

public import ReverseMath.Numbers.RealQuot
public import ReverseMath.Numbers.RealCode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Complete separable metric spaces

A model of [`RCA₀`](##ReverseMath.RCA₀) has only numbers and sets of numbers, so a space such as `ℝ`
must be coded by sets of numbers. Separability makes this possible: it is enough to code a countable
dense part. Following [BrownSimpson1986] and [Simpson2009], Definition II.5.1, the code of a
complete separable metric space `Â` is a nonempty set `A` of numbers, the dense set, with a real
`d(a, b)` for all `a, b ∈ A`. The points of `Â` are the sequences `a₀, a₁, …` in `A` that converge
fast, which means `d(aᵢ, aⱼ) ≤ 2⁻ⁱ` for `i < j`. For example, `ℝ` has the set of rationals as `A`,
and its points are the fast Cauchy sequences of rationals, which are the reals of the model
([`Metric.Real`](##ReverseMath.Metric.Real)).

## Main definitions

* `MetricCode 𝔐`: a code of a space in the model `𝔐`: the dense set `A` and the metric on it.
* `MetricCode.Point X`: the points of the space `X`. An element of `A` is a point, by
  `MetricCode.ofDense`.
* `Point.dist x y`: the distance `d(x, y) = limₖ d(aₖ, bₖ)` of `x = (aₖ)` and `y = (bₖ)`, a real of
  the model. Two points are equal, written `x ≈ y`, if `d(x, y) =ℝ 0`, where `=ℝ` is equality of
  reals.
* `PointSeq X`: a sequence of points, given by one function of the model. `PointSeq.Converges` and
  `PointSeq.Cauchy` say that it converges and that it is a Cauchy sequence.
* `MetricCode.restrict X A`: the closure in `X` of a nonempty subset `A` of its dense set, as a
  space of its own.

## Main results

* `MetricCode.abs_d_sub_dist`: `|d(aₖ, bₖ) - d(x, y)| ≤ 2 · 2⁻ᵏ`, so `Point.dist` is the limit that
  defines the distance in [Simpson2009].
* `MetricCode.mk_dist_self`, `mk_dist_comm`, `mk_dist_triangle`: the distance is a pseudometric, a
  metric except that different sequences may have distance `0`. So `≈` is an equivalence relation
  (`Point.setoid`).
* `MetricCode.mk_dist_term_le`: `A` is dense, because `d(x, aₖ) ≤ 2⁻ᵏ` for the terms `aₖ` of `x`.
* `PointSeq.exists_lim_of_fast`: the space is complete: a sequence with `d(xₙ, xₘ) ≤ 2⁻ⁿ` for
  `n ≤ m` converges, provably in `RCA₀` ([Simpson2009], Exercise II.5.2).

## Implementation notes

* Distinct elements of `A` may have distance `0`, as in [Simpson2009]. This is needed for `ℝ`,
  because one rational has many codes.
* The metric is one sequence of reals `distSeq`. Its member with index `⟪a, b⟫`, the number that
  codes the pair of `a` and `b`, is `d(a, b)`. It is defined for all pairs of numbers; only its
  values on `A` are used.
* `d ≥ 0` is not an axiom, because it follows from the others (`MetricCode.mk_d_nonneg`).
* Estimates are proved in the ordered field [`RealQuot 𝔐`](##ReverseMath.RealQuot) of the reals
  modulo `=ℝ`, where `linarith` applies: `RealQuot.mk (x.dist y)` is the distance as an element of
  that field. The lemmas whose names start with `mk_d` or `mk_dist` are about these elements.
* A statement *at the level of codes* speaks about the numbers that code rationals, not about the
  rationals. `MetricCode.dist_lt_iff_code` states `d(x, y) < r` in this form. It shows that the
  condition is `Σ⁰₁`, one quantifier `∃ m` over numbers before a decidable condition, so that it can
  be used in comprehension and induction.

## References

* [Simpson2009], §II.5
* [BrownSimpson1986]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

/-- A code of a complete separable metric space in the model `𝔐`: a nonempty set `A` of numbers, the
dense set, with a pseudometric `d` whose values are reals of `𝔐` ([Simpson2009], Definition II.5.1).
In a pseudometric, different elements may have distance `0`. The space is the completion of `A`; its
points are `MetricCode.Point`. -/
structure MetricCode (𝔐 : Model.{u}) [RCA₀ 𝔐] where
  /-- The dense set `A`. -/
  carrier : Set 𝔐.N
  /-- `A` is a set of the model. -/
  carrier_mem : carrier ∈ 𝔐.sets
  /-- `A` is nonempty. -/
  carrier_nonempty : carrier.Nonempty
  /-- The metric as a sequence of reals: `d(a, b)` is the real with index `⟪a, b⟫`. -/
  distSeq : RealSeq 𝔐
  /-- `d(a, a) = 0`. -/
  dist_self : ∀ a ∈ carrier, (distSeq.row ⟪a, a⟫).REq 0
  /-- `d(a, b) = d(b, a)`. -/
  dist_comm : ∀ a ∈ carrier, ∀ b ∈ carrier, (distSeq.row ⟪a, b⟫).REq (distSeq.row ⟪b, a⟫)
  /-- `d(a, c) ≤ d(a, b) + d(b, c)`. -/
  dist_triangle : ∀ a ∈ carrier, ∀ b ∈ carrier, ∀ c ∈ carrier,
    distSeq.row ⟪a, c⟫ ≤ distSeq.row ⟪a, b⟫ + distSeq.row ⟪b, c⟫

namespace MetricCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- The elements of the dense set `A`. -/
abbrev Dense (X : MetricCode 𝔐) : Type u := X.carrier

/-- The distance `d(a, b)` of two elements of `A`. -/
noncomputable def d (X : MetricCode 𝔐) (a b : X.Dense) : ModelReal 𝔐 := X.distSeq.row ⟪a, b⟫

/-- A point of the space: a sequence `a₀, a₁, …` in `A`, a function of the model, with
`d(aᵢ, aⱼ) ≤ 2⁻ⁱ` for `i < j` ([Simpson2009], Definition II.5.1). -/
structure Point (X : MetricCode 𝔐) where
  /-- The sequence `a₀, a₁, …`. -/
  seq : 𝔐.N → 𝔐.N
  /-- Every term is in `A`. -/
  mem : ∀ k, seq k ∈ X.carrier
  /-- The sequence is a function of the model. -/
  mem_funs : seq ∈ 𝔐.funs
  /-- The sequence converges fast. -/
  cauchy : ∀ i j, i < j → X.d ⟨seq i, mem i⟩ ⟨seq j, mem j⟩ ≤ ModelReal.ofQ (QCode.twoInvPow i)

variable {X Y : MetricCode 𝔐}

/-- The `k`-th term `aₖ` of a point, as an element of `A`. -/
def Point.term (x : X.Point) (k : 𝔐.N) : X.Dense := ⟨x.seq k, x.mem k⟩

/-! ### The metric on the dense set -/

/-- `d(a, a) = 0`. -/
@[simp] lemma mk_d_self (a : X.Dense) : RealQuot.mk (X.d a a) = 0 :=
  RealQuot.mk_eq_of (X.dist_self a a.2)

/-- `d(a, b) = d(b, a)`. -/
lemma mk_d_comm (a b : X.Dense) : RealQuot.mk (X.d a b) = RealQuot.mk (X.d b a) :=
  RealQuot.mk_eq_of (X.dist_comm a a.2 b b.2)

/-- The triangle inequality on `A`. -/
lemma mk_d_triangle (a b c : X.Dense) :
    RealQuot.mk (X.d a c) ≤ RealQuot.mk (X.d a b) + RealQuot.mk (X.d b c) := by
  rw [← RealQuot.mk_add, RealQuot.mk_le_mk]
  exact X.dist_triangle a a.2 b b.2 c c.2

/-- Distances in `A` are nonnegative: `0 = d(a, a) ≤ 2 · d(a, b)`. -/
lemma mk_d_nonneg (a b : X.Dense) : 0 ≤ RealQuot.mk (X.d a b) := by
  have h1 := mk_d_triangle a b a
  rw [mk_d_self, mk_d_comm b a] at h1
  linarith

/-- `d(aᵢ, aⱼ) ≤ 2⁻ⁱ` for `i ≤ j`, for the terms of a point. -/
lemma Point.mk_d_term_le (x : X.Point) {i j : 𝔐.N} (h : i ≤ j) :
    RealQuot.mk (X.d (x.term i) (x.term j)) ≤ RealQuot.ofQ (QCode.twoInvPow i) := by
  rcases h.lt_or_eq with h | rfl
  · exact RealQuot.mk_le_mk.2 (x.cauchy i j h)
  · rw [mk_d_self]
    exact (RealQuot.ofQ_twoInvPow_pos i).le

/-- The distances `d(aₖ, bₖ)` of the terms of two points converge:
`|d(aₖ, bₖ) - d(aₘ, bₘ)| ≤ 2 · 2⁻ᵏ` for `k ≤ m`. -/
lemma abs_d_term_sub_le (x y : X.Point) {k m : 𝔐.N} (h : k ≤ m) :
    |RealQuot.mk (X.d (x.term k) (y.term k)) - RealQuot.mk (X.d (x.term m) (y.term m))| ≤
      2 * RealQuot.ofQ (QCode.twoInvPow k) := by
  have hx := x.mk_d_term_le h
  have hy := y.mk_d_term_le h
  have t1 := mk_d_triangle (x.term k) (x.term m) (y.term k)
  have t2 := mk_d_triangle (x.term m) (y.term m) (y.term k)
  have t3 := mk_d_triangle (x.term m) (x.term k) (y.term m)
  have t4 := mk_d_triangle (x.term k) (y.term k) (y.term m)
  rw [mk_d_comm (y.term m)] at t2
  rw [mk_d_comm (x.term m) (x.term k)] at t3
  rw [abs_le]
  constructor <;> linarith

/-! ### The distance of two points -/

/-- The distance `d(x, y) = limₖ d(aₖ, bₖ)` of the points `x = (aₖ)` and `y = (bₖ)`. A real is a
sequence of rationals; the `k`-th rational of `d(x, y)` is the `(k+2)`-th rational of
`d(a₍ₖ₊₂₎, b₍ₖ₊₂₎)`. The lemma `MetricCode.abs_d_sub_dist` proves that this real is the limit. -/
noncomputable def Point.dist (x y : X.Point) : ModelReal 𝔐 where
  seq k := (X.d (x.term (k + 1 + 1)) (y.term (k + 1 + 1))).seq (k + 1 + 1)
  valid k := (X.d _ _).valid _
  mem_funs := by
    have := x.mem_funs
    have := y.mem_funs
    have := X.distSeq.mem_funs
    have h : (fun k ↦ X.distSeq.seq ⟪⟪x.seq (k + 1 + 1), y.seq (k + 1 + 1)⟫, k + 1 + 1⟫) ∈
        𝔐.funs := RCA₀.fun_mem
    exact h
  cauchy k i := by
    change |(X.d _ _).val (k + 1 + 1) - (X.d _ _).val (k + i + 1 + 1)| ≤ _
    have hk : k + 1 + 1 ≤ k + i + 1 + 1 := by simp
    have h1 := RealQuot.abs_mk_sub_val_le
      (X.d (x.term (k + 1 + 1)) (y.term (k + 1 + 1))) (k + 1 + 1)
    have h2 := RealQuot.abs_mk_sub_val_le
      (X.d (x.term (k + i + 1 + 1)) (y.term (k + i + 1 + 1))) (k + i + 1 + 1)
    have h3 := abs_d_term_sub_le x y hk
    have h4 := RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) hk
    have h5 := RealQuot.ofQ_twoInvPow_succ (𝔐 := 𝔐) (k + 1)
    have h6 := RealQuot.ofQ_twoInvPow_succ (𝔐 := 𝔐) k
    rw [← RealQuot.ofQ_le_ofQ (𝔐 := 𝔐), RealQuot.ofQ_abs, map_sub]
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith

/-- `d(x, y)` is the limit of the distances `d(aₖ, bₖ)` of the terms:
`|d(aₖ, bₖ) - d(x, y)| ≤ 2 · 2⁻ᵏ`. -/
lemma abs_d_sub_dist (x y : X.Point) (k : 𝔐.N) :
    |RealQuot.mk (X.d (x.term k) (y.term k)) - RealQuot.mk (x.dist y)| ≤
      2 * RealQuot.ofQ (QCode.twoInvPow k) := by
  refine RealQuot.le_of_forall_mul_twoInvPow (c := 2) (by norm_num) k fun m hm ↦ ?_
  have hm2 : m ≤ m + 1 + 1 := by simp [_root_.add_assoc]
  have h1 := RealQuot.abs_mk_sub_val_le (x.dist y) m
  have h2 := RealQuot.abs_mk_sub_val_le (X.d (x.term (m + 1 + 1)) (y.term (m + 1 + 1))) (m + 1 + 1)
  have h3 := abs_d_term_sub_le x y (hm.trans hm2)
  have h4 := RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) hm2
  change |_ - RealQuot.ofQ ((X.d (x.term (m + 1 + 1)) (y.term (m + 1 + 1))).val (m + 1 + 1))| ≤ _
    at h1
  rw [abs_le] at *
  constructor <;> linarith

/-- `d(x, x) = 0`. -/
@[simp] lemma mk_dist_self (x : X.Point) : RealQuot.mk (x.dist x) = 0 := by
  refine le_antisymm ?_ ?_ <;>
    refine RealQuot.le_of_forall_mul_twoInvPow (c := 2) (by norm_num) 0 fun m _ ↦ ?_ <;>
    have h := abs_le.1 (abs_d_sub_dist x x m) <;>
    rw [mk_d_self] at h <;>
    linarith

/-- `d(x, y) = d(y, x)`. -/
lemma mk_dist_comm (x y : X.Point) : RealQuot.mk (x.dist y) = RealQuot.mk (y.dist x) := by
  refine le_antisymm ?_ ?_ <;>
    refine RealQuot.le_of_forall_mul_twoInvPow (c := 4) (by norm_num) 0 fun m _ ↦ ?_ <;>
    have h := abs_le.1 (abs_d_sub_dist x y m) <;>
    have h' := abs_le.1 (abs_d_sub_dist y x m) <;>
    rw [mk_d_comm (y.term m)] at h' <;>
    linarith

/-- The triangle inequality `d(x, z) ≤ d(x, y) + d(y, z)`. -/
lemma mk_dist_triangle (x y z : X.Point) :
    RealQuot.mk (x.dist z) ≤ RealQuot.mk (x.dist y) + RealQuot.mk (y.dist z) := by
  refine RealQuot.le_of_forall_mul_twoInvPow (c := 6) (by norm_num) 0 fun m _ ↦ ?_
  have h1 := abs_le.1 (abs_d_sub_dist x y m)
  have h2 := abs_le.1 (abs_d_sub_dist y z m)
  have h3 := abs_le.1 (abs_d_sub_dist x z m)
  have := mk_d_triangle (x.term m) (y.term m) (z.term m)
  linarith

/-- Distances are nonnegative. -/
lemma mk_dist_nonneg (x y : X.Point) : 0 ≤ RealQuot.mk (x.dist y) := by
  have h1 := mk_dist_triangle x y x
  rw [mk_dist_self, mk_dist_comm y x] at h1
  linarith

/-- Equality of points: `x ≈ y` if `d(x, y) =ℝ 0` ([Simpson2009], Definition II.5.1). -/
instance Point.setoid (X : MetricCode 𝔐) : Setoid X.Point where
  r x y := (x.dist y).REq 0
  iseqv := by
    refine ⟨fun x ↦ RealQuot.mk_eq_mk.1 (mk_dist_self x), fun {x y} h ↦ ?_, fun {x y z} h h' ↦ ?_⟩
    · exact RealQuot.mk_eq_mk.1 ((mk_dist_comm y x).trans (RealQuot.mk_eq_mk.2 h))
    · have h1 := RealQuot.mk_eq_mk.2 h
      have h2 := RealQuot.mk_eq_mk.2 h'
      have h3 := mk_dist_triangle x y z
      rw [h1, h2] at h3
      exact RealQuot.mk_eq_mk.1
        (le_antisymm (h3.trans_eq (_root_.add_zero (0 : RealQuot 𝔐))) (mk_dist_nonneg x z))

/-- `x ≈ y` iff `d(x, y) = 0` in the field of reals. -/
lemma equiv_iff {x y : X.Point} : x ≈ y ↔ RealQuot.mk (x.dist y) = 0 := RealQuot.mk_eq_mk.symm

/-- `x ≈ y` iff `d(x, y) ≤ 0`. -/
lemma equiv_iff_le {x y : X.Point} : x ≈ y ↔ RealQuot.mk (x.dist y) ≤ 0 :=
  equiv_iff.trans ⟨le_of_eq, fun h ↦ le_antisymm h (mk_dist_nonneg x y)⟩

/-- Equal points have the same distance to every point. -/
lemma mk_dist_congr_left {x x' : X.Point} (h : x ≈ x') (y : X.Point) :
    RealQuot.mk (x.dist y) = RealQuot.mk (x'.dist y) := by
  have h0 := equiv_iff.1 h
  have h1 := mk_dist_triangle x x' y
  have h2 := mk_dist_triangle x' x y
  rw [mk_dist_comm x' x] at h2
  rw [h0, _root_.zero_add] at h1 h2
  exact le_antisymm h1 h2

/-! ### Elements of `A` as points -/

/-- An element `a` of `A` as a point: the constant sequence. -/
noncomputable def ofDense (a : X.Dense) : X.Point where
  seq _ := a
  mem _ := a.2
  mem_funs := RCA₀.fun_mem
  cauchy i j _ := by
    rw [← RealQuot.mk_le_mk, mk_d_self a]
    exact (RealQuot.ofQ_twoInvPow_pos i).le

noncomputable instance : Coe X.Dense X.Point := ⟨ofDense⟩

/-- On `A`, the distance of points is the metric of the code. -/
@[simp] lemma mk_dist_ofDense (a b : X.Dense) :
    RealQuot.mk ((ofDense a).dist (ofDense b)) = RealQuot.mk (X.d a b) := by
  refine le_antisymm ?_ ?_ <;>
    refine RealQuot.le_of_forall_mul_twoInvPow (c := 2) (by norm_num) 0 fun m _ ↦ ?_ <;>
    have h := abs_le.1 (abs_d_sub_dist (ofDense a) (ofDense b) m) <;>
    change _ ≤ RealQuot.mk (X.d a b) - _ ∧ RealQuot.mk (X.d a b) - _ ≤ _ at h <;>
    linarith

/-- `A` is dense: the `k`-th term `aₖ` of a point `x` satisfies `d(x, aₖ) ≤ 2⁻ᵏ`. -/
lemma mk_dist_term_le (x : X.Point) (k : 𝔐.N) :
    RealQuot.mk (x.dist (x.term k)) ≤ RealQuot.ofQ (QCode.twoInvPow k) := by
  refine RealQuot.le_of_forall_mul_twoInvPow (c := 2) (by norm_num) k fun m hm ↦ ?_
  have h := abs_le.1 (abs_d_sub_dist x (x.term k) m)
  have h' := x.mk_d_term_le hm
  change _ ≤ RealQuot.mk (X.d (x.term m) (x.term k)) - _ ∧ _ at h
  rw [mk_d_comm] at h
  linarith

/-- Two elements of `A` near a point `x` are near each other: `d(a, b) ≤ d(x, a) + d(x, b)`. -/
lemma mk_d_le_of_dist (x : X.Point) (a b : X.Dense) :
    RealQuot.mk (X.d a b) ≤ RealQuot.mk (x.dist a) + RealQuot.mk (x.dist b) := by
  have h := mk_dist_triangle (ofDense a) x b
  rwa [mk_dist_ofDense, mk_dist_comm (ofDense a) x] at h

/-! ### Distances at the level of codes -/

/-- `d(x, y) < r`, for the rational `r` with code `c`, at the level of codes: a `Σ⁰₁` condition on
`c` and the sequences of `x` and `y`. -/
lemma dist_lt_iff_code (x y : X.Point) {c : 𝔐.N} (hc : qValid c) :
    x.dist y < ModelReal.ofQ (QCode.mk c hc) ↔
      ∃ m, qLt (qAdd (X.distSeq.seq ⟪⟪x.seq (m + 1 + 1), y.seq (m + 1 + 1)⟫, m + 1 + 1⟫)
        (qMul (qOfZ (zNat 2)) (qInvPow2 m))) c :=
  ModelReal.lt_ofQ_mk_iff_code hc

/-- `r < d(x, y)`, for the rational `r` with code `c`, at the level of codes: a `Σ⁰₁` condition on
`c` and the sequences of `x` and `y`. -/
lemma lt_dist_iff_code (x y : X.Point) {c : 𝔐.N} (hc : qValid c) :
    ModelReal.ofQ (QCode.mk c hc) < x.dist y ↔
      ∃ m, qLt (qAdd c (qMul (qOfZ (zNat 2)) (qInvPow2 m)))
        (X.distSeq.seq ⟪⟪x.seq (m + 1 + 1), y.seq (m + 1 + 1)⟫, m + 1 + 1⟫) :=
  ModelReal.ofQ_mk_lt_iff_code hc

/-- `d(x, a) < r`, for `a` in `A` and the rational `r` with code `c`, at the level of codes. -/
lemma dist_dense_lt_iff_code (x : X.Point) {a c : 𝔐.N} (ha : a ∈ X.carrier) (hc : qValid c) :
    x.dist (ofDense ⟨a, ha⟩) < ModelReal.ofQ (QCode.mk c hc) ↔
      ∃ m, qLt (qAdd (X.distSeq.seq ⟪⟪x.seq (m + 1 + 1), a⟫, m + 1 + 1⟫)
        (qMul (qOfZ (zNat 2)) (qInvPow2 m))) c :=
  ModelReal.lt_ofQ_mk_iff_code hc

/-! ### Sequences of points -/

/-- A sequence of points of `X`: one function `seq` of the model, with `seq ⟪n, k⟫` the `k`-th term
of the `n`-th point. -/
structure PointSeq (X : MetricCode 𝔐) where
  /-- `seq ⟪n, k⟫` is the `k`-th term of the `n`-th point. -/
  seq : 𝔐.N → 𝔐.N
  /-- Every term is in the dense set. -/
  mem : ∀ n k, seq ⟪n, k⟫ ∈ X.carrier
  /-- The sequence is a function of the model. -/
  mem_funs : seq ∈ 𝔐.funs
  /-- Every row is a point. -/
  cauchy : ∀ n i j, i < j →
    X.d ⟨seq ⟪n, i⟫, mem n i⟩ ⟨seq ⟪n, j⟫, mem n j⟩ ≤ ModelReal.ofQ (QCode.twoInvPow i)

namespace PointSeq

/-- The `n`-th point `xₙ` of a sequence. -/
noncomputable def row (x : PointSeq X) (n : 𝔐.N) : X.Point where
  seq k := x.seq ⟪n, k⟫
  mem := x.mem n
  mem_funs := by
    have := x.mem_funs
    exact RCA₀.fun_mem
  cauchy := x.cauchy n

/-- The sequence `n ↦ x_(g n)` for a function `g` of the model. If `g` is strictly increasing, this
is a subsequence. -/
noncomputable def comp (x : PointSeq X) (g : 𝔐.N → 𝔐.N) (hg : g ∈ 𝔐.funs) : PointSeq X where
  seq p := x.seq ⟪g (π₁ p), π₂ p⟫
  mem n k := by simpa using x.mem (g n) k
  mem_funs := by
    have := x.mem_funs
    exact RCA₀.fun_mem
  cauchy n i j h := by simpa using x.cauchy (g n) i j h

/-- The `n`-th point of `x.comp g` is `x_(g n)`. -/
@[simp] lemma row_comp (x : PointSeq X) {g : 𝔐.N → 𝔐.N} (hg : g ∈ 𝔐.funs) (n : 𝔐.N) :
    (x.comp g hg).row n = x.row (g n) := by
  simp [row, comp]

/-- The sequence `n ↦ g n` of elements of `A`, for a function `g` of the model. -/
noncomputable def ofFun (X : MetricCode 𝔐) (g : 𝔐.N → 𝔐.N) (hg : g ∈ 𝔐.funs)
    (hA : ∀ n, g n ∈ X.carrier) : PointSeq X where
  seq p := g (π₁ p)
  mem n k := by simpa using hA n
  mem_funs := RCA₀.fun_mem
  cauchy n i j _ := by
    simp only [pi₁_pair]
    rw [← RealQuot.mk_le_mk, mk_d_self]
    exact (RealQuot.ofQ_twoInvPow_pos i).le

/-- The `n`-th point of `PointSeq.ofFun X g` is `g n`. -/
@[simp] lemma row_ofFun {g : 𝔐.N → 𝔐.N} (hg : g ∈ 𝔐.funs) (hA : ∀ n, g n ∈ X.carrier)
    (n : 𝔐.N) : (ofFun X g hg hA).row n = ofDense ⟨g n, hA n⟩ := by
  simp [row, ofFun, ofDense]

/-- The constant sequence `x, x, …`. -/
noncomputable def const (x : X.Point) : PointSeq X where
  seq p := x.seq (π₂ p)
  mem n k := by simpa using x.mem k
  mem_funs := by
    have := x.mem_funs
    exact RCA₀.fun_mem
  cauchy n i j h := by simpa using x.cauchy i j h

/-- Every point of the constant sequence is `x`. -/
@[simp] lemma row_const (x : X.Point) (n : 𝔐.N) : (const x).row n = x := by
  simp [row, const]

/-- `xₙ → L`: for every `ε > 0`, `d(xₙ, L) < ε` for all large `n`. -/
def Converges (x : PointSeq X) (L : X.Point) : Prop :=
  ∀ ε : QCode 𝔐.N, 0 < ε → ∃ N, ∀ n, N ≤ n → (x.row n).dist L < ModelReal.ofQ ε

/-- `x` is a Cauchy sequence: for every `ε > 0`, `d(xₙ, xₙ') < ε` for all large `n` and `n'`. -/
def Cauchy (x : PointSeq X) : Prop :=
  ∀ ε : QCode 𝔐.N, 0 < ε → ∃ N, ∀ n n', N ≤ n → N ≤ n' →
    (x.row n).dist (x.row n') < ModelReal.ofQ ε

/-- Convergence with the bounds `2⁻ᵏ`: `xₙ → L` iff for every `k`, `d(xₙ, L) ≤ 2⁻ᵏ` for all large
`n`. -/
lemma converges_iff {x : PointSeq X} {L : X.Point} : x.Converges L ↔
    ∀ k, ∃ N, ∀ n, N ≤ n → RealQuot.mk ((x.row n).dist L) ≤ RealQuot.ofQ (QCode.twoInvPow k) := by
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h _ (QCode.twoInvPow_pos k)
    exact ⟨N, fun n hn ↦ (RealQuot.mk_lt_mk.2 (hN n hn)).le⟩
  · intro h ε hε
    obtain ⟨k, hk⟩ := QCode.exists_twoInvPow_lt hε
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn ↦ RealQuot.mk_lt_mk.1 ((hN n hn).trans_lt (RealQuot.ofQ_lt_ofQ.2 hk))⟩

/-- The Cauchy condition with the bounds `2⁻ᵏ`: for every `k`, `d(xₙ, xₙ') ≤ 2⁻ᵏ` for all large `n`
and `n'`. -/
lemma cauchy_iff {x : PointSeq X} : x.Cauchy ↔ ∀ k, ∃ N, ∀ n n', N ≤ n → N ≤ n' →
    RealQuot.mk ((x.row n).dist (x.row n')) ≤ RealQuot.ofQ (QCode.twoInvPow k) := by
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h _ (QCode.twoInvPow_pos k)
    exact ⟨N, fun n n' hn hn' ↦ (RealQuot.mk_lt_mk.2 (hN n n' hn hn')).le⟩
  · intro h ε hε
    obtain ⟨k, hk⟩ := QCode.exists_twoInvPow_lt hε
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n n' hn hn' ↦
      RealQuot.mk_lt_mk.1 ((hN n n' hn hn').trans_lt (RealQuot.ofQ_lt_ofQ.2 hk))⟩

/-- **Completeness in `RCA₀`**: a sequence with `d(xₙ, xₘ) ≤ 2⁻ⁿ` for `n ≤ m` has a limit `L`, with
`d(xₙ, L) ≤ 2⁻ⁿ` ([Simpson2009], Exercise II.5.2). The `k`-th term of `L` is the `(k+2)`-th term of
`x₍ₖ₊₂₎`. -/
theorem exists_lim_of_fast (x : PointSeq X)
    (h : ∀ n m, n ≤ m → RealQuot.mk ((x.row n).dist (x.row m)) ≤
      RealQuot.ofQ (QCode.twoInvPow n)) :
    ∃ L : X.Point, ∀ n, RealQuot.mk ((x.row n).dist L) ≤ RealQuot.ofQ (QCode.twoInvPow n) := by
  have hx := x.mem_funs
  let a (k : 𝔐.N) : X.Dense := (x.row (k + 1 + 1)).term (k + 1 + 1)
  have ha (k : 𝔐.N) : RealQuot.mk ((x.row (k + 1 + 1)).dist (a k)) ≤
      RealQuot.ofQ (QCode.twoInvPow k) / 4 := by
    have h1 := mk_dist_term_le (x.row (k + 1 + 1)) (k + 1 + 1)
    rw [RealQuot.ofQ_twoInvPow_succ, RealQuot.ofQ_twoInvPow_succ] at h1
    exact h1.trans_eq (by ring)
  let L : X.Point :=
    { seq := fun k ↦ x.seq ⟪k + 1 + 1, k + 1 + 1⟫
      mem := fun k ↦ x.mem _ _
      mem_funs := RCA₀.fun_mem
      cauchy := fun i j hij ↦ by
        rw [← RealQuot.mk_le_mk]
        change RealQuot.mk (X.d (a i) (a j)) ≤ RealQuot.ofQ _
        have h1 := h (i + 1 + 1) (j + 1 + 1) (by simpa using hij.le)
        have h2 := mk_d_le_of_dist (x.row (i + 1 + 1)) (a i) (a j)
        have h3 := mk_dist_triangle (x.row (i + 1 + 1)) (x.row (j + 1 + 1)) (a j)
        have h4 := RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) hij.le
        have h5 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) i
        rw [RealQuot.ofQ_twoInvPow_succ, RealQuot.ofQ_twoInvPow_succ] at h1
        linarith [ha i, ha j] }
  refine ⟨L, fun n ↦ ?_⟩
  refine RealQuot.le_of_forall_mul_twoInvPow (c := 2) (by norm_num) n fun m hm ↦ ?_
  have h1 := h n (m + 1 + 1) (hm.trans (by simp [_root_.add_assoc]))
  have h2 := mk_dist_triangle (x.row n) (x.row (m + 1 + 1)) L
  have h3 := mk_dist_triangle (x.row (m + 1 + 1)) (a m) L
  have h4 : RealQuot.mk (L.dist (a m)) ≤ _ := mk_dist_term_le L m
  have h5 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) m
  rw [mk_dist_comm] at h4
  linarith [ha m]

/-- A sequence with `d(xₙ, L) ≤ 2⁻ⁿ` for all `n` converges to `L`. -/
lemma converges_of_le {x : PointSeq X} {L : X.Point}
    (h : ∀ n, RealQuot.mk ((x.row n).dist L) ≤ RealQuot.ofQ (QCode.twoInvPow n)) :
    x.Converges L :=
  converges_iff.2 fun k ↦ ⟨k, fun n hn ↦ (h n).trans (RealQuot.ofQ_twoInvPow_antitone hn)⟩

/-- Limits are unique up to equality of points. -/
theorem Converges.unique {x : PointSeq X} {L L' : X.Point} (h : x.Converges L)
    (h' : x.Converges L') : L ≈ L' := by
  refine equiv_iff_le.2 ?_
  refine RealQuot.le_of_forall_mul_twoInvPow (c := 2) (by norm_num) 0 fun m _ ↦ ?_
  obtain ⟨N, hN⟩ := h _ (QCode.twoInvPow_pos m)
  obtain ⟨N', hN'⟩ := h' _ (QCode.twoInvPow_pos m)
  have h1 := RealQuot.mk_lt_mk.2 (hN (max N N') (le_max_left _ _))
  have h2 := RealQuot.mk_lt_mk.2 (hN' (max N N') (le_max_right _ _))
  have h3 := mk_dist_triangle L (x.row (max N N')) L'
  rw [mk_dist_comm L (x.row _)] at h3
  change _ < RealQuot.ofQ _ at h1 h2
  linarith

end PointSeq

/-! ### Subspaces -/

/-- The closure in `X` of a nonempty subset `A` of its dense set, as a space of its own: its dense
set is `A`, and its metric is that of `X`. -/
def restrict (X : MetricCode 𝔐) (A : Set 𝔐.N) (hA : A ∈ 𝔐.sets) (hsub : A ⊆ X.carrier)
    (hne : A.Nonempty) : MetricCode 𝔐 where
  carrier := A
  carrier_mem := hA
  carrier_nonempty := hne
  distSeq := X.distSeq
  dist_self a ha := X.dist_self a (hsub ha)
  dist_comm a ha b hb := X.dist_comm a (hsub ha) b (hsub hb)
  dist_triangle a ha b hb c hc := X.dist_triangle a (hsub ha) b (hsub hb) c (hsub hc)

/-- A point of the subspace `X.restrict A` is a point of `X`, with the same sequence. -/
def Point.ofRestrict {A : Set 𝔐.N} {hA : A ∈ 𝔐.sets} {hsub : A ⊆ X.carrier} {hne : A.Nonempty}
    (x : (X.restrict A hA hsub hne).Point) : X.Point where
  seq := x.seq
  mem k := hsub (x.mem k)
  mem_funs := x.mem_funs
  cauchy := x.cauchy

end MetricCode

end ReverseMath
