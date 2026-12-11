module

public import ReverseMath.Metric.Space
public import ReverseMath.Numbers.RealSeq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Group.MinMax

/-!
# The real line and closed intervals as metric spaces

The real line is the complete separable metric space whose dense set is the set of rationals, with
`d(q, q') = |q - q'|` ([Simpson2009], Example II.5.3). The interval `[p, q]`, for rationals
`p ≤ q`, is the space whose dense set is `ℚ ∩ [p, q]`. This file proves that the points of the real
line are the reals of the model, and that the points of `[p, q]` are, up to equality of reals `=ℝ`,
the reals between `p` and `q`.

## Main definitions

* `MetricCode.real 𝔐`: the real line.
* `MetricCode.interval p q h`: the closed interval `[p, q]`, with rational endpoints `p ≤ q`;
  `MetricCode.unitInterval 𝔐` is `[0, 1]`.
* `Point.toReal`, `Point.ofReal`: a point of `real 𝔐` as a real of the model, and back.
* `MetricCode.intervalReal x`: the real given by a point `x` of `[p, q]`.
* `MetricCode.clamp p q c`: the rational code `c` moved into `[p, q]`: a rational outside the
  interval is replaced by the nearer endpoint. `MetricCode.intervalPt` gives the result as an
  element of the dense set of `[p, q]`; `MetricCode.clampPt` and `MetricCode.clampSeq` do the same
  for a real and for a sequence of reals.
* `MetricCode.grid p q h`: the dyadic grid, the sequence of the points `p + j · 2⁻ᵏ · (q - p)` of
  `[p, q]`, at index `⟪j, k⟫`. The points with the same `k` and `j ≤ 2ᵏ` are its `k`-th level.
* `PointSeq.toRealSeq`, `PointSeq.ofRealSeq`: a sequence of points of `ℝ` as a sequence of reals,
  and back.

## Main results

* `MetricCode.toReal_ofReal`, `MetricCode.ofReal_toReal`: points of `real 𝔐` and reals of the model
  are the same sequences.
* `MetricCode.mk_dist_real`, `MetricCode.mk_dist_interval`: the distance of two points is `|x - y|`.
* `MetricCode.intervalReal_mem`, `MetricCode.exists_intervalReal`: the points of `[p, q]` are, up
  to `=ℝ`, the reals between `p` and `q`.
* `MetricCode.mk_clampPt`: the point `clampPt h x` is the real `max(p, min(x, q))`.
* `MetricCode.exists_grid_near`: every rational of `[p, q]` is within `2⁻ᵏ · (q - p)` of a point of
  the `k`-th level of the grid.

## Implementation notes

* The endpoints are rational. For real endpoints `a` and `b`, the set `ℚ ∩ [a, b]` need not be a
  set of the model, and it is empty if `a = b` is irrational.
* The dense set of `real 𝔐` is the set of valid rational codes, the numbers that code a rational. So
  two codes of the same rational are distinct elements at distance `0`.

## References

* [Simpson2009], §II.5
-/

@[expose] public section

universe u

namespace ReverseMath

/-- Moving two elements of a linearly ordered field into the interval from `a` to `b` does not
increase their distance. -/
lemma abs_clamp_sub_clamp_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b x y : K) : |max a (min x b) - max a (min y b)| ≤ |x - y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

namespace MetricCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### The real line -/

open Classical in
/-- The code of `|q - q'|` for `p = ⟪q, q'⟫` with valid rational codes `q`, `q'`, and the code of
`0` otherwise. -/
noncomputable def absDiff (p : 𝔐.N) : 𝔐.N :=
  if qValid (π₁ p) ∧ qValid (π₂ p) then qAbs (qSub (π₁ p) (π₂ p)) else qOfZ (zNat 0)

/-- The values of `absDiff` are valid rational codes. -/
lemma qValid_absDiff (p : 𝔐.N) : qValid (absDiff p) := by
  unfold absDiff
  split_ifs with h
  · exact qValid_qAbs (qValid_qSub h.1 h.2)
  · exact qValid_qOfZ _

/-- `absDiff` is a function of the model. -/
lemma absDiff_mem_funs : (absDiff : 𝔐.N → 𝔐.N) ∈ 𝔐.funs := RCA₀.fun_mem

/-- The constant real with code `absDiff ⟪a, b⟫` is `|a - b|`. -/
private lemma mk_row_absDiff {a b : 𝔐.N} (ha : qValid a) (hb : qValid b) :
    RealQuot.mk ((RealSeq.ofRat absDiff absDiff_mem_funs qValid_absDiff).row ⟪a, b⟫) =
      RealQuot.ofQ |QCode.mk a ha - QCode.mk b hb| := by
  refine RealQuot.mk_eq_of fun k ↦ ?_
  have : (RealSeq.ofRat absDiff absDiff_mem_funs qValid_absDiff).val ⟪a, b⟫ k =
      |QCode.mk a ha - QCode.mk b hb| := by
    rw [RealSeq.val_ofRat, ← QCode.mk_qSub ha hb, ← QCode.mk_qAbs (qValid_qSub ha hb)]
    refine QCode.mk_eq_of ?_
    simp only [absDiff, pi₁_pair, pi₂_pair, ha, hb, and_self, ↓reduceIte]
    exact qEq_refl _
  rw [RealSeq.row_val, this, ModelReal.val_ofQ, _root_.sub_self, abs_zero]
  have := QCode.twoInvPow_pos k
  positivity

/-- The real line: the completion of the set of rational codes with `d(q, q') = |q - q'|`
([Simpson2009], Example II.5.3). -/
noncomputable def real (𝔐 : Model.{u}) [RCA₀ 𝔐] : MetricCode 𝔐 where
  carrier := {c | qValid c}
  carrier_mem := RCA₀.setOf_mem
  carrier_nonempty := ⟨_, qValid_qOfZ (zNat 0)⟩
  distSeq := RealSeq.ofRat absDiff absDiff_mem_funs qValid_absDiff
  dist_self a ha := by
    refine RealQuot.mk_eq_mk.1 ((mk_row_absDiff ha ha).trans ?_)
    rw [_root_.sub_self, abs_zero, map_zero]
    rfl
  dist_comm a ha b hb := by
    refine RealQuot.mk_eq_mk.1 ((mk_row_absDiff ha hb).trans ?_)
    rw [abs_sub_comm, mk_row_absDiff hb ha]
  dist_triangle a ha b hb c hc := by
    rw [← RealQuot.mk_le_mk, RealQuot.mk_add, mk_row_absDiff ha hc, mk_row_absDiff ha hb,
      mk_row_absDiff hb hc, ← map_add, RealQuot.ofQ_le_ofQ]
    exact abs_sub_le _ _ _

/-- The rational of an element of the dense set of `ℝ`. -/
def ratOf (a : (real 𝔐).Dense) : QCode 𝔐.N := QCode.mk a.1 a.2

/-- The metric of `ℝ` on rational codes is `|q - q'|`. -/
lemma mk_d_real (a b : (real 𝔐).Dense) :
    RealQuot.mk ((real 𝔐).d a b) = |RealQuot.ofQ (ratOf a) - RealQuot.ofQ (ratOf b)| := by
  rw [← map_sub, ← RealQuot.ofQ_abs]
  exact mk_row_absDiff a.2 b.2

/-- The real number given by a point of `ℝ`: the same sequence of rational codes. -/
def Point.toReal (x : (real 𝔐).Point) : ModelReal 𝔐 where
  seq := x.seq
  valid := x.mem
  mem_funs := x.mem_funs
  cauchy k i := by
    have h := x.mk_d_term_le (show k ≤ k + i by simp)
    rw [mk_d_real, ← map_sub, ← RealQuot.ofQ_abs, RealQuot.ofQ_le_ofQ] at h
    exact h

/-- The point of `ℝ` given by a real number: the same sequence of rational codes. -/
def Point.ofReal (x : ModelReal 𝔐) : (real 𝔐).Point where
  seq := x.seq
  mem := x.valid
  mem_funs := x.mem_funs
  cauchy i j h := by
    rw [← RealQuot.mk_le_mk, mk_d_real, ← map_sub, ← RealQuot.ofQ_abs]
    exact RealQuot.ofQ_le_ofQ.2 (x.abs_sub_le h.le)

/-- A real as a point of `ℝ` is the same real. -/
@[simp] lemma toReal_ofReal (x : ModelReal 𝔐) : (Point.ofReal x).toReal = x := rfl

/-- A point of `ℝ` as a real is the same point. -/
@[simp] lemma ofReal_toReal (x : (real 𝔐).Point) : Point.ofReal x.toReal = x := rfl

/-- The distance of two points of `ℝ` is `|x - y|`. -/
lemma mk_dist_real (x y : (real 𝔐).Point) :
    RealQuot.mk (x.dist y) = |RealQuot.mk x.toReal - RealQuot.mk y.toReal| := by
  have key (m : 𝔐.N) : abs (RealQuot.mk (x.dist y) -
      |RealQuot.mk x.toReal - RealQuot.mk y.toReal|) ≤
        0 + 4 * RealQuot.ofQ (QCode.twoInvPow m) := by
    have h1 := abs_d_sub_dist x y m
    have h2 := RealQuot.abs_mk_sub_val_le x.toReal m
    have h3 := RealQuot.abs_mk_sub_val_le y.toReal m
    rw [mk_d_real] at h1
    change abs (|RealQuot.ofQ (x.toReal.val m) - RealQuot.ofQ (y.toReal.val m)| - _) ≤ _ at h1
    generalize RealQuot.ofQ (x.toReal.val m) = a at *
    generalize RealQuot.ofQ (y.toReal.val m) = b at *
    generalize RealQuot.mk x.toReal = c at *
    generalize RealQuot.mk y.toReal = d at *
    have h5 := abs_abs_sub_abs_le (a - b) (c - d)
    have h6 : |a - b - (c - d)| ≤ |c - a| + |d - b| := by
      rw [show a - b - (c - d) = -(c - a) + (d - b) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have h7 := abs_sub_le (RealQuot.mk (x.dist y)) |a - b| |c - d|
    rw [abs_sub_comm (RealQuot.mk (x.dist y)) |a - b|] at h7
    linarith
  have := RealQuot.le_of_forall_mul_twoInvPow (c := 4) (by norm_num) (0 : 𝔐.N) fun m _ ↦ key m
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- The distance of a point of `ℝ` to a rational. -/
lemma mk_dist_real_dense (x : (real 𝔐).Point) (b : (real 𝔐).Dense) :
    RealQuot.mk (x.dist b) = |RealQuot.mk x.toReal - RealQuot.ofQ (ratOf b)| := by
  rw [mk_dist_real]
  have : RealQuot.mk (Point.toReal (ofDense b)) = RealQuot.ofQ (ratOf b) := by
    refine RealQuot.mk_eq_of fun k ↦ ?_
    rw [ModelReal.val_ofQ]
    change |ratOf b - ratOf b| ≤ _
    rw [_root_.sub_self, abs_zero]
    have := QCode.twoInvPow_pos k
    positivity
  rw [this]

/-- Points of `ℝ` are equal iff they are `=ℝ` as reals. -/
lemma equiv_real_iff {x y : (real 𝔐).Point} :
    x ≈ y ↔ RealQuot.mk x.toReal = RealQuot.mk y.toReal := by
  rw [equiv_iff, mk_dist_real, abs_eq_zero, sub_eq_zero]

/-! ### Closed intervals -/

/-- The closed interval `[p, q]` with rational endpoints `p ≤ q`, as a space of its own: its dense
set is the set of rational codes between `p` and `q` ([Simpson2009], Example II.5.3). -/
noncomputable def interval (p q : QCode 𝔐.N) (h : p ≤ q) : MetricCode 𝔐 :=
  (real 𝔐).restrict {c | qValid c ∧ qLe p.rep c ∧ qLe c q.rep} RCA₀.setOf_mem (fun _ h ↦ h.1)
    ⟨p.rep, p.valid_rep, qLe_iff.2 le_rfl, by
      rw [← QCode.mk_le_mk (hx := p.valid_rep) (hy := q.valid_rep), QCode.mk_rep, QCode.mk_rep]
      exact h⟩

/-- The closed unit interval `[0, 1]`. -/
noncomputable abbrev unitInterval (𝔐 : Model.{u}) [RCA₀ 𝔐] : MetricCode 𝔐 :=
  interval 0 1 zero_le_one

variable {p q : QCode 𝔐.N} {h : p ≤ q}

/-- The real number given by a point of `[p, q]`: the same sequence. -/
noncomputable def intervalReal (x : (interval p q h).Point) : ModelReal 𝔐 := x.ofRestrict.toReal

/-- The distance of two points of `[p, q]` is `|x - y|`. -/
lemma mk_dist_interval (x y : (interval p q h).Point) : RealQuot.mk (x.dist y) =
    |RealQuot.mk (intervalReal x) - RealQuot.mk (intervalReal y)| :=
  mk_dist_real x.ofRestrict y.ofRestrict

/-- The membership condition of the dense set of `[p, q]`, with rationals instead of codes. -/
lemma mem_interval_iff {c : 𝔐.N} (hc : qValid c) :
    c ∈ (interval p q h).carrier ↔ p ≤ QCode.mk c hc ∧ QCode.mk c hc ≤ q := by
  conv_rhs => rw [← QCode.mk_rep p, ← QCode.mk_rep q, QCode.mk_le_mk, QCode.mk_le_mk]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc, h⟩⟩

/-- Elements of the dense set of `[p, q]` are rational codes. -/
lemma qValid_of_mem_interval {c : 𝔐.N} (hc : c ∈ (interval p q h).carrier) : qValid c := hc.1

/-- The rational of an element of the dense set of `[p, q]`. -/
def intervalRat (a : (interval p q h).Dense) : QCode 𝔐.N := QCode.mk a.1 a.2.1

/-- The rational of an element of the dense set of `[p, q]` is between `p` and `q`. -/
lemma intervalRat_mem (a : (interval p q h).Dense) : p ≤ intervalRat a ∧ intervalRat a ≤ q :=
  (mem_interval_iff a.2.1).1 a.2

/-- An element of the dense set of `[p, q]`, as a real, is its rational. -/
@[simp] lemma mk_intervalReal_ofDense (a : (interval p q h).Dense) :
    RealQuot.mk (intervalReal (ofDense a)) = RealQuot.ofQ (intervalRat a) := by
  refine RealQuot.mk_eq_of fun k ↦ ?_
  rw [ModelReal.val_ofQ]
  change |intervalRat a - intervalRat a| ≤ _
  rw [_root_.sub_self, abs_zero]
  have := QCode.twoInvPow_pos k
  positivity

/-- A point of `[p, q]` is, as a real, between `p` and `q`. -/
lemma intervalReal_mem (x : (interval p q h).Point) :
    ModelReal.ofQ p ≤ intervalReal x ∧ intervalReal x ≤ ModelReal.ofQ q := by
  constructor
  · refine ModelReal.ofQ_le_iff.2 fun m ↦ ?_
    have h1 : p ≤ (intervalReal x).val m := (intervalRat_mem (x.term m)).1
    have := QCode.twoInvPow_pos m
    linarith
  · refine ModelReal.le_ofQ_iff.2 fun m ↦ ?_
    have h1 : (intervalReal x).val m ≤ q := (intervalRat_mem (x.term m)).2
    have := QCode.twoInvPow_pos m
    linarith

open Classical in
/-- The rational code `c` moved into `[p, q]`: `p` if `c < p`, `q` if `q < c`, and `c` otherwise. -/
noncomputable def clamp (p q : QCode 𝔐.N) (c : 𝔐.N) : 𝔐.N :=
  if qLt c p.rep then p.rep else if qLt q.rep c then q.rep else c

/-- `clamp` maps valid rational codes to valid rational codes. -/
lemma qValid_clamp {c : 𝔐.N} (hc : qValid c) : qValid (clamp p q c) := by
  unfold clamp
  split_ifs
  exacts [p.valid_rep, q.valid_rep, hc]

/-- Equal codes have equal rationals. -/
private lemma mk_congr {x y : 𝔐.N} (h : x = y) (hx : qValid x) (hy : qValid y) :
    QCode.mk x hx = QCode.mk y hy := by
  subst h
  rfl

/-- The rational of `clamp p q c` is `max p (min c q)`. -/
lemma mk_clamp (h : p ≤ q) {c : 𝔐.N} (hc : qValid c) :
    QCode.mk (clamp p q c) (qValid_clamp hc) = max p (min (QCode.mk c hc) q) := by
  have hp : qLt c p.rep ↔ QCode.mk c hc < p := by
    conv_rhs => rw [← QCode.mk_rep p, QCode.mk_lt_mk]
  have hq : qLt q.rep c ↔ q < QCode.mk c hc := by
    conv_rhs => rw [← QCode.mk_rep q, QCode.mk_lt_mk]
  by_cases h1 : qLt c p.rep
  · rw [mk_congr (show clamp p q c = p.rep by simp [clamp, h1]) _ p.valid_rep, QCode.mk_rep,
      max_eq_left ((min_le_left _ _).trans (hp.1 h1).le)]
  have h1' := not_lt.1 (hp.not.1 h1)
  by_cases h2 : qLt q.rep c
  · rw [mk_congr (show clamp p q c = q.rep by simp [clamp, h1, h2]) _ q.valid_rep, QCode.mk_rep,
      min_eq_right (hq.1 h2).le, max_eq_right h]
  · rw [mk_congr (show clamp p q c = c by simp [clamp, h1, h2]) _ hc,
      min_eq_left (not_lt.1 (hq.not.1 h2)), max_eq_right h1']

/-- `clamp p q c` is in the dense set of `[p, q]`. -/
lemma clamp_mem (h : p ≤ q) {c : 𝔐.N} (hc : qValid c) :
    clamp p q c ∈ (interval p q h).carrier := by
  rw [mem_interval_iff (qValid_clamp hc), mk_clamp h hc]
  exact ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

/-- A rational code, moved into `[p, q]`, as an element of the dense set of `[p, q]`. -/
noncomputable def intervalPt (h : p ≤ q) {c : 𝔐.N} (hc : qValid c) : (interval p q h).Dense :=
  ⟨clamp p q c, clamp_mem h hc⟩

/-- The rational of `intervalPt h hc` is `max p (min c q)`. -/
lemma intervalRat_intervalPt_eq (h : p ≤ q) {c : 𝔐.N} (hc : qValid c) :
    intervalRat (intervalPt h hc) = max p (min (QCode.mk c hc) q) := mk_clamp h hc

/-- The rational of `intervalPt h hc` is `c` if `c` is in `[p, q]`. -/
lemma intervalRat_intervalPt (h : p ≤ q) {c : 𝔐.N} (hc : qValid c) (h1 : p ≤ QCode.mk c hc)
    (h2 : QCode.mk c hc ≤ q) : intervalRat (intervalPt h hc) = QCode.mk c hc := by
  rw [intervalRat_intervalPt_eq, min_eq_left h2, max_eq_right h1]

/-- The rational of `clamp p q (x.seq k)`, for a real `x`. -/
private lemma mk_clamp_val (h : p ≤ q) (x : ModelReal 𝔐) (k : 𝔐.N) :
    QCode.mk (clamp p q (x.seq k)) (qValid_clamp (x.valid k)) = max p (min (x.val k) q) :=
  mk_clamp h (x.valid k)

/-- A real `x` moved into `[p, q]`: each rational of the sequence `x` is moved into `[p, q]`. -/
noncomputable def clampPt (h : p ≤ q) (x : ModelReal 𝔐) : (interval p q h).Point where
  seq k := clamp p q (x.seq k)
  mem k := clamp_mem h (x.valid k)
  mem_funs := by
    have := x.mem_funs
    exact RCA₀.fun_mem
  cauchy i j hij := by
    have e := mk_d_real (⟨_, qValid_clamp (p := p) (q := q) (x.valid i)⟩ : (real 𝔐).Dense)
      ⟨_, qValid_clamp (p := p) (q := q) (x.valid j)⟩
    rw [ratOf, ratOf, mk_clamp_val h, mk_clamp_val h, ← map_sub, ← RealQuot.ofQ_abs] at e
    rw [← RealQuot.mk_le_mk]
    refine e.trans_le (RealQuot.ofQ_le_ofQ.2 ?_)
    exact (abs_clamp_sub_clamp_le _ _ _ _).trans (x.abs_sub_le hij.le)

/-- If `x` is between `p` and `q`, then the real of the point `clampPt h x` is `=ℝ x`. -/
lemma rEq_clampPt (h : p ≤ q) {x : ModelReal 𝔐} (h1 : ModelReal.ofQ p ≤ x)
    (h2 : x ≤ ModelReal.ofQ q) : (intervalReal (clampPt h x)).REq x := by
  intro k
  have hp := ModelReal.ofQ_le_iff.1 h1 k
  have hq := ModelReal.le_ofQ_iff.1 h2 k
  have := QCode.twoInvPow_pos k
  change |QCode.mk (clamp p q (x.seq k)) (qValid_clamp (x.valid k)) - x.val k| ≤ _
  rw [mk_clamp_val h, abs_le]
  constructor
  · rcases le_total (x.val k) q with h' | h'
    · rw [min_eq_left h']
      linarith [le_max_right p (x.val k)]
    · rw [min_eq_right h']
      linarith [le_max_right p q]
  · rw [sub_le_iff_le_add, max_le_iff]
    constructor
    · linarith
    · linarith [min_le_left (x.val k) q]

/-- The real of the point `clampPt h x` is `max p (min x q)`. -/
lemma mk_clampPt (h : p ≤ q) (x : ModelReal 𝔐) : RealQuot.mk (intervalReal (clampPt h x)) =
    max (RealQuot.ofQ p) (min (RealQuot.mk x) (RealQuot.ofQ q)) := by
  refine eq_of_abs_sub_nonpos <|
    RealQuot.le_of_forall_mul_twoInvPow (c := 2) (by norm_num) (0 : 𝔐.N) fun k _ ↦ ?_
  have hmono : Monotone (RealQuot.ofQ (𝔐 := 𝔐)) := fun _ _ h ↦ RealQuot.ofQ_le_ofQ.2 h
  have e : RealQuot.ofQ ((intervalReal (clampPt h x)).val k) =
      max (RealQuot.ofQ p) (min (RealQuot.ofQ (x.val k)) (RealQuot.ofQ q)) := by
    rw [← hmono.map_min, ← hmono.map_max]
    exact congrArg _ (mk_clamp_val h x k)
  have h1 := RealQuot.abs_mk_sub_val_le (intervalReal (clampPt h x)) k
  have h2 := RealQuot.abs_mk_sub_val_le x k
  have h3 : |max (RealQuot.ofQ p) (min (RealQuot.ofQ (x.val k)) (RealQuot.ofQ q)) -
      max (RealQuot.ofQ p) (min (RealQuot.mk x) (RealQuot.ofQ q))| ≤
        |RealQuot.ofQ (x.val k) - RealQuot.mk x| :=
    abs_clamp_sub_clamp_le _ _ _ _
  rw [abs_sub_comm (RealQuot.ofQ (x.val k))] at h3
  rw [e] at h1
  have h4 := abs_sub_le (RealQuot.mk (intervalReal (clampPt h x)))
    (max (RealQuot.ofQ p) (min (RealQuot.ofQ (x.val k)) (RealQuot.ofQ q)))
    (max (RealQuot.ofQ p) (min (RealQuot.mk x) (RealQuot.ofQ q)))
  linarith

/-- Every real `x` between `p` and `q` is, up to `=ℝ`, the real of a point of `[p, q]`. -/
theorem exists_intervalReal (h : p ≤ q) (x : ModelReal 𝔐) (h1 : ModelReal.ofQ p ≤ x)
    (h2 : x ≤ ModelReal.ofQ q) : ∃ y : (interval p q h).Point, (intervalReal y).REq x :=
  ⟨clampPt h x, rEq_clampPt h h1 h2⟩

/-- A sequence of reals moved into `[p, q]`. -/
noncomputable def clampSeq (h : p ≤ q) (x : RealSeq 𝔐) : PointSeq (interval p q h) where
  seq n := clamp p q (x.seq n)
  mem n k := clamp_mem h (x.valid n k)
  mem_funs := by
    have := x.mem_funs
    exact RCA₀.fun_mem
  cauchy n := (clampPt h (x.row n)).cauchy

/-- The `n`-th point of `clampSeq h x` is the `n`-th real of `x`, moved into `[p, q]`. -/
@[simp] lemma row_clampSeq (h : p ≤ q) (x : RealSeq 𝔐) (n : 𝔐.N) :
    (clampSeq h x).row n = clampPt h (x.row n) := rfl

/-- The left endpoint `p` as a point of `[p, q]`. -/
noncomputable def leftPt (p q : QCode 𝔐.N) (h : p ≤ q) : (interval p q h).Point :=
  ofDense ⟨p.rep, (mem_interval_iff p.valid_rep).2 (by rw [QCode.mk_rep]; exact ⟨le_rfl, h⟩)⟩

/-- The right endpoint `q` as a point of `[p, q]`. -/
noncomputable def rightPt (p q : QCode 𝔐.N) (h : p ≤ q) : (interval p q h).Point :=
  ofDense ⟨q.rep, (mem_interval_iff q.valid_rep).2 (by rw [QCode.mk_rep]; exact ⟨h, le_rfl⟩)⟩

/-- The left endpoint of `[p, q]`, as a real, is `p`. -/
@[simp] lemma mk_leftPt : RealQuot.mk (intervalReal (leftPt p q h)) = RealQuot.ofQ p := by
  rw [leftPt, mk_intervalReal_ofDense, intervalRat, QCode.mk_rep]

/-- The right endpoint of `[p, q]`, as a real, is `q`. -/
@[simp] lemma mk_rightPt : RealQuot.mk (intervalReal (rightPt p q h)) = RealQuot.ofQ q := by
  rw [rightPt, mk_intervalReal_ofDense, intervalRat, QCode.mk_rep]

/-- Two elements of the dense set of `[p, q]` with the same rational are equal points. -/
lemma equiv_of_intervalRat_eq {a b : (interval p q h).Dense} (hab : intervalRat a = intervalRat b) :
    (ofDense a) ≈ (ofDense b) := by
  rw [equiv_iff, mk_dist_interval, mk_intervalReal_ofDense, mk_intervalReal_ofDense, hab,
    _root_.sub_self, abs_zero]

/-! ### The dyadic grid of an interval -/

/-- The code of the rational `p + j · 2⁻ᵏ · (q - p)`. -/
noncomputable def gridCode (p q : QCode 𝔐.N) (j k : 𝔐.N) : 𝔐.N :=
  qAdd p.rep (qMul (qMul (qOfZ (zNat j)) (qInvPow2 k)) (qSub q.rep p.rep))

/-- `gridCode p q j k` is a valid rational code. -/
lemma qValid_gridCode (p q : QCode 𝔐.N) (j k : 𝔐.N) : qValid (gridCode p q j k) :=
  qValid_qAdd p.valid_rep (qValid_qMul (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k))
    (qValid_qSub q.valid_rep p.valid_rep))

/-- The rational of `gridCode p q j k` is `p + j · 2⁻ᵏ · (q - p)`. -/
lemma mk_gridCode (p q : QCode 𝔐.N) (j k : 𝔐.N) :
    QCode.mk (gridCode p q j k) (qValid_gridCode p q j k) =
      p + QCode.ofV j * QCode.twoInvPow k * (q - p) := by
  unfold gridCode
  rw [QCode.mk_qAdd p.valid_rep (qValid_qMul (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k))
      (qValid_qSub q.valid_rep p.valid_rep)),
    QCode.mk_qMul (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k))
      (qValid_qSub q.valid_rep p.valid_rep),
    QCode.mk_qMul (qValid_qOfZ _) (qValid_qInvPow2 k), QCode.mk_qSub q.valid_rep p.valid_rep,
    QCode.mk_qOfZ_zNat, QCode.mk_rep, QCode.mk_rep]
  rfl

/-- The dyadic grid of `[p, q]`: the sequence of points with `p + j · 2⁻ᵏ · (q - p)` at index
`⟪j, k⟫`, for `j ≤ 2ᵏ`. These points, for a fixed `k`, are the `k`-th level of the grid. For larger
`j` the point is the endpoint `q`. -/
noncomputable def grid (p q : QCode 𝔐.N) (h : p ≤ q) : PointSeq (interval p q h) :=
  PointSeq.ofFun (interval p q h) (fun n ↦ clamp p q (gridCode p q (π₁ n) (π₂ n)))
    (by unfold clamp gridCode; exact RCA₀.fun_mem) fun _ ↦ clamp_mem h (qValid_gridCode p q _ _)

/-- The point of the grid with index `⟪j, k⟫`. -/
lemma grid_row (j k : 𝔐.N) :
    (grid p q h).row ⟪j, k⟫ = ofDense (intervalPt h (qValid_gridCode p q j k)) := by
  refine (PointSeq.row_ofFun _ _ _).trans (congrArg ofDense (Subtype.ext ?_))
  change clamp p q (gridCode p q (π₁ ⟪j, k⟫) (π₂ ⟪j, k⟫)) = clamp p q (gridCode p q j k)
  rw [pi₁_pair, pi₂_pair]

/-- The rational `p + j · 2⁻ᵏ · (q - p)` is in `[p, q]` for `j ≤ 2ᵏ`. -/
lemma gridCode_mem (h : p ≤ q) {j k : 𝔐.N} (hj : j ≤ Exp.exp k) :
    p ≤ QCode.mk (gridCode p q j k) (qValid_gridCode p q j k) ∧
      QCode.mk (gridCode p q j k) (qValid_gridCode p q j k) ≤ q := by
  have hk := QCode.twoInvPow_pos k
  have h0 : (0 : QCode 𝔐.N) ≤ QCode.ofV j := by
    rw [← map_zero QCode.ofV, QCode.ofV_le_ofV]; exact zero_le
  have h1 : QCode.ofV j * QCode.twoInvPow k ≤ 1 := by
    have he : (0 : QCode 𝔐.N) < QCode.ofV (Exp.exp k) := by
      rw [← map_zero QCode.ofV, QCode.ofV_lt_ofV]; exact exp_pos k
    rw [QCode.twoInvPow_eq_inv, ← div_eq_mul_inv, div_le_one he]
    exact QCode.ofV_le_ofV.2 hj
  have h2 := sub_nonneg.2 h
  rw [mk_gridCode]
  constructor
  · have := mul_nonneg (mul_nonneg h0 hk.le) h2
    linarith
  · have := mul_le_mul_of_nonneg_right h1 h2
    linarith

/-- The real of the point of the grid with index `⟪j, k⟫` is `p + j · 2⁻ᵏ · (q - p)`. -/
lemma mk_grid {j k : 𝔐.N} (hj : j ≤ Exp.exp k) :
    RealQuot.mk (intervalReal ((grid p q h).row ⟪j, k⟫)) =
      RealQuot.ofQ (p + QCode.ofV j * QCode.twoInvPow k * (q - p)) := by
  obtain ⟨h1, h2⟩ := gridCode_mem h hj
  rw [grid_row, mk_intervalReal_ofDense, intervalRat_intervalPt h _ h1 h2, mk_gridCode]

/-- The point with index `⟪2 j, k + 1⟫` and the point with index `⟪j, k⟫` are equal, for all `j` and
`k`. So every level of the grid contains the level before it. -/
lemma mk_grid_double (j k : 𝔐.N) :
    RealQuot.mk (intervalReal ((grid p q h).row ⟪2 * j, k + 1⟫)) =
      RealQuot.mk (intervalReal ((grid p q h).row ⟪j, k⟫)) := by
  have e : QCode.mk (gridCode p q (2 * j) (k + 1)) (qValid_gridCode p q _ _) =
      QCode.mk (gridCode p q j k) (qValid_gridCode p q j k) := by
    rw [mk_gridCode, mk_gridCode, QCode.twoInvPow_succ, map_mul, map_ofNat]
    ring
  rw [grid_row, grid_row, mk_intervalReal_ofDense, mk_intervalReal_ofDense,
    intervalRat_intervalPt_eq, intervalRat_intervalPt_eq, e]

/-- For every `w ≥ 0` there is `c` such that `2⁻⁽ᵏ⁺ᶜ⁾ · w ≤ 2⁻ᵏ` for all `k`. -/
lemma exists_twoInvPow_mul_le {w : QCode 𝔐.N} (hw : 0 ≤ w) :
    ∃ c : 𝔐.N, ∀ k, QCode.twoInvPow (k + c) * w ≤ QCode.twoInvPow k := by
  have hw1 : 0 < w + 1 := by linarith
  obtain ⟨c, hc⟩ := QCode.exists_twoInvPow_lt (inv_pos.2 hw1)
  have hc0 := QCode.twoInvPow_pos c
  have hc1 : QCode.twoInvPow c * w ≤ 1 := by
    have := mul_lt_mul_of_pos_right hc hw1
    rw [_root_.inv_mul_cancel₀ hw1.ne'] at this
    linarith
  refine ⟨c, fun k ↦ ?_⟩
  rw [QCode.twoInvPow_add, _root_.mul_assoc]
  exact (mul_le_mul_of_nonneg_left hc1 (QCode.twoInvPow_pos k).le).trans_eq (_root_.mul_one _)

/-- Every rational `a` of `[p, q]` is within `2⁻ᵏ · (q - p)` of a point of the `k`-th level of the
grid: take the least `j` with `a ≤ p + j · 2⁻ᵏ · (q - p)`. -/
lemma exists_grid_near {a : QCode 𝔐.N} (h1 : p ≤ a) (h2 : a ≤ q) (k : 𝔐.N) :
    ∃ j ≤ Exp.exp k,
      |p + QCode.ofV j * QCode.twoInvPow k * (q - p) - a| ≤ QCode.twoInvPow k * (q - p) := by
  have hk := QCode.twoInvPow_pos k
  have hw : 0 ≤ QCode.twoInvPow k * (q - p) := mul_nonneg hk.le (sub_nonneg.2 (h1.trans h2))
  have htop : a ≤ p + QCode.ofV (Exp.exp k) * QCode.twoInvPow k * (q - p) := by
    have he : (0 : QCode 𝔐.N) < QCode.ofV (Exp.exp k) := by
      rw [← map_zero QCode.ofV, QCode.ofV_lt_ofV]; exact exp_pos k
    rw [QCode.twoInvPow_eq_inv, _root_.mul_inv_cancel₀ he.ne']
    linarith
  have hcode (j : 𝔐.N) : qLe a.rep (gridCode p q j k) ↔
      a ≤ p + QCode.ofV j * QCode.twoInvPow k * (q - p) := by
    rw [← mk_gridCode, ← QCode.mk_le_mk (hx := a.valid_rep) (hy := qValid_gridCode p q j k),
      QCode.mk_rep]
  obtain ⟨j, hj, hmin⟩ := RCA₀.least_number (P := fun j ↦ qLe a.rep (gridCode p q j k))
    ((hcode _).2 htop) (by unfold gridCode; rm_definability)
  have hj' := (hcode j).1 hj
  refine ⟨j, not_lt.1 fun hlt ↦ hmin _ hlt ((hcode _).2 htop), ?_⟩
  rcases eq_zero_or_pos j with rfl | hpos
  · rw [map_zero] at hj' ⊢
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨i, rfl⟩ := eq_succ_of_pos hpos
    have hi := (hcode i).not.1 (hmin i (lt_add_one i))
    rw [map_add, map_one] at hj' ⊢
    rw [abs_le]
    constructor <;> linarith

/-! ### Sequences of reals as sequences of points -/

namespace PointSeq

/-- A sequence of points of `ℝ` as a sequence of reals: the same function. -/
def toRealSeq (x : PointSeq (real 𝔐)) : RealSeq 𝔐 where
  seq := x.seq
  valid := x.mem
  mem_funs := x.mem_funs
  cauchy n := (x.row n).toReal.cauchy

/-- The `n`-th real of `x.toRealSeq` is the `n`-th point of `x`. -/
@[simp] lemma row_toRealSeq (x : PointSeq (real 𝔐)) (n : 𝔐.N) :
    x.toRealSeq.row n = (x.row n).toReal := rfl

/-- A sequence of reals as a sequence of points of `ℝ`: the same function. -/
def ofRealSeq (x : RealSeq 𝔐) : PointSeq (real 𝔐) where
  seq := x.seq
  mem := x.valid
  mem_funs := x.mem_funs
  cauchy n := (Point.ofReal (x.row n)).cauchy

/-- The `n`-th point of `ofRealSeq x` is the `n`-th real of `x`. -/
@[simp] lemma row_ofRealSeq (x : RealSeq 𝔐) (n : 𝔐.N) :
    (ofRealSeq x).row n = Point.ofReal (x.row n) := rfl

end PointSeq

end MetricCode

end ReverseMath
