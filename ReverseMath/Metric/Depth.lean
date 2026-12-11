module

public import ReverseMath.Metric.OpenSet
public import ReverseMath.Numbers.RealCut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The depth of a point in an open set

Many proofs about an open set `U` use the distance from a point `x` to the complement of `U`: it is
positive exactly if `x ∈ U`, and it changes by at most `d(x, x')` from `x` to `x'`. But it is an
infimum over all points outside `U`, and [`RCA₀`](##ReverseMath.RCA₀) does not prove that it exists.
The *depth* of `x` in `U` replaces it. It is a real between `0` and `1` with the same two
properties, and `RCA₀` proves that it exists.

The depth is computed from the code of `U`, a set of triples `p = (n, a, r)` that stand for the
balls `B(a, r)` whose union is `U`. The number `r - d(x, a)` is positive exactly if `x` is in the
ball. The triple `p` gives `x` the depth `min(2⁻ᵖ, r - d(x, a))`, where the `p` in `2⁻ᵖ` is the
number that codes the triple. The depth of `x` in `U` is the supremum of `0` and the depths that the
triples of the code give.

The bound `2⁻ᵖ` is the reason why `RCA₀` proves that this supremum exists: the triples `p ≥ m` give
depths of at most `2⁻ᵐ`, so the finitely many triples `p < m` determine the supremum up to `2⁻ᵐ`.

Two codes of the same set can give different depths.

## Main definitions

* `MetricCode.OpenCode.depth U x`: the depth of `x` in `U`.
* `MetricCode.BallDepth x p t`: the triple `p` gives `x` the depth `t`.
* `MetricCode.OpenCode.IsDepth U x s`: the real `s` is the supremum that defines the depth.
* `MetricCode.OpenSeq.const U`: the sequence `U, U, …` of open sets.

## Main results

* `MetricCode.exists_isDepth`: the depth exists in `RCA₀`.
* `MetricCode.OpenCode.mem_iff_depth_pos`: `x ∈ U` iff the depth of `x` in `U` is positive.
* `MetricCode.OpenCode.depth_le_add_dist`, `MetricCode.OpenCode.abs_depth_sub_le`: the depth changes
  by at most `d(x, x')`.
* `MetricCode.OpenCode.depth_mono`: a code with more triples gives a greater or equal depth.
* `MetricCode.OpenSeq.exists_depthSeq`, `MetricCode.OpenSeq.exists_depthSeq_dense`: the depths of a
  sequence of points, or of the elements of the dense set, in a sequence of open sets form a
  sequence of reals of the model.

## Implementation notes

* `RCA₀` does not prove that the distance to the complement exists, for the following reason. Let
  `s₀ < s₁ < ⋯` be a bounded sequence of positive rationals, and let `U` be the union of the
  intervals `(-sₙ, sₙ)` in `ℝ`. The distance from `0` to the complement of `U` is the supremum of
  the `sₙ`. That all such suprema exist is equivalent to `ACA` over `RCA₀` ([Simpson2009],
  Theorem III.2.2; [`RCA₀.mct_iff_aca`](##ReverseMath.RCA₀.mct_iff_aca)), and `RCA₀` does not prove
  `ACA` ([`not_rca₀_entails_aca`](##ReverseMath.not_rca₀_entails_aca)).
* The proof of [Simpson2009], Lemma II.7.1, uses the sum of an infinite series instead of a
  supremum: every triple `p = (n, a, r)` of the code contributes the term
  `max(0, r - d(x, a)) / (r · 2ᵖ⁺¹)`. With a supremum no theory of series is needed.

## See also

* [`MetricCode.exists_contFun_depth`](##ReverseMath.MetricCode.exists_contFun_depth): the depth is
  a continuous function of `x`.
* [`RCA₀.urysohnLemma`](##ReverseMath.RCA₀.urysohnLemma),
  [`RCA₀.tietzeExtension`](##ReverseMath.RCA₀.tietzeExtension): two theorems proved with the depth.

## References

* [Simpson2009], §II.7
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

namespace MetricCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : MetricCode 𝔐}

/-- The triple `p = (n, a, r)` gives the point `x` the depth `t = min(2⁻ᵖ, r - d(x, a))`. -/
def BallDepth (x : X.Point) (p : 𝔐.N) (t : RealQuot 𝔐) : Prop :=
  ∃ (ha : π₁ (π₂ p) ∈ X.carrier) (hc : qValid (π₂ (π₂ p))),
    t = min (RealQuot.ofQ (QCode.twoInvPow p))
      (RealQuot.ofQ (QCode.mk _ hc) - RealQuot.mk (x.dist (ofDense ⟨_, ha⟩)))

/-- The real `s` is the depth of `x` in `U`: the least upper bound of `0` and the depths that the
triples of the code of `U` give. -/
def OpenCode.IsDepth (U : OpenCode X) (x : X.Point) (s : RealQuot 𝔐) : Prop :=
  IsLUB {t | t = 0 ∨ ∃ p ∈ U.code, BallDepth x p t} s

/-! ### The depths exist -/

/-- "The triple `p` gives `x` a depth greater than `q`", at the level of codes: a `Σ⁰₁` condition.
-/
private lemma exists_ballDepth_gt_iff (x : X.Point) (p : 𝔐.N) {c : 𝔐.N} (hc : qValid c) :
    (∃ t, BallDepth x p t ∧ RealQuot.ofQ (QCode.mk c hc) < t) ↔
      (π₁ (π₂ p) ∈ X.carrier ∧ qValid (π₂ (π₂ p))) ∧ qLt c (qInvPow2 p) ∧
        ∃ m, qLt (qAdd (X.distSeq.seq ⟪⟪x.seq (m + 1 + 1), π₁ (π₂ p)⟫, m + 1 + 1⟫)
          (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (qSub (π₂ (π₂ p)) c) := by
  have key (ha : π₁ (π₂ p) ∈ X.carrier) (hr : qValid (π₂ (π₂ p))) :
      RealQuot.ofQ (QCode.mk c hc) < RealQuot.ofQ (QCode.mk _ hr) -
        RealQuot.mk (x.dist (ofDense ⟨_, ha⟩)) ↔ _ :=
    Iff.trans (by
      change _ ↔ RealQuot.mk (x.dist (ofDense ⟨_, ha⟩)) <
        RealQuot.ofQ (QCode.mk (qSub (π₂ (π₂ p)) c) (qValid_qSub hr hc))
      rw [QCode.mk_qSub hr hc, map_sub, lt_sub_comm]) (RealQuot.mk_lt_mk.trans
        (dist_dense_lt_iff_code x ha (qValid_qSub hr hc)))
  constructor
  · rintro ⟨_, ⟨ha, hr, rfl⟩, h⟩
    rw [lt_min_iff, RealQuot.ofQ_lt_ofQ, key ha hr] at h
    exact ⟨⟨ha, hr⟩, QCode.mk_lt_mk.1 h.1, h.2⟩
  · rintro ⟨⟨ha, hr⟩, h⟩
    refine ⟨_, ⟨ha, hr, rfl⟩, ?_⟩
    rw [lt_min_iff, RealQuot.ofQ_lt_ofQ, key ha hr]
    exact ⟨QCode.mk_lt_mk.2 h.1, h.2⟩

/-- "If the triple `p` gives `x` a depth, it is less than `q`", at the level of codes: a `Σ⁰₁`
condition. -/
private lemma forall_ballDepth_lt_iff (x : X.Point) (p : 𝔐.N) {c : 𝔐.N} (hc : qValid c) :
    (∀ t, BallDepth x p t → t < RealQuot.ofQ (QCode.mk c hc)) ↔
      (π₁ (π₂ p) ∈ X.carrier ∧ qValid (π₂ (π₂ p)) → qLt (qInvPow2 p) c ∨
        ∃ m, qLt (qAdd (qSub (π₂ (π₂ p)) c) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))
          (X.distSeq.seq ⟪⟪x.seq (m + 1 + 1), π₁ (π₂ p)⟫, m + 1 + 1⟫)) := by
  have key (ha : π₁ (π₂ p) ∈ X.carrier) (hr : qValid (π₂ (π₂ p))) :
      RealQuot.ofQ (QCode.mk _ hr) - RealQuot.mk (x.dist (ofDense ⟨_, ha⟩)) <
        RealQuot.ofQ (QCode.mk c hc) ↔ _ :=
    Iff.trans (by
      change _ ↔ RealQuot.ofQ (QCode.mk (qSub (π₂ (π₂ p)) c) (qValid_qSub hr hc)) <
        RealQuot.mk (x.dist (ofDense ⟨_, ha⟩))
      rw [QCode.mk_qSub hr hc, map_sub, sub_lt_comm]) (RealQuot.mk_lt_mk.trans
        (lt_dist_iff_code x (ofDense ⟨_, ha⟩) (qValid_qSub hr hc)))
  constructor
  · rintro h ⟨ha, hr⟩
    have h := h _ ⟨ha, hr, rfl⟩
    rw [min_lt_iff, RealQuot.ofQ_lt_ofQ, key ha hr] at h
    exact h.imp_left QCode.mk_lt_mk.1
  · rintro h _ ⟨ha, hr, rfl⟩
    rw [min_lt_iff, RealQuot.ofQ_lt_ofQ, key ha hr]
    exact (h ⟨ha, hr⟩).imp_left QCode.mk_lt_mk.2

/-- A depth that a triple `p` gives is at most `2⁻ᵖ`. -/
lemma BallDepth.le {x : X.Point} {p : 𝔐.N} {t : RealQuot 𝔐} (h : BallDepth x p t) :
    t ≤ RealQuot.ofQ (QCode.twoInvPow p) := by
  obtain ⟨_, _, rfl⟩ := h
  exact min_le_left _ _

/-- The condition `q < s` for the depth `s` of `x` in `U`, stated without `s`: `q < 0`, or some
triple of the code gives `x` a depth greater than `q`. -/
private def LtDepth (U : OpenCode X) (x : X.Point) (q : QCode 𝔐.N) : Prop :=
  q < 0 ∨ ∃ p ∈ U.code, ∃ t, BallDepth x p t ∧ RealQuot.ofQ q < t

/-- The condition `s < q` for the depth `s` of `x` in `U`, stated without `s`: for some `m` with
`2⁻ᵐ < q`, the depths that the triples `p < m` give are less than `q`. The other triples give depths
of at most `2⁻ᵐ`. -/
private def DepthLt (U : OpenCode X) (x : X.Point) (q : QCode 𝔐.N) : Prop :=
  0 < q ∧ ∃ m, QCode.twoInvPow m < q ∧
    ∀ p < m, p ∈ U.code → ∀ t, BallDepth x p t → t < RealQuot.ofQ q

/-- The conditions `LtDepth` and `DepthLt` form a cut. -/
private lemma isCut_depth (U : OpenCode X) (x : X.Point) : IsCut (LtDepth U x) (DepthLt U x) where
  lower := ⟨-1, .inl (by norm_num)⟩
  upper := ⟨2, by norm_num, 0, by norm_num, fun p hp ↦ absurd hp (by simp)⟩
  lt := by
    rintro q q' (h | ⟨p, hp, t, ht, hqt⟩) ⟨h0, m, hm, h'⟩
    · exact h.trans h0
    · refine RealQuot.ofQ_lt_ofQ.1 (hqt.trans ?_)
      rcases lt_or_ge p m with hpm | hpm
      · exact h' p hpm hp t ht
      · exact (ht.le.trans (RealQuot.ofQ_twoInvPow_antitone hpm)).trans_lt
          (RealQuot.ofQ_lt_ofQ.2 hm)
  located := by
    intro q q' hqq'
    unfold LtDepth DepthLt
    by_contra! h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    obtain ⟨m, hm⟩ := QCode.exists_twoInvPow_lt (h0.trans_lt hqq')
    obtain ⟨p, -, hp, t, ht, hqt⟩ := h2 (h0.trans_lt hqq') m hm
    exact (((RealQuot.ofQ_lt_ofQ.2 hqq').trans_le hqt).trans_le (h1 p hp t ht)).false

/-- `LtDepth` is `Σ⁰₁`, uniformly in the open set and the point. -/
private lemma ltDepth_definable (U : OpenSeq X) (x : PointSeq X) : 𝔐.DefinableRel (𝚺⁰ 1)
    fun n c ↦ OnQ (LtDepth (U.row (π₁ n)) (x.row (π₂ n))) c := by
  have hx := x.mem_funs
  have hd := X.distSeq.mem_funs
  have hA := X.carrier_mem
  have hU := U.code_mem
  have h : 𝔐.DefinableRel (𝚺⁰ 1) fun n c ↦ qValid c ∧ (qLt c (qOfZ (zNat 0)) ∨
      ∃ p, ⟪π₁ n, p⟫ ∈ U.code ∧
        (π₁ (π₂ p) ∈ X.carrier ∧ qValid (π₂ (π₂ p))) ∧ qLt c (qInvPow2 p) ∧
        ∃ m, qLt (qAdd (X.distSeq.seq ⟪⟪x.seq ⟪π₂ n, m + 1 + 1⟫, π₁ (π₂ p)⟫, m + 1 + 1⟫)
          (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (qSub (π₂ (π₂ p)) c)) := by
    rm_definability
  refine h.of_iff fun v ↦ ?_
  refine exists_prop.symm.trans (exists_congr fun hc ↦
    or_congr ?_ (exists_congr fun p ↦ and_congr Iff.rfl ?_))
  · exact (QCode.mk_lt_mk (hx := hc) (hy := qValid_qOfZ _)).symm
  · exact (exists_ballDepth_gt_iff (x.row (π₂ (v 0))) p hc).symm

/-- `DepthLt` is `Σ⁰₁`, uniformly in the open set and the point. -/
private lemma depthLt_definable (U : OpenSeq X) (x : PointSeq X) : 𝔐.DefinableRel (𝚺⁰ 1)
    fun n c ↦ OnQ (DepthLt (U.row (π₁ n)) (x.row (π₂ n))) c := by
  have hx := x.mem_funs
  have hd := X.distSeq.mem_funs
  have hA := X.carrier_mem
  have hU := U.code_mem
  have h : 𝔐.DefinableRel (𝚺⁰ 1) fun n c ↦ qValid c ∧ (qLt (qOfZ (zNat 0)) c ∧
      ∃ m, qLt (qInvPow2 m) c ∧ ∀ p < m, ⟪π₁ n, p⟫ ∈ U.code →
        (π₁ (π₂ p) ∈ X.carrier ∧ qValid (π₂ (π₂ p)) → qLt (qInvPow2 p) c ∨
          ∃ m, qLt (qAdd (qSub (π₂ (π₂ p)) c) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))
            (X.distSeq.seq ⟪⟪x.seq ⟪π₂ n, m + 1 + 1⟫, π₁ (π₂ p)⟫, m + 1 + 1⟫))) := by
    rm_definability
  refine h.of_iff fun v ↦ ?_
  refine exists_prop.symm.trans (exists_congr fun hc ↦
    and_congr ?_ (exists_congr fun m ↦ and_congr ?_
    (forall₂_congr fun p _ ↦ imp_congr Iff.rfl ?_)))
  · exact (QCode.mk_lt_mk (hx := qValid_qOfZ _) (hy := hc)).symm
  · exact (QCode.mk_lt_mk (hx := qValid_qInvPow2 _) (hy := hc)).symm
  · exact (forall_ballDepth_lt_iff (x.row (π₂ (v 0))) p hc).symm

/-- A real that the cut `LtDepth`, `DepthLt` determines is the depth. -/
private lemma isDepth_of_isCut {U : OpenCode X} {x : X.Point} {s : RealQuot 𝔐}
    (h1 : ∀ q, LtDepth U x q → RealQuot.ofQ q ≤ s) (h2 : ∀ q, DepthLt U x q → s ≤ RealQuot.ofQ q) :
    U.IsDepth x s := by
  constructor
  · rintro t (rfl | ⟨p, hp, ht⟩) <;> refine RealQuot.le_of_forall_ofQ_lt fun q hq ↦ h1 q ?_
    · exact .inl (by rwa [← map_zero RealQuot.ofQ, RealQuot.ofQ_lt_ofQ] at hq)
    · exact .inr ⟨p, hp, t, ht, hq⟩
  · intro s' hs'
    refine RealQuot.le_of_forall_lt_ofQ fun q hq ↦ ?_
    obtain ⟨q', hq1, hq2⟩ := RealQuot.exists_ofQ_between hq
    refine h2 q (((isCut_depth U x).located (RealQuot.ofQ_lt_ofQ.1 hq2)).resolve_left ?_)
    rintro (h | ⟨p, hp, t, ht, hqt⟩)
    · have h3 := hs' (.inl rfl)
      have h4 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 h
      rw [map_zero] at h4
      linarith
    · linarith [hs' (.inr ⟨p, hp, ht⟩)]

/-- The depths of the points `xₙ` in the open sets `Uⱼ` form a sequence of reals of the model. -/
private lemma exists_isDepth_seq (U : OpenSeq X) (x : PointSeq X) :
    ∃ y : RealSeq 𝔐, ∀ j n, (U.row j).IsDepth (x.row n) (RealQuot.mk (y.row ⟪j, n⟫)) := by
  obtain ⟨y, hy⟩ := RealSeq.exists_of_isCut (fun n ↦ isCut_depth (U.row (π₁ n)) (x.row (π₂ n)))
    (ltDepth_definable U x) (depthLt_definable U x)
  refine ⟨y, fun j n ↦ ?_⟩
  have h := hy ⟪j, n⟫
  simp only [pi₁_pair, pi₂_pair] at h
  exact isDepth_of_isCut h.1 h.2

/-- The sequence `U, U, …` of open sets. -/
def OpenSeq.const (U : OpenCode X) : OpenSeq X where
  code := {p | π₂ p ∈ U.code}
  code_mem := by
    have := U.code_mem
    exact RCA₀.setOf_mem

/-- Every set of the constant sequence is `U`. -/
@[simp] lemma OpenSeq.row_const (U : OpenCode X) (j : 𝔐.N) : (OpenSeq.const U).row j = U := by
  obtain ⟨U, hU⟩ := U
  simp only [row, const, OpenCode.mk.injEq]
  ext p
  change π₂ ⟪j, p⟫ ∈ U ↔ _
  rw [pi₂_pair]

/-- **The depth exists in `RCA₀`**: for every open set `U` and every point `x`, the supremum that
defines the depth exists.

Proof: the conditions `q < s` and `s < q` on the supremum `s` can be stated without `s`, as `Σ⁰₁`
conditions that form a cut. Such a cut gives a real
([`RealSeq.exists_of_isCut`](##ReverseMath.RealSeq.exists_of_isCut)). -/
theorem exists_isDepth (U : OpenCode X) (x : X.Point) : ∃ s, U.IsDepth x s := by
  obtain ⟨y, hy⟩ := exists_isDepth_seq (OpenSeq.const U) (PointSeq.const x)
  have h := hy 0 0
  rw [OpenSeq.row_const, PointSeq.row_const] at h
  exact ⟨_, h⟩

/-- The depth of the point `x` in the open set `U`: the supremum of `0` and the numbers
`min(2⁻ᵖ, r - d(x, a))` for the triples `p = (n, a, r)` of the code of `U`. -/
noncomputable def OpenCode.depth (U : OpenCode X) (x : X.Point) : RealQuot 𝔐 :=
  (exists_isDepth U x).choose

namespace OpenCode

variable {U V : OpenCode X} {x x' : X.Point}

/-- The depth is the supremum that defines it. -/
lemma isDepth_depth (U : OpenCode X) (x : X.Point) : U.IsDepth x (U.depth x) :=
  (exists_isDepth U x).choose_spec

/-- The depth is at least `0`. -/
lemma depth_nonneg (U : OpenCode X) (x : X.Point) : 0 ≤ U.depth x :=
  (U.isDepth_depth x).1 (.inl rfl)

/-- The depth is at most `1`. -/
lemma depth_le_one (U : OpenCode X) (x : X.Point) : U.depth x ≤ 1 := by
  refine (U.isDepth_depth x).2 ?_
  rintro t (rfl | ⟨p, -, hp⟩)
  · exact zero_le_one
  · refine hp.le.trans ((RealQuot.ofQ_twoInvPow_antitone zero_le).trans_eq ?_)
    rw [QCode.twoInvPow_zero, map_one]

/-- `x ∈ U` iff the depth of `x` in `U` is positive. -/
theorem mem_iff_depth_pos : x ∈ U ↔ 0 < U.depth x := by
  rw [mem_iff]
  constructor
  · rintro ⟨p, hp, ha, hc, h⟩
    refine lt_of_lt_of_le
      (lt_min (RealQuot.ofQ_twoInvPow_pos p) (sub_pos.2 (RealQuot.mk_lt_mk.2 h)))
      ((U.isDepth_depth x).1 (.inr ⟨p, hp, ha, hc, rfl⟩))
  · intro h
    by_contra! h'
    refine h.not_ge ((U.isDepth_depth x).2 ?_)
    rintro t (rfl | ⟨p, hp, ha, hc, rfl⟩)
    · exact le_rfl
    · refine (min_le_right _ _).trans (sub_nonpos.2 (not_lt.1 fun hlt ↦ h' p hp ⟨ha, hc, ?_⟩))
      exact RealQuot.mk_lt_mk.1 hlt

/-- `x ∉ U` iff the depth of `x` in `U` is `0`. -/
lemma notMem_iff_depth_eq_zero : x ∉ U ↔ U.depth x = 0 := by
  rw [mem_iff_depth_pos, not_lt]
  exact ⟨fun h ↦ le_antisymm h (U.depth_nonneg x), le_of_eq⟩

/-- The depth of `x` is at most the depth of `x'` plus `d(x, x')`. Every triple has this property,
so the supremum has it. -/
theorem depth_le_add_dist (U : OpenCode X) (x x' : X.Point) :
    U.depth x ≤ U.depth x' + RealQuot.mk (x.dist x') := by
  refine (U.isDepth_depth x).2 ?_
  rintro t (rfl | ⟨p, hp, ha, hc, rfl⟩)
  · exact add_nonneg (U.depth_nonneg x') (mk_dist_nonneg x x')
  · have h := (U.isDepth_depth x').1 (.inr ⟨p, hp, ha, hc, rfl⟩)
    have h1 := mk_dist_triangle x' x (ofDense ⟨_, ha⟩)
    rw [mk_dist_comm x' x] at h1
    have h2 := mk_dist_nonneg x x'
    rw [← sub_le_iff_le_add]
    refine le_trans (le_min ?_ ?_) h
    · linarith [min_le_left (RealQuot.ofQ (𝔐 := 𝔐) (QCode.twoInvPow p))
        (RealQuot.ofQ (QCode.mk _ hc) - RealQuot.mk (x.dist (ofDense ⟨_, ha⟩)))]
    · linarith [min_le_right (RealQuot.ofQ (𝔐 := 𝔐) (QCode.twoInvPow p))
        (RealQuot.ofQ (QCode.mk _ hc) - RealQuot.mk (x.dist (ofDense ⟨_, ha⟩)))]

/-- `|depth x - depth x'| ≤ d(x, x')`. -/
lemma abs_depth_sub_le (U : OpenCode X) (x x' : X.Point) :
    |U.depth x - U.depth x'| ≤ RealQuot.mk (x.dist x') := by
  have h1 := U.depth_le_add_dist x x'
  have h2 := U.depth_le_add_dist x' x
  rw [mk_dist_comm] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- If the code of `V` contains the code of `U`, then the depth in `V` is at least the depth in
`U`. -/
lemma depth_mono (h : U.code ⊆ V.code) (x : X.Point) : U.depth x ≤ V.depth x := by
  refine (U.isDepth_depth x).2 ?_
  rintro t (rfl | ⟨p, hp, ht⟩)
  · exact V.depth_nonneg x
  · exact (V.isDepth_depth x).1 (.inr ⟨p, h hp, ht⟩)

end OpenCode

/-- The depths of the points `xₙ` of a sequence in the open sets `Uⱼ` of a sequence form a sequence
of reals of the model. -/
theorem OpenSeq.exists_depthSeq (U : OpenSeq X) (x : PointSeq X) :
    ∃ y : RealSeq 𝔐, ∀ j n, RealQuot.mk (y.row ⟪j, n⟫) = (U.row j).depth (x.row n) := by
  obtain ⟨y, hy⟩ := exists_isDepth_seq U x
  exact ⟨y, fun j n ↦ (hy j n).unique ((U.row j).isDepth_depth _)⟩

/-- The depths of the elements `a` of the dense set in the open sets `Uⱼ` form a sequence of
reals. -/
theorem OpenSeq.exists_depthSeq_dense (U : OpenSeq X) : ∃ y : RealSeq 𝔐, ∀ (a : X.Dense) j,
    RealQuot.mk (y.row ⟪(a : 𝔐.N), j⟫) = (U.row j).depth (ofDense a) := by
  classical
  obtain ⟨a₀, ha₀⟩ := X.carrier_nonempty
  have hA := X.carrier_mem
  let g (n : 𝔐.N) : 𝔐.N := if n ∈ X.carrier then n else a₀
  have hg : g ∈ 𝔐.funs := RCA₀.fun_mem
  have hgA (n : 𝔐.N) : g n ∈ X.carrier := by
    unfold g
    split_ifs with h
    exacts [h, ha₀]
  obtain ⟨y, hy⟩ := U.exists_depthSeq (PointSeq.ofFun X g hg hgA)
  refine ⟨y.comp (fun p ↦ ⟪π₂ p, π₁ p⟫) RCA₀.fun_mem, fun a j ↦ ?_⟩
  rw [RealSeq.row_comp, pi₁_pair, pi₂_pair, hy, PointSeq.row_ofFun]
  congr 2
  exact Subtype.ext (by simp [g, a.2])

end MetricCode

end ReverseMath
