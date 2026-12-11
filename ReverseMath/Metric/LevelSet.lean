module

public import ReverseMath.Metric.Depth
public import ReverseMath.Metric.SignChange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Open sets and real-valued functions

A set of points is open iff it is `{x | φ(x) > 0}` for a continuous function `φ : X → ℝ`
([Simpson2009], Lemma II.7.1). This module proves both directions in
[`RCA₀`](##ReverseMath.RCA₀).

For a continuous partial function `φ`, it also gives codes of the sets `{φ < q}` and `{φ > q}` for
all rationals `q` at once. These are open sets of `X` whose points in the domain of `φ` are those
with `φ(x) < q`, or `φ(x) > q`. They may have other points outside the domain.

## Main definitions

* `MetricCode.ContCode.below F`, `MetricCode.ContCode.above F`: the open sets `{φ < q}` and
  `{φ > q}` as sequences of open sets, indexed by the codes of the rationals `q`.

## Main results

* `MetricCode.ContCode.HasValue.mem_below_iff`, `MetricCode.ContCode.HasValue.mem_above_iff`: if
  `φ(x) = y`, then `x` is in `{φ < q}` iff `y < q`, and in `{φ > q}` iff `y > q`.
* `MetricCode.exists_openCode_pos`: for a continuous function `φ` the set `{φ > 0}` is open.
* `MetricCode.exists_contFun_pos`: every open set is `{φ > 0}` for a continuous function `φ` with
  values between `0` and `1`.
* `MetricCode.exists_contFun_depth`: the [depth](##ReverseMath.MetricCode.OpenCode.depth) of `x` in
  an open set is a continuous function of `x`.

## References

* [Simpson2009], Lemma II.7.1
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

namespace MetricCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : MetricCode 𝔐}

/-! ### The open sets `{φ < q}` and `{φ > q}` -/

namespace ContCode

/-- The open sets `{φ < q}`, for all rationals `q`. The set with the index `c`, a code of `q`, is
the union of the balls `B(a, r)` of the facts `(a, r) Φ (b, s)` with `b + s < q`: on such a ball
`φ ≤ b + s < q`. In the triples `(n, a, r)` of its code, `n` is the number of the fact. -/
noncomputable def below (F : ContCode X (real 𝔐)) : OpenSeq X where
  code := {p | F.IsFact (π₁ (π₂ p)) ∧ π₂ (π₂ p) = ⟪factA (π₁ (π₂ p)), factR (π₁ (π₂ p))⟫ ∧
    qLt (qAdd (factB (π₁ (π₂ p))) (factS (π₁ (π₂ p)))) (π₁ p)}
  code_mem := by
    have hΦ := F.code_mem
    have hA := X.carrier_mem
    have hB := (real 𝔐).carrier_mem
    unfold IsFact factA factR factB factS
    exact RCA₀.setOf_mem

/-- The open sets `{φ > q}`, for all rationals `q`. The set with the index `c`, a code of `q`, is
the union of the balls `B(a, r)` of the facts `(a, r) Φ (b, s)` with `b - s > q`: on such a ball
`φ ≥ b - s > q`. In the triples `(n, a, r)` of its code, `n` is the number of the fact. -/
noncomputable def above (F : ContCode X (real 𝔐)) : OpenSeq X where
  code := {p | F.IsFact (π₁ (π₂ p)) ∧ π₂ (π₂ p) = ⟪factA (π₁ (π₂ p)), factR (π₁ (π₂ p))⟫ ∧
    qLt (π₁ p) (qSub (factB (π₁ (π₂ p))) (factS (π₁ (π₂ p))))}
  code_mem := by
    have hΦ := F.code_mem
    have hA := X.carrier_mem
    have hB := (real 𝔐).carrier_mem
    unfold IsFact factA factR factB factS
    exact RCA₀.setOf_mem

variable {F : ContCode X (real 𝔐)}

/-- The triples of the code of `{φ < q}`. -/
private lemma mem_below_code {c p : 𝔐.N} (hc : qValid c) : p ∈ (F.below.row c).code ↔
    ∃ h : F.IsFact (π₁ p), π₂ p = ⟪factA (π₁ p), factR (π₁ p)⟫ ∧
      ratOf h.b + h.s < QCode.mk c hc := by
  rw [OpenSeq.mem_row_code]
  change F.IsFact (π₁ (π₂ ⟪c, p⟫)) ∧ π₂ (π₂ ⟪c, p⟫) = ⟪factA (π₁ (π₂ ⟪c, p⟫)), _⟫ ∧ _ ↔ _
  rw [pi₂_pair, pi₁_pair, ← exists_prop]
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ ?_
  rw [← QCode.mk_lt_mk (hx := qValid_qAdd h.2.2.2.1 h.2.2.2.2.1) (hy := hc), QCode.mk_qAdd]
  rfl

/-- The triples of the code of `{φ > q}`. -/
private lemma mem_above_code {c p : 𝔐.N} (hc : qValid c) : p ∈ (F.above.row c).code ↔
    ∃ h : F.IsFact (π₁ p), π₂ p = ⟪factA (π₁ p), factR (π₁ p)⟫ ∧
      QCode.mk c hc < ratOf h.b - h.s := by
  rw [OpenSeq.mem_row_code]
  change F.IsFact (π₁ (π₂ ⟪c, p⟫)) ∧ π₂ (π₂ ⟪c, p⟫) = ⟪factA (π₁ (π₂ ⟪c, p⟫)), _⟫ ∧ _ ↔ _
  rw [pi₂_pair, pi₁_pair, ← exists_prop]
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ ?_
  rw [← QCode.mk_lt_mk (hx := hc) (hy := qValid_qSub h.2.2.2.1 h.2.2.2.2.1), QCode.mk_qSub]
  rfl

/-- The code of `{φ < q}` grows with `q`. -/
lemma below_mono {c c' : 𝔐.N} (hc : qValid c) (hc' : qValid c')
    (h : QCode.mk c hc ≤ QCode.mk c' hc') : (F.below.row c).code ⊆ (F.below.row c').code := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := (mem_below_code hc).1 hp
  exact (mem_below_code hc').2 ⟨h1, h2, h3.trans_le h⟩

/-- The code of `{φ > q}` shrinks if `q` grows. -/
lemma above_anti {c c' : 𝔐.N} (hc : qValid c) (hc' : qValid c')
    (h : QCode.mk c hc ≤ QCode.mk c' hc') : (F.above.row c').code ⊆ (F.above.row c).code := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := (mem_above_code hc').1 hp
  exact (mem_above_code hc).2 ⟨h1, h2, h.trans_lt h3⟩

/-- If the triple `p = (n, a, r)` is made from the fact `n`, then its ball is the ball `B(a, r)` of
the fact. -/
private lemma inBall_iff_of_isFact {x : X.Point} {p : 𝔐.N} (h : F.IsFact (π₁ p))
    (hp : π₂ p = ⟪factA (π₁ p), factR (π₁ p)⟫) : InBall x p ↔ x.dist h.a < ModelReal.ofQ h.r := by
  have e : p = ⟪π₁ p, ⟪(h.a : 𝔐.N), factR (π₁ p)⟫⟫ := by
    conv_lhs => rw [← pair_unpair p, hp]
    rfl
  conv_lhs => rw [e]
  exact inBall_triple x _ h.a h.2.2.1

/-- If `φ(x) = y`, then for every `ε > 0` there is a fact `(a, r) Φ (b, s)` with `x` in `B(a, r)`,
`b + s < y + ε` and `b - s > y - ε`. -/
private lemma HasValue.exists_isFact {x : X.Point} {y : (real 𝔐).Point} (h : F.HasValue x y)
    {ε : RealQuot 𝔐} (hε : 0 < ε) : ∃ n, ∃ hn : F.IsFact n, x.dist hn.a < ModelReal.ofQ hn.r ∧
      RealQuot.ofQ (ratOf hn.b + hn.s) < RealQuot.mk y.toReal + ε ∧
        RealQuot.mk y.toReal - ε < RealQuot.ofQ (ratOf hn.b - hn.s) := by
  obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt (half_pos hε)
  obtain ⟨a, r, b, s, hR, hx, hs⟩ := h.1 _ (QCode.twoInvPow_pos k)
  have h1 := RealQuot.mk_le_mk.2 (h.2 a r b s hR hx)
  rw [mk_dist_real_dense] at h1
  have h1 := abs_le.1 (show _ ≤ RealQuot.ofQ s from h1)
  have h2 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 hs
  obtain ⟨n, hn, rfl, rfl, rfl, rfl⟩ := exists_isFact_of_rel hR
  refine ⟨n, hn, hx, ?_, ?_⟩
  · rw [map_add]; linarith
  · rw [map_sub]; linarith

/-- If `φ(x) = y`, then `x` is in the open set `{φ < q}` iff `y < q`. -/
theorem HasValue.mem_below_iff {x : X.Point} {y : (real 𝔐).Point} (h : F.HasValue x y) {c : 𝔐.N}
    (hc : qValid c) :
    x ∈ F.below.row c ↔ RealQuot.mk y.toReal < RealQuot.ofQ (QCode.mk c hc) := by
  rw [OpenCode.mem_iff]
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨hn, h1, h2⟩ := (mem_below_code hc).1 hp
    have h3 := RealQuot.mk_le_mk.2 (h.2 _ _ _ _ hn.rel ((inBall_iff_of_isFact hn h1).1 hx))
    rw [mk_dist_real_dense] at h3
    have h3 := abs_le.1 (show _ ≤ RealQuot.ofQ hn.s from h3)
    have h4 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 h2
    rw [map_add] at h4
    linarith
  · intro hy
    obtain ⟨n, hn, hx, h1, -⟩ := h.exists_isFact (sub_pos.2 hy)
    have e : π₁ ⟪n, ⟪factA n, factR n⟫⟫ = n := pi₁_pair _ _
    refine ⟨⟪n, ⟪factA n, factR n⟫⟫, (mem_below_code hc).2 ?_,
      (inBall_triple x n hn.a hn.2.2.1).2 hx⟩
    rw [e, pi₂_pair]
    exact ⟨hn, rfl, RealQuot.ofQ_lt_ofQ.1 (h1.trans_eq (by ring))⟩

/-- If `φ(x) = y`, then `x` is in the open set `{φ > q}` iff `y > q`. -/
theorem HasValue.mem_above_iff {x : X.Point} {y : (real 𝔐).Point} (h : F.HasValue x y) {c : 𝔐.N}
    (hc : qValid c) :
    x ∈ F.above.row c ↔ RealQuot.ofQ (QCode.mk c hc) < RealQuot.mk y.toReal := by
  rw [OpenCode.mem_iff]
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨hn, h1, h2⟩ := (mem_above_code hc).1 hp
    have h3 := RealQuot.mk_le_mk.2 (h.2 _ _ _ _ hn.rel ((inBall_iff_of_isFact hn h1).1 hx))
    rw [mk_dist_real_dense] at h3
    have h3 := abs_le.1 (show _ ≤ RealQuot.ofQ hn.s from h3)
    have h4 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 h2
    rw [map_sub] at h4
    linarith
  · intro hy
    obtain ⟨n, hn, hx, -, h1⟩ := h.exists_isFact (sub_pos.2 hy)
    have e : π₁ ⟪n, ⟪factA n, factR n⟫⟫ = n := pi₁_pair _ _
    refine ⟨⟪n, ⟪factA n, factR n⟫⟫, (mem_above_code hc).2 ?_,
      (inBall_triple x n hn.a hn.2.2.1).2 hx⟩
    rw [e, pi₂_pair]
    exact ⟨hn, rfl, RealQuot.ofQ_lt_ofQ.1 ((show _ = _ by ring).trans_lt h1)⟩

end ContCode

/-! ### Lemma II.7.1 of [Simpson2009] -/

/-- For every continuous function `φ : X → ℝ` the set `{φ > 0}` is open ([Simpson2009],
Lemma II.7.1, second part). -/
theorem exists_openCode_pos (F : ContFun X (real 𝔐)) :
    ∃ U : OpenCode X, ∀ x, x ∈ U ↔ 0 < F.re x := by
  refine ⟨F.above.row (qOfZ (zNat 0)), fun x ↦ ?_⟩
  rw [(F.hasValue x).mem_above_iff (qValid_qOfZ _), QCode.mk_qOfZ_zNat, map_zero, map_zero,
    ← RealQuot.mk_lt_mk]
  rfl

/-- **The depth is continuous**: for every open set `U` there is a continuous function `φ : X → ℝ`
whose value at `x` is the depth of `x` in `U`.

Proof: the depth is the place where `q ↦ q - depth U x` changes its sign. -/
theorem exists_contFun_depth (U : OpenCode X) :
    ∃ F : ContFun X (real 𝔐), ∀ x, RealQuot.mk (F.re x) = U.depth x := by
  have hD : ChangesSign fun (x : X.Point) q ↦ RealQuot.ofQ q - U.depth x :=
    { seq := by
        obtain ⟨y, hy⟩ := (OpenSeq.const U).exists_depthSeq_dense
        obtain ⟨e, he⟩ := RealSeq.exists_ofQ_mul_pair
          (RealSeq.ofRat (fun _ ↦ qOfZ (zNat (1 : 𝔐.N))) RCA₀.fun_mem fun _ ↦ qValid_qOfZ _)
        obtain ⟨z, hz⟩ := e.exists_sub y
        refine ⟨z, fun a c hc ↦ ?_⟩
        rw [hz, he _ _ hc, hy, OpenSeq.row_const, RealSeq.mk_row_ofRat, QCode.mk_qOfZ_zNat,
          map_one, map_one, _root_.mul_one]
      lipschitz := fun x x' q ↦ by
        have h1 := U.depth_le_add_dist x' x
        rw [mk_dist_comm] at h1
        have h2 := mul_le_mul_of_nonneg_right (one_le_ofQ_signSlope (𝔐 := 𝔐) q)
          (mk_dist_nonneg x x')
        linarith
      mono := fun x p q h ↦ sub_le_sub_right (RealQuot.ofQ_le_ofQ.2 h) _
      located := fun x p q h ↦ by
        have := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 h
        rcases lt_or_ge (RealQuot.ofQ p) (U.depth x) with h' | h'
        · exact .inl (sub_neg.2 h')
        · exact .inr (sub_pos.2 (h'.trans_lt this))
      lower := fun x ↦ ⟨-1, by
        rw [map_neg, map_one]
        linarith [U.depth_nonneg x]⟩
      upper := fun x ↦ ⟨2, by
        rw [map_ofNat]
        linarith [U.depth_le_one x]⟩ }
  obtain ⟨F, hF⟩ := hD.exists_contFun
  exact ⟨F, fun x ↦ le_antisymm (RealQuot.le_of_forall_lt_ofQ fun q hq ↦ (hF x q).1 (sub_pos.2 hq))
    (RealQuot.le_of_forall_ofQ_lt fun q hq ↦ (hF x q).2 (sub_neg.2 hq))⟩

/-- For every open set `U` there is a continuous function `φ : X → ℝ` with `0 ≤ φ ≤ 1` and
`U = {φ > 0}` ([Simpson2009], Lemma II.7.1, first part). -/
theorem exists_contFun_pos (U : OpenCode X) :
    ∃ F : ContFun X (real 𝔐), ∀ x, 0 ≤ F.re x ∧ F.re x ≤ 1 ∧ (x ∈ U ↔ 0 < F.re x) := by
  obtain ⟨F, hF⟩ := exists_contFun_depth U
  refine ⟨F, fun x ↦ ?_⟩
  rw [← RealQuot.mk_le_mk, ← RealQuot.mk_le_mk, ← RealQuot.mk_lt_mk, hF]
  exact ⟨U.depth_nonneg x, U.depth_le_one x, OpenCode.mem_iff_depth_pos⟩

end MetricCode

end ReverseMath
