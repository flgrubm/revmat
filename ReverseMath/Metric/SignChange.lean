module

public import ReverseMath.Metric.RealFunction
public import ReverseMath.Numbers.RealCut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous functions given by a change of sign

A real `z` can be given by the place where a function `D` of the rationals changes its sign:
`D q < 0` for `q < z`, and `D q > 0` for `q > z`. For example, if `b > 0`, then the quotient `a / b`
is the place where `q ↦ q · b - a` changes its sign. This describes the quotient without a division.

If `D` also depends on a point `x` of a space `X`, then the place where it changes its sign is a
function `z(x)`. This module proves in [`RCA₀`](##ReverseMath.RCA₀) that `z` is a continuous
function, under two conditions on `D`:

* the values `D x q`, for `x` in the dense set and `q` rational, form a sequence of reals of the
  model;
* from `x` to `x'` the value `D x q` changes by at most `(2 + 2|q|) · d(x, x')`.

Two theorems are proved in this way. The function of Urysohn's lemma is a quotient
`h₀ / (h₀ + h₁)`, the place where `q ↦ q · (h₀(x) + h₁(x)) - h₀(x)` changes its sign
([`RCA₀.urysohnLemma`](##ReverseMath.RCA₀.urysohnLemma)). The Tietze extension theorem uses a
function `D` whose sign changes at `f(x)` for every `x` in the closed set on which `f` is given
([`RCA₀.tietzeExtension`](##ReverseMath.RCA₀.tietzeExtension)).

## Main definitions

* `MetricCode.ChangesSign D`: the hypotheses on `D`.
* `MetricCode.signSlope q`: the factor `2 + 2|q|`. From `x` to `x'` the value `D x q` may change by
  at most `signSlope q · d(x, x')`.

## Main results

* `MetricCode.ChangesSign.exists_contFun`: there is a continuous function `F : X → ℝ` whose value
  `F x` is where `D x` changes its sign.

## Implementation notes

* A code of a continuous function `F` consists of facts `(a, r) Φ (b, s)`: "`F` maps the ball
  `B(a, r)` into the closed ball of radius `s` around `b`". Here this is a fact if there are
  rationals `p` and `q` between `b - s` and `b + s` such that `D a p` is so negative and `D a q` so
  positive that `D x p < 0 < D x q` holds for all `x` with `d(x, a) ≤ r`. Then the sign of `D x`
  changes between `p` and `q`, hence between `b - s` and `b + s`.
* Any positive function of `q` that the model has could take the place of the factor `2 + 2|q|`.
  This one is large enough for all applications.

## References

* [Simpson2009], §II.6, for the codes of continuous functions
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

namespace MetricCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : MetricCode 𝔐}

/-- The factor `2 + 2|q|`, a bound on how fast `D x q` may change with `x` in `ChangesSign D`. -/
noncomputable def signSlope (q : QCode 𝔐.N) : QCode 𝔐.N := 2 + 2 * |q|

/-- `2 + 2|q| ≥ 1`. -/
lemma one_le_ofQ_signSlope (q : QCode 𝔐.N) : 1 ≤ RealQuot.ofQ (𝔐 := 𝔐) (signSlope q) := by
  unfold signSlope
  rw [map_add, map_mul, map_ofNat, RealQuot.ofQ_abs]
  linarith [abs_nonneg (RealQuot.ofQ (𝔐 := 𝔐) q)]

/-- For every point `x`, the function `D x` on the rationals changes its sign from negative to
positive at one place, and `D x q` depends on `x` and `q` in a way that `RCA₀` can use. -/
structure ChangesSign (D : X.Point → QCode 𝔐.N → RealQuot 𝔐) : Prop where
  /-- The values `D a q`, for `a` in the dense set and `q` rational, form a sequence of reals of the
  model, indexed by `a` and the code of `q`. -/
  seq : ∃ E : RealSeq 𝔐, ∀ (a : X.Dense) (c : 𝔐.N) (hc : qValid c),
    RealQuot.mk (E.row ⟪(a : 𝔐.N), c⟫) = D (ofDense a) (QCode.mk c hc)
  /-- From `x'` to `x` the value `D x q` grows by at most `(2 + 2|q|) · d(x, x')`. -/
  lipschitz : ∀ x x' q,
    D x q ≤ D x' q + RealQuot.ofQ (signSlope q) * RealQuot.mk (x.dist x')
  /-- `D x` is nondecreasing. -/
  mono : ∀ x, Monotone (D x)
  /-- The sign changes at one place: if `p < q`, then `D x p < 0` or `D x q > 0`. -/
  located : ∀ x {p q}, p < q → D x p < 0 ∨ 0 < D x q
  /-- `D x` has a negative value. -/
  lower : ∀ x, ∃ p, D x p < 0
  /-- `D x` has a positive value. -/
  upper : ∀ x, ∃ q, 0 < D x q

/-- The relation `(a, r) Φ (b, s)` of the code of the function: some rationals `p > b - s` and
`q < b + s` have `D a p + (2 + 2|p|) r < 0` and `D a q - (2 + 2|q|) r > 0`. Then `D x p < 0 < D x q`
for all `x` in the ball `B(a, r)`, so `D x` changes its sign between `b - s` and `b + s`. -/
private def SignRel (D : X.Point → QCode 𝔐.N → RealQuot 𝔐) (a : X.Dense) (r b s : QCode 𝔐.N) :
    Prop :=
  (0 < r ∧ 0 < s) ∧ ∃ p q, b - s < p ∧ q < b + s ∧
    D (ofDense a) p < -RealQuot.ofQ (signSlope p * r) ∧
      RealQuot.ofQ (signSlope q * r) < D (ofDense a) q

variable {D : X.Point → QCode 𝔐.N → RealQuot 𝔐}

/-- `2 + 2|q| > 0`. -/
lemma signSlope_pos (q : QCode 𝔐.N) : 0 < signSlope q := by
  unfold signSlope; positivity

/-- `2 + 2|q| > 0`, in the field of reals. -/
private lemma ofQ_signSlope_pos (q : QCode 𝔐.N) : 0 < RealQuot.ofQ (𝔐 := 𝔐) (signSlope q) := by
  rw [← map_zero RealQuot.ofQ]
  exact RealQuot.ofQ_lt_ofQ.2 (signSlope_pos q)

namespace ChangesSign

/-- If `D x p < 0 < D x q`, then `p < q`. -/
lemma lt (hD : ChangesSign D) {x : X.Point} {p q : QCode 𝔐.N} (hp : D x p < 0) (hq : 0 < D x q) :
    p < q := by
  by_contra! h
  exact ((hD.mono x h).trans_lt hp).not_gt hq

/-- The condition on `p` in `SignRel` gives `D x p < 0` for all `x` with `d(x, a) ≤ r`. -/
private lemma neg_of_rel (hD : ChangesSign D) {a : X.Dense} {r p : QCode 𝔐.N} {x : X.Point}
    (h : D (ofDense a) p < -RealQuot.ofQ (signSlope p * r))
    (hx : RealQuot.mk (x.dist a) ≤ RealQuot.ofQ r) : D x p < 0 := by
  have h1 := hD.lipschitz x a p
  have h2 := mul_le_mul_of_nonneg_left hx (ofQ_signSlope_pos p).le
  rw [← map_mul] at h2
  linarith

/-- The condition on `q` in `SignRel` gives `D x q > 0` for all `x` with `d(x, a) ≤ r`. -/
private lemma pos_of_rel (hD : ChangesSign D) {a : X.Dense} {r q : QCode 𝔐.N} {x : X.Point}
    (h : RealQuot.ofQ (signSlope q * r) < D (ofDense a) q)
    (hx : RealQuot.mk (x.dist a) ≤ RealQuot.ofQ r) : 0 < D x q := by
  have h1 := hD.lipschitz a x q
  rw [mk_dist_comm] at h1
  have h2 := mul_le_mul_of_nonneg_left hx (ofQ_signSlope_pos q).le
  rw [← map_mul] at h2
  linarith

/-- Two facts about the same ball are compatible: the number `p` of the one fact is less than the
number `q` of the other, so the intervals around `b` and `b'` meet. -/
private lemma consistent (hD : ChangesSign D) {a : X.Dense} {r b s b' s' : QCode 𝔐.N}
    (h : SignRel D a r b s) (h' : SignRel D a r b' s') : |b - b'| ≤ s + s' := by
  obtain ⟨⟨hr, -⟩, p, q, h1, h2, h3, h4⟩ := h
  obtain ⟨-, p', q', h1', h2', h3', h4'⟩ := h'
  have ha : RealQuot.mk ((ofDense a).dist (ofDense a)) ≤ RealQuot.ofQ r := by
    rw [mk_dist_self, ← map_zero RealQuot.ofQ]
    exact RealQuot.ofQ_le_ofQ.2 hr.le
  have h5 := hD.lt (hD.neg_of_rel h3 ha) (hD.pos_of_rel h4' ha)
  have h6 := hD.lt (hD.neg_of_rel h3' ha) (hD.pos_of_rel h4 ha)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A fact about a ball holds for every ball inside it. -/
private lemma shrink (hD : ChangesSign D) {a a' : X.Dense} {r b s r' : QCode 𝔐.N}
    (h : SignRel D a r b s) (hr' : 0 < r')
    (ha : RealQuot.mk (X.d a a') + RealQuot.ofQ r' < RealQuot.ofQ r) : SignRel D a' r' b s := by
  obtain ⟨⟨hr, hs⟩, p, q, h1, h2, h3, h4⟩ := h
  have slope (q : QCode 𝔐.N) : RealQuot.ofQ (signSlope q) * RealQuot.mk (X.d a a') +
      RealQuot.ofQ (signSlope q * r') ≤ RealQuot.ofQ (signSlope q * r) := by
    rw [map_mul, map_mul, ← _root_.mul_add]
    exact mul_le_mul_of_nonneg_left ha.le (ofQ_signSlope_pos q).le
  refine ⟨⟨hr', hs⟩, p, q, h1, h2, ?_, ?_⟩
  · have h5 := hD.lipschitz a' a p
    rw [mk_dist_ofDense, mk_d_comm] at h5
    linarith [slope p]
  · have h5 := hD.lipschitz a a' q
    rw [mk_dist_ofDense] at h5
    linarith [slope q]

/-- The ball around `b` may be replaced by a larger ball that contains it. -/
private lemma enlarge {a : X.Dense} {r b s b' s' : QCode 𝔐.N} (h : SignRel D a r b s)
    (hb : |b - b'| + s < s') : SignRel D a r b' s' := by
  obtain ⟨⟨hr, hs⟩, p, q, h1, h2, h3⟩ := h
  obtain ⟨h5, h6⟩ := abs_le.1 (le_refl |b - b'|)
  have := abs_nonneg (b - b')
  exact ⟨⟨hr, by linarith⟩, p, q, by linarith, by linarith, h3⟩

/-! ### The relation is `Σ⁰₁` -/

/-- `signSlope`, on codes. -/
private noncomputable def slopeCode (c : 𝔐.N) : 𝔐.N :=
  qAdd (qOfZ (zNat 2)) (qMul (qOfZ (zNat 2)) (qAbs c))

/-- If `c` is a code of `q`, then `slopeCode c` is a code of `2 + 2|q|`. -/
private lemma slopeCode_spec {c : 𝔐.N} (hc : qValid c) :
    ∃ h : qValid (slopeCode c), QCode.mk _ h = signSlope (QCode.mk c hc) := by
  have h2 := qValid_qOfZ (zNat (2 : 𝔐.N))
  have h := qValid_qMul h2 (qValid_qAbs hc)
  refine ⟨qValid_qAdd h2 h, ?_⟩
  unfold slopeCode signSlope
  rw [QCode.mk_qAdd h2 h, QCode.mk_qMul h2 (qValid_qAbs hc), QCode.mk_qAbs hc, QCode.mk_qOfZ_two]

/-- The condition of `SignRel` on `p` and `q`, on codes: `p > b - s`, `q < b + s`,
`D a p < -(2 + 2|p|) r` and `(2 + 2|q|) r < D a q`. -/
private def RelCode (E : RealSeq 𝔐) (a r b s p q : 𝔐.N) : Prop :=
  qLt (qSub b s) p ∧ qLt q (qAdd b s) ∧
    (∃ m, qLt (qAdd (E.seq ⟪⟪a, p⟫, m⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))
      (qSub (qOfZ (zNat 0)) (qMul (slopeCode p) r))) ∧
    ∃ m, qLt (qAdd (qMul (slopeCode q) r) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))
      (E.seq ⟪⟪a, q⟫, m⟫)

variable {E : RealSeq 𝔐}

/-- `RelCode` says the same as the condition in `SignRel`. -/
private lemma relCode_iff (hE : ∀ (a : X.Dense) (c : 𝔐.N) (hc : qValid c),
      RealQuot.mk (E.row ⟪(a : 𝔐.N), c⟫) = D (ofDense a) (QCode.mk c hc))
    (a : X.Dense) {r b s p q : 𝔐.N} (hr : qValid r) (hb : qValid b) (hs : qValid s)
    (hp : qValid p) (hq : qValid q) :
    RelCode E a r b s p q ↔ QCode.mk b hb - QCode.mk s hs < QCode.mk p hp ∧
      QCode.mk q hq < QCode.mk b hb + QCode.mk s hs ∧
      D (ofDense a) (QCode.mk p hp) < -RealQuot.ofQ (signSlope (QCode.mk p hp) * QCode.mk r hr) ∧
      RealQuot.ofQ (signSlope (QCode.mk q hq) * QCode.mk r hr) <
        D (ofDense a) (QCode.mk q hq) := by
  have h0 := qValid_qOfZ (zNat (0 : 𝔐.N))
  have e0 : QCode.mk (qOfZ (zNat (0 : 𝔐.N))) h0 = 0 := by rw [QCode.mk_qOfZ_zNat, map_zero]
  obtain ⟨vp, ep⟩ := slopeCode_spec hp
  obtain ⟨vq, eq⟩ := slopeCode_spec hq
  have vp' := qValid_qMul vp hr
  have vq' := qValid_qMul vq hr
  refine and_congr ?_ (and_congr ?_ (and_congr (Iff.symm ?_) (Iff.symm ?_)))
  · rw [← QCode.mk_qSub hb hs, QCode.mk_lt_mk]
  · rw [← QCode.mk_qAdd hb hs, QCode.mk_lt_mk]
  · refine Iff.trans ?_ (ModelReal.lt_ofQ_mk_iff_code (x := E.row ⟪(a : 𝔐.N), p⟫)
      (qValid_qSub h0 vp'))
    rw [← hE, ← RealQuot.mk_lt_mk, QCode.mk_qSub h0 vp', e0, _root_.zero_sub,
      QCode.mk_qMul vp hr, ep, ← map_neg]
    rfl
  · refine Iff.trans ?_ (ModelReal.ofQ_mk_lt_iff_code (x := E.row ⟪(a : 𝔐.N), q⟫) vq')
    rw [← hE, ← RealQuot.mk_lt_mk, QCode.mk_qMul vq hr, eq]
    rfl

/-- `SignRel` is `Σ⁰₁`. -/
private lemma signRel_definable (hD : ChangesSign D) :
    𝔐.Definable (𝚺⁰ 1) fun v : Fin 4 → 𝔐.N ↦ OnCodes (X := X) (Y := real 𝔐)
      (fun a r b s ↦ SignRel D a r (ratOf b) s) (v 0) (v 1) (v 2) (v 3) := by
  obtain ⟨E, hE⟩ := hD.seq
  have := E.mem_funs
  have h1 := X.carrier_mem
  have h2 := (real 𝔐).carrier_mem
  have h : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 4 → 𝔐.N ↦
      (v 0 ∈ X.carrier ∧ qValid (v 1) ∧ v 2 ∈ (real 𝔐).carrier ∧ qValid (v 3)) ∧
      (qLt (qOfZ (zNat 0)) (v 1) ∧ qLt (qOfZ (zNat 0)) (v 3)) ∧
        ∃ p q, (qValid p ∧ qValid q) ∧ RelCode E (v 0) (v 1) (v 2) (v 3) p q := by
    unfold RelCode slopeCode
    rm_definability
  have e0 {c : 𝔐.N} (hc : qValid c) : qLt (qOfZ (zNat 0)) c ↔ 0 < QCode.mk c hc := by
    rw [← map_zero QCode.ofV, ← QCode.mk_qOfZ_zNat, QCode.mk_lt_mk]
  refine h.of_iff fun v ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨ha, hr, hb, hs⟩, ⟨h1, h2⟩, p, q, ⟨hp, hq⟩, h⟩
    exact ⟨ha, hr, hb, hs, ⟨(e0 hr).1 h1, (e0 hs).1 h2⟩, _, _,
      (relCode_iff hE ⟨_, ha⟩ hr hb hs hp hq).1 h⟩
  · rintro ⟨ha, hr, hb, hs, ⟨h1, h2⟩, p, q, h⟩
    refine ⟨⟨ha, hr, hb, hs⟩, ⟨(e0 hr).2 h1, (e0 hs).2 h2⟩, p.rep, q.rep,
      ⟨p.valid_rep, q.valid_rep⟩,
      (relCode_iff hE ⟨_, ha⟩ hr hb hs p.valid_rep q.valid_rep).2 ?_⟩
    simp only [QCode.mk_rep]
    exact h

/-! ### The function is total -/

/-- The condition `0 < D x q` on `q` is `Σ⁰₁`, for a fixed point `x`: it says that
`D xₖ q > (2 + 2|q|) · 2⁻ᵏ` for some term `xₖ` of `x`. -/
private lemma pos_definable (hD : ChangesSign D) (x : X.Point) :
    𝔐.DefinablePred (𝚺⁰ 1) (OnQ fun q ↦ 0 < D x q) := by
  obtain ⟨E, hE⟩ := hD.seq
  have := E.mem_funs
  have := x.mem_funs
  have h : 𝔐.DefinablePred (𝚺⁰ 1) fun c ↦ qValid c ∧ ∃ k, ∃ m,
      qLt (qAdd (qMul (slopeCode c) (qInvPow2 k)) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))
        (E.seq ⟪⟪x.seq k, c⟫, m⟫) := by
    unfold slopeCode
    rm_definability
  refine h.of_iff fun v ↦ exists_prop.symm.trans (exists_congr fun hc ↦ ?_)
  obtain ⟨vc, ec⟩ := slopeCode_spec hc
  have key (k : 𝔐.N) : RealQuot.ofQ (signSlope (QCode.mk _ hc) * QCode.twoInvPow k) <
      D (x.term k) (QCode.mk _ hc) ↔ ∃ m, qLt (qAdd (qMul (slopeCode (v 0)) (qInvPow2 k))
        (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (E.seq ⟪⟪x.seq k, v 0⟫, m⟫) := by
    have vk := qValid_qMul vc (qValid_qInvPow2 k)
    refine Iff.trans ?_ (ModelReal.ofQ_mk_lt_iff_code (x := E.row ⟪(x.term k : 𝔐.N), v 0⟫) vk)
    rw [← hE, ← RealQuot.mk_lt_mk, QCode.mk_qMul vc (qValid_qInvPow2 k), ec]
    rfl
  simp only [← key]
  constructor
  · rintro ⟨k, hk⟩
    exact hD.pos_of_rel hk (mk_dist_term_le x k)
  · intro h
    have hK := ofQ_signSlope_pos (QCode.mk _ hc)
    have hK2 := mul_pos (zero_lt_two' (RealQuot 𝔐)) hK
    obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt (div_pos h hK2)
    rw [lt_div_iff₀ hK2] at hk
    refine ⟨k, ?_⟩
    have h1 := hD.lipschitz x (x.term k) (QCode.mk _ hc)
    have h2 := mul_le_mul_of_nonneg_left (mk_dist_term_le x k) hK.le
    rw [map_mul]
    linarith

/-- The signs of `D x` form a cut. -/
private lemma isCut (hD : ChangesSign D) (x : X.Point) :
    IsCut (fun p ↦ D x p < 0) fun q ↦ 0 < D x q where
  lower := hD.lower x
  upper := hD.upper x
  lt := hD.lt
  located := hD.located x

/-- Near every point `x` there are facts with arbitrarily small `s`.

Proof: by `IsCut.exists_gap` there are `p` and `q` with `D x p < 0 < D x q` and `q - p < ε`. Take
the midpoint of `p` and `q` as `b`, the difference `q - p` as `s`, and a late term `xₘ` of `x` as
`a`. -/
private lemma exists_signRel (hD : ChangesSign D) (x : X.Point) {ε : QCode 𝔐.N} (hε : 0 < ε) :
    ∃ a r b s, SignRel D a r b s ∧ x.dist (ofDense a) < ModelReal.ofQ r ∧ s < ε := by
  obtain ⟨p, q, hp, hq, hpq⟩ := (hD.isCut x).exists_gap (hD.pos_definable x) hε
  have hlt := hD.lt hp hq
  have hK (q : QCode 𝔐.N) := ofQ_signSlope_pos q
  have hK3 (q : QCode 𝔐.N) := mul_pos (zero_lt_three' (RealQuot 𝔐)) (hK q)
  obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt (div_pos (neg_pos.2 hp) (hK3 p))
  obtain ⟨k', hk'⟩ := RealQuot.exists_twoInvPow_lt (div_pos hq (hK3 q))
  rw [lt_div_iff₀ (hK3 _)] at hk hk'
  set m := max k k'
  have hm := mul_le_mul_of_nonneg_right
    (RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) (le_max_left k k')) (hK p).le
  have hm' := mul_le_mul_of_nonneg_right
    (RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) (le_max_right k k')) (hK q).le
  have hx := mk_dist_term_le x m
  have h2 := QCode.twoInvPow_pos m
  refine ⟨x.term m, 2 * QCode.twoInvPow m, (p + q) / 2, q - p,
    ⟨⟨by positivity, sub_pos.2 hlt⟩, p, q, by linarith, by linarith, ?_, ?_⟩, ?_, hpq⟩
  · have h3 := hD.lipschitz (x.term m) x p
    rw [mk_dist_comm] at h3
    have h4 := mul_le_mul_of_nonneg_left hx (hK p).le
    rw [map_mul, map_mul, map_ofNat]
    linarith
  · have h3 := hD.lipschitz x (x.term m) q
    have h4 := mul_le_mul_of_nonneg_left hx (hK q).le
    rw [map_mul, map_mul, map_ofNat]
    linarith
  · have h5 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) m
    rw [← RealQuot.mk_lt_mk]
    change _ < RealQuot.ofQ _
    rw [map_mul, map_ofNat]
    linarith

/-- There is a continuous function `F : X → ℝ` whose code has the relation `SignRel D`. -/
private lemma exists_contFun_signRel (hD : ChangesSign D) : ∃ F : ContFun X (real 𝔐),
    ∀ a r b s, F.Rel a r b s ↔ SignRel D a r (ratOf b) s := by
  obtain ⟨F, hF⟩ := exists_contCode (X := X) (Y := real 𝔐)
    (P := fun a r b s ↦ SignRel D a r (ratOf b) s) hD.signRel_definable (fun h ↦ h.1)
    (fun h h' ↦ by
      rw [mk_d_real, ← map_sub, ← RealQuot.ofQ_abs, ← map_add]
      exact RealQuot.ofQ_le_ofQ.2 (hD.consistent h h'))
    (fun h hr' ha ↦ hD.shrink h hr' ha)
    (fun h hb ↦ by
      refine enlarge h (RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.1 ?_)
      rw [map_add, RealQuot.ofQ_abs, map_sub]
      rwa [mk_d_real] at hb)
  refine ⟨⟨F, fun x ε hε ↦ ?_⟩, hF⟩
  obtain ⟨a, r, b, s, h, hx, hs⟩ := hD.exists_signRel x hε
  refine ⟨a, r, ⟨b.rep, b.valid_rep⟩, s, (hF _ _ _ _).2 ?_, hx, hs⟩
  rwa [show ratOf ⟨b.rep, b.valid_rep⟩ = b from QCode.mk_rep b]

/-- **Continuous functions from a change of sign**: if `D` satisfies `ChangesSign`, then there is a
continuous function `F : X → ℝ` with `F x ≤ q` whenever `D x q > 0`, and `q ≤ F x` whenever
`D x q < 0`. So `F x` is the place where `D x` changes its sign.

Proof: take the function with the relation `SignRel D`. For every `k` it has a fact about a ball
around `x` with `s < 2⁻ᵏ`. Its numbers `p` and `q` satisfy `D x p < 0 < D x q` and are within `2s`
of `F x`. -/
theorem exists_contFun (hD : ChangesSign D) : ∃ F : ContFun X (real 𝔐), ∀ x q,
    (0 < D x q → RealQuot.mk (F.re x) ≤ RealQuot.ofQ q) ∧
      (D x q < 0 → RealQuot.ofQ q ≤ RealQuot.mk (F.re x)) := by
  obtain ⟨F, hF⟩ := hD.exists_contFun_signRel
  have near (x : X.Point) (k : 𝔐.N) : ∃ p q, D x p < 0 ∧ 0 < D x q ∧
      RealQuot.ofQ q ≤ RealQuot.mk (F.re x) + 2 * RealQuot.ofQ (QCode.twoInvPow k) ∧
      RealQuot.mk (F.re x) ≤ RealQuot.ofQ p + 2 * RealQuot.ofQ (QCode.twoInvPow k) := by
    obtain ⟨a, r, b, s, h, hx, hs⟩ := F.total x _ (QCode.twoInvPow_pos k)
    have h' := abs_le.1 (ContFun.abs_re_sub_le_of_rel h hx)
    obtain ⟨-, p, q, h1, h2, h3, h4⟩ := (hF _ _ _ _).1 h
    have hx' := (RealQuot.mk_lt_mk.2 hx).le
    have h1 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 h1
    have h2 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 h2
    have hs := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 hs
    rw [map_sub] at h1
    rw [map_add] at h2
    exact ⟨p, q, hD.neg_of_rel h3 hx', hD.pos_of_rel h4 hx', by linarith, by linarith⟩
  refine ⟨F, fun x q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩⟩ <;>
    refine RealQuot.le_of_forall_mul_twoInvPow (c := 2) (by norm_num) 0 fun k _ ↦ ?_ <;>
    obtain ⟨p', q', h1, h2, h3, h4⟩ := near x k
  · linarith [RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 (hD.lt h1 hq)]
  · linarith [RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 (hD.lt hq h2)]

end ChangesSign

end MetricCode

end ReverseMath
