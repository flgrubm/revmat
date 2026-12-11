module

public import ReverseMath.Metric.RealFunction
public import ReverseMath.Principles.MetricHeineBorel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous functions on compact spaces, from weak König's lemma

Over [`RCA₀`](##ReverseMath.RCA₀), weak König's lemma ([`WKL`](##ReverseMath.WKL)) proves the
classical theorems about a continuous function `F` on a compact metric space `X` ([Simpson2009],
Theorem IV.2.2; [Brown1987]). `F` has a *modulus of uniform continuity*: a function `h` of the model
such that `d(x, x') < 2⁻ʰ⁽ⁿ⁾` implies `d(F x, F x') < 2⁻ⁿ`. If the values of `F` are real, `F` is
bounded, has a supremum, and attains it. Conversely, each of these theorems for `X = [0, 1]` proves
`WKL` ([`Principles.ContinuousReversals`](##ReverseMath.Principles.ContinuousReversals)).

## Main definitions

* `CompactModulus`: a continuous function on a compact space has a modulus of uniform continuity.
* `UnitUniformContinuity`, `UnitBoundedness`, `UnitSupremum`, `UnitSupremumAttained`,
  `UnitMaximum`: the statements about continuous functions `[0, 1] → ℝ` of [Simpson2009], Theorem
  IV.2.3, and the existence of a maximum.

## Main results

* `RCA₀.compactModulus_of_wkl`: `WKL` proves `CompactModulus`.
* `ContFun.UniformlyContinuous.isBounded`, `ContFun.HasModulus.exists_isSup`: in `RCA₀`, a
  real-valued function on a compact space is bounded if it is uniformly continuous, and has a
  supremum if it has a modulus of uniform continuity.
* `RCA₀.exists_rEq_of_isSup_of_wkl`, `RCA₀.exists_max_of_wkl`: with `WKL`, the supremum is attained,
  so `F` has a maximum.

## Implementation notes

* A continuous function `F` is given by a code, a set of facts `(a, r) Φ (b, s)`. Such a fact says
  that `F` maps the ball `B(a, r)` into the closed ball of radius `s` around `b`
  ([`Metric.Function`](##ReverseMath.Metric.Function)). The open covers in the proofs consist of
  balls `B(a, r)` of such facts, or of smaller balls around `a`.
* `CompactModulus` uses the Heine–Borel theorem for a sequence of covers
  ([`RCA₀.exists_uniform_subcover_of_wkl`](##ReverseMath.RCA₀.exists_uniform_subcover_of_wkl)). The
  `n`-th cover consists of balls `B(a, 2⁻ᵏ)` such that a fact of the code shows that `F` varies by
  less than `2⁻ⁿ` on `B(a, 2 · 2⁻ᵏ)`. If the balls with `k < l` already cover the space, then
  `d(x, x') < 2⁻ˡ` implies `d(F x, F x') < 2⁻ⁿ`, so `l` is the value of a modulus at `n`.
* The supremum is the limit of the values at points `x₀, x₁, …` of a net, chosen such that no value
  of `F` exceeds `F xₙ` by more than `3 · 2⁻ⁿ`.

## References

* [Simpson2009], §IV.2
* [Brown1987]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open MetricCode

section Principles

variable (𝔐 : Model.{u}) [RCA₀ 𝔐]

/-- Every continuous function on a compact space has a modulus of uniform continuity: a function `h`
of the model such that `d(x, x') < 2⁻ʰ⁽ⁿ⁾` implies `d(F x, F x') < 2⁻ⁿ` ([Simpson2009], Theorem
IV.2.2, for functions defined on the whole space). -/
def CompactModulus : Prop :=
  ∀ X Y : MetricCode 𝔐, X.IsCompact → ∀ F : ContFun X Y, F.HasModulus

/-- Every continuous function `[0, 1] → ℝ` is uniformly continuous ([Simpson2009], Theorem IV.2.3
(2)). -/
def UnitUniformContinuity : Prop := ∀ F : ContFun (unitInterval 𝔐) (real 𝔐), F.UniformlyContinuous

/-- Every continuous function `[0, 1] → ℝ` is bounded ([Simpson2009], Theorem IV.2.3 (3)). -/
def UnitBoundedness : Prop := ∀ F : ContFun (unitInterval 𝔐) (real 𝔐), F.IsBounded

/-- Every bounded, uniformly continuous function `[0, 1] → ℝ` has a supremum ([Simpson2009], Theorem
IV.2.3 (4)). -/
def UnitSupremum : Prop :=
  ∀ F : ContFun (unitInterval 𝔐) (real 𝔐), F.IsBounded → F.UniformlyContinuous → ∃ s, F.IsSup s

/-- Every bounded, uniformly continuous function `[0, 1] → ℝ` that has a supremum attains it
([Simpson2009], Theorem IV.2.3 (5)). -/
def UnitSupremumAttained : Prop :=
  ∀ F : ContFun (unitInterval 𝔐) (real 𝔐), F.IsBounded → F.UniformlyContinuous →
    ∀ s, F.IsSup s → ∃ x, (F.re x).REq s

/-- **The maximum principle**: every continuous function `[0, 1] → ℝ` has a maximum. -/
def UnitMaximum : Prop := ∀ F : ContFun (unitInterval 𝔐) (real 𝔐), ∃ x, ∀ y, F.re y ≤ F.re x

end Principles

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X Y : MetricCode 𝔐}

/-! ### A modulus of uniform continuity -/

/-- Near a point `z` of its domain, the code `F` has a fact `(a, 2 · 2⁻ᵏ) Φ (b, s)` with `s < ε` and
`d(z, a) < 2⁻ᵏ`. So `z` is not only in the ball `B(a, 2 · 2⁻ᵏ)` of the fact, but in the ball of half
its radius. -/
lemma MetricCode.ContCode.Defined.exists_rel_half {F : ContCode X Y} {z : X.Point}
    (h : F.Defined z) {ε : QCode 𝔐.N} (hε : 0 < ε) : ∃ (k : 𝔐.N) (a : X.Dense) (b : Y.Dense)
      (s : QCode 𝔐.N), F.Rel a (QCode.twoInvPow k + QCode.twoInvPow k) b s ∧
        z.dist a < ModelReal.ofQ (QCode.twoInvPow k) ∧ s < ε := by
  obtain ⟨a, r, b, s, hR, hz, hs⟩ := h ε hε
  have hz' := RealQuot.mk_lt_mk.2 hz
  change _ < RealQuot.ofQ _ at hz'
  obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt
    (show 0 < (RealQuot.ofQ r - RealQuot.mk (z.dist a)) / 4 by linarith)
  have h0 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) k
  have h1 := mk_dist_term_le z (k + 1)
  rw [RealQuot.ofQ_twoInvPow_succ] at h1
  refine ⟨k, z.term (k + 1), b, s, F.shrink hR (add_pos (QCode.twoInvPow_pos k)
    (QCode.twoInvPow_pos k)) (RealQuot.mk_lt_mk.1 ?_), RealQuot.mk_lt_mk.1 ?_, hs⟩
  · have h2 := mk_d_le_of_dist z a (z.term (k + 1))
    rw [RealQuot.mk_add]
    change _ + RealQuot.ofQ _ < RealQuot.ofQ _
    rw [map_add]
    linarith
  · change _ < RealQuot.ofQ _
    linarith

/-- The covers for the modulus of `F`: the `n`-th cover has, at index `k`, the balls `B(a, 2⁻ᵏ)` for
the facts `(a, r) Φ (b, s)` with `2 · 2⁻ᵏ ≤ r` and `s < 2⁻⁽ⁿ⁺²⁾`. A ball is coded by a triple of an
index, a center and a radius; the index here is the quintuple that codes the fact. -/
private def modulusCovers (F : ContCode X Y) : Set 𝔐.N :=
  {t | F.IsFact (π₁ (π₂ (π₂ t))) ∧
    π₂ (π₂ (π₂ t)) = ⟪ContCode.factA (π₁ (π₂ (π₂ t))), qInvPow2 (π₁ (π₂ t))⟫ ∧
    qLe (qAdd (qInvPow2 (π₁ (π₂ t))) (qInvPow2 (π₁ (π₂ t)))) (ContCode.factR (π₁ (π₂ (π₂ t)))) ∧
    qLt (ContCode.factS (π₁ (π₂ (π₂ t)))) (qInvPow2 (π₁ t + 1 + 1))}

private lemma modulusCovers_mem (F : ContCode X Y) : modulusCovers F ∈ 𝔐.sets := by
  have := F.code_mem
  have := X.carrier_mem
  have := Y.carrier_mem
  unfold modulusCovers ContCode.IsFact ContCode.factA ContCode.factR ContCode.factB ContCode.factS
  exact RCA₀.setOf_mem

private lemma mem_modulusCovers {F : ContCode X Y} {n k w u : 𝔐.N} :
    ⟪n, ⟪k, ⟪w, u⟫⟫⟫ ∈ modulusCovers F ↔ ∃ hw : F.IsFact w, u = ⟪(hw.a : 𝔐.N), qInvPow2 k⟫ ∧
      QCode.twoInvPow k + QCode.twoInvPow k ≤ hw.r ∧ hw.s < QCode.twoInvPow (n + 1 + 1) := by
  simp only [modulusCovers, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair]
  constructor
  · rintro ⟨hw, hu, hr, hs⟩
    refine ⟨hw, hu, ?_, QCode.mk_lt_mk.2 hs⟩
    rw [QCode.twoInvPow, ← QCode.mk_qAdd (qValid_qInvPow2 k) (qValid_qInvPow2 k)]
    exact QCode.mk_le_mk.2 hr
  · rintro ⟨hw, hu, hr, hs⟩
    rw [QCode.twoInvPow, ← QCode.mk_qAdd (qValid_qInvPow2 k) (qValid_qInvPow2 k)] at hr
    exact ⟨hw, hu, QCode.mk_le_mk.1 hr, QCode.mk_lt_mk.1 hs⟩

/-- **`WKL` proves that a continuous function on a compact space has a modulus of uniform
continuity** ([Simpson2009], Theorem IV.2.2). Let `l n` be such that the balls with index `k < l n`
of the `n`-th cover `modulusCovers F` contain every point. If `d(x, x') < 2⁻⁽ˡ ⁿ⁾`, and `x` is in
the ball `B(a, 2⁻ᵏ)` with `k < l n`, then `x` and `x'` are in `B(a, 2 · 2⁻ᵏ)`, where `F` varies by
less than `2⁻ⁿ`. -/
theorem RCA₀.compactModulus_of_wkl (hW : WKL 𝔐) : CompactModulus 𝔐 := by
  intro X Y hX F
  obtain ⟨l, hl, h⟩ := RCA₀.exists_uniform_subcover_of_wkl hW hX
    (modulusCovers_mem F.toContCode) fun n z ↦ by
      obtain ⟨k, a, b, s, hR, hz, hs⟩ := (F.total z).exists_rel_half
        (QCode.twoInvPow_pos (n + 1 + 1))
      obtain ⟨w, hw, rfl, hr, rfl, rfl⟩ := ContCode.exists_isFact_of_rel hR
      exact ⟨k, ⟪w, ⟪(hw.a : 𝔐.N), qInvPow2 k⟫⟫, mem_modulusCovers.2 ⟨hw, rfl, hr.ge, hs⟩,
        (inBall_triple z w hw.a (qValid_qInvPow2 k)).2 hz⟩
  refine ⟨l, hl, fun n x x' hxx ↦ ?_⟩
  obtain ⟨k, hk, p, hp, hx⟩ := h n x
  obtain ⟨w, u, rfl⟩ : ∃ w u, p = ⟪w, u⟫ := ⟨π₁ p, π₂ p, (pair_unpair p).symm⟩
  obtain ⟨hw, rfl, hr, hs⟩ := mem_modulusCovers.1 hp
  have hxa := RealQuot.mk_lt_mk.2 ((inBall_triple x w hw.a (qValid_qInvPow2 k)).1 hx)
  change _ < RealQuot.ofQ (QCode.twoInvPow k) at hxa
  have hxx' := RealQuot.mk_lt_mk.2 hxx
  change _ < RealQuot.ofQ _ at hxx'
  have h0 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) k
  have h1 := RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) hk.le
  have h2 := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 hr
  have h3 := mk_dist_triangle x' x hw.a
  rw [mk_dist_comm x' x] at h3
  rw [map_add] at h2
  refine RealQuot.mk_lt_mk.1 (((F.hasValue x).mk_dist_le (F.hasValue x') hw.rel
    (RealQuot.mk_lt_mk.1 ?_) (RealQuot.mk_lt_mk.1 ?_)).trans_lt ?_)
  · change _ < RealQuot.ofQ _
    linarith
  · change _ < RealQuot.ofQ _
    linarith
  · have h4 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 hs
    rw [RealQuot.ofQ_twoInvPow_succ, RealQuot.ofQ_twoInvPow_succ] at h4
    have h5 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) n
    change _ < RealQuot.ofQ (QCode.twoInvPow n)
    linarith

/-! ### Bounds and the supremum, from a modulus

The results of this section hold in `RCA₀`. -/

namespace ContFun

variable {F : ContFun X (real 𝔐)}

/-- The modulus with real values: `|F x - F x'| < 2⁻ⁿ` if `d(x, x') < 2⁻ʰ⁽ⁿ⁾`. -/
private lemma abs_re_sub_lt {h : 𝔐.N → 𝔐.N} (hh : ∀ (n : 𝔐.N) (x x' : X.Point),
      x.dist x' < ModelReal.ofQ (QCode.twoInvPow (h n)) →
        (F x).dist (F x') < ModelReal.ofQ (QCode.twoInvPow n)) {n : 𝔐.N} {x x' : X.Point}
    (hx : x.dist x' < ModelReal.ofQ (QCode.twoInvPow (h n))) :
    |RealQuot.mk (F.re x) - RealQuot.mk (F.re x')| < RealQuot.ofQ (QCode.twoInvPow n) := by
  rw [← mk_dist_eval]
  exact RealQuot.mk_lt_mk.2 (hh n x x' hx)

/-- **Points with nearly maximal values.** On a compact space, a function `F` with a modulus of
uniform continuity has a sequence of points `x₀, x₁, …` of the model with `F z ≤ F xₙ + 3 · 2⁻ⁿ` for
all `z`.

Proof: let `h` be the modulus. A net has finitely many elements such that every point is within
`2⁻ʰ⁽ⁿ⁾` of one of them. Let `xₙ` be one of these whose value has the largest `n`-th rational
approximation. The modulus costs an error of `2⁻ⁿ`, and so does each of the two approximations. -/
theorem HasModulus.exists_nearMax (hF : F.HasModulus) (hX : X.IsCompact) :
    ∃ x : PointSeq X, ∀ n z, RealQuot.mk (F.re z) ≤
      RealQuot.mk (F.re (x.row n)) + 3 * RealQuot.ofQ (QCode.twoInvPow n) := by
  obtain ⟨h, hh, hmod⟩ := hF
  obtain ⟨N⟩ := hX.exists_net
  have := N.bound_mem_funs
  set a := PointSeq.ofFun X N.seq N.mem_funs N.mem
  obtain ⟨y, hy⟩ := F.exists_reSeq a
  have := y.mem_funs
  have hcode (i i' j n : 𝔐.N) : qLe (y.seq ⟪⟪i', j⟫, n⟫) (y.seq ⟪⟪i, j⟫, n⟫) ↔
      (y.row ⟪i', j⟫).val n ≤ (y.row ⟪i, j⟫).val n := QCode.mk_le_mk.symm
  -- the index of a largest `n`-th rational among the first `b + 1` values
  have hmax (n b : 𝔐.N) : ∃ i ≤ b, ∀ i' ≤ b,
      qLe (y.seq ⟪⟪i', h n⟫, n⟫) (y.seq ⟪⟪i, h n⟫, n⟫) := by
    refine RCA₀.induction (P := fun b ↦ ∃ i ≤ b, ∀ i' ≤ b,
      qLe (y.seq ⟪⟪i', h n⟫, n⟫) (y.seq ⟪⟪i, h n⟫, n⟫)) ⟨0, le_rfl, fun i' hi' ↦ ?_⟩
      (fun b ⟨i, hi, hib⟩ ↦ ?_) b
    · rw [nonpos_iff_eq_zero.1 hi', hcode]
    · simp only [hcode] at hib ⊢
      rcases le_total ((y.row ⟪b + 1, h n⟫).val n) ((y.row ⟪i, h n⟫).val n) with hle | hle
      · refine ⟨i, hi.trans (by simp), fun i' hi' ↦ ?_⟩
        rcases hi'.lt_or_eq with hlt | rfl
        · exact hib i' (lt_succ_iff_le.1 hlt)
        · exact hle
      · refine ⟨b + 1, le_rfl, fun i' hi' ↦ ?_⟩
        rcases hi'.lt_or_eq with hlt | rfl
        · exact (hib i' (lt_succ_iff_le.1 hlt)).trans hle
        · exact le_rfl
  obtain ⟨g, hg, hgmax⟩ := RCA₀.exists_fun_of_sigma01 (R := fun n i ↦ i ≤ N.bound (h n) ∧
    ∀ i' ≤ N.bound (h n), qLe (y.seq ⟪⟪i', h n⟫, n⟫) (y.seq ⟪⟪i, h n⟫, n⟫)) fun n ↦ hmax n _
  have hgf : (fun n ↦ ⟪g n, h n⟫) ∈ 𝔐.funs := RCA₀.fun_mem
  refine ⟨a.comp _ hgf, fun n z ↦ ?_⟩
  obtain ⟨i, hi, hz⟩ := N.near z (h n)
  have h1 := (abs_lt.1 (abs_re_sub_lt hmod hz)).2
  have h2 := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 ((hcode _ _ _ _).1 ((hgmax n).2 i hi))
  have h3 := abs_le.1 (RealQuot.abs_mk_sub_val_le (y.row ⟪i, h n⟫) n)
  have h4 := abs_le.1 (RealQuot.abs_mk_sub_val_le (y.row ⟪g n, h n⟫) n)
  have h5 : RealQuot.mk (y.row ⟪i, h n⟫) = RealQuot.mk (F.re (ofDense (N.pt i (h n)))) := by
    rw [hy, PointSeq.row_ofFun]
    rfl
  rw [PointSeq.row_comp, ← hy]
  change _ - RealQuot.mk (F.re (ofDense (N.pt i (h n)))) < _ at h1
  rw [← h5] at h1
  linarith [h3.1, h3.2, h4.1, h4.2]

/-- **The supremum exists**: on a compact space, a function with a modulus of uniform continuity has
a supremum. It is the limit of the values `F xₙ` at the points `xₙ` of `exists_nearMax`. -/
theorem HasModulus.exists_isSup (hF : F.HasModulus) (hX : X.IsCompact) : ∃ s, F.IsSup s := by
  obtain ⟨x, hx⟩ := hF.exists_nearMax hX
  have hg : (fun n ↦ n + 1 + 1) ∈ 𝔐.funs := RCA₀.fun_mem
  obtain ⟨y, hy⟩ := F.exists_evalSeq (x.comp _ hg)
  have hy' (n : 𝔐.N) : RealQuot.mk (y.row n).toReal = RealQuot.mk (F.re (x.row (n + 1 + 1))) := by
    rw [← PointSeq.row_comp x hg]
    exact equiv_real_iff.1 (hy n)
  have h4 (n : 𝔐.N) : RealQuot.ofQ (QCode.twoInvPow (n + 1 + 1)) =
      RealQuot.ofQ (𝔐 := 𝔐) (QCode.twoInvPow n) / 4 := by
    rw [RealQuot.ofQ_twoInvPow_succ, RealQuot.ofQ_twoInvPow_succ]; ring
  obtain ⟨s, hs⟩ := y.exists_lim_of_fast fun n m hnm ↦ by
    have h1 := hx (n + 1 + 1) (x.row (m + 1 + 1))
    have h2 := hx (m + 1 + 1) (x.row (n + 1 + 1))
    have h3 := RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) hnm
    have h5 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) n
    rw [h4] at h1 h2
    rw [mk_dist_real, hy', hy', abs_le]
    constructor <;> linarith
  have hs' (n : 𝔐.N) := hs n
  simp only [mk_dist_real, hy', abs_le] at hs'
  refine ⟨s.toReal, fun z ↦ RealQuot.mk_le_mk.1 ?_, fun b hb ↦ RealQuot.mk_le_mk.1 ?_⟩
  · refine RealQuot.le_of_forall_mul_twoInvPow (c := 2) (by norm_num) 0 fun n _ ↦ ?_
    have h1 := hx (n + 1 + 1) z
    have h5 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) n
    rw [h4] at h1
    linarith [(hs' n).2]
  · refine RealQuot.le_of_forall_mul_twoInvPow (c := 1) (by norm_num) 0 fun n _ ↦ ?_
    have h1 := RealQuot.mk_le_mk.2 (hb (x.row (n + 1 + 1)))
    linarith [(hs' n).1]

/-- **Boundedness**: on a compact space, a uniformly continuous function is bounded. Proof: by
uniform continuity, a net has finitely many elements such that every value of `F` is within `1` of
the value at one of them. These finitely many values have a common bound. -/
theorem UniformlyContinuous.isBounded (hF : F.UniformlyContinuous) (hX : X.IsCompact) :
    F.IsBounded := by
  obtain ⟨δ, hδ, hmod⟩ := hF 1 one_pos
  obtain ⟨k, hk⟩ := QCode.exists_twoInvPow_lt hδ
  obtain ⟨N⟩ := hX.exists_net
  obtain ⟨y, hy⟩ := F.exists_reSeq (PointSeq.ofFun X N.seq N.mem_funs N.mem)
  have := y.mem_funs
  have hval (i : 𝔐.N) : ∃ c, qLt (qAbs (y.seq ⟪⟪i, k⟫, 0⟫)) (qOfZ (zNat c)) := by
    obtain ⟨c, hc⟩ := QCode.exists_ofV_lt |(y.row ⟪i, k⟫).val 0|
    refine ⟨c, (QCode.mk_lt_mk (hx := qValid_qAbs (y.valid _ _)) (hy := qValid_qOfZ _)).1 ?_⟩
    rw [QCode.mk_qAbs (y.valid _ _), QCode.mk_qOfZ_zNat]
    exact hc
  obtain ⟨b, hb⟩ := RCA₀.bounding (a := N.bound k + 1)
    (R := fun i c ↦ qLt (qAbs (y.seq ⟪⟪i, k⟫, 0⟫)) (qOfZ (zNat c))) fun i _ ↦ hval i
  refine isBounded_iff.2 ⟨b + 1 + 1, fun z ↦ ?_⟩
  obtain ⟨i, hi, hz⟩ := N.near z k
  obtain ⟨c, hcb, hc⟩ := hb i (lt_succ_iff_le.2 hi)
  have h1 := abs_lt.1 ((mk_dist_eval F _ _).symm.trans_lt (RealQuot.mk_lt_mk.2 (hmod _ _
    (ModelReal.lt_of_lt_of_le hz (ModelReal.ofQ_le_ofQ.2 hk.le)))))
  have h3 := abs_le.1 (RealQuot.abs_mk_sub_val_le (y.row ⟪i, k⟫) 0)
  have h5 : RealQuot.mk (y.row ⟪i, k⟫) = RealQuot.mk (F.re (ofDense (N.pt i k))) := by
    rw [hy, PointSeq.row_ofFun]
    rfl
  have h6 : RealQuot.ofQ |(y.row ⟪i, k⟫).val 0| < RealQuot.ofV (𝔐 := 𝔐) c := by
    rw [RealQuot.ofV_apply, RealQuot.ofQ_lt_ofQ, ← QCode.mk_qOfZ_zNat]
    exact (QCode.mk_qAbs (y.valid _ _)).symm.trans_lt (QCode.mk_lt_mk.2 hc)
  have h7 : RealQuot.ofV (𝔐 := 𝔐) c ≤ RealQuot.ofV b := RealQuot.ofV_le_ofV.2 hcb.le
  change -RealQuot.ofQ 1 < _ - RealQuot.mk (F.re (ofDense (N.pt i k))) ∧
    _ - RealQuot.mk (F.re (ofDense (N.pt i k))) < RealQuot.ofQ 1 at h1
  rw [← h5, map_one] at h1
  rw [QCode.twoInvPow_zero, map_one] at h3
  rw [RealQuot.ofQ_abs] at h6
  have h8 := abs_lt.1 h6
  rw [map_add, map_add, map_one, abs_le]
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h8.1, h8.2]

end ContFun

/-! ### The supremum is attained -/

/-- A sequence of open sets `Uₙ` such that `F x ≤ s - 2⁻ⁿ` on `Uₙ`. The set `Uₙ` consists of the
balls `B(a, r)` of the facts `(a, r) Φ (b, e)` with `b + e + 2 · 2⁻ⁿ ≤ sₙ`, where `sₙ` is the `n`-th
rational approximation of `s`. This suffices because `F x ≤ b + e` on the ball and
`sₙ ≤ s + 2⁻ⁿ`. -/
private noncomputable def belowSup (F : ContCode X (real 𝔐)) (s : ModelReal 𝔐) : OpenSeq X where
  code := {t | F.IsFact (π₁ (π₂ t)) ∧
    π₂ (π₂ t) = ⟪ContCode.factA (π₁ (π₂ t)), ContCode.factR (π₁ (π₂ t))⟫ ∧
    qLe (qAdd (qAdd (ContCode.factB (π₁ (π₂ t))) (ContCode.factS (π₁ (π₂ t))))
      (qMul (qOfZ (zNat 2)) (qInvPow2 (π₁ t)))) (s.seq (π₁ t))}
  code_mem := by
    have := F.code_mem
    have := X.carrier_mem
    have := (real 𝔐).carrier_mem
    have := s.mem_funs
    unfold ContCode.IsFact ContCode.factA ContCode.factR ContCode.factB ContCode.factS
    exact RCA₀.setOf_mem

private lemma mem_belowSup {F : ContCode X (real 𝔐)} {s : ModelReal 𝔐} {n : 𝔐.N} {x : X.Point} :
    x ∈ (belowSup F s).row n ↔ ∃ w, ∃ hw : F.IsFact w, x.dist hw.a < ModelReal.ofQ hw.r ∧
      ratOf hw.b + hw.s + 2 * QCode.twoInvPow n ≤ s.val n := by
  have key {w : 𝔐.N} (hw : F.IsFact w) : qLe (qAdd (qAdd (ContCode.factB w) (ContCode.factS w))
      (qMul (qOfZ (zNat 2)) (qInvPow2 n))) (s.seq n) ↔
        ratOf hw.b + hw.s + 2 * QCode.twoInvPow n ≤ s.val n := by
    have hb : qValid (ContCode.factB w) := hw.b.2
    have hs : qValid (ContCode.factS w) := hw.2.2.2.2.1
    have h2 := qValid_qMul (qValid_qOfZ (zNat (2 : 𝔐.N))) (qValid_qInvPow2 n)
    have e : QCode.mk _ (qValid_qAdd (qValid_qAdd hb hs) h2) =
        ratOf hw.b + hw.s + 2 * QCode.twoInvPow n := by
      rw [QCode.mk_qAdd (qValid_qAdd hb hs) h2, QCode.mk_qAdd hb hs,
        QCode.mk_qMul (qValid_qOfZ _) (qValid_qInvPow2 n), QCode.mk_qOfZ_zNat, map_ofNat]
      rfl
    rw [← e]
    exact QCode.mk_le_mk.symm
  rw [OpenSeq.mem_row_iff]
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨w, u, rfl⟩ : ∃ w u, p = ⟪w, u⟫ := ⟨π₁ p, π₂ p, (pair_unpair p).symm⟩
    simp only [belowSup, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair] at hp
    obtain ⟨hw, rfl, hle⟩ := hp
    exact ⟨w, hw, (inBall_triple x w hw.a hw.2.2.1).1 hx, (key hw).1 hle⟩
  · rintro ⟨w, hw, hx, hle⟩
    refine ⟨⟪w, ⟪ContCode.factA w, ContCode.factR w⟫⟫, ?_,
      (inBall_triple x w hw.a hw.2.2.1).2 hx⟩
    simp only [belowSup, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair]
    exact ⟨hw, trivial, (key hw).2 hle⟩

/-- **`WKL` proves that the supremum is attained** ([Simpson2009], Theorem IV.2.2). Proof: suppose
that `F x < s` for all `x`. Then the open sets `Uₙ` of `belowSup`, on which `F x ≤ s - 2⁻ⁿ`, cover
the space. By the Heine–Borel theorem the sets `Uₙ` with `n < N` cover it for some `N`. So
`s - 2⁻ᴺ` is an upper bound of `F`, smaller than the least one. -/
theorem RCA₀.exists_rEq_of_isSup_of_wkl (hW : WKL 𝔐) (hX : X.IsCompact) (F : ContFun X (real 𝔐))
    {s : ModelReal 𝔐} (hs : F.IsSup s) : ∃ x, (F.re x).REq s := by
  by_contra! hne
  have hlt (x : X.Point) : RealQuot.mk (F.re x) < RealQuot.mk s :=
    lt_of_le_of_ne (RealQuot.mk_le_mk.2 (hs.1 x)) fun h ↦ hne x (RealQuot.mk_eq_mk.1 h)
  have hval (n : 𝔐.N) := abs_le.1 (RealQuot.abs_mk_sub_val_le s n)
  obtain ⟨N, hN⟩ := RCA₀.compactHeineBorel_of_wkl hW X hX (belowSup F.toContCode s) fun x ↦ by
    obtain ⟨n, hn⟩ := RealQuot.exists_twoInvPow_lt
      (show 0 < (RealQuot.mk s - RealQuot.mk (F.re x)) / 8 by linarith [hlt x])
    obtain ⟨a, r, b, e, hR, hx, he⟩ := F.total x _ (QCode.twoInvPow_pos n)
    obtain ⟨w, hw, rfl, rfl, rfl, rfl⟩ := ContCode.exists_isFact_of_rel hR
    refine ⟨n, mem_belowSup.2 ⟨w, hw, hx, ?_⟩⟩
    have h1 := abs_le.1 (ContFun.abs_re_sub_le_of_rel hR hx)
    have h2 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 he
    rw [← RealQuot.ofQ_le_ofQ (𝔐 := 𝔐), map_add, map_add, map_mul, map_ofNat]
    linarith [(hval n).2, h1.1]
  have hb : s ≤ s + -ModelReal.ofQ (QCode.twoInvPow N) := hs.2 _ fun x ↦ RealQuot.mk_le_mk.1 (by
    obtain ⟨n, hn, hx⟩ := hN x
    obtain ⟨w, hw, hx, hle⟩ := mem_belowSup.1 hx
    have h1 := abs_le.1 (ContFun.abs_re_sub_le_of_rel hw.rel hx)
    have h2 := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 hle
    have h3 := RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) hn.le
    rw [map_add, map_add, map_mul, map_ofNat] at h2
    change _ ≤ RealQuot.mk s + -RealQuot.ofQ _
    linarith [(hval n).1, h1.2])
  have := RealQuot.mk_le_mk.2 hb
  change _ ≤ RealQuot.mk s + -RealQuot.ofQ _ at this
  linarith [RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) N]

/-- **`WKL` proves the maximum principle** for compact spaces: a continuous function `F : X → ℝ` has
a maximum. Proof: its supremum exists and is attained. -/
theorem RCA₀.exists_max_of_wkl (hW : WKL 𝔐) (hX : X.IsCompact) (F : ContFun X (real 𝔐)) :
    ∃ x, ∀ y, F.re y ≤ F.re x := by
  obtain ⟨s, hs⟩ := (RCA₀.compactModulus_of_wkl hW X _ hX F).exists_isSup hX
  obtain ⟨x, hx⟩ := RCA₀.exists_rEq_of_isSup_of_wkl hW hX F hs
  refine ⟨x, fun y ↦ RealQuot.mk_le_mk.1 ?_⟩
  rw [RealQuot.mk_eq_mk.2 hx]
  exact RealQuot.mk_le_mk.2 (hs.1 y)

end ReverseMath
