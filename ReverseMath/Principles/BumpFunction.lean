module

public import ReverseMath.Metric.RealFunction
public import ReverseMath.Principles.CantorBumps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A continuous function from a tree without a path

Weak König's lemma says that every infinite binary tree has a path. If it fails in a model of
[`RCA₀`](##ReverseMath.RCA₀), there is an infinite binary tree `T` without a path. From such a tree
and rationals `0 = c₀ ≤ c₁ ≤ c₂ ≤ …` this file builds, in `RCA₀`, a continuous function
`F : [0, 1] → ℝ` that is at least `cₙ` somewhere, for every `n`, while every single value is at most
some `cₙ`. Depending on the choice of `c`, the function `F` is unbounded, has no supremum, or has a
supremum that it does not attain. These are the counterexamples behind the reversals in
[`Principles.ContinuousReversals`](##ReverseMath.Principles.ContinuousReversals).

A binary sequence `σ` of length `k` has an interval `C_σ` of length `3⁻ᵏ` in the construction of the
Cantor set. The *bump* of `σ` is the piecewise linear function that has the value `cₖ`, its
*height*, on `C_σ` and falls to `0` at distance `3⁻ᵏ / 2` from `C_σ`
([`Principles.CantorBumps`](##ReverseMath.Principles.CantorBumps)). The function `F` is the supremum
of the bumps of all sequences in `T`. Three facts give its properties:

* *There are bumps of every height.* Since `T` is infinite, it has a sequence `σ` of every length
  `n`, and `F` is at least `cₙ` on `C_σ`.
* *Near every point only finitely many bumps matter.* Since `T` has no path, every point of `[0, 1]`
  has a neighbourhood on which the bumps of all sequences in `T` longer than some `m` are at most
  `0`. So `F` is continuous, and its values on this neighbourhood are at most `cₘ`.
* *Longer sequences add little.* If `σ` extends `τ`, then the bump of `σ` exceeds the bump of `τ` by
  at most `c_|σ| - c_|τ|`. So if `c` is a Cauchy sequence, then, up to any given error, only the
  bumps of sequences of bounded length matter. These have a common bound for their slopes, so `F` is
  uniformly continuous.

## Main definitions

* `IsBumpFun T c F`: every value `F x` is the supremum of the values at `x` of the bumps of the
  sequences in `T`.

## Main results

* `RCA₀.exists_isBumpFun`: if `T` is an infinite binary tree without a path, such an `F` exists.
* `IsBumpFun.exists_le_re`, `IsBumpFun.exists_re_le`: `F` is at least `cₙ` somewhere, for every `n`;
  and every value of `F` is at most some `cₙ`.
* `IsBumpFun.uniformlyContinuous`: if `c` is a Cauchy sequence, `F` is uniformly continuous.

## Implementation notes

[Simpson2009] uses another function for the same purpose. It also has the value `cₖ` on intervals
`C_σ` with `|σ| = k`, but it differs from `F` in two ways.

* *The sequences.* Simpson's intervals belong to the *minimal* sequences outside `T`: those outside
  `T` all of whose proper initial segments are in `T`. These intervals are pairwise disjoint. The
  intervals here belong to the sequences in `T`, and `C_σ` is inside `C_τ` if `σ` extends `τ`.
* *The values between the intervals.* Simpson's function is linear from each interval to the next. A
  direct construction of a code for it has to find the two neighbouring intervals of a point. A
  supremum of bumps needs no such search: the code of `F` speaks only about the finitely many bumps
  that matter near a point.

The zone in which a bump falls has width `3⁻ᵏ / 2`, so it shrinks with the length `k` of the
sequence. This keeps the bumps of long sequences in `T` away from the points next to the interval
`C_τ` of a sequence `τ` that has left `T`. If all zones had the same width, infinitely many bumps
could matter near such a point.

## References

* [Simpson2009], Theorem IV.2.3
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open MetricCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### The code of the function -/

namespace Heights

variable (c : Heights 𝔐)

/-- The code of the bump of `σ` at the rational with code `a`. -/
noncomputable def bumpCode (σ a : 𝔐.N) : 𝔐.N :=
  qMul (c.seq (lh σ)) (qSub (qOfZ (zNat 1)) (qMul (qOfZ (zNat (pw 2 (lh σ)))) (qAdd
    (qSub (qAbs (qSub a (qFrac (2 * digitVal 2 σ (lh σ) + 1) (2 * pw 2 (lh σ)))))
      (qFrac 1 (2 * pw 2 (lh σ))))
    (qAbs (qSub (qAbs (qSub a (qFrac (2 * digitVal 2 σ (lh σ) + 1) (2 * pw 2 (lh σ)))))
      (qFrac 1 (2 * pw 2 (lh σ))))))))

/-- `bumpCode c σ a` is a rational code, and codes the bump of `σ` at the rational of `a`. -/
lemma bumpCode_spec (σ : 𝔐.N) {a : 𝔐.N} (ha : qValid a) :
    ∃ h : qValid (c.bumpCode σ a), QCode.mk _ h = c.bumpQ σ (QCode.mk a ha) := by
  have hp := pw_pos 2 (lh σ)
  have hp2 : 0 < 2 * pw 2 (lh σ) := mul_pos (by simp) hp
  have hq := pwQ_pos 2 (lh σ)
  have h1 := qValid_qFrac (a := 2 * digitVal 2 σ (lh σ) + 1) hp2
  have h2 := qValid_qFrac (a := 1) hp2
  have h3 := qValid_qAbs (qValid_qSub ha h1)
  have h4 := qValid_qSub h3 h2
  have h5 := qValid_qAdd h4 (qValid_qAbs h4)
  have h6 := qValid_qMul (qValid_qOfZ (zNat (pw 2 (lh σ)))) h5
  refine ⟨qValid_qMul (c.valid _) (qValid_qSub (qValid_qOfZ _) h6), ?_⟩
  have e1 : QCode.mk _ h1 = cantorMid σ := by
    rw [mk_qFrac hp2, cantorMid, dyad, pwInv]
    simp only [map_add, map_mul, map_one, map_ofNat]
    field_simp
  have e2 : QCode.mk _ h2 = (QCode.ofV (pw 2 (lh σ)))⁻¹ / 2 := by
    rw [mk_qFrac hp2]
    simp only [map_mul, map_one, map_ofNat]
    field_simp
  unfold bumpCode bumpQ trapezoid
  rw [QCode.mk_qMul (c.valid _) (qValid_qSub (qValid_qOfZ _) h6),
    QCode.mk_qSub (qValid_qOfZ _) h6, QCode.mk_qMul (qValid_qOfZ _) h5,
    QCode.mk_qAdd h4 (qValid_qAbs h4), QCode.mk_qAbs h4, QCode.mk_qSub h3 h2,
    QCode.mk_qAbs (qValid_qSub ha h1), QCode.mk_qSub ha h1, e1, e2, QCode.mk_qOfZ_zNat,
    QCode.mk_qOfZ_zNat, map_one]
  rfl

/-- The code of the slope bound `c.slope m`. -/
noncomputable def slopeCode (m : 𝔐.N) : 𝔐.N :=
  qMul (qMul (qOfZ (zNat 2)) (c.seq m)) (qOfZ (zNat (pw 2 m)))

/-- `slopeCode c m` is a rational code, and codes `c.slope m`. -/
lemma slopeCode_spec (m : 𝔐.N) : ∃ h : qValid (c.slopeCode m), QCode.mk _ h = c.slope m := by
  have h := qValid_qMul (qValid_qOfZ (zNat (2 : 𝔐.N))) (c.valid m)
  refine ⟨qValid_qMul h (qValid_qOfZ _), ?_⟩
  unfold slopeCode
  rw [QCode.mk_qMul h (qValid_qOfZ _), QCode.mk_qMul (qValid_qOfZ _) (c.valid m),
    QCode.mk_qOfZ_zNat, QCode.mk_qOfZ_zNat, map_ofNat]
  rfl

end Heights

/-- The relation of the code of `F`: the fact `(a, r) Φ (b, s)` says that `F` is between `b - s` and
`b + s` on the interval `[a - r, a + r]`. The relation asks for a finite reason for this. First, for
some `m` the interval is clear at `m` ([`Clear`](##ReverseMath.Clear)), so that only the bumps of
sequences in `T` of length at most `m` matter. Second, the values of these bumps at `a` and the
bound `c.slope m` for their slopes show that on the interval all of them are below `b + s` and one
of them is above `b - s`. -/
def BumpRel (T : Set 𝔐.N) (hT : T ∈ 𝔐.sets) (c : Heights 𝔐) (a r b s : QCode 𝔐.N) : Prop :=
  (0 < r ∧ 0 < s) ∧ ∃ m, Clear T hT m a r ∧
    (∀ σ ∈ T, lh σ ≤ m → c.bumpQ σ a + c.slope m * r < b + s) ∧
    ∃ σ ∈ T, lh σ ≤ m ∧ b < c.bumpQ σ a - c.slope m * r + s

section BumpRel

variable {T : Set 𝔐.N} {hT : T ∈ 𝔐.sets} {c : Heights 𝔐} {a r b s : QCode 𝔐.N}

/-- If `BumpRel` holds, every bump of a sequence in `T` is below `b + s` on the interval. -/
lemma BumpRel.bump_lt (hbin : IsBinaryTree T) (hinf : IsInfinite T) (h : BumpRel T hT c a r b s)
    {x : RealQuot 𝔐} (hx : |x - RealQuot.ofQ a| ≤ RealQuot.ofQ r) {σ : 𝔐.N} (hσ : σ ∈ T) :
    c.bump σ x < RealQuot.ofQ (b + s) := by
  obtain ⟨⟨hr, -⟩, m, hm, h1, -⟩ := h
  have hL := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 (c.slope_nonneg m)
  rw [map_zero] at hL
  have short {σ : 𝔐.N} (hσ : σ ∈ T) (hl : lh σ ≤ m) : c.bump σ x < RealQuot.ofQ (b + s) := by
    have h2 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 (h1 σ hσ hl)
    rw [map_add, map_mul, ← c.bump_ofQ] at h2
    have h3 := c.bump_le_add hl x (RealQuot.ofQ a)
    have h4 := mul_le_mul_of_nonneg_left hx hL
    linarith
  rcases le_or_gt (lh σ) m with hl | hl
  · exact short hσ hl
  · obtain ⟨τ, hτ, hτl⟩ := hbin.isInfinite_iff.1 hinf 0
    have hτ0 : τ = ∅ := (hbin.seq hτ).isempty_of_lh_eq_zero hτl
    have h5 := short hτ (hτl.trans_le zero_le)
    rw [hτ0, c.bump_empty] at h5
    exact (hm.bump_nonpos hbin hr c hσ hl hx).trans_lt h5

/-- If `BumpRel` holds, the bump of some sequence in `T` is above `b - s` on the interval. -/
lemma BumpRel.lt_bump (h : BumpRel T hT c a r b s) {x : RealQuot 𝔐}
    (hx : |x - RealQuot.ofQ a| ≤ RealQuot.ofQ r) :
    ∃ σ ∈ T, RealQuot.ofQ b - RealQuot.ofQ s < c.bump σ x := by
  obtain ⟨-, m, -, -, σ, hσ, hl, h1⟩ := h
  refine ⟨σ, hσ, ?_⟩
  have hL := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 (c.slope_nonneg m)
  rw [map_zero] at hL
  have h2 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 h1
  rw [map_add, map_sub, map_mul, ← c.bump_ofQ] at h2
  have h3 := c.bump_le_add hl (RealQuot.ofQ a) x
  rw [abs_sub_comm] at h3
  have h4 := mul_le_mul_of_nonneg_left hx hL
  linarith

/-- A smaller interval inside `[a - r, a + r]` satisfies `BumpRel` with the same `m`. -/
lemma BumpRel.shrink (h : BumpRel T hT c a r b s) {a' r' : QCode 𝔐.N} (hr' : 0 < r')
    (ha : |a - a'| + r' < r) : BumpRel T hT c a' r' b s := by
  obtain ⟨⟨hr, hs⟩, m, ⟨n, hn, h1, h2⟩, h3, σ, hσ, hl, h4⟩ := h
  obtain ⟨h5, h6⟩ := abs_le.1 (le_refl |a - a'|)
  have hL := c.slope_nonneg m
  have h7 := mul_le_mul_of_nonneg_left ha.le hL
  have slope {σ : 𝔐.N} (hl : lh σ ≤ m) (x y : QCode 𝔐.N) :
      c.bumpQ σ x ≤ c.bumpQ σ y + c.slope m * |x - y| := by
    refine RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.1 ?_
    rw [map_add, map_mul, RealQuot.ofQ_abs, map_sub, ← c.bump_ofQ, ← c.bump_ofQ]
    exact c.bump_le_add hl _ _
  refine ⟨⟨hr', hs⟩, m, ⟨n, hn, by linarith, by linarith⟩, fun σ hσ hl ↦ ?_, σ, hσ, hl, ?_⟩
  · have h8 := slope hl a' a
    rw [abs_sub_comm] at h8
    linarith [h3 σ hσ hl]
  · linarith [slope hl a a']

/-- `BumpRel` also holds for every interval around `[b - s, b + s]`. -/
lemma BumpRel.enlarge (h : BumpRel T hT c a r b s) {b' s' : QCode 𝔐.N}
    (hb : |b - b'| + s < s') : BumpRel T hT c a r b' s' := by
  obtain ⟨⟨hr, hs⟩, m, hm, h3, σ, hσ, hl, h4⟩ := h
  obtain ⟨h5, h6⟩ := abs_le.1 (le_refl |b - b'|)
  have := abs_nonneg (b - b')
  exact ⟨⟨hr, by linarith⟩, m, hm, fun σ hσ hl ↦ by linarith [h3 σ hσ hl], σ, hσ, hl, by linarith⟩

/-- Two facts about the same interval are compatible. -/
lemma BumpRel.consistent (hbin : IsBinaryTree T) (hinf : IsInfinite T)
    (h : BumpRel T hT c a r b s) {b' s' : QCode 𝔐.N} (h' : BumpRel T hT c a r b' s') :
    |b - b'| ≤ s + s' := by
  have ha : |RealQuot.ofQ (𝔐 := 𝔐) a - RealQuot.ofQ a| ≤ RealQuot.ofQ r := by
    rw [_root_.sub_self, abs_zero, ← map_zero RealQuot.ofQ]
    exact RealQuot.ofQ_le_ofQ.2 h.1.1.le
  obtain ⟨σ, hσ, h1⟩ := h.lt_bump ha
  obtain ⟨σ', hσ', h2⟩ := h'.lt_bump ha
  have h3 := h1.trans (h'.bump_lt hbin hinf ha hσ)
  have h4 := h2.trans (h.bump_lt hbin hinf ha hσ')
  rw [← map_sub, RealQuot.ofQ_lt_ofQ] at h3 h4
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `BumpRel`, on the codes of the four rationals. -/
private def BumpRelCode (T : Set 𝔐.N) (c : Heights 𝔐) (a r b s : 𝔐.N) : Prop :=
  (qLt (qOfZ (zNat 0)) r ∧ qLt (qOfZ (zNat 0)) s) ∧ ∃ m,
    (∃ n, lh (π₁ n) ≤ m ∧
      qLe (qAdd (π₁ (RCA₀.cantorSeq T n)) (qFrac 1 (pw 2 m))) (qSub a r) ∧
      qLe (qAdd (qAdd a r) (qFrac 1 (pw 2 m))) (π₂ (RCA₀.cantorSeq T n))) ∧
    (∀ σ < Exp.exp ⟪m, 1⟫, σ ∈ T → lh σ ≤ m →
      qLt (qAdd (c.bumpCode σ a) (qMul (c.slopeCode m) r)) (qAdd b s)) ∧
    ∃ σ ∈ T, lh σ ≤ m ∧ qLt b (qAdd (qSub (c.bumpCode σ a) (qMul (c.slopeCode m) r)) s)

/-- `BumpRelCode` says the same as `BumpRel`. -/
private lemma bumpRel_iff_code (hbin : IsBinaryTree T) {a r b s : 𝔐.N} (ha : qValid a)
    (hr : qValid r) (hb : qValid b) (hs : qValid s) :
    BumpRel T hT c (QCode.mk a ha) (QCode.mk r hr) (QCode.mk b hb) (QCode.mk s hs) ↔
      BumpRelCode T c a r b s := by
  have e0 : QCode.mk (qOfZ (zNat (0 : 𝔐.N))) (qValid_qOfZ _) = 0 := by
    rw [QCode.mk_qOfZ_zNat, map_zero]
  have hp (m : 𝔐.N) : qValid (qFrac 1 (pw 2 m)) := qValid_qFrac (pw_pos 2 m)
  have e2 (m : 𝔐.N) : QCode.mk _ (hp m) = pwInv 2 m := by
    rw [mk_qFrac (pw_pos 2 m), map_one, one_div, pwInv]
  have hn (n : 𝔐.N) := RCA₀.qValid_cantorSeq T n
  unfold BumpRel Clear BumpRelCode
  refine and_congr (and_congr ?_ ?_) (exists_congr fun m ↦ ?_)
  · rw [← e0, QCode.mk_lt_mk]
  · rw [← e0, QCode.mk_lt_mk]
  obtain ⟨hL, eL⟩ := c.slopeCode_spec m
  have hLr := qValid_qMul hL hr
  refine and_congr (exists_congr fun n ↦ and_congr_right fun _ ↦ and_congr ?_ ?_)
    (and_congr ?_ (exists_congr fun σ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_))
  · rw [← QCode.mk_le_mk (hx := qValid_qAdd (hn n).1 (hp m)) (hy := qValid_qSub ha hr),
      QCode.mk_qAdd (hn n).1 (hp m), QCode.mk_qSub ha hr, e2]
    rfl
  · rw [← QCode.mk_le_mk (hx := qValid_qAdd (qValid_qAdd ha hr) (hp m)) (hy := (hn n).2),
      QCode.mk_qAdd (qValid_qAdd ha hr) (hp m), QCode.mk_qAdd ha hr, e2]
    rfl
  · have key (σ : 𝔐.N) : c.bumpQ σ (QCode.mk a ha) + c.slope m * QCode.mk r hr <
        QCode.mk b hb + QCode.mk s hs ↔
          qLt (qAdd (c.bumpCode σ a) (qMul (c.slopeCode m) r)) (qAdd b s) := by
      obtain ⟨h, e⟩ := c.bumpCode_spec σ ha
      rw [← QCode.mk_lt_mk (hx := qValid_qAdd h hLr) (hy := qValid_qAdd hb hs),
        QCode.mk_qAdd h hLr, QCode.mk_qAdd hb hs, QCode.mk_qMul hL hr, e, eL]
    exact ⟨fun h σ _ hσ hl ↦ (key σ).1 (h σ hσ hl),
      fun h σ hσ hl ↦ (key σ).2 (h σ ((hbin.isBinarySeq hσ).lt_exp hl) hσ hl)⟩
  · obtain ⟨h, e⟩ := c.bumpCode_spec σ ha
    rw [← QCode.mk_lt_mk (hx := hb) (hy := qValid_qAdd (qValid_qSub h hLr) hs),
      QCode.mk_qAdd (qValid_qSub h hLr) hs, QCode.mk_qSub h hLr, QCode.mk_qMul hL hr, e, eL]

/-- The relation of the code of `F` is `Σ⁰₁`. -/
private lemma bumpRel_definable (hT : T ∈ 𝔐.sets) (hbin : IsBinaryTree T) (c : Heights 𝔐) :
    𝔐.Definable (𝚺⁰ 1) fun v : Fin 4 → 𝔐.N ↦ OnCodes (X := unitInterval 𝔐) (Y := real 𝔐)
      (fun a r b s ↦ BumpRel T hT c (intervalRat a) r (ratOf b) s) (v 0) (v 1) (v 2) (v 3) := by
  have hc := c.mem_funs
  have hD := RCA₀.cantorSeq_mem_funs hT
  have h1 := (unitInterval 𝔐).carrier_mem
  have h2 := (real 𝔐).carrier_mem
  have h : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 4 → 𝔐.N ↦
      (v 0 ∈ (unitInterval 𝔐).carrier ∧ qValid (v 1) ∧ v 2 ∈ (real 𝔐).carrier ∧ qValid (v 3)) ∧
        BumpRelCode T c (v 0) (v 1) (v 2) (v 3) := by
    unfold BumpRelCode Heights.bumpCode Heights.slopeCode
    rm_definability
  refine h.of_iff fun v ↦ ?_
  constructor
  · rintro ⟨⟨ha, hr, hb, hs⟩, h⟩
    exact ⟨ha, hr, hb, hs, (bumpRel_iff_code hbin ha.1 hr hb hs).2 h⟩
  · rintro ⟨ha, hr, hb, hs, h⟩
    exact ⟨⟨ha, hr, hb, hs⟩, (bumpRel_iff_code hbin ha.1 hr hb hs).1 h⟩

/-- **An approximate maximum**: for every `m`, rational `a` and `k`, some rational `b` is above all
bumps at `a` of the sequences in `T` of length at most `m`, and at most `2⁻ᵏ` above one of them.
Proof: take the least multiple `b` of `2⁻ᵏ` above them. -/
private lemma exists_near_max (hT : T ∈ 𝔐.sets) (hbin : IsBinaryTree T) (hinf : IsInfinite T)
    (c : Heights 𝔐) (a : QCode 𝔐.N) (m k : 𝔐.N) :
    ∃ b : QCode 𝔐.N, (∀ σ ∈ T, lh σ ≤ m → c.bumpQ σ a < b) ∧
      ∃ σ ∈ T, lh σ ≤ m ∧ b ≤ c.bumpQ σ a + QCode.twoInvPow k := by
  have hcm := c.mem_funs
  have hk := QCode.twoInvPow_pos k
  have ha := a.valid_rep
  have hv (j : 𝔐.N) : qValid (qMul (qOfZ (zNat j)) (qInvPow2 k)) :=
    qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k)
  have key (σ j : 𝔐.N) : qLt (c.bumpCode σ a.rep) (qMul (qOfZ (zNat j)) (qInvPow2 k)) ↔
      c.bumpQ σ a < QCode.ofV j * QCode.twoInvPow k := by
    obtain ⟨h, e⟩ := c.bumpCode_spec σ ha
    rw [← QCode.mk_lt_mk (hx := h) (hy := hv j), e, QCode.mk_rep,
      QCode.mk_qMul (qValid_qOfZ _) (qValid_qInvPow2 k), QCode.mk_qOfZ_zNat]
    rfl
  have top (σ : 𝔐.N) (hl : lh σ ≤ m) : c.bumpQ σ a ≤ c.val m := by
    refine RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.1 ?_
    rw [← c.bump_ofQ]
    exact (c.bump_le σ _).trans (RealQuot.ofQ_le_ofQ.2 (c.val_mono hl))
  obtain ⟨j₀, hj₀⟩ := QCode.exists_ofV_lt (c.val m / QCode.twoInvPow k)
  rw [div_lt_iff₀ hk] at hj₀
  obtain ⟨j, hj, hjm⟩ := RCA₀.least_number (P := fun j ↦ ∀ σ < Exp.exp ⟪m, 1⟫, σ ∈ T → lh σ ≤ m →
    qLt (c.bumpCode σ a.rep) (qMul (qOfZ (zNat j)) (qInvPow2 k))) (a := j₀)
    (fun σ _ _ hl ↦ (key σ j₀).2 ((top σ hl).trans_lt hj₀))
    (by unfold Heights.bumpCode; rm_definability)
  have hlt (σ : 𝔐.N) (hσ : σ ∈ T) (hl : lh σ ≤ m) :
      c.bumpQ σ a < QCode.ofV j * QCode.twoInvPow k :=
    (key σ j).1 (hj σ ((hbin.isBinarySeq hσ).lt_exp hl) hσ hl)
  refine ⟨_, hlt, ?_⟩
  -- `j ≠ 0`, because the bump of the empty sequence is `0`.
  have hempty : c.bumpQ ∅ a = 0 := by
    have h := c.bump_empty (RealQuot.ofQ a)
    rw [c.bump_ofQ, ← map_zero RealQuot.ofQ] at h
    exact le_antisymm (RealQuot.ofQ_le_ofQ.1 h.le) (RealQuot.ofQ_le_ofQ.1 h.ge)
  obtain ⟨τ, hτ, hτl⟩ := hbin.isInfinite_iff.1 hinf 0
  have hτ0 : τ = ∅ := (hbin.seq hτ).isempty_of_lh_eq_zero hτl
  rcases zero_or_succ j with rfl | ⟨i, rfl⟩
  · have h := hlt τ hτ (hτl.trans_le zero_le)
    rw [hτ0, hempty, map_zero, zero_mul] at h
    exact absurd h (lt_irrefl _)
  · have h := hjm i (lt_add_one i)
    push Not at h
    obtain ⟨σ, -, hσ, hl, h⟩ := h
    rw [key, not_lt] at h
    refine ⟨σ, hσ, hl, ?_⟩
    rw [map_add, map_one]
    linarith

/-- **Every point of `[0, 1]` is in the domain of the code**, if `T` has no path. Proof: take an
interval around `x` that is clear at some `m`, so that only the bumps of sequences of length at most
`m` matter. Their slopes have a common bound, so on a small interval around a rational `a` near `x`
their maximum is close to an approximate maximum `b` at `a`. -/
private lemma exists_bumpRel (hT : T ∈ 𝔐.sets) (hbin : IsBinaryTree T) (hinf : IsInfinite T)
    (hnp : ¬∃ f ∈ 𝔐.funs, IsFunPath T f) (c : Heights 𝔐) (x : (unitInterval 𝔐).Point)
    {ε : QCode 𝔐.N} (hε : 0 < ε) : ∃ (a : (unitInterval 𝔐).Dense) (r b s : QCode 𝔐.N),
      BumpRel T hT c (intervalRat a) r b s ∧ x.dist a < ModelReal.ofQ r ∧ s < ε := by
  obtain ⟨h0, h1⟩ := intervalReal_mem x
  obtain ⟨δ, hδ, m, hm⟩ := exists_clear (hT := hT) hnp (intervalReal x) h0 h1
  obtain ⟨J, hJ⟩ := QCode.exists_forall_mul_twoInvPow_lt (c.slope_nonneg m) (ε := ε / 4)
    (by positivity)
  obtain ⟨J', hJ'⟩ := QCode.exists_forall_mul_twoInvPow_lt (c := 2) (by norm_num) hδ
  set j := max J J'
  have hj := hJ j (le_max_left _ _)
  have hj' := hJ' j (le_max_right _ _)
  obtain ⟨k, hk⟩ := QCode.exists_twoInvPow_lt (ε := ε / 4) (by positivity)
  have hr := QCode.twoInvPow_pos j
  obtain ⟨b, hb, σ, hσ, hl, hbσ⟩ := exists_near_max hT hbin hinf c (intervalRat (x.term (j + 1)))
    m k
  have hx := mk_dist_term_le x (j + 1)
  rw [RealQuot.ofQ_twoInvPow_succ] at hx
  have hr' := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 hr
  rw [map_zero] at hr'
  refine ⟨x.term (j + 1), QCode.twoInvPow j, b, ε / 2, ⟨⟨hr, by positivity⟩, m,
    hm m le_rfl _ _ ?_, fun σ hσ hl ↦ ?_, σ, hσ, hl, ?_⟩, RealQuot.mk_lt_mk.1 ?_, by linarith⟩
  · have h2 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 hj'
    rw [map_mul, map_ofNat] at h2
    rw [mk_dist_interval, mk_intervalReal_ofDense] at hx
    linarith
  · linarith [hb σ hσ hl]
  · linarith
  · change _ < RealQuot.ofQ _
    linarith

/-- **The code exists**: `BumpRel` is the relation of the code of a total continuous function.
Proof: the relation is `Σ⁰₁`, has the properties 1 to 3 of a code, and is defined at every point by
`exists_bumpRel`. -/
private lemma exists_contFun (hT : T ∈ 𝔐.sets) (hbin : IsBinaryTree T) (hinf : IsInfinite T)
    (hnp : ¬∃ f ∈ 𝔐.funs, IsFunPath T f) (c : Heights 𝔐) :
    ∃ F : ContFun (unitInterval 𝔐) (real 𝔐), ∀ a r b s,
      F.Rel a r b s ↔ BumpRel T hT c (intervalRat a) r (ratOf b) s := by
  obtain ⟨F, hF⟩ := exists_contCode (X := unitInterval 𝔐) (Y := real 𝔐)
    (P := fun a r b s ↦ BumpRel T hT c (intervalRat a) r (ratOf b) s)
    (bumpRel_definable hT hbin c) (fun h ↦ h.1)
    (fun h h' ↦ by
      rw [mk_d_real, ← map_sub, ← RealQuot.ofQ_abs, ← map_add]
      exact RealQuot.ofQ_le_ofQ.2 (h.consistent hbin hinf h'))
    (fun {a r b s a' r'} h hr' ha ↦ by
      refine h.shrink hr' (RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.1 ?_)
      rw [map_add, RealQuot.ofQ_abs, map_sub]
      refine lt_of_eq_of_lt ?_ ha
      congr 1
      exact (mk_d_real (𝔐 := 𝔐) ⟨a.1, a.2.1⟩ ⟨a'.1, a'.2.1⟩).symm)
    (fun h hb ↦ by
      refine h.enlarge (RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.1 ?_)
      rw [map_add, RealQuot.ofQ_abs, map_sub]
      rwa [mk_d_real] at hb)
  refine ⟨⟨F, fun x ε hε ↦ ?_⟩, hF⟩
  obtain ⟨a, r, b, s, h, hx, hs⟩ := exists_bumpRel hT hbin hinf hnp c x hε
  refine ⟨a, r, ⟨b.rep, b.valid_rep⟩, s, (hF _ _ _ _).2 ?_, hx, hs⟩
  rwa [show ratOf ⟨b.rep, b.valid_rep⟩ = b from QCode.mk_rep b]

end BumpRel

/-! ### The function -/

/-- `F` is the function with the bumps of `T` and the heights `c`: for every `x ∈ [0, 1]` the value
`F x` is the supremum of the values at `x` of the bumps of the sequences in `T`.

This is not the function in the proof of [Simpson2009], Theorem IV.2.3. That function has its values
`cₖ` on the intervals `C_σ` of the minimal sequences `σ` outside `T`, not of the sequences in `T`.
Between the intervals it is linear from one to the next. A direct construction of a code for it has
to find the neighbouring intervals of a point. A supremum of bumps needs no such search.

The bump of a sequence of length `k` falls to `0` in a zone of width `3⁻ᵏ / 2`. The zone must shrink
with `k`, so that the bumps of long sequences stay away from the points next to the interval of a
sequence that has left `T`. -/
def IsBumpFun (T : Set 𝔐.N) (c : Heights 𝔐) (F : ContFun (unitInterval 𝔐) (real 𝔐)) : Prop :=
  ∀ x, IsLUB {y | ∃ σ ∈ T, c.bump σ (RealQuot.mk (intervalReal x)) = y} (RealQuot.mk (F.re x))

/-- **The function exists**: for an infinite binary tree `T` without a path, `RCA₀` proves that
there is a continuous function on `[0, 1]` whose values are the suprema of the bumps of `T`.

Proof: take the function with the code `BumpRel`. For every `k` the code has a fact
`(a, r) Φ (b, s)` with `x` in the ball `B(a, r)` and `s < 2⁻⁽ᵏ⁺¹⁾`. Both `F x` and the supremum of
the bumps at `x` are between `b - s` and `b + s`, so they differ by at most `2⁻ᵏ`. -/
theorem RCA₀.exists_isBumpFun {T : Set 𝔐.N} (hT : T ∈ 𝔐.sets) (hbin : IsBinaryTree T)
    (hinf : IsInfinite T) (hnp : ¬∃ f ∈ 𝔐.funs, IsFunPath T f) (c : Heights 𝔐) :
    ∃ F : ContFun (unitInterval 𝔐) (real 𝔐), IsBumpFun T c F := by
  obtain ⟨F, hF⟩ := exists_contFun hT hbin hinf hnp c
  refine ⟨F, fun x ↦ ?_⟩
  set X := RealQuot.mk (intervalReal x) with hX
  have near (k : 𝔐.N) : ∃ b s, 2 * RealQuot.ofQ s < RealQuot.ofQ (QCode.twoInvPow k) ∧
      |RealQuot.mk (F.re x) - RealQuot.ofQ b| ≤ RealQuot.ofQ s ∧
      (∀ σ ∈ T, c.bump σ X < RealQuot.ofQ (b + s)) ∧
      ∃ σ ∈ T, RealQuot.ofQ b - RealQuot.ofQ s < c.bump σ X := by
    obtain ⟨a, r, b, s, h, hx, hs⟩ := F.total x _ (QCode.twoInvPow_pos (k + 1))
    have h' := (hF _ _ _ _).1 h
    have hx' : |X - RealQuot.ofQ (intervalRat a)| ≤ RealQuot.ofQ r := by
      rw [← mk_intervalReal_ofDense, hX, ← mk_dist_interval]
      exact (RealQuot.mk_lt_mk.2 hx).le
    have hs' := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 hs
    rw [RealQuot.ofQ_twoInvPow_succ] at hs'
    exact ⟨ratOf b, s, by linarith, ContFun.abs_re_sub_le_of_rel h hx,
      fun σ hσ ↦ h'.bump_lt hbin hinf hx' hσ, h'.lt_bump hx'⟩
  constructor
  · rintro _ ⟨σ, hσ, rfl⟩
    refine RealQuot.le_of_forall_mul_twoInvPow (c := 1) zero_le_one 0 fun k _ ↦ ?_
    obtain ⟨b, s, hs, h1, h2, -⟩ := near k
    have h3 := h2 σ hσ
    rw [map_add] at h3
    linarith [(abs_le.1 h1).1]
  · intro B hB
    refine RealQuot.le_of_forall_mul_twoInvPow (c := 1) zero_le_one 0 fun k _ ↦ ?_
    obtain ⟨b, s, hs, h1, -, σ, hσ, h2⟩ := near k
    have h3 := hB ⟨σ, hσ, rfl⟩
    linarith [(abs_le.1 h1).2]

/-! ### The values of the function -/

namespace IsBumpFun

variable {T : Set 𝔐.N} {c : Heights 𝔐} {F : ContFun (unitInterval 𝔐) (real 𝔐)}

/-- The values of `F` are nonnegative. -/
lemma re_nonneg (hF : IsBumpFun T c F) (hbin : IsBinaryTree T) (hinf : IsInfinite T)
    (x : (unitInterval 𝔐).Point) : 0 ≤ RealQuot.mk (F.re x) := by
  obtain ⟨τ, hτ, hτl⟩ := hbin.isInfinite_iff.1 hinf 0
  have hτ0 : τ = ∅ := (hbin.seq hτ).isempty_of_lh_eq_zero hτl
  have h := (hF x).1 ⟨τ, hτ, rfl⟩
  rwa [hτ0, c.bump_empty] at h

/-- **Large values**: for every `n`, the function is at least `cₙ` somewhere, namely at the midpoint
of `C_σ` for `σ` in `T` of length `n`. -/
theorem exists_le_re (hF : IsBumpFun T c F) (hbin : IsBinaryTree T) (hinf : IsInfinite T)
    (n : 𝔐.N) : ∃ x, RealQuot.ofQ (c.val n) ≤ RealQuot.mk (F.re x) := by
  obtain ⟨σ, hσ, hl⟩ := hbin.isInfinite_iff.1 hinf n
  have h0 := dyad_nonneg 2 σ (lh σ)
  have h1 := dyad_add_pwInv_le_one (d := 2) (hbin.isBinarySeq hσ).2 (le_refl (lh σ))
  have hp := pwInv_pos 2 (lh σ)
  obtain ⟨x, hx⟩ := exists_intervalReal (zero_le_one (α := QCode 𝔐.N))
    (ModelReal.ofQ (cantorMid σ)) (ModelReal.ofQ_le_ofQ.2 (by unfold cantorMid; linarith))
    (ModelReal.ofQ_le_ofQ.2 (by unfold cantorMid; linarith))
  refine ⟨x, ?_⟩
  have h := (hF x).1 ⟨σ, hσ, rfl⟩
  rw [RealQuot.mk_eq_mk.2 hx] at h
  change c.bump σ (RealQuot.ofQ (cantorMid σ)) ≤ _ at h
  rwa [c.bump_mid, hl] at h

/-- **Every value is at most some `cₘ`**, if `T` has no path. Proof: by `exists_clear` there is an
`m` such that the bumps of sequences in `T` longer than `m` are at most `0` at `x`. The other bumps
are at most `cₘ`. -/
theorem exists_re_le (hF : IsBumpFun T c F) (hT : T ∈ 𝔐.sets) (hbin : IsBinaryTree T)
    (hnp : ¬∃ f ∈ 𝔐.funs, IsFunPath T f) (x : (unitInterval 𝔐).Point) :
    ∃ m, RealQuot.mk (F.re x) ≤ RealQuot.ofQ (c.val m) := by
  obtain ⟨h0, h1⟩ := intervalReal_mem x
  obtain ⟨δ, hδ, m, hm⟩ := exists_clear (hT := hT) hnp (intervalReal x) h0 h1
  obtain ⟨j, hj⟩ := QCode.exists_forall_mul_twoInvPow_lt (c := 2) (by norm_num) hδ
  have hj := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 (hj j le_rfl)
  rw [map_mul, map_ofNat] at hj
  have hx := mk_dist_term_le x j
  rw [mk_dist_interval, mk_intervalReal_ofDense] at hx
  have hc := hm m le_rfl (intervalRat (x.term j)) (QCode.twoInvPow j) (by linarith)
  refine ⟨m, (hF x).2 ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  rcases le_or_gt (lh σ) m with hl | hl
  · exact (c.bump_le σ _).trans (RealQuot.ofQ_le_ofQ.2 (c.val_mono hl))
  · exact (hc.bump_nonpos hbin (QCode.twoInvPow_pos j) c hσ hl hx).trans (c.ofQ_val_nonneg m)

/-- If all heights are at most `B`, all values of `F` are at most `B`. -/
theorem re_le (hF : IsBumpFun T c F) {B : RealQuot 𝔐} (hB : ∀ n, RealQuot.ofQ (c.val n) ≤ B)
    (x : (unitInterval 𝔐).Point) : RealQuot.mk (F.re x) ≤ B := by
  refine (hF x).2 ?_
  rintro _ ⟨σ, -, rfl⟩
  exact (c.bump_le σ _).trans (hB _)

end IsBumpFun

/-- **Uniform continuity**: if the heights form a Cauchy sequence, `F` is uniformly continuous.
Proof: choose `N` such that `cₙ` exceeds `c_N` by at most the given error, for all `n ≥ N`. Up to
this error the bump of a sequence longer than `N` is at most the bump of its initial segment of
length `N` (`Heights.bump_le_bump_add`). So only the bumps of sequences of length at most `N`
matter, and their slopes have a common bound. -/
theorem IsBumpFun.uniformlyContinuous {T : Set 𝔐.N} {c : Heights 𝔐}
    {F : ContFun (unitInterval 𝔐) (real 𝔐)} (hF : IsBumpFun T c F) (hbin : IsBinaryTree T)
    (hc : ∀ k, ∃ N, ∀ n, N ≤ n → c.val n ≤ c.val N + QCode.twoInvPow k) :
    F.UniformlyContinuous := by
  intro ε hε
  obtain ⟨k, hk⟩ := QCode.exists_twoInvPow_lt (ε := ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := hc k
  obtain ⟨j, hj⟩ := QCode.exists_forall_mul_twoInvPow_lt (c.slope_nonneg N) (ε := ε / 2)
    (by positivity)
  have hj := hj j le_rfl
  have hL := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 (c.slope_nonneg N)
  rw [map_zero] at hL
  -- One inequality; the other follows by exchanging the points.
  have half (x y : (unitInterval 𝔐).Point)
      (hxy : RealQuot.mk (x.dist y) ≤ RealQuot.ofQ (QCode.twoInvPow j)) :
      RealQuot.mk (F.re x) ≤ RealQuot.mk (F.re y) +
        RealQuot.ofQ (QCode.twoInvPow k + c.slope N * QCode.twoInvPow j) := by
    rw [mk_dist_interval] at hxy
    have short {τ : 𝔐.N} (hτ : τ ∈ T) (hl : lh τ ≤ N) :
        c.bump τ (RealQuot.mk (intervalReal x)) ≤ RealQuot.mk (F.re y) +
          RealQuot.ofQ (c.slope N) * RealQuot.ofQ (QCode.twoInvPow j) :=
      (c.bump_le_add hl _ _).trans
        (add_le_add ((hF y).1 ⟨τ, hτ, rfl⟩) (mul_le_mul_of_nonneg_left hxy hL))
    have hk0 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) k
    refine (hF x).2 ?_
    rintro _ ⟨σ, hσ, rfl⟩
    rw [map_add, map_mul]
    rcases le_total (lh σ) N with hl | hl
    · linarith [short hσ hl]
    · have hseq := hbin.seq hσ
      have hτl := hseq.restr_lh hl
      have h1 := c.bump_le_bump_add (hbin.isBinarySeq hσ) (hseq.restr hl)
        (restr_subset_self _ _) (RealQuot.mk (intervalReal x))
      have h2 := short (hbin.mem_of_subset hσ (hseq.restr hl) (restr_subset_self _ _)) hτl.le
      have h3 := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 (hN _ hl)
      rw [map_add] at h3
      rw [hτl] at h1
      linarith
  refine ⟨_, QCode.twoInvPow_pos j, fun x y hxy ↦ RealQuot.mk_lt_mk.1 ?_⟩
  have hxy' := (RealQuot.mk_lt_mk.2 hxy).le
  have h1 := half x y hxy'
  have h2 := half y x (by rw [mk_dist_comm]; exact hxy')
  have h3 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2
    (show QCode.twoInvPow k + c.slope N * QCode.twoInvPow j < ε by linarith)
  rw [ContFun.mk_dist_eval]
  change _ < RealQuot.ofQ ε
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end ReverseMath
