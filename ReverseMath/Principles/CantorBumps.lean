module

public import ReverseMath.Numbers.RealQuot
public import ReverseMath.Principles.HeineBorel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bumps on the intervals of the Cantor set

A binary sequence `σ` of length `k` has an interval `C_σ` of length `3⁻ᵏ` in the construction of the
Cantor set ([`Principles.HeineBorel`](##ReverseMath.Principles.HeineBorel)): the empty sequence has
`[0, 1]`, and the two extensions of `σ` by one entry have the lower and the upper third of `C_σ`.
Given rationals `0 = c₀ ≤ c₁ ≤ c₂ ≤ …`, the *bump* of `σ` is the piecewise linear function that has
the value `cₖ`, its *height*, on `C_σ` and falls to `0` at distance `3⁻ᵏ / 2` from `C_σ`.

This file proves three facts about the bumps of the sequences in a binary tree `T`.
[`Principles.BumpFunction`](##ReverseMath.Principles.BumpFunction) uses them to show that the
supremum of these bumps is a continuous function on `[0, 1]` if `T` has no path. The proofs use the
open intervals of [`RCA₀.cantorCover T`](##ReverseMath.RCA₀.cantorCover): the middle thirds of all
`C_τ`, and an interval around `C_τ` for every `τ` outside `T`. They cover `[0, 1]` if `T` has no
path.

## Main definitions

* `trapezoid c p μ`: the piecewise linear function of height `c` over the interval of length `1 / p`
  around `μ`.
* `Heights 𝔐`: a sequence `0 = c₀ ≤ c₁ ≤ …` of rationals, as a function of the model.
* `Heights.bump c σ x`: the bump of `σ` at the real `x`.
* `Clear T hT m a r`: the interval `[a - r, a + r]` is *clear at `m`*: it lies inside an interval of
  the cover that belongs to a sequence of length at most `m`, at distance at least `3⁻ᵐ` from the
  ends.

## Main results

* `Clear.bump_nonpos`: on an interval that is clear at `m`, the bumps of all sequences in `T` longer
  than `m` are at most `0`.
* `exists_clear`: if `T` has no path, every point of `[0, 1]` has a clear interval around it.
* `Heights.bump_le_bump_add`: if `σ` extends `τ`, the bump of `σ` exceeds the bump of `τ` by at most
  `c_|σ| - c_|τ|`.

## Implementation notes

* The zone in which a bump falls shrinks with the length of its sequence. Let `τ` be a sequence that
  has left `T`. Then `C_σ`, for a longer `σ` in `T`, is at distance at least `3⁻|τ|` from `C_τ`, and
  the bump of `σ` falls to `0` in less than half of this gap. So the points next to `C_τ` are out of
  its reach. If all zones had the same width, they could be wider than the gap.
* [Simpson2009] uses the intervals of the minimal sequences outside `T` instead, and no bumps;
  [`IsBumpFun`](##ReverseMath.IsBumpFun) compares the two functions.
* `Heights.bump` is negative far away from `C_σ`, if its height is not `0`. This saves a case
  distinction in the formula. It does not change the supremum, because the bump of the empty
  sequence is `0`.

## References

* [Simpson2009], Theorem IV.2.3
-/

@[expose] public section

universe u

namespace ReverseMath

/-! ### Trapezoids -/

section Trapezoid

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The trapezoid of height `c` over the interval of length `1 / p` around `μ`: it is `c` at
distance at most `1 / (2 p)` from `μ`, falls linearly, and is `0` at distance `1 / p`. Further away
it is negative if `c > 0`. With `u = |x - μ| - 1 / (2 p)`, the number `u + |u|` is twice the
distance of `x` to the interval. -/
def trapezoid (c p μ x : K) : K :=
  c * (1 - p * (|x - μ| - p⁻¹ / 2 + |(|x - μ| - p⁻¹ / 2)|))

variable {c c' p p' μ μ' x y : K}

private lemma add_abs_nonneg (u : K) : 0 ≤ u + |u| := by linarith [neg_abs_le u]

private lemma add_abs_mono {u v : K} (h : u ≤ v) : u + |u| ≤ v + |v| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (hu.trans h)]
    linarith
  · rw [abs_of_nonpos hu]
    linarith [add_abs_nonneg v]

/-- The trapezoid is at most its height. -/
lemma trapezoid_le (hc : 0 ≤ c) (hp : 0 < p) : trapezoid c p μ x ≤ c := by
  have := mul_nonneg hc (mul_nonneg hp.le (add_abs_nonneg (|x - μ| - p⁻¹ / 2)))
  unfold trapezoid
  linarith

/-- On the interval the trapezoid is its height. -/
lemma trapezoid_eq (hx : |x - μ| ≤ p⁻¹ / 2) : trapezoid c p μ x = c := by
  unfold trapezoid
  rw [abs_of_nonpos (by linarith : |x - μ| - p⁻¹ / 2 ≤ 0)]
  ring

/-- At distance at least `1 / p` from the midpoint the trapezoid is at most `0`. -/
lemma trapezoid_nonpos (hc : 0 ≤ c) (hp : 0 < p) (hx : p⁻¹ ≤ |x - μ|) :
    trapezoid c p μ x ≤ 0 := by
  unfold trapezoid
  have hp' : 0 < p⁻¹ := inv_pos.2 hp
  rw [abs_of_nonneg (by linarith : 0 ≤ |x - μ| - p⁻¹ / 2)]
  have h1 := mul_le_mul_of_nonneg_left hx hp.le
  rw [mul_inv_cancel₀ hp.ne'] at h1
  have h2 : p * (|x - μ| - p⁻¹ / 2 + (|x - μ| - p⁻¹ / 2)) = 2 * (p * |x - μ|) - p * p⁻¹ := by ring
  rw [h2, mul_inv_cancel₀ hp.ne']
  exact mul_nonpos_of_nonneg_of_nonpos hc (by linarith)

/-- The trapezoid has slope at most `2 c p`. -/
lemma trapezoid_le_add (hc : 0 ≤ c) (hp : 0 < p) :
    trapezoid c p μ x ≤ trapezoid c p μ y + 2 * c * p * |x - y| := by
  have h1 : |y - μ| ≤ |x - μ| + |x - y| := by
    have := abs_sub_le y x μ
    rw [abs_sub_comm y x] at this
    linarith
  have h2 := add_abs_mono (sub_le_sub_right h1 (p⁻¹ / 2))
  have h3 : |(|x - μ| + |x - y| - p⁻¹ / 2)| ≤ |(|x - μ| - p⁻¹ / 2)| + |x - y| := by
    have := abs_add_le (|x - μ| - p⁻¹ / 2) |x - y|
    rwa [abs_abs, show |x - μ| - p⁻¹ / 2 + |x - y| = |x - μ| + |x - y| - p⁻¹ / 2 by ring] at this
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl h3)) (mul_nonneg hc hp.le)
  unfold trapezoid
  linarith

/-- A higher and steeper trapezoid over a smaller interval exceeds the other one by at most the
difference of the heights. -/
lemma trapezoid_le_of_nested (hc : 0 ≤ c) (hcc : c ≤ c') (hp : 0 < p) (hpp : p ≤ p')
    (hμ : |μ' - μ| ≤ p⁻¹ / 2 - p'⁻¹ / 2) :
    trapezoid c' p' μ' x ≤ trapezoid c p μ x + (c' - c) := by
  have h1 : |x - μ| - p⁻¹ / 2 ≤ |x - μ'| - p'⁻¹ / 2 := by
    have := abs_sub_le x μ' μ
    linarith
  have h2 := add_abs_mono h1
  have h3 := mul_le_mul (mul_le_mul hcc hpp hp.le (hc.trans hcc)) h2 (add_abs_nonneg _)
    (mul_nonneg (hc.trans hcc) (hp.le.trans hpp))
  unfold trapezoid
  linarith

end Trapezoid

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

/-! ### Heights and bumps -/

/-- A sequence `0 = c₀ ≤ c₁ ≤ c₂ ≤ …` of rationals: a function of the model, whose values are codes.
They are the heights of the bumps. -/
structure Heights (𝔐 : Model.{u}) [RCA₀ 𝔐] where
  /-- The code of `cₙ`. -/
  seq : 𝔐.N → 𝔐.N
  /-- Each code is a valid rational code. -/
  valid : ∀ n, qValid (seq n)
  /-- The sequence is a function of the model. -/
  mem_funs : seq ∈ 𝔐.funs
  /-- `c₀ = 0`. -/
  zero : QCode.mk (seq 0) (valid 0) = 0
  /-- The sequence increases. -/
  mono : ∀ n m, n ≤ m → QCode.mk (seq n) (valid n) ≤ QCode.mk (seq m) (valid m)

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- The midpoint of the interval `C_σ`. -/
noncomputable def cantorMid (σ : 𝔐.N) : QCode 𝔐.N :=
  dyad 2 σ (lh σ) + pwInv 2 (lh σ) / 2

namespace Heights

variable (c : Heights 𝔐)

/-- The rational `cₙ`. -/
noncomputable def val (n : 𝔐.N) : QCode 𝔐.N := QCode.mk (c.seq n) (c.valid n)

/-- The heights are nonnegative. -/
lemma val_nonneg (n : 𝔐.N) : 0 ≤ c.val n := c.zero.symm.trans_le (c.mono 0 n zero_le)

/-- The heights increase: `cₙ ≤ cₘ` for `n ≤ m`. -/
lemma val_mono {n m : 𝔐.N} (h : n ≤ m) : c.val n ≤ c.val m := c.mono n m h

/-- `cₙ ≥ 0`, as a real. -/
lemma ofQ_val_nonneg (n : 𝔐.N) : 0 ≤ RealQuot.ofQ (c.val n) := by
  rw [← map_zero RealQuot.ofQ]
  exact RealQuot.ofQ_le_ofQ.2 (c.val_nonneg n)

/-- The bump of `σ` at a rational: the trapezoid of height `c_|σ|` over `C_σ`. -/
noncomputable def bumpQ (σ : 𝔐.N) (a : QCode 𝔐.N) : QCode 𝔐.N :=
  trapezoid (c.val (lh σ)) (QCode.ofV (pw 2 (lh σ))) (cantorMid σ) a

/-- The bump of `σ` at a real: the trapezoid of height `c_|σ|` over `C_σ`. -/
noncomputable def bump (σ : 𝔐.N) (x : RealQuot 𝔐) : RealQuot 𝔐 :=
  trapezoid (RealQuot.ofQ (c.val (lh σ))) (RealQuot.ofQ (QCode.ofV (pw 2 (lh σ))))
    (RealQuot.ofQ (cantorMid σ)) x

/-- The number `2 · cₘ · 3ᵐ`, a bound for the slopes of the bumps of sequences of length at most
`m`. -/
noncomputable def slope (m : 𝔐.N) : QCode 𝔐.N := 2 * c.val m * QCode.ofV (pw 2 m)

/-- On rationals, `bump` is `bumpQ`. -/
lemma bump_ofQ (σ : 𝔐.N) (a : QCode 𝔐.N) :
    c.bump σ (RealQuot.ofQ a) = RealQuot.ofQ (c.bumpQ σ a) := by
  simp only [bump, bumpQ, trapezoid, map_mul, map_sub, map_one, map_add, RealQuot.ofQ_abs,
    map_div₀, map_inv₀, map_ofNat]

end Heights

/-! ### Bumps of long sequences stay away from a covered point

The intervals of [`RCA₀.cantorCover T`](##ReverseMath.RCA₀.cantorCover) are the open middle thirds
of all `C_τ`, and open intervals around the `C_τ` with `τ` outside `T`. No `C_σ` with `σ` in `T`
and longer than `τ` meets the interval of `τ`. So a point inside this interval is out of reach of
the bumps of long sequences in `T`, whose zones of falling are short. -/

section Clear

/-- `3ᵏ > 0`, as a real. -/
private lemma ofQ_pw_pos (k : 𝔐.N) : 0 < RealQuot.ofQ (𝔐 := 𝔐) (QCode.ofV (pw 2 k)) := by
  rw [← map_zero RealQuot.ofQ]
  exact RealQuot.ofQ_lt_ofQ.2 (pwQ_pos 2 k)

/-- `3⁻ᵐ ≤ 2⁻ᵐ`. -/
private lemma pwInv_two_le (m : 𝔐.N) : pwInv 2 m ≤ QCode.twoInvPow m := by
  have h : Exp.exp m ≤ pw 2 m := by
    refine RCA₀.induction (P := fun m ↦ Exp.exp m ≤ pw 2 m) (by simp) (fun m ih ↦ ?_) m
    rw [exp_succ, pw_succ]
    exact mul_le_mul le_self_add ih zero_le zero_le
  rw [pwInv, QCode.twoInvPow_eq_inv]
  refine inv_anti₀ (ofV_pos (exp_pos m)) (QCode.ofV_le_ofV.2 h)

/-- `3⁻ᵏ ≤ 3⁻ʲ` for `j ≤ k`. -/
private lemma pwInv_antitone {j k : 𝔐.N} (h : j ≤ k) : pwInv 2 k ≤ pwInv 2 j := by
  obtain ⟨i, rfl⟩ := le_iff_exists_add.1 h
  have h1 := dyad_nested (d := 2) (s := (∅ : 𝔐.N)) (k := j + i) (j := j) (m := j + i)
    (fun i _ ↦ .inl (znth_prop_not (.inr (by simp)))) h le_rfl
  linarith [h1.1, h1.2]

variable {T : Set 𝔐.N} {hT : T ∈ 𝔐.sets}

/-- The interval `[a - r, a + r]` is *clear at `m`*: it lies inside an interval of `cantorCover T`
that belongs to a sequence of length at most `m`, at distance at least `3⁻ᵐ` from the ends. -/
def Clear (T : Set 𝔐.N) (hT : T ∈ 𝔐.sets) (m : 𝔐.N) (a r : QCode 𝔐.N) : Prop :=
  ∃ n, lh (π₁ n) ≤ m ∧ (RCA₀.cantorCover T hT).left n + pwInv 2 m ≤ a - r ∧
    a + r + pwInv 2 m ≤ (RCA₀.cantorCover T hT).right n

/-- **Long bumps miss a clear interval**: if `[a - r, a + r]` is clear at `m` and `σ` in `T` is
longer than `m`, the midpoint of `C_σ` is at least `3⁻ᵏ`, `k = |σ|`, away from the interval.

Proof: as in `RCA₀.not_covers_cantorCover`. The interval lies in an interval `I` of the cover, which
is the middle third of some `C_τ`, or an interval around `C_τ` for some `τ` outside `T`, where
`|τ| ≤ m < k`. If `σ` extends `τ`, then `τ` is in `T`, so `I` is the middle third, and `C_σ` is in
the lower or upper third of `C_τ`. Otherwise `C_σ` is at distance at least `3⁻|τ|` from `C_τ`. In
both cases `C_σ` does not meet `I`. So its distance from `[a - r, a + r]` is at least `3⁻ᵐ`, which
is more than the width `3⁻ᵏ / 2` of the zone in which the bump falls. -/
private lemma Clear.mid_far (hbin : IsBinaryTree T) {m : 𝔐.N} {a r : QCode 𝔐.N}
    (h : Clear T hT m a r) (hr : 0 < r) {σ : 𝔐.N} (hσ : σ ∈ T) (hm : m < lh σ) :
    cantorMid σ + pwInv 2 (lh σ) ≤ a - r ∨ a + r ≤ cantorMid σ - pwInv 2 (lh σ) := by
  obtain ⟨n, hn, hl, hr'⟩ := h
  have hσb : Digits01 σ (lh σ) := (hbin.isBinarySeq hσ).2
  obtain ⟨τ, e, rfl⟩ : ∃ τ e, n = ⟪τ, e⟫ := ⟨π₁ n, π₂ n, (pair_unpair n).symm⟩
  rw [pi₁_pair] at hn
  have hτσ : lh τ < lh σ := hn.trans_lt hm
  have ht := pwInv_pos 2 (lh σ)
  have hj := pwInv_pos 2 (lh τ)
  have htm : 3 * pwInv 2 (lh σ) ≤ pwInv 2 m := by
    have h1 := pwInv_antitone (succ_le_iff_lt.2 hm)
    rw [RCA₀.pwInv_two_succ] at h1
    linarith
  have ht3 := RCA₀.pwInv_two_succ (lh τ)
  have h2 : QCode.ofV (2 : 𝔐.N) = 2 := map_ofNat _ 2
  -- If `σ` does not extend `τ`, the two intervals are apart.
  have apart (hτ : IsBinarySeq τ) (hag : ¬∀ i < lh τ, znth τ i = znth σ i) :
      dyad 2 σ (lh σ) + pwInv 2 (lh τ) ≤ dyad 2 τ (lh τ) ∨
        dyad 2 τ (lh τ) + 2 * pwInv 2 (lh τ) ≤ dyad 2 σ (lh σ) := by
    push Not at hag
    obtain ⟨i, hi, hne⟩ := hag
    rw [← h2]
    exact dyad_apart (d := 2) le_rfl hσb hτ.2 hτσ.le ⟨i, hi, hne.symm⟩
  unfold cantorMid
  by_cases hA : IsBinarySeq τ ∧ e = 0
  · obtain ⟨hτb, rfl⟩ := hA
    rw [RCA₀.cantorCover_left_mid hτb] at hl
    rw [RCA₀.cantorCover_right_mid hτb] at hr'
    by_cases hag : ∀ i < lh τ, znth τ i = znth σ i
    · rw [dyad_congr hag] at hl hr'
      rcases dyad_cases (d := 2) hσb hτσ with h | h <;> rw [ht3] at h <;> (try rw [h2] at h)
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    · rcases apart hτb hag with h | h
      · exact .inl (by linarith)
      · exact .inr (by linarith)
  by_cases hB : IsBinarySeq τ ∧ e = 1 ∧ τ ∉ T
  · obtain ⟨hτb, rfl, hτT⟩ := hB
    rw [RCA₀.cantorCover_left_enl hτb hτT] at hl
    rw [RCA₀.cantorCover_right_enl hτb hτT] at hr'
    have hag : ¬∀ i < lh τ, znth τ i = znth σ i := fun hag ↦ hτT
      (hbin.mem_of_subset hσ hτb.1 ((hτb.1.subset_iff (hbin.seq hσ)).2 ⟨hτσ.le, hag⟩))
    rcases apart hτb hag with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  obtain ⟨h0, h0'⟩ := RCA₀.cantorCover_empty (T := T) (hT := hT) hA hB
  rw [h0] at hl
  rw [h0'] at hr'
  linarith

/-- If `[a - r, a + r]` is clear at `m`, the bumps of the sequences in `T` longer than `m` are at
most `0` on it. -/
lemma Clear.bump_nonpos (hbin : IsBinaryTree T) {m : 𝔐.N} {a r : QCode 𝔐.N}
    (h : Clear T hT m a r) (hr : 0 < r) (c : Heights 𝔐) {σ : 𝔐.N} (hσ : σ ∈ T) (hm : m < lh σ)
    {x : RealQuot 𝔐} (hx : |x - RealQuot.ofQ a| ≤ RealQuot.ofQ r) : c.bump σ x ≤ 0 := by
  refine trapezoid_nonpos (c.ofQ_val_nonneg _) (ofQ_pw_pos _) ?_
  rw [← map_inv₀]
  change RealQuot.ofQ (pwInv 2 (lh σ)) ≤ _
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rcases h.mid_far hbin hr hσ hm with h | h
  · have h' := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 h
    rw [map_add, map_sub] at h'
    exact le_trans (by linarith) (le_abs_self _)
  · have h' := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 h
    rw [map_add, map_sub] at h'
    exact le_trans (by linarith) (neg_le_abs _)

/-- **Every point is in a clear interval**: if `T` is a binary tree without a path, every
`x ∈ [0, 1]` has a distance `δ > 0` and a number `m₀` such that every interval `[a - r, a + r]`
within `δ` of `x` is clear at every `m ≥ m₀`. Proof: since `T` has no path, `cantorCover T` covers
`[0, 1]`, so `x` lies in one of its open intervals. -/
lemma exists_clear (hnp : ¬∃ f ∈ 𝔐.funs, IsFunPath T f)
    (x : ModelReal 𝔐) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    ∃ δ : QCode 𝔐.N, 0 < δ ∧ ∃ m₀, ∀ m, m₀ ≤ m → ∀ a r : QCode 𝔐.N,
      |RealQuot.mk x - RealQuot.ofQ a| + RealQuot.ofQ r ≤ RealQuot.ofQ δ → Clear T hT m a r := by
  obtain ⟨n, h1, h2⟩ := RCA₀.cantorCover_covers hT hnp x hx₀ hx₁
  have h1' := RealQuot.mk_lt_mk.2 h1
  have h2' := RealQuot.mk_lt_mk.2 h2
  change RealQuot.ofQ _ < _ at h1'
  change _ < RealQuot.ofQ _ at h2'
  obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt (lt_min (sub_pos.2 h1') (sub_pos.2 h2'))
  obtain ⟨hk1, hk2⟩ := lt_min_iff.1 hk
  refine ⟨QCode.twoInvPow (k + 1), QCode.twoInvPow_pos _, max (k + 1) (lh (π₁ n)),
    fun m hm a r har ↦ ⟨n, (le_max_right _ _).trans hm, ?_, ?_⟩⟩
  all_goals
    have h3 := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 ((pwInv_two_le m).trans
      (QCode.twoInvPow_antitone ((le_max_left _ _).trans hm)))
    rw [RealQuot.ofQ_twoInvPow_succ] at har h3
    have h4 := abs_le.1 (le_refl |RealQuot.mk x - RealQuot.ofQ a|)
    refine RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.1 ?_
    simp only [map_add, map_sub]
    linarith [h4.1, h4.2]

end Clear

/-! ### Slope, height and comparison of bumps -/

namespace Heights

variable (c : Heights 𝔐)

/-- The bumps of sequences of length at most `m` have slope at most `c.slope m`. -/
lemma bump_le_add {σ m : 𝔐.N} (hm : lh σ ≤ m) (x y : RealQuot 𝔐) :
    c.bump σ x ≤ c.bump σ y + RealQuot.ofQ (c.slope m) * |x - y| := by
  have h1 := trapezoid_le_add (μ := RealQuot.ofQ (cantorMid σ)) (x := x) (y := y)
    (c.ofQ_val_nonneg (lh σ)) (ofQ_pw_pos (lh σ))
  refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))
  have h2 : 2 * c.val (lh σ) * QCode.ofV (pw 2 (lh σ)) ≤ c.slope m := by
    have h3 := pwInv_antitone hm
    have h4 : QCode.ofV (pw 2 (lh σ)) ≤ QCode.ofV (pw 2 m) :=
      (inv_le_inv₀ (pwQ_pos 2 m) (pwQ_pos 2 (lh σ))).1 h3
    have h5 := c.val_mono hm
    have h6 := c.val_nonneg m
    have h7 := pwQ_pos 2 (lh σ)
    unfold slope
    gcongr
  have h8 := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 h2
  rwa [map_mul, map_mul, map_ofNat] at h8

/-- The slope bound is nonnegative. -/
lemma slope_nonneg (m : 𝔐.N) : 0 ≤ c.slope m := by
  have := c.val_nonneg m
  have := pwQ_pos 2 m
  unfold slope
  positivity

/-- The bump of `σ` is at most its height `c_|σ|`. -/
lemma bump_le (σ : 𝔐.N) (x : RealQuot 𝔐) : c.bump σ x ≤ RealQuot.ofQ (c.val (lh σ)) :=
  trapezoid_le (c.ofQ_val_nonneg _) (ofQ_pw_pos _)

/-- The bump of the empty sequence is `0`, because `c₀ = 0`. -/
lemma bump_empty (x : RealQuot 𝔐) : c.bump ∅ x = 0 := by
  have h : c.val (lh ∅) = 0 := by
    rw [lh_empty]
    exact c.zero
  rw [bump, trapezoid, h, map_zero, zero_mul]

/-- The bump of `σ` at the midpoint of `C_σ` is its height `c_|σ|`. -/
lemma bump_mid (σ : 𝔐.N) :
    c.bump σ (RealQuot.ofQ (cantorMid σ)) = RealQuot.ofQ (c.val (lh σ)) := by
  have := inv_pos.2 (ofQ_pw_pos (𝔐 := 𝔐) (lh σ))
  exact trapezoid_eq (by rw [_root_.sub_self, abs_zero]; positivity)

/-- **Longer sequences add little**: if `σ` extends `τ`, the bump of `σ` exceeds the bump of `τ` by
at most `c_|σ| - c_|τ|`. Proof: `C_σ` is inside `C_τ`, and the bump of `σ` falls more steeply. -/
lemma bump_le_bump_add {σ τ : 𝔐.N} (hσ : IsBinarySeq σ) (hτ : Seq τ)
    (h : τ ⊆ σ) (x : RealQuot 𝔐) :
    c.bump σ x ≤ c.bump τ x + (RealQuot.ofQ (c.val (lh σ)) - RealQuot.ofQ (c.val (lh τ))) := by
  obtain ⟨hl, hz⟩ := (hτ.subset_iff hσ.1).1 h
  have h1 := dyad_nested (d := 2) hσ.2 hl le_rfl
  rw [← dyad_congr hz] at h1
  have h2 := inv_anti₀ (pwInv_pos 2 (lh σ)) (pwInv_antitone hl)
  rw [pwInv, pwInv, inv_inv, inv_inv] at h2
  refine trapezoid_le_of_nested (c.ofQ_val_nonneg _) (RealQuot.ofQ_le_ofQ.2 (c.val_mono hl))
    (ofQ_pw_pos _) (RealQuot.ofQ_le_ofQ.2 h2) ?_
  have h3 : |cantorMid σ - cantorMid τ| ≤ pwInv 2 (lh τ) / 2 - pwInv 2 (lh σ) / 2 := by
    unfold cantorMid
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h4 := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 h3
  simpa only [pwInv, map_sub, RealQuot.ofQ_abs, map_div₀, map_inv₀, map_ofNat] using h4

end Heights

end ReverseMath
