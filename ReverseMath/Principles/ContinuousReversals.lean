module

public import ReverseMath.Principles.BumpFunction
public import ReverseMath.Principles.ContinuousFunctions
import ReverseMath.Principles.RangeSeries
import ReverseMath.Principles.WKL
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous functions on `[0, 1]` and weak König's lemma

Over [`RCA₀`](##ReverseMath.RCA₀), weak König's lemma ([`WKL`](##ReverseMath.WKL)) is equivalent to
each of four classical theorems about continuous functions `F : [0, 1] → ℝ` ([Simpson2009], Theorem
IV.2.3):

* every `F` is uniformly continuous;
* every `F` is bounded;
* every bounded, uniformly continuous `F` has a supremum;
* every bounded, uniformly continuous `F` that has a supremum attains it.

Two further equivalents are that every `F` has a maximum, and that every continuous function on a
compact metric space has a modulus of uniform continuity.

[`Principles.ContinuousFunctions`](##ReverseMath.Principles.ContinuousFunctions) proves these
theorems from `WKL`. This file proves the reversals: each theorem proves `WKL`. If `WKL` fails,
there is an infinite binary tree `T` without a path. From `T` and rationals `0 = c₀ ≤ c₁ ≤ …`,
called heights, [`Principles.BumpFunction`](##ReverseMath.Principles.BumpFunction) builds a
continuous function on `[0, 1]` that is at least `cₙ` somewhere, for every `n`, while each single
value is at most some `cₙ`. Three choices of `c` refute the theorems:

| `cₙ` | The function |
| --- | --- |
| `n` | is unbounded, so it has no maximum and is not uniformly continuous |
| `1 - 2⁻ⁿ` | is uniformly continuous and has the supremum `1`, but does not attain it |
| `∑_{i < n} 2^(-f i)` | is bounded and uniformly continuous; a supremum gives the range of `f` |

In the last row, `f` is any injective function of the model. If suprema exist, then the range of
every such `f` is a set of the model. This is equivalent to arithmetical comprehension
([`ACA`](##ReverseMath.ACA)), which proves `WKL`, against the assumption that `WKL` fails.

## Main results

* `RCA₀.unitUniformContinuity_iff_wkl`, `RCA₀.unitBoundedness_iff_wkl`,
  `RCA₀.unitSupremum_iff_wkl`, `RCA₀.unitSupremumAttained_iff_wkl`: [Simpson2009], Theorem IV.2.3.
* `RCA₀.unitMaximum_iff_wkl`, `RCA₀.compactModulus_iff_wkl`: the maximum principle for `[0, 1]`, and
  moduli of uniform continuity on compact spaces.
* `wkl₀_iff_unitBoundedness` and its siblings: `WKL₀` is `RCA₀` plus any of these statements.

## Implementation notes

* [Simpson2009] refutes the theorems with a different function, for the same choices of `c`;
  [`IsBumpFun`](##ReverseMath.IsBumpFun) compares the two.

## References

* [Simpson2009], §IV.2
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open MetricCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### Three sequences of heights -/

/-- The heights `cₙ = n`. -/
private noncomputable def natHeights (𝔐 : Model.{u}) [RCA₀ 𝔐] : Heights 𝔐 where
  seq n := qOfZ (zNat n)
  valid _ := qValid_qOfZ _
  mem_funs := RCA₀.fun_mem
  zero := by rw [QCode.mk_qOfZ_zNat, map_zero]
  mono n m h := by
    rw [QCode.mk_qOfZ_zNat, QCode.mk_qOfZ_zNat]
    exact QCode.ofV_le_ofV.2 h

private lemma natHeights_val (n : 𝔐.N) : (natHeights 𝔐).val n = QCode.ofV n := QCode.mk_qOfZ_zNat n

private lemma mk_one_sub (n : 𝔐.N) : QCode.mk (qSub (qOfZ (zNat 1)) (qInvPow2 n))
    (qValid_qSub (qValid_qOfZ _) (qValid_qInvPow2 n)) = 1 - QCode.twoInvPow n := by
  rw [QCode.mk_qSub (qValid_qOfZ _) (qValid_qInvPow2 n), QCode.mk_qOfZ_zNat, map_one]
  rfl

/-- The heights `cₙ = 1 - 2⁻ⁿ`. -/
private noncomputable def oneHeights (𝔐 : Model.{u}) [RCA₀ 𝔐] : Heights 𝔐 where
  seq n := qSub (qOfZ (zNat 1)) (qInvPow2 n)
  valid n := qValid_qSub (qValid_qOfZ _) (qValid_qInvPow2 n)
  mem_funs := RCA₀.fun_mem
  zero := by rw [mk_one_sub, QCode.twoInvPow_zero, _root_.sub_self]
  mono n m h := by
    rw [mk_one_sub, mk_one_sub]
    linarith [QCode.twoInvPow_antitone h]

private lemma oneHeights_val (n : 𝔐.N) : (oneHeights 𝔐).val n = 1 - QCode.twoInvPow n :=
  mk_one_sub n

namespace RCA₀

/-! ### The reversals -/

/-- To prove `WKL`, one may assume an infinite binary tree without a path, because there is one if
`WKL` fails. -/
private lemma wkl_of_no_tree (H : ∀ T ∈ 𝔐.sets, IsBinaryTree T → IsInfinite T →
    (¬∃ f ∈ 𝔐.funs, IsFunPath T f) → WKL 𝔐) : WKL 𝔐 := by
  by_contra hW
  refine hW (wkl_iff_wklFun.2 fun T hT hbin hinf ↦ ?_)
  by_contra hnp
  exact hW (H T hT hbin hinf hnp)

/-- **Boundedness gives `WKL`**: if `WKL` fails, the function with the heights `cₙ = n` is at least
`n` somewhere, for every `n`, so it is unbounded. -/
theorem wkl_of_unitBoundedness (h : UnitBoundedness 𝔐) : WKL 𝔐 := by
  refine wkl_of_no_tree fun T hT hbin hinf hnp ↦ ?_
  obtain ⟨F, hF⟩ := exists_isBumpFun hT hbin hinf hnp (natHeights 𝔐)
  obtain ⟨b, hb⟩ := ContFun.isBounded_iff.1 (h F)
  obtain ⟨x, hx⟩ := hF.exists_le_re hbin hinf (b + 1)
  have h1 := (le_abs_self _).trans (hb x)
  rw [natHeights_val, map_add, map_one, map_add, map_one] at hx
  rw [RealQuot.ofV_apply] at h1
  linarith

/-- **Uniform continuity gives `WKL`**: since `[0, 1]` is compact, uniformly continuous functions on
it are bounded, and boundedness gives `WKL`. -/
theorem wkl_of_unitUniformContinuity (h : UnitUniformContinuity 𝔐) : WKL 𝔐 :=
  wkl_of_unitBoundedness fun F ↦ (h F).isBounded isCompact_unitInterval

/-- **The maximum principle gives `WKL`**: if `WKL` fails, take the function with the heights
`cₙ = n`. Its maximum would be at most some `m`, but the function is at least `m + 1` somewhere. -/
theorem wkl_of_unitMaximum (h : UnitMaximum 𝔐) : WKL 𝔐 := by
  refine wkl_of_no_tree fun T hT hbin hinf hnp ↦ ?_
  obtain ⟨F, hF⟩ := exists_isBumpFun hT hbin hinf hnp (natHeights 𝔐)
  obtain ⟨x, hx⟩ := h F
  obtain ⟨m, hm⟩ := hF.exists_re_le hT hbin hnp x
  obtain ⟨y, hy⟩ := hF.exists_le_re hbin hinf (m + 1)
  have h1 := RealQuot.mk_le_mk.2 (hx y)
  rw [natHeights_val] at hm
  rw [natHeights_val, map_add, map_one, map_add, map_one] at hy
  linarith

/-- If all heights are at most `2`, the function with these bumps is bounded. -/
private lemma isBounded_of_isBumpFun {T : Set 𝔐.N} {c : Heights 𝔐}
    {F : ContFun (unitInterval 𝔐) (real 𝔐)} (hF : IsBumpFun T c F) (hbin : IsBinaryTree T)
    (hinf : IsInfinite T) (hc : ∀ n, c.val n ≤ 2) : F.IsBounded := by
  refine ContFun.isBounded_iff.2 ⟨2, fun x ↦ ?_⟩
  rw [abs_of_nonneg (hF.re_nonneg hbin hinf x), RealQuot.ofV_apply, map_ofNat]
  exact hF.re_le (fun n ↦ RealQuot.ofQ_le_ofQ.2 (hc n)) x

/-- **Attained suprema give `WKL`**: if `WKL` fails, take the function with the heights
`cₙ = 1 - 2⁻ⁿ`. It has the supremum `1`, but every value is at most some `cₘ < 1`. -/
theorem wkl_of_unitSupremumAttained (h : UnitSupremumAttained 𝔐) : WKL 𝔐 := by
  refine wkl_of_no_tree fun T hT hbin hinf hnp ↦ ?_
  obtain ⟨F, hF⟩ := exists_isBumpFun hT hbin hinf hnp (oneHeights 𝔐)
  have hval (n : 𝔐.N) : RealQuot.ofQ ((oneHeights 𝔐).val n) =
      1 - RealQuot.ofQ (QCode.twoInvPow n) := by
    rw [oneHeights_val, map_sub, map_one]
  have e1 : RealQuot.mk (1 : ModelReal 𝔐) = 1 := map_one RealQuot.ofQ
  have hsup : F.IsSup 1 := by
    refine ⟨fun x ↦ RealQuot.mk_le_mk.1 (hF.re_le (fun n ↦ ?_) x),
      fun b hb ↦ RealQuot.mk_le_mk.1 ?_⟩
    · rw [hval, e1]
      linarith [RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) n]
    · rw [e1]
      refine RealQuot.le_of_forall_mul_twoInvPow (c := 1) zero_le_one 0 fun n _ ↦ ?_
      obtain ⟨x, hx⟩ := hF.exists_le_re hbin hinf n
      rw [hval] at hx
      linarith [RealQuot.mk_le_mk.2 (hb x)]
  obtain ⟨x, hx⟩ := h F
    (isBounded_of_isBumpFun hF hbin hinf fun n ↦ by
      rw [oneHeights_val]
      linarith [QCode.twoInvPow_pos n])
    (hF.uniformlyContinuous hbin fun k ↦ ⟨k, fun n _ ↦ by
      rw [oneHeights_val, oneHeights_val]
      linarith [QCode.twoInvPow_pos n]⟩) 1 hsup
  obtain ⟨m, hm⟩ := hF.exists_re_le hT hbin hnp x
  rw [RealQuot.mk_eq_mk.2 hx, e1, hval] at hm
  linarith [RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) m]

/-- **Suprema give ranges**: if `T` is an infinite binary tree without a path, and bounded,
uniformly continuous functions on `[0, 1]` have suprema, then the range of every injection `f`
exists. Proof: take the function whose heights are the partial sums `cₙ = ∑_{i < n} 2^(-f i)`. Its
supremum is the limit of the sequence `c`, and this limit gives the range of `f`
(`range_mem_of_converges`). -/
private lemma rangeInj_of_unitSupremum (h : UnitSupremum 𝔐) {T : Set 𝔐.N} (hT : T ∈ 𝔐.sets)
    (hbin : IsBinaryTree T) (hinf : IsInfinite T) (hnp : ¬∃ f ∈ 𝔐.funs, IsFunPath T f) :
    RangeInj 𝔐 := by
  intro f hf hinj
  obtain ⟨cf, hcf, hv, h0, hstep, h2, hmono, htail⟩ := exists_partialSums hf hinj
  let c : Heights 𝔐 := ⟨cf, hv, hcf, h0, fun n m hnm ↦ by
    obtain ⟨i, rfl⟩ := le_iff_exists_add.1 hnm
    exact hmono n i⟩
  have hc (k : 𝔐.N) : ∃ N, ∀ n, N ≤ n → c.val n ≤ c.val N + QCode.twoInvPow k := by
    obtain ⟨N, hN⟩ := htail (k + 1)
    refine ⟨N, fun n hn ↦ (hN n hn).trans_eq ?_⟩
    rw [QCode.twoInvPow_succ]
    change c.val N + _ = _
    ring
  obtain ⟨F, hF⟩ := exists_isBumpFun hT hbin hinf hnp c
  obtain ⟨s, hs⟩ := h F (isBounded_of_isBumpFun hF hbin hinf h2) (hF.uniformlyContinuous hbin hc)
  refine range_mem_of_converges hf hcf hv hstep s fun k ↦ ?_
  obtain ⟨N, hN⟩ := hc k
  refine ⟨N, fun n hn ↦ RealQuot.distLe_iff.2 ?_⟩
  have e : RealQuot.mk ((RealSeq.ofRat cf hcf hv).row n) = RealQuot.ofQ (c.val n) :=
    RealQuot.mk_eq_of fun m ↦ by
      rw [RealSeq.row_val, RealSeq.val_ofRat, ModelReal.val_ofQ]
      change |c.val n - c.val n| ≤ _
      rw [_root_.sub_self, abs_zero]
      exact mul_nonneg zero_le_two (QCode.twoInvPow_pos m).le
  -- `cₙ ≤ s`, because the function is at least `cₙ` somewhere.
  obtain ⟨x, hx⟩ := hF.exists_le_re hbin hinf n
  have h3 := hx.trans (RealQuot.mk_le_mk.2 (hs.1 x))
  -- `s ≤ c_N + 2⁻ᵏ`, because all values are below this number.
  have h4 : s ≤ ModelReal.ofQ (c.val N + QCode.twoInvPow k) := hs.2 _ fun y ↦
    RealQuot.mk_le_mk.1 (hF.re_le (fun m ↦ RealQuot.ofQ_le_ofQ.2 (by
      rcases le_total N m with hm | hm
      · exact hN m hm
      · linarith [c.val_mono hm, QCode.twoInvPow_pos k])) y)
  have h4' := RealQuot.mk_le_mk.2 h4
  change _ ≤ RealQuot.ofQ _ at h4'
  rw [map_add] at h4'
  have h5 := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 (c.val_mono hn)
  rw [e, abs_le]
  constructor <;> linarith [RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) k]

/-- **Suprema give `WKL`**: if `WKL` fails, then suprema give the range of every injection, and so
arithmetical comprehension, which proves `WKL`. -/
theorem wkl_of_unitSupremum (h : UnitSupremum 𝔐) : WKL 𝔐 :=
  wkl_of_no_tree fun _ hT hbin hinf hnp ↦
    have : ACA₀ 𝔐 := (aca₀_iff 𝔐).2
      ⟨inferInstance, aca_iff_rangeInj.2 (rangeInj_of_unitSupremum h hT hbin hinf hnp)⟩
    ACA₀.wkl

/-! ### The equivalences -/

/-- Over `RCA₀`, `WKL` is equivalent to the existence of a modulus of uniform continuity for every
continuous function on a compact metric space ([Simpson2009], Theorems IV.2.2 and IV.2.3). -/
theorem compactModulus_iff_wkl : CompactModulus 𝔐 ↔ WKL 𝔐 :=
  ⟨fun h ↦ wkl_of_unitUniformContinuity fun F ↦
    (h _ _ isCompact_unitInterval F).uniformlyContinuous, compactModulus_of_wkl⟩

/-- Over `RCA₀`, `WKL` is equivalent to the uniform continuity of every continuous function
`[0, 1] → ℝ` ([Simpson2009], Theorem IV.2.3). -/
theorem unitUniformContinuity_iff_wkl : UnitUniformContinuity 𝔐 ↔ WKL 𝔐 :=
  ⟨wkl_of_unitUniformContinuity, fun hW F ↦
    (compactModulus_of_wkl hW _ _ isCompact_unitInterval F).uniformlyContinuous⟩

/-- Over `RCA₀`, `WKL` is equivalent to the boundedness of every continuous function `[0, 1] → ℝ`
([Simpson2009], Theorem IV.2.3). -/
theorem unitBoundedness_iff_wkl : UnitBoundedness 𝔐 ↔ WKL 𝔐 :=
  ⟨wkl_of_unitBoundedness, fun hW F ↦
    (unitUniformContinuity_iff_wkl.2 hW F).isBounded isCompact_unitInterval⟩

/-- Over `RCA₀`, `WKL` is equivalent to the existence of the supremum of every bounded, uniformly
continuous function `[0, 1] → ℝ` ([Simpson2009], Theorem IV.2.3). -/
theorem unitSupremum_iff_wkl : UnitSupremum 𝔐 ↔ WKL 𝔐 :=
  ⟨wkl_of_unitSupremum, fun hW F _ _ ↦
    (compactModulus_of_wkl hW _ _ isCompact_unitInterval F).exists_isSup isCompact_unitInterval⟩

/-- Over `RCA₀`, `WKL` is equivalent to the statement that every bounded, uniformly continuous
function `[0, 1] → ℝ` with a supremum attains it ([Simpson2009], Theorem IV.2.3). -/
theorem unitSupremumAttained_iff_wkl : UnitSupremumAttained 𝔐 ↔ WKL 𝔐 :=
  ⟨wkl_of_unitSupremumAttained, fun hW F _ _ _ hs ↦
    exists_rEq_of_isSup_of_wkl hW isCompact_unitInterval F hs⟩

/-- Over `RCA₀`, `WKL` is equivalent to the maximum principle: every continuous function
`[0, 1] → ℝ` has a maximum. -/
theorem unitMaximum_iff_wkl : UnitMaximum 𝔐 ↔ WKL 𝔐 :=
  ⟨wkl_of_unitMaximum, fun hW F ↦ exists_max_of_wkl hW isCompact_unitInterval F⟩

end RCA₀

section Theories

variable (𝔐 : Model.{u})

/-- `WKL₀` is `RCA₀` plus a modulus of uniform continuity for every continuous function on a compact
metric space. -/
theorem wkl₀_iff_compactModulus : WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, CompactModulus 𝔐 := by
  rw [wkl₀_iff]
  exact exists_congr fun _ ↦ RCA₀.compactModulus_iff_wkl.symm

/-- `WKL₀` is `RCA₀` plus the uniform continuity of every continuous function `[0, 1] → ℝ`. -/
theorem wkl₀_iff_unitUniformContinuity : WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, UnitUniformContinuity 𝔐 := by
  rw [wkl₀_iff]
  exact exists_congr fun _ ↦ RCA₀.unitUniformContinuity_iff_wkl.symm

/-- `WKL₀` is `RCA₀` plus the boundedness of every continuous function `[0, 1] → ℝ`. -/
theorem wkl₀_iff_unitBoundedness : WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, UnitBoundedness 𝔐 := by
  rw [wkl₀_iff]
  exact exists_congr fun _ ↦ RCA₀.unitBoundedness_iff_wkl.symm

/-- `WKL₀` is `RCA₀` plus the existence of suprema of bounded, uniformly continuous functions
`[0, 1] → ℝ`. -/
theorem wkl₀_iff_unitSupremum : WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, UnitSupremum 𝔐 := by
  rw [wkl₀_iff]
  exact exists_congr fun _ ↦ RCA₀.unitSupremum_iff_wkl.symm

/-- `WKL₀` is `RCA₀` plus the statement that bounded, uniformly continuous functions `[0, 1] → ℝ`
attain their suprema. -/
theorem wkl₀_iff_unitSupremumAttained : WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, UnitSupremumAttained 𝔐 := by
  rw [wkl₀_iff]
  exact exists_congr fun _ ↦ RCA₀.unitSupremumAttained_iff_wkl.symm

/-- `WKL₀` is `RCA₀` plus the maximum principle for continuous functions `[0, 1] → ℝ`. -/
theorem wkl₀_iff_unitMaximum : WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, UnitMaximum 𝔐 := by
  rw [wkl₀_iff]
  exact exists_congr fun _ ↦ RCA₀.unitMaximum_iff_wkl.symm

end Theories

end ReverseMath
