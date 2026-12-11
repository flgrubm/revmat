module

public import ReverseMath.Numbers.SlowRealQuot
public import ReverseMath.Principles.Analysis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reals with and without a rate

The library has two notions of real number: Cauchy sequences of rationals with the rate `2⁻ᵏ`
([`Numbers.Real`](##ReverseMath.Numbers.Real)), and Cauchy sequences without a rate
([`Numbers.SlowReal`](##ReverseMath.Numbers.SlowReal)). This file compares them. Over
[`RCA₀`](##ReverseMath.RCA₀) every real with a rate is a real without one, and this respects the
order and the operations. The converse, that every real without a rate is equal to one with a rate,
is equivalent to arithmetical comprehension ([FreundPischkeUftring2026], Remark 2.2). So over
`RCA₀` a theorem about one kind of real need not hold for the other kind.

## Main definitions

* `ModelReal.toSlow x`: the real `x` without its rate, the same sequence of rationals.
* `SlowRealRate 𝔐`: every real of `𝔐` without a rate is equal to some `y.toSlow`.

## Main results

* `RCA₀.slowRealRate_iff_aca`: `SlowRealRate` is equivalent to [`ACA`](##ReverseMath.ACA).
* `ModelReal.toSlow_le_toSlow`, `toSlow_rEq_toSlow`, `toSlow_add`, `toSlow_neg`, `toSlow_mul`:
  `toSlow` preserves and reflects the order and respects the operations.

## Implementation notes

* Both directions go through [`CauchyComplete`](##ReverseMath.CauchyComplete), the completeness of
  the reals **with** a rate, which is equivalent to `ACA`.
* **`ACA → SlowRealRate`.** The rationals of a real without a rate are a Cauchy sequence of constant
  reals. Its limit is an equal real with a rate.
* **`SlowRealRate → ACA`.** The rationals `x_(n,n)` of a Cauchy sequence of reals with a rate form a
  Cauchy sequence, that is, a real without a rate. An equal real with a rate is the limit of the
  sequence.

## References

* [FreundPischkeUftring2026]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

namespace ModelReal

/-! ### Forgetting the rate -/

/-- A real with the rate `2⁻ᵏ` as a real without a rate: the same sequence of rationals. -/
def toSlow (x : ModelReal 𝔐) : SlowReal 𝔐 where
  seq := x.seq
  valid := x.valid
  mem_funs := x.mem_funs
  cauchy ε hε := by
    obtain ⟨N, hN⟩ := QCode.exists_twoInvPow_lt (show 0 < ε / 2 by positivity)
    refine ⟨N, fun i j hi hj ↦ ?_⟩
    have h₁ := abs_le.1 (x.abs_sub_le hi)
    have h₂ := abs_le.1 (x.abs_sub_le hj)
    change |x.val i - x.val j| < ε
    exact abs_lt.2 ⟨by linarith [h₁.1, h₁.2, h₂.1, h₂.2], by linarith [h₁.1, h₁.2, h₂.1, h₂.2]⟩

/-- `toSlow` keeps the rationals. -/
@[simp] lemma val_toSlow (x : ModelReal 𝔐) (k : 𝔐.N) : x.toSlow.val k = x.val k := rfl

/-- Forgetting the rate preserves and reflects equality of reals. -/
lemma toSlow_rEq_toSlow {x y : ModelReal 𝔐} : SlowReal.REq x.toSlow y.toSlow ↔ REq x y :=
  SlowReal.rEq_iff_near.trans (rEq_iff_near x y).symm

/-- Forgetting the rate preserves and reflects the order. -/
lemma toSlow_le_toSlow {x y : ModelReal 𝔐} : x.toSlow ≤ y.toSlow ↔ x ≤ y := by
  have key {x y : ModelReal 𝔐} (h : x ≤ y) : x.toSlow ≤ y.toSlow := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := QCode.exists_forall_mul_twoInvPow_lt (c := 2) (by norm_num) hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have := le_iff_leAdd.1 h n
    rw [val_toSlow, val_toSlow]
    linarith [hN n hn]
  refine ⟨fun h ↦ ?_, key⟩
  rcases ModelReal.le_total x y with h' | h'
  · exact h'
  · exact le_of_rEq (toSlow_rEq_toSlow.1 ⟨h, key h'⟩)

/-- Forgetting the rate respects sums. -/
lemma toSlow_add (x y : ModelReal 𝔐) : SlowReal.REq (x + y).toSlow (x.toSlow + y.toSlow) :=
  SlowReal.rEq_iff_near.2 (near_add x y)

/-- Forgetting the rate respects negatives. -/
lemma toSlow_neg (x : ModelReal 𝔐) : SlowReal.REq (-x).toSlow (-x.toSlow) :=
  SlowReal.rEq_iff_near.2 (near_neg x)

/-- Forgetting the rate respects products. -/
lemma toSlow_mul (x y : ModelReal 𝔐) : SlowReal.REq (x * y).toSlow (x.toSlow * y.toSlow) :=
  SlowReal.rEq_iff_near.2 (near_mul x y)

end ModelReal

/-! ### Finding a rate -/

variable (𝔐) in
/-- Every real without a rate is equal to a real with the rate `2⁻ᵏ`. -/
def SlowRealRate : Prop := ∀ x : SlowReal 𝔐, ∃ y : ModelReal 𝔐, SlowReal.REq x y.toSlow

namespace RCA₀

/-- `ACA` implies that every real without a rate is equal to one with a rate: its rationals, as
constant reals, are a Cauchy sequence of reals with a rate, which has a limit with a rate by
[`CauchyComplete`](##ReverseMath.CauchyComplete). -/
theorem slowRealRate_of_aca (hA : ACA 𝔐) : SlowRealRate 𝔐 := by
  intro x
  obtain ⟨y, hy⟩ := cauchyComplete_of_aca hA (RealSeq.ofRat x.seq x.mem_funs x.valid) fun k ↦ by
    obtain ⟨N, hN⟩ := x.cauchy_val _ (QCode.twoInvPow_pos k)
    refine ⟨N, fun n n' hn hn' m ↦ ?_⟩
    rw [RealSeq.row_val, RealSeq.row_val, RealSeq.val_ofRat, RealSeq.val_ofRat]
    have h : |x.val n - x.val n'| < _ := hN n n' hn hn'
    have := QCode.twoInvPow_pos m
    exact h.le.trans (by linarith)
  refine ⟨y, SlowReal.rEq_iff_near.2 fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := QCode.exists_twoInvPow_lt (show 0 < ε / 2 by positivity)
  obtain ⟨N, hN⟩ := hy k
  obtain ⟨M, hM⟩ := QCode.exists_forall_mul_twoInvPow_lt (c := 2) (by norm_num)
    (show 0 < ε / 2 by positivity)
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have h₁ := hN n ((le_max_left _ _).trans hn) n
  rw [RealSeq.row_val, RealSeq.val_ofRat] at h₁
  change |x.val n - y.val n| ≤ _ at h₁
  rw [ModelReal.val_toSlow]
  linarith [hM n ((le_max_right _ _).trans hn)]

/-- If every real without a rate is equal to one with a rate, then every Cauchy sequence `x` of
reals with a rate converges to a real with a rate: the rationals `x_(n,n)` form a real without a
rate, and an equal real with a rate is the limit. -/
theorem cauchyComplete_of_slowRealRate (h : SlowRealRate 𝔐) : CauchyComplete 𝔐 := by
  intro x hx
  have hclose {k N n j : 𝔐.N} (hN : ∀ n n', N ≤ n → N ≤ n' →
      (x.row n).DistLe (x.row n') (QCode.twoInvPow k)) (hn : N ≤ n) (hj : N ≤ j) :
      |x.val n j - x.val j j| ≤ QCode.twoInvPow k + 2 * QCode.twoInvPow j := hN n j hn hj j
  let z : SlowReal 𝔐 :=
    { seq := fun n ↦ x.seq ⟪n, n⟫
      valid := fun n ↦ x.valid n n
      mem_funs := by
        have := x.mem_funs
        exact fun_mem
      cauchy := fun ε hε ↦ by
        obtain ⟨k, hk⟩ := QCode.exists_twoInvPow_lt (show 0 < ε / 4 by positivity)
        obtain ⟨N, hN⟩ := hx k
        obtain ⟨M, hM⟩ := QCode.exists_forall_mul_twoInvPow_lt (c := 3) (by norm_num)
          (show 0 < ε / 4 by positivity)
        have key {i j : 𝔐.N} (hi : max N M ≤ i) (hij : i ≤ j) :
            |x.val i i - x.val j j| < ε := by
          have hNi := (le_max_left _ _).trans hi
          have h₁ := abs_le.1 (hclose hN hNi (hNi.trans hij))
          have h₂ := abs_le.1 (x.abs_sub_le i hij)
          have h₃ := hM i ((le_max_right _ _).trans hi)
          have h₄ := hM j ((le_max_right _ _).trans (hi.trans hij))
          have h₅ := QCode.twoInvPow_pos i
          have h₆ := QCode.twoInvPow_pos j
          exact abs_lt.2 ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
        refine ⟨max N M, fun i j hi hj ↦ ?_⟩
        change |x.val i i - x.val j j| < ε
        rcases le_total i j with hij | hij
        · exact key hi hij
        · rw [abs_sub_comm]
          exact key hj hij }
  obtain ⟨y, hy⟩ := h z
  refine ⟨y, fun k ↦ ?_⟩
  obtain ⟨N, hN⟩ := hx (k + 1)
  obtain ⟨M, hM⟩ := SlowReal.rEq_iff_near.1 hy _ (QCode.twoInvPow_pos (k + 1))
  refine ⟨N, fun n hn ↦ ModelReal.DistLe.of_eventually (c := 2) (by norm_num) (max N M)
    fun j hj ↦ ?_⟩
  have h₁ := hclose hN hn ((le_max_left _ _).trans hj)
  have h₂ : |x.val j j - y.val j| < _ := hM j ((le_max_right _ _).trans hj)
  rw [QCode.twoInvPow_succ] at h₁ h₂
  calc |x.val n j - y.val j| = |(x.val n j - x.val j j) + (x.val j j - y.val j)| := by ring_nf
    _ ≤ |x.val n j - x.val j j| + |x.val j j - y.val j| := abs_add_le _ _
    _ ≤ QCode.twoInvPow k + 2 * QCode.twoInvPow j := by linarith

/-- **Finding a rate takes arithmetical comprehension** ([FreundPischkeUftring2026], Remark 2.2):
over `RCA₀`, every real without a rate is equal to one with the rate `2⁻ᵏ` iff
[`ACA`](##ReverseMath.ACA) holds. -/
theorem slowRealRate_iff_aca : SlowRealRate 𝔐 ↔ ACA 𝔐 :=
  ⟨fun h ↦ cauchyComplete_iff_aca.1 (cauchyComplete_of_slowRealRate h), slowRealRate_of_aca⟩

end RCA₀

end ReverseMath
