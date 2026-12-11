module

public import ReverseMath.Algebra.Rational
public import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Tactic.LinearCombination

/-!
# The ring of Gaussian integers

The Gaussian integers are the numbers `x + y i` with integers `x`, `y` and `i² = -1`. This file
defines them as a coded ring in a model of [`RCA₀`](##ReverseMath.RCA₀). The reversal for orderings
of formally real fields
([`Principles.RealFieldReversal`](##ReverseMath.Principles.RealFieldReversal)) uses polynomials with
Gaussian integers as coefficients.

## Main definitions

* `gaussRing 𝔐`: the coded ring.
* `gaussRingEquiv`: its isomorphism to Mathlib's `QuadraticAlgebra (intRing 𝔐).Elem (-1) 0`, the
  pairs of integers with the multiplication of the Gaussian integers.
* `Gauss.re`, `Gauss.im`, `Gauss.I`: real part, imaginary part and the element `i`.

## Main results

* `eq_zero_of_intRing_sum_sq_eq_zero`: a sum of squares of integers is `0` only if all the integers
  are `0`. The length of the sum is any number of the model.
* `gaussRing 𝔐` is an integral domain.

## Implementation notes

* `gaussRing` is irreducible, like [`intRing`](##ReverseMath.intRing): Lean does not unfold its
  definition, which would make type checking slow.

## References

* [Simpson2009], §IV.4
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {k : ℕ}

/-! ### Sums of squares of integers -/

/-- The sum of two squares of integers is `0` only if both integers are `0`. -/
lemma intRing_sq_add_sq_eq_zero {a b : (intRing 𝔐).Elem} (h : a * a + b * b = 0) :
    a = 0 ∧ b = 0 := by
  have h' := congrArg (intRingEquiv 𝔐) h
  rw [map_add, map_mul, map_mul, map_zero, mul_self_add_mul_self_eq_zero] at h'
  exact h'.imp (map_eq_zero_iff _ (intRingEquiv 𝔐).injective).1
    (map_eq_zero_iff _ (intRingEquiv 𝔐).injective).1

/-- Every square of an integer is a natural number of the model. -/
private lemma exists_intOf_eq_mul_self (a : (intRing 𝔐).Elem) : ∃ n, a * a = intOf n := by
  obtain ⟨n, hn⟩ : ∃ n, intRingEquiv 𝔐 (a * a) = .ofV n := by
    rw [map_mul]
    obtain ⟨n, hn⟩ := ZCode.le_def.1 (mul_self_nonneg (intRingEquiv 𝔐 a))
    exact ⟨n, by rw [← hn, _root_.zero_add]⟩
  exact ⟨n, (intRingEquiv 𝔐).injective (by rw [hn, intRingEquiv_intOf])⟩

/-- A sum of squares of integers is `0` only if all the integers are `0`. The length `n` of the sum
may be nonstandard, so the proof is by induction in the model: the sum is a natural number `s` of
the model, and if `s = 0`, all the integers are `0`. -/
theorem eq_zero_of_intRing_sum_sq_eq_zero {a : 𝔐.N → (intRing 𝔐).Elem} {n : 𝔐.N}
    (h : (intRing 𝔐).sum (fun i ↦ a i * a i) n = 0)
    (ha : Model.DefinableFn (k := 1) fun v ↦ (a (v 0)).code := by rm_definability) :
    ∀ i < n, a i = 0 := by
  have hadd (m l : 𝔐.N) : (intOf (m + l) : (intRing 𝔐).Elem) = intOf m + intOf l :=
    (intRingEquiv 𝔐).injective (by simp)
  have h0 : (intOf 0 : (intRing 𝔐).Elem) = 0 := (intRingEquiv 𝔐).injective (by simp)
  have hinj {m l : 𝔐.N} (h : (intOf m : (intRing 𝔐).Elem) = intOf l) : m = l := by
    simpa using congrArg (intRingEquiv 𝔐) h
  obtain ⟨s, hs, hs0⟩ := RCA₀.induction (P := fun n ↦ ∃ s,
    (intRing 𝔐).sum (fun i ↦ a i * a i) n = intOf s ∧ (s = 0 → ∀ i < n, a i = 0))
    ⟨0, by rw [AbGroupCode.sum_zero, h0], fun _ i hi ↦ absurd hi (by simp)⟩
    (fun n ⟨s, hs, hs0⟩ ↦ by
      obtain ⟨q, hq⟩ := exists_intOf_eq_mul_self (a n)
      refine ⟨s + q, by rw [AbGroupCode.sum_succ, hs, hq, hadd], fun h i hi ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := add_eq_zero.1 h
      rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
      · exact hs0 rfl i hi
      · rw [h0] at hq
        exact mul_self_eq_zero.1 hq) n
  exact hs0 (hinj (by rw [← hs, h, h0]))

/-! ### Gaussian integers -/

/-- The presentation of the Gaussian integers `x + y i`: the pair of the codes of the integers `x`
and `y` is a name of `x + y i`. -/
noncomputable def gaussPres (𝔐 : Model.{u}) [RCA₀ 𝔐] :
    Presentation 𝔐 (QuadraticAlgebra (intRing 𝔐).Elem (-1) 0) where
  val x := ⟨(intRing 𝔐).ofCode (π₁ x), (intRing 𝔐).ofCode (π₂ x)⟩
  surjective z := ⟨⟪z.re.code, z.im.code⟫, by simp⟩
  eq_mem := by
    simp only [QuadraticAlgebra.mk.injEq]
    exact RCA₀.setOf_mem

/-- The operations on the Gaussian integers are definable on codes. -/
lemma gaussPres_hasRingOps : (gaussPres 𝔐).HasRingOps := by
  have key {k : ℕ} {f : (Fin k → 𝔐.N) → QuadraticAlgebra (intRing 𝔐).Elem (-1) 0}
      (h₁ : Model.DefinableFn fun v ↦ (f v).re.code)
      (h₂ : Model.DefinableFn fun v ↦ (f v).im.code) :
      Model.DefinableFn fun v ↦ (gaussPres 𝔐).code (f v) :=
    (gaussPres 𝔐).definableFn_code_of_val (h₁.pair h₂) fun v ↦ by simp [gaussPres]
  refine ⟨key ?_ ?_, key ?_ ?_, key ?_ ?_⟩ <;>
  · simp only [gaussPres, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul]
    rm_definability

/-- The Gaussian integers have no zero divisors. If `z w = 0` with `z = x + y i ≠ 0`, multiplying by
the conjugate `x - y i` gives `(x² + y²) w = 0`, where `x² + y² ≠ 0`. So `w = 0`. -/
private instance : IsDomain (QuadraticAlgebra (intRing 𝔐).Elem (-1) 0) :=
  have : NoZeroDivisors (QuadraticAlgebra (intRing 𝔐).Elem (-1) 0) := by
    refine ⟨fun {z w} h ↦ or_iff_not_imp_left.2 fun hz ↦ ?_⟩
    have h₁ := congrArg QuadraticAlgebra.re h
    have h₂ := congrArg QuadraticAlgebra.im h
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_zero,
      QuadraticAlgebra.im_zero] at h₁ h₂
    have hn : z.re * z.re + z.im * z.im ≠ 0 := fun h ↦
      hz (QuadraticAlgebra.ext (intRing_sq_add_sq_eq_zero h).1 (intRing_sq_add_sq_eq_zero h).2)
    refine QuadraticAlgebra.ext ?_ ?_
    · refine (mul_eq_zero.1 (?_ : (z.re * z.re + z.im * z.im) * w.re = 0)).resolve_left hn
      linear_combination z.re * h₁ + z.im * h₂
    · refine (mul_eq_zero.1 (?_ : (z.re * z.re + z.im * z.im) * w.im = 0)).resolve_left hn
      linear_combination z.re * h₂ - z.im * h₁
  NoZeroDivisors.to_isDomain _

/-- The ring of Gaussian integers of the model. -/
noncomputable def gaussRing (𝔐 : Model.{u}) [RCA₀ 𝔐] : RingCode 𝔐 :=
  (gaussPres 𝔐).toRing gaussPres_hasRingOps.add gaussPres_hasRingOps.neg gaussPres_hasRingOps.mul

/-- The coded ring `gaussRing 𝔐` is isomorphic to the ring of the numbers `x + y i`. -/
noncomputable def gaussRingEquiv (𝔐 : Model.{u}) [RCA₀ 𝔐] :
    (gaussRing 𝔐).Elem ≃+* QuadraticAlgebra (intRing 𝔐).Elem (-1) 0 :=
  Presentation.ringEquiv _ _ _

/-- The Gaussian integers of the model form an integral domain. -/
instance : IsDomain (gaussRing 𝔐).Elem := (gaussRingEquiv 𝔐).isDomain _

namespace Gauss

/-- The real part `x` of a Gaussian integer `x + y i`. -/
noncomputable def re : (gaussRing 𝔐).Elem →+ (intRing 𝔐).Elem where
  toFun z := (gaussRingEquiv 𝔐 z).re
  map_zero' := by simp
  map_add' := by simp

/-- The imaginary part `y` of a Gaussian integer `x + y i`. -/
noncomputable def im : (gaussRing 𝔐).Elem →+ (intRing 𝔐).Elem where
  toFun z := (gaussRingEquiv 𝔐 z).im
  map_zero' := by simp
  map_add' := by simp

/-- The Gaussian integer `i`. -/
noncomputable def I : (gaussRing 𝔐).Elem := (gaussRingEquiv 𝔐).symm ⟨0, 1⟩

variable (z w : (gaussRing 𝔐).Elem)

/-- The real part of a product. -/
@[simp] lemma re_mul : re (z * w) = re z * re w - im z * im w := by
  simp [re, im, sub_eq_add_neg]

/-- The imaginary part of a product. -/
@[simp] lemma im_mul : im (z * w) = re z * im w + im z * re w := by simp [re, im]

/-- The real part of `1` is `1`. -/
@[simp] lemma re_one : re (1 : (gaussRing 𝔐).Elem) = 1 := by
  simp [re, QuadraticAlgebra.re_one]

/-- The imaginary part of `1` is `0`. -/
@[simp] lemma im_one : im (1 : (gaussRing 𝔐).Elem) = 0 := by
  simp [im, QuadraticAlgebra.im_one]

/-- The real part of `i` is `0`. -/
@[simp] lemma re_I : re (I : (gaussRing 𝔐).Elem) = 0 := by simp [re, I]

/-- The imaginary part of `i` is `1`. -/
@[simp] lemma im_I : im (I : (gaussRing 𝔐).Elem) = 1 := by simp [im, I]

/-- A Gaussian integer is determined by its real and its imaginary part. -/
lemma ext {z w : (gaussRing 𝔐).Elem} (h₁ : re z = re w) (h₂ : im z = im w) : z = w :=
  (gaussRingEquiv 𝔐).injective (QuadraticAlgebra.ext h₁ h₂)

/-- The square of `i` is `-1`. -/
lemma I_mul_I : (I : (gaussRing 𝔐).Elem) * I = -1 := ext (by simp) (by simp)

end Gauss

namespace Model.DefinableFn

variable {f : (Fin k → 𝔐.N) → (gaussRing 𝔐).Elem}

private lemma code_re_val {g : (Fin k → 𝔐.N) → 𝔐.N} (hg : DefinableFn g) :
    DefinableFn fun v ↦ ((gaussPres 𝔐).val (g v)).re.code := by
  simp only [gaussPres]
  rm_definability

private lemma code_im_val {g : (Fin k → 𝔐.N) → 𝔐.N} (hg : DefinableFn g) :
    DefinableFn fun v ↦ ((gaussPres 𝔐).val (g v)).im.code := by
  simp only [gaussPres]
  rm_definability

/-- The real part is definable. -/
@[rm_definability] lemma code_gauss_re (hf : DefinableFn fun v ↦ (f v).code) :
    DefinableFn fun v ↦ (Gauss.re (f v)).code := code_re_val hf

/-- The imaginary part is definable. -/
@[rm_definability] lemma code_gauss_im (hf : DefinableFn fun v ↦ (f v).code) :
    DefinableFn fun v ↦ (Gauss.im (f v)).code := code_im_val hf

end Model.DefinableFn

attribute [irreducible] gaussRing

end ReverseMath
