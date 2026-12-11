module

public import ReverseMath.Algebra.Presentation
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.RingTheory.Localization.Basic

/-!
# Presentations of rings of fractions

Let `A` be a commutative ring, and `S` a set of elements that contains `1`, is closed under products
and contains no zero divisors. The *ring of fractions* consists of the fractions `a / s` with
`s ∈ S` (Mathlib's `Localization S`). It contains `A`, and the elements of `S` are invertible in it.

This file turns a presentation of `A` in a model of [`RCA₀`](##ReverseMath.RCA₀) into one of the
ring of fractions. A presentation names the elements by numbers, such that equality is decidable in
the model ([`Algebra.Presentation`](##ReverseMath.Algebra.Presentation)). Here the pair of a name of
`a` and a name of `s` names the fraction `a / s`.

Reversals use rings of fractions to make an element invertible if some `Σ⁰₁` property holds, for
example the variable `xₖ` if `k` is in the range of a given function. The model may not be able to
decide whether the property holds, and so which elements are in `S`. But it is enough that `S` is
`Σ⁰₁`:

* a function of the model enumerates the elements of `S`, so they have names;
* equality of fractions is decidable, because `a / s = b / t` means `t a = s b` in `A`.

## Main definitions

* `Presentation.localization`: the presentation of the ring of fractions.

## Main results

* `Presentation.isUnit_mk`: the fractions `a / s` with `a ∈ S` are invertible.
* `Presentation.hasRingOps_localization`: the operations on the fractions are definable if those of
  `A` are.
* `Presentation.HasRingOps.subring`: so are the operations of a `Σ⁰₁` subring.
* `Presentation.HasRingOps.exists_fractionField`: the fraction field of an integral domain is
  isomorphic to a coded field.

## References

* [Simpson2009], §III.5
-/

@[expose] public section

universe u v

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {A : Type v} {k : ℕ}

namespace Presentation

variable {P : Presentation 𝔐 A}

/-! ### Rings of fractions -/

section Localization

variable [CommRing A] {S : Submonoid A}

/-- If `S` contains no zero divisors, `a / s = b / t` iff `t a = s b`. -/
lemma mk_eq_mk_iff (hS : S ≤ nonZeroDivisors A) {a b : A} {s t : S} :
    Localization.mk a s = Localization.mk b t ↔ t * a = s * b := by
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨1, by rw [h]⟩⟩
  exact (mul_cancel_left_mem_nonZeroDivisors (hS c.2)).1 hc

/-- The fraction `a / s` is a unit, that is, invertible, if `a` is in `S`. Its inverse is
`s / a`. -/
lemma isUnit_mk {a : A} (ha : a ∈ S) (s : S) : IsUnit (Localization.mk a s) :=
  IsUnit.of_mul_eq_one (Localization.mk s.1 ⟨a, ha⟩) <| by
    rw [Localization.mk_mul, mul_comm a]
    exact Localization.mk_self (s * ⟨a, ha⟩)

/-- A presentation of the ring of fractions `a / s` with `s` in `S`. No element of `S` may be a zero
divisor, and "`x` names an element of `S`" must be a `Σ⁰₁` condition. The pair `⟪x, y⟫` names the
fraction `a / s` if `x` names `a`, and `y` names `s` in the presentation
[`Presentation.subtype`](##ReverseMath.Presentation.subtype) of `S`. Equality is decidable, because
`a / s = b / t` iff `t a = s b`. -/
noncomputable def localization (hP : P.HasRingOps) (hS : S ≤ nonZeroDivisors A)
    (hdef : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ P.val x ∈ S) : Presentation 𝔐 (Localization S) where
  val x := Localization.mk (P.val (π₁ x)) ((P.subtype ⟨1, S.one_mem⟩ hdef).val (π₂ x))
  surjective := by
    intro z
    induction z with | _ y
    obtain ⟨x, hx⟩ := P.surjective y.1
    obtain ⟨s, hs⟩ := (P.subtype ⟨1, S.one_mem⟩ hdef).surjective y.2
    exact ⟨⟪x, s⟫, by simp [hx, hs]⟩
  eq_mem := by
    simp only [mk_eq_mk_iff hS, ← P.code_injective.eq_iff]
    have h (i j : 𝔐.N → 𝔐.N) (hi : Model.DefinableFn (k := 1) fun v ↦ i (v 0))
        (hj : Model.DefinableFn (k := 1) fun v ↦ j (v 0)) : Model.DefinableFn (k := 1) fun v ↦
          P.code (((P.subtype ⟨1, S.one_mem⟩ hdef).val (π₂ (i (v 0)))).1 *
            P.val (π₁ (j (v 0)))) :=
      hP.code_mul (definableFn_code_val_subtype (by rm_definability)) (by rm_definability)
    have h₁ := h (fun p ↦ π₂ p) (fun p ↦ π₁ p) (by rm_definability) (by rm_definability)
    have h₂ := h (fun p ↦ π₁ p) (fun p ↦ π₂ p) (by rm_definability) (by rm_definability)
    exact RCA₀.setOf_mem (.eq_fn one_pos h₁ h₂) (.eq_fn one_pos h₁ h₂)

variable {hP : P.HasRingOps} {hS : S ≤ nonZeroDivisors A}
  {hdef : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ P.val x ∈ S}

/-- If the families `a` and `s` have definable codes, so has the family of the fractions `a / s`. -/
lemma definableFn_code_mk {a : (Fin k → 𝔐.N) → A} {s : (Fin k → 𝔐.N) → S}
    (ha : Model.DefinableFn fun v ↦ P.code (a v)) (hs : Model.DefinableFn fun v ↦ P.code (s v).1) :
    Model.DefinableFn fun v ↦ (P.localization hP hS hdef).code (Localization.mk (a v) (s v)) := by
  refine definableFn_code_of_val _ (t := fun v ↦ ⟪P.code (a v),
    (P.subtype ⟨1, S.one_mem⟩ hdef).code (s v)⟫)
    (.pair ha (definableFn_code_subtype (p := (· ∈ S)) hs)) fun v ↦ ?_
  simp [localization]

/-- The operations of the ring of fractions are definable on codes. -/
lemma hasRingOps_localization : (P.localization hP hS hdef).HasRingOps := by
  have hnum {k : ℕ} {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : Model.DefinableFn f) :
      Model.DefinableFn fun v ↦ P.code (P.val (π₁ (f v))) := by rm_definability
  have hden {k : ℕ} {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : Model.DefinableFn f) : Model.DefinableFn
      fun v ↦ P.code ((P.subtype ⟨1, S.one_mem⟩ hdef).val (π₂ (f v))).1 :=
    definableFn_code_val_subtype (.pi₂ hf)
  refine ⟨?_, ?_, ?_⟩
  · simp only [localization, Localization.add_mk]
    exact definableFn_code_mk (hP := hP) (hS := hS)
      (hP.code_add (hP.code_mul (hden (.var 0)) (hnum (.var 1)))
        (hP.code_mul (hden (.var 1)) (hnum (.var 0)))) (hP.code_mul (hden (.var 0)) (hden (.var 1)))
  · simp only [localization, Localization.neg_mk]
    exact definableFn_code_mk (hP := hP) (hS := hS) (hP.code_neg (hnum (.var 0))) (hden (.var 0))
  · simp only [localization, Localization.mk_mul]
    exact definableFn_code_mk (hP := hP) (hS := hS) (hP.code_mul (hnum (.var 0)) (hnum (.var 1)))
      (hP.code_mul (hden (.var 0)) (hden (.var 1)))

end Localization

/-! ### Subrings and fraction fields -/

/-- The operations of a `Σ⁰₁` subring are definable on codes if those of the ring are. -/
lemma HasRingOps.subring [CommRing A] (hP : P.HasRingOps) (T : Subring A)
    (hT : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ P.val x ∈ T) :
    HasRingOps (A := T) (P.subtype ⟨0, T.zero_mem⟩ hT) where
  add := definableFn_code_subtype (hP.code_add (definableFn_code_val_subtype (.var 0))
    (definableFn_code_val_subtype (.var 1)))
  neg := definableFn_code_subtype (hP.code_neg (definableFn_code_val_subtype (.var 0)))
  mul := definableFn_code_subtype (hP.code_mul (definableFn_code_val_subtype (.var 0))
    (definableFn_code_val_subtype (.var 1)))

/-- The fraction field of an integral domain `A` with definable operations is isomorphic to a coded
field `K`. The embedding of `A` in `K` maps definable families to definable families. -/
lemma HasRingOps.exists_fractionField [CommRing A] [IsDomain A] (hP : P.HasRingOps) :
    ∃ (K : FieldCode 𝔐) (e : FractionRing A ≃+* K.Elem), ∀ (k : ℕ) (a : (Fin k → 𝔐.N) → A),
      (Model.DefinableFn fun v ↦ P.code (a v)) →
        Model.DefinableFn fun v ↦ (e (algebraMap A _ (a v))).code := by
  have hdef : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ P.val x ∈ nonZeroDivisors A := by
    simp only [mem_nonZeroDivisors_iff_ne_zero, ne_eq, ← P.code_injective.eq_iff]
    rm_definability
  have h := hasRingOps_localization (hP := hP) (hS := le_rfl) (hdef := hdef)
  refine ⟨toField (A := FractionRing A) _ h.add h.neg h.mul,
    (fieldEquiv (A := FractionRing A) h.add h.neg h.mul).symm, fun k a ha ↦ ?_⟩
  have := definableFn_code_mk (hP := hP) (hS := le_rfl) (hdef := hdef) (s := fun _ ↦ 1) ha
    (.const _)
  simp only [Localization.mk_one_eq_algebraMap] at this
  exact this

end Presentation

end ReverseMath
