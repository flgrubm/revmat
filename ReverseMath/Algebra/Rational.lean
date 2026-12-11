module

public import ReverseMath.Algebra.Presentation
public import ReverseMath.Numbers.RatDefinable

/-!
# The ring of integers and the field of rational numbers

The integers of a model of [`RCA₀`](##ReverseMath.RCA₀) as a coded ring, and its rational numbers as
a coded field. Reversals construct abelian groups and vector spaces whose elements are linear
combinations with coefficients in them.

The types [`ZCode`](##ReverseMath.ZCode) of integers and [`QCode`](##ReverseMath.QCode) of rational
numbers are quotients: an integer is a class of pairs `⟪m, n⟫`, which stand for `m - n`, and a
rational number is a class of fractions. The numbers in a class are names of the integer or the
rational number, and its least name is its code in the ring or the field
([`Algebra.Presentation`](##ReverseMath.Algebra.Presentation)).

## Main definitions

* `intRing 𝔐`, `ratField 𝔐`: the coded ring and the coded field.
* `intRingEquiv`, `ratFieldEquiv`: the isomorphisms to the types `ZCode` and `QCode` of the model.
* `intOf n`, `ratOf n`: the number `n` of the model as an element of `intRing` and `ratField`. Here
  `n` may be nonstandard, unlike in Lean's numerals and casts, which take a natural number.

## Implementation notes

* `intRing`, `ratField`, `intOf` and `ratOf` are irreducible: Lean does not unfold their
  definitions, which would make type checking slow. `intRingEquiv` and `ratFieldEquiv` say all that
  is needed about them.

## References

* [Simpson2009], §§II.4, II.9
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable (𝔐 : Model.{u}) [RCA₀ 𝔐]

/-! ### The integers -/

/-- The presentation of the integers of the model in which the pair `⟪m, n⟫` names `m - n`. -/
noncomputable def intPres : Presentation 𝔐 (ZCode 𝔐.N) where
  val := ZCode.mk
  surjective := ZCode.ind fun x ↦ ⟨x, rfl⟩
  eq_mem := by
    simp only [ZCode.mk_eq_mk]
    exact RCA₀.setOf_mem

private lemma intPres_add : Model.DefinableFn (k := 2) fun v ↦
    (intPres 𝔐).code ((intPres 𝔐).val (v 0) + (intPres 𝔐).val (v 1)) :=
  (intPres 𝔐).definableFn_code_of_val (t := fun v ↦ zAdd (v 0) (v 1)) (by rm_definability)
    fun _ ↦ ZCode.mk_zAdd _ _

private lemma intPres_neg : Model.DefinableFn (k := 1) fun v ↦
    (intPres 𝔐).code (-(intPres 𝔐).val (v 0)) :=
  (intPres 𝔐).definableFn_code_of_val (t := fun v ↦ zNeg (v 0)) (by rm_definability)
    fun _ ↦ ZCode.mk_zNeg _

private lemma intPres_mul : Model.DefinableFn (k := 2) fun v ↦
    (intPres 𝔐).code ((intPres 𝔐).val (v 0) * (intPres 𝔐).val (v 1)) :=
  (intPres 𝔐).definableFn_code_of_val (t := fun v ↦ zMul (v 0) (v 1)) (by rm_definability)
    fun _ ↦ ZCode.mk_zMul _ _

/-- The ring of integers of the model. -/
noncomputable def intRing : RingCode 𝔐 :=
  (intPres 𝔐).toRing (by exact intPres_add 𝔐) (by exact intPres_neg 𝔐) (by exact intPres_mul 𝔐)

/-- The ring `intRing` is isomorphic to the integers of the model. -/
noncomputable def intRingEquiv : (intRing 𝔐).Elem ≃+* ZCode 𝔐.N :=
  Presentation.ringEquiv _ _ _

/-- The integers of the model form an integral domain. -/
instance : IsDomain (intRing 𝔐).Elem := (intRingEquiv 𝔐).isDomain _

variable {𝔐} {k : ℕ}

/-- The number `n` of the model as an element of `intRing`. -/
noncomputable def intOf (n : 𝔐.N) : (intRing 𝔐).Elem := (intRingEquiv 𝔐).symm (.ofV n)

/-- `intOf n` corresponds to the integer `n`. -/
@[simp] lemma intRingEquiv_intOf (n : 𝔐.N) : intRingEquiv 𝔐 (intOf n) = .ofV n :=
  (intRingEquiv 𝔐).apply_symm_apply _

/-- The code of `intOf n` is definable from `n`. -/
@[rm_definability] lemma Model.DefinableFn.code_intOf {f : (Fin k → 𝔐.N) → 𝔐.N}
    (hf : DefinableFn f) : DefinableFn fun v ↦ (intOf (f v)).code :=
  (intPres 𝔐).definableFn_code_of_val (f := fun v ↦ .ofV (f v)) (.zNat hf) fun _ ↦ ZCode.mk_zNat _

variable (𝔐)

/-! ### The rational numbers -/

open Classical in
/-- The presentation of the rational numbers of the model in which a fraction names its value. The
numbers that do not code a fraction with positive denominator name `0`, because in a presentation
every number names an element. -/
noncomputable def ratPres : Presentation 𝔐 (QCode 𝔐.N) where
  val x := if h : qValid x then .mk x h else 0
  surjective := QCode.ind fun x hx ↦ ⟨x, dite_eq_left hx⟩
  eq_mem := by
    have h (x y : 𝔐.N) : ((if h : qValid x then QCode.mk x h else 0) =
        if h : qValid y then QCode.mk y h else 0) ↔
        qEq (if qValid x then x else qOfZ (zNat 0)) (if qValid y then y else qOfZ (zNat 0)) := by
      split_ifs <;> simp only [← QCode.mk_qOfZ_zero, QCode.mk_eq_mk, qEq_refl]
    simp only [h]
    exact RCA₀.setOf_mem

variable {𝔐}

/-- A fraction names its value in the presentation `ratPres`. -/
lemma ratPres_val {x : 𝔐.N} (hx : qValid x) : (ratPres 𝔐).val x = .mk x hx := dite_eq_left hx

variable (𝔐)

/-- Some definable function `t` takes every number to a fraction that names the same rational
number: it replaces the numbers that are not fractions by a fraction for `0`. -/
private lemma exists_ratPres_valid : ∃ t : 𝔐.N → 𝔐.N, (Model.DefinableFn (k := 1) fun v ↦ t (v 0)) ∧
    ∀ x, ∃ h : qValid (t x), (ratPres 𝔐).val x = .mk (t x) h := by
  classical
  refine ⟨fun x ↦ if qValid x then x else qOfZ (zNat 0), by rm_definability, fun x ↦ ?_⟩
  by_cases h : qValid x
  · simp only [ite_eq_left h]
    exact ⟨h, ratPres_val h⟩
  · simp only [ite_eq_right h]
    exact ⟨qValid_qOfZ _, dite_eq_right h⟩

private lemma ratPres_add : Model.DefinableFn (k := 2) fun v ↦
    (ratPres 𝔐).code ((ratPres 𝔐).val (v 0) + (ratPres 𝔐).val (v 1)) := by
  obtain ⟨t, ht, h⟩ := exists_ratPres_valid 𝔐
  refine (ratPres 𝔐).definableFn_code_of_val (t := fun v ↦ qAdd (t (v 0)) (t (v 1)))
    (by rm_definability) fun v ↦ ?_
  obtain ⟨⟨h₀, e₀⟩, h₁, e₁⟩ := And.intro (h (v 0)) (h (v 1))
  rw [e₀, e₁, ← QCode.mk_qAdd, ratPres_val]

private lemma ratPres_neg : Model.DefinableFn (k := 1) fun v ↦
    (ratPres 𝔐).code (-(ratPres 𝔐).val (v 0)) := by
  obtain ⟨t, ht, h⟩ := exists_ratPres_valid 𝔐
  refine (ratPres 𝔐).definableFn_code_of_val (t := fun v ↦ qNeg (t (v 0)))
    (by rm_definability) fun v ↦ ?_
  obtain ⟨h₀, e₀⟩ := h (v 0)
  rw [e₀, ← QCode.mk_qNeg, ratPres_val]

private lemma ratPres_mul : Model.DefinableFn (k := 2) fun v ↦
    (ratPres 𝔐).code ((ratPres 𝔐).val (v 0) * (ratPres 𝔐).val (v 1)) := by
  obtain ⟨t, ht, h⟩ := exists_ratPres_valid 𝔐
  refine (ratPres 𝔐).definableFn_code_of_val (t := fun v ↦ qMul (t (v 0)) (t (v 1)))
    (by rm_definability) fun v ↦ ?_
  obtain ⟨⟨h₀, e₀⟩, h₁, e₁⟩ := And.intro (h (v 0)) (h (v 1))
  rw [e₀, e₁, ← QCode.mk_qMul, ratPres_val]

/-- The field of rational numbers of the model. -/
noncomputable def ratField : FieldCode 𝔐 :=
  (ratPres 𝔐).toField (by exact ratPres_add 𝔐) (by exact ratPres_neg 𝔐) (by exact ratPres_mul 𝔐)

/-- The field `ratField` is isomorphic to the rational numbers of the model. -/
noncomputable def ratFieldEquiv : (ratField 𝔐).Elem ≃+* QCode 𝔐.N :=
  Presentation.fieldEquiv _ _ _

variable {𝔐}

/-- The number `n` of the model as an element of `ratField`. -/
noncomputable def ratOf (n : 𝔐.N) : (ratField 𝔐).Elem := (ratFieldEquiv 𝔐).symm (.ofV n)

/-- `ratOf n` corresponds to the rational number `n`. -/
@[simp] lemma ratFieldEquiv_ratOf (n : 𝔐.N) : ratFieldEquiv 𝔐 (ratOf n) = .ofV n :=
  (ratFieldEquiv 𝔐).apply_symm_apply _

/-- `ratOf 0` is `0`. -/
@[simp] lemma ratOf_zero : ratOf (0 : 𝔐.N) = 0 := (ratFieldEquiv 𝔐).injective (by simp)

/-- `ratOf 1` is `1`. -/
@[simp] lemma ratOf_one : ratOf (1 : 𝔐.N) = 1 := (ratFieldEquiv 𝔐).injective (by simp)

/-- `ratOf` preserves sums. -/
lemma ratOf_add (m n : 𝔐.N) : ratOf (m + n) = ratOf m + ratOf n :=
  (ratFieldEquiv 𝔐).injective (by simp)

/-- `ratOf` preserves products. -/
lemma ratOf_mul (m n : 𝔐.N) : ratOf (m * n) = ratOf m * ratOf n :=
  (ratFieldEquiv 𝔐).injective (by simp)

/-- `ratOf` is injective. -/
@[simp] lemma ratOf_inj {m n : 𝔐.N} : ratOf m = ratOf n ↔ m = n := by
  refine ⟨fun h ↦ ?_, congrArg _⟩
  have h : (QCode.ofV m : QCode 𝔐.N) = .ofV n := by simpa using congrArg (ratFieldEquiv 𝔐) h
  exact le_antisymm (QCode.ofV_le_ofV.1 h.le) (QCode.ofV_le_ofV.1 h.ge)

private lemma definableFn_ratOf :
    Model.DefinableFn (k := 1) fun v ↦ (ratPres 𝔐).code (.ofV (v 0)) :=
  (ratPres 𝔐).definableFn_code_of_val (t := fun v ↦ qOfZ (zNat (v 0))) (by rm_definability)
    fun _ ↦ (ratPres_val (qValid_qOfZ _)).trans (QCode.mk_qOfZ_zNat _)

/-- The code of `ratOf n` is definable from `n`. -/
@[rm_definability] lemma Model.DefinableFn.code_ratOf {f : (Fin k → 𝔐.N) → 𝔐.N}
    (hf : DefinableFn f) : DefinableFn fun v ↦ (ratOf (f v)).code :=
  definableFn_ratOf.comp₁ (g := fun n ↦ (ratPres 𝔐).code (.ofV n)) hf

/-- The code of the rational number `n` is at least `n`. So a search for a number `n` with
`ratOf n = r` can stop at the code of `r`. -/
lemma le_code_ratOf (n : 𝔐.N) : n ≤ (ratOf n).code := by
  set c := (ratOf n).code
  have hc : (ratPres 𝔐).val c = .ofV n := (ratPres 𝔐).val_code _
  by_cases h : qValid c
  · rw [ratPres_val h, ← QCode.mk_qOfZ_zNat, QCode.mk_eq_mk, qEq_iff] at hc
    simp only [qDen_qOfZ, qNum_qOfZ, ZCode.mk_zNat, mul_one] at hc
    have hden : 1 ≤ qDen c := ZCode.one_le_of_pos (qValid_iff.1 h)
    have h₁ : ZCode.ofV n ≤ .ofV (π₁ (π₁ c)) :=
      calc ZCode.ofV n ≤ .ofV n * qDen c := le_mul_of_one_le_right (ZCode.zero_le_ofV n) hden
        _ = .ofV (π₁ (π₁ c)) - .ofV (π₂ (π₁ c)) := by rw [← hc, qNum, ZCode.mk_eq_sub]
        _ ≤ .ofV (π₁ (π₁ c)) := sub_le_self _ (ZCode.zero_le_ofV _)
    exact (ZCode.ofV_le_ofV.1 h₁).trans ((pi₁_le_self _).trans (pi₁_le_self _))
  · have h0 : (ratPres 𝔐).val c = 0 := dite_eq_right h
    rw [h0, ← map_zero QCode.ofV] at hc
    rw [← le_antisymm (QCode.ofV_le_ofV.1 hc.le) (QCode.ofV_le_ofV.1 hc.ge)]
    exact zero_le

-- Outside this file, these are used only through `intRingEquiv` and `ratFieldEquiv`.
attribute [irreducible] intRing ratField intOf ratOf

end ReverseMath
