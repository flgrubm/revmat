module

public import ReverseMath.Numbers.Real
public import ReverseMath.OmegaModel.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The real numbers of a model of `RCA₀` as an ordered field

[`Numbers.Real`](##ReverseMath.Numbers.Real) proves the laws of an ordered field for the reals of a
model `𝔐` of [`RCA₀`](##ReverseMath.RCA₀) up to `=ℝ`. This file takes the quotient by `=ℝ`: the
type `RealQuot 𝔐` is a Mathlib `Field`, `LinearOrder` and `IsStrictOrderedRing`, so `ring`,
`field_simp`, `linarith`, `positivity` and the lemmas of Mathlib apply to it. The rationals
`QCode 𝔐.N` embed as an ordered subfield.

## Main definitions

* `RealQuot 𝔐`: the reals of `𝔐` modulo `=ℝ`; `RealQuot.mk x` is the class of a real `x`.
* `RealQuot.ofQ`: the embedding `QCode 𝔐.N →+* RealQuot 𝔐` of the rationals.
* `RealQuot.ofV`: the embedding `𝔐.N →+* RealQuot 𝔐` of the natural numbers of `𝔐`.

## Main results

* `ModelReal.REq.inv_congr`: `⁻¹` respects `=ℝ` also at reals `=ℝ 0`, where it takes the junk
  value `0` (`ModelReal.inv_of_REq_zero`). So `⁻¹` descends to the quotient.
* `RealQuot.instField`, `RealQuot.instLinearOrder`, `RealQuot.instIsStrictOrderedRing`: the
  ordered field structure.
* `RealQuot.mk_add`, `mk_neg`, `mk_mul`, `mk_inv`, `mk_lt_mk`, `mk_le_mk`, `mk_eq_mk`: the
  operations and relations on reals are those of `RealQuot 𝔐`.
* `RealQuot.ofQ_le_ofQ`, `ofQ_lt_ofQ`, `ofQ_injective`: `ofQ` preserves and reflects the order.
* `RealQuot.exists_lt_ofV`, `RealQuot.exists_lt_ofV_mul`: the Archimedean property relative to
  the natural numbers of `𝔐`: every real is below `n` (and below `n · y` for `y > 0`) for some
  `n : 𝔐.N`.
* `RealQuot.instArchimedean`: for an ω-model, `RealQuot (Model.omega 𝓢)` is an Archimedean
  field in Mathlib's sense.

## Implementation notes

* `RealQuot 𝔐` is the `Quotient` of the setoid `ModelReal.setoid`; each field axiom reduces to
  the corresponding lemma up to `=ℝ` of `Numbers.Real`.
* `RealQuot 𝔐` is Archimedean in Mathlib's sense (with respect to the metatheory's `ℕ`) only if
  the natural numbers of `𝔐` are standard: in a nonstandard model the infinite elements of
  `𝔐.N` give reals above every standard natural number. The relative statement
  `exists_lt_ofV` holds in every model.
* The order is classical: `≤` is `¬ y < x`, and `LinearOrder` takes `Classical.decRel`.

## See also

* [`Numbers.Rat`](##ReverseMath.Numbers.Rat): the same construction for the rationals `QCode`.
* [`OmegaModel.Basic`](##ReverseMath.OmegaModel.Basic): `Model.omega`.

## References

* [Simpson2009], §II.4
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

namespace ModelReal

/-- A real `=ℝ 0` is not apart from `0`: it stays within `2⁻ᵏ` of `0` from index `k + 1` on. -/
lemma not_apart_of_REq_zero {x : ModelReal 𝔐} (h : REq x 0) :
    ¬∃ k, ∀ m, k ≤ m → QCode.twoInvPow k < |x.val m| := by
  rintro ⟨k, hk⟩
  have h1 := hk (k + 1) (by simp)
  have h2 := h (k + 1)
  rw [val_zero, _root_.sub_zero, QCode.twoInvPow_succ] at h2
  have : 2 * (QCode.twoInvPow k / 2) = QCode.twoInvPow k := by ring
  linarith

/-- The junk value: `x⁻¹ = 0` for `x =ℝ 0`. -/
lemma inv_of_REq_zero {x : ModelReal 𝔐} (h : REq x 0) : x⁻¹ = 0 := by
  change inv x = 0
  simp only [inv, not_apart_of_REq_zero h, ↓reduceDIte]

/-- Inversion respects `=ℝ`, also at reals `=ℝ 0` (where `x⁻¹ = x'⁻¹ = 0`). -/
lemma REq.inv_congr {x x' : ModelReal 𝔐} (h : REq x x') : REq x⁻¹ x'⁻¹ := by
  by_cases hx : REq x 0
  · rw [inv_of_REq_zero hx, inv_of_REq_zero (h.symm.trans hx)]
    exact REq.refl _
  · exact REq.inv h hx

end ModelReal

/-- The real numbers of the model `𝔐` modulo `=ℝ`: an ordered field
([Simpson2009], §II.4). -/
def RealQuot (𝔐 : Model.{u}) [RCA₀ 𝔐] : Type u := Quotient (ModelReal.setoid (𝔐 := 𝔐))

namespace RealQuot

/-- The class of a real. -/
def mk (x : ModelReal 𝔐) : RealQuot 𝔐 := Quotient.mk _ x

/-- Induction on the class of a real. -/
@[elab_as_elim] protected lemma ind {P : RealQuot 𝔐 → Prop} (h : ∀ x, P (mk x))
    (a : RealQuot 𝔐) : P a := Quotient.ind h a

/-- Two reals have the same class iff they are `=ℝ`. -/
lemma mk_eq_mk {x y : ModelReal 𝔐} : mk x = mk y ↔ ModelReal.REq x y :=
  Quotient.eq (r := ModelReal.setoid)

/-- `=ℝ` reals have the same class. -/
lemma mk_eq_of {x y : ModelReal 𝔐} (h : ModelReal.REq x y) : mk x = mk y := mk_eq_mk.2 h

noncomputable instance : Zero (RealQuot 𝔐) := ⟨mk 0⟩
noncomputable instance : One (RealQuot 𝔐) := ⟨mk 1⟩
noncomputable instance : Add (RealQuot 𝔐) :=
  ⟨Quotient.map₂ (· + ·) fun _ _ hx _ _ hy ↦ ModelReal.REq.add hx hy⟩
noncomputable instance : Neg (RealQuot 𝔐) :=
  ⟨Quotient.map (-·) fun _ _ hx ↦ ModelReal.REq.neg hx⟩
noncomputable instance : Mul (RealQuot 𝔐) :=
  ⟨Quotient.map₂ (· * ·) fun _ _ hx _ _ hy ↦ ModelReal.REq.mul hx hy⟩
noncomputable instance : Inv (RealQuot 𝔐) :=
  ⟨Quotient.map (·⁻¹) fun _ _ hx ↦ ModelReal.REq.inv_congr hx⟩

/-- The class of `0`. -/
lemma mk_zero : mk (0 : ModelReal 𝔐) = 0 := rfl
/-- The class of `1`. -/
lemma mk_one : mk (1 : ModelReal 𝔐) = 1 := rfl
/-- The class of a sum is the sum of the classes. -/
@[simp] lemma mk_add (x y : ModelReal 𝔐) : mk (x + y) = mk x + mk y := rfl
/-- The class of a negative is the negative of the class. -/
@[simp] lemma mk_neg (x : ModelReal 𝔐) : mk (-x) = -mk x := rfl
/-- The class of a product is the product of the classes. -/
@[simp] lemma mk_mul (x y : ModelReal 𝔐) : mk (x * y) = mk x * mk y := rfl
/-- The class of an inverse is the inverse of the class. -/
@[simp] lemma mk_inv (x : ModelReal 𝔐) : mk x⁻¹ = (mk x)⁻¹ := rfl

noncomputable instance instCommRing : CommRing (RealQuot 𝔐) where
  add_assoc a b c := by
    induction a using RealQuot.ind with | _ x => ?_
    induction b using RealQuot.ind with | _ y => ?_
    induction c using RealQuot.ind with | _ z => ?_
    exact mk_eq_of (ModelReal.add_assoc x y z)
  zero_add a := by
    induction a using RealQuot.ind with | _ x => ?_
    exact mk_eq_of (ModelReal.zero_add x)
  add_zero a := by
    induction a using RealQuot.ind with | _ x => ?_
    exact mk_eq_of (ModelReal.add_zero x)
  add_comm a b := by
    induction a using RealQuot.ind with | _ x => ?_
    induction b using RealQuot.ind with | _ y => ?_
    exact mk_eq_of (ModelReal.add_comm x y)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    induction a using RealQuot.ind with | _ x => ?_
    exact mk_eq_of ((ModelReal.add_comm _ x).trans (ModelReal.add_neg_cancel x))
  mul_assoc a b c := by
    induction a using RealQuot.ind with | _ x => ?_
    induction b using RealQuot.ind with | _ y => ?_
    induction c using RealQuot.ind with | _ z => ?_
    exact mk_eq_of (ModelReal.mul_assoc x y z)
  one_mul a := by
    induction a using RealQuot.ind with | _ x => ?_
    exact mk_eq_of (ModelReal.one_mul x)
  mul_one a := by
    induction a using RealQuot.ind with | _ x => ?_
    exact mk_eq_of (ModelReal.mul_one x)
  zero_mul a := by
    induction a using RealQuot.ind with | _ x => ?_
    exact mk_eq_of (ModelReal.zero_mul x)
  mul_zero a := by
    induction a using RealQuot.ind with | _ x => ?_
    exact mk_eq_of (ModelReal.mul_zero x)
  left_distrib a b c := by
    induction a using RealQuot.ind with | _ x => ?_
    induction b using RealQuot.ind with | _ y => ?_
    induction c using RealQuot.ind with | _ z => ?_
    exact mk_eq_of (ModelReal.mul_add x y z)
  right_distrib a b c := by
    induction a using RealQuot.ind with | _ x => ?_
    induction b using RealQuot.ind with | _ y => ?_
    induction c using RealQuot.ind with | _ z => ?_
    exact mk_eq_of (ModelReal.add_mul x y z)
  mul_comm a b := by
    induction a using RealQuot.ind with | _ x => ?_
    induction b using RealQuot.ind with | _ y => ?_
    exact mk_eq_of (ModelReal.mul_comm x y)

/-- A class `mk x` is `0` iff `x =ℝ 0`. -/
lemma mk_eq_zero_iff {x : ModelReal 𝔐} : mk x = 0 ↔ ModelReal.REq x 0 := mk_eq_mk

/-- `0 ≠ 1` in `RealQuot 𝔐`. -/
instance : Nontrivial (RealQuot 𝔐) :=
  ⟨⟨0, 1, fun h ↦ by
    have := ModelReal.REq_ofQ.1 (mk_eq_mk.1 h)
    exact zero_ne_one this⟩⟩

noncomputable instance instField : Field (RealQuot 𝔐) where
  inv_zero := congrArg mk (ModelReal.inv_of_REq_zero (ModelReal.REq.refl 0))
  mul_inv_cancel a h := by
    induction a using RealQuot.ind with | _ x => ?_
    exact mk_eq_of (ModelReal.mul_inv_cancel (mk_eq_zero_iff.not.1 h))
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  qsmul := _
  qsmul_def := fun _ _ ↦ rfl

/-! ### Order -/

noncomputable instance : LE (RealQuot 𝔐) :=
  ⟨Quotient.lift₂ (fun x y : ModelReal 𝔐 ↦ x ≤ y) fun _ _ _ _ h₁ h₂ ↦
    propext ⟨ModelReal.le_congr h₁ h₂, ModelReal.le_congr h₁.symm h₂.symm⟩⟩

/-- `≤` on classes is `≤ℝ` on reals. -/
lemma mk_le_mk {x y : ModelReal 𝔐} : mk x ≤ mk y ↔ x ≤ y := Iff.rfl

noncomputable instance instLinearOrder : LinearOrder (RealQuot 𝔐) where
  le_refl a := by
    induction a using RealQuot.ind with | _ x => ?_
    exact ModelReal.le_refl x
  le_trans a b c := by
    induction a using RealQuot.ind with | _ x => ?_
    induction b using RealQuot.ind with | _ y => ?_
    induction c using RealQuot.ind with | _ z => ?_
    exact ModelReal.le_trans
  le_antisymm a b := by
    induction a using RealQuot.ind with | _ x => ?_
    induction b using RealQuot.ind with | _ y => ?_
    exact fun h₁ h₂ ↦ mk_eq_of (ModelReal.REq_of_le_of_le h₁ h₂)
  le_total a b := by
    induction a using RealQuot.ind with | _ x => ?_
    induction b using RealQuot.ind with | _ y => ?_
    exact ModelReal.le_total x y
  toDecidableLE := Classical.decRel _

/-- `<` on classes is `<ℝ` on reals. -/
lemma mk_lt_mk {x y : ModelReal 𝔐} : mk x < mk y ↔ x < y := by
  rw [lt_iff_not_ge, mk_le_mk, ModelReal.le_def, not_not]

/-- `x ≤ y` implies `x + z ≤ y + z` on reals. -/
private lemma add_le_add_right_real {x y : ModelReal 𝔐}
    (z : ModelReal 𝔐) (h : x ≤ y) : x + z ≤ y + z := fun h' ↦ by
  have := ModelReal.add_lt_add_right (-z) h'
  have e (w : ModelReal 𝔐) : ModelReal.REq (w + z + -z) w :=
    (ModelReal.add_assoc w z (-z)).trans
      ((ModelReal.REq.add (ModelReal.REq.refl w) (ModelReal.add_neg_cancel z)).trans
        (ModelReal.add_zero w))
  exact h (ModelReal.lt_congr (e y) (e x) this)

/-- Addition on `RealQuot 𝔐` is monotone. -/
noncomputable instance instIsOrderedAddMonoid : IsOrderedAddMonoid (RealQuot 𝔐) where
  add_le_add_left a b hab c := by
    induction a using RealQuot.ind with | _ x => ?_
    induction b using RealQuot.ind with | _ y => ?_
    induction c using RealQuot.ind with | _ z => ?_
    exact add_le_add_right_real z hab

/-- The reals of `𝔐` are a strictly ordered ring. -/
noncomputable instance instIsStrictOrderedRing : IsStrictOrderedRing (RealQuot 𝔐) :=
  haveI : ZeroLEOneClass (RealQuot 𝔐) := ⟨ModelReal.le_of_lt ModelReal.zero_lt_one⟩
  IsStrictOrderedRing.of_mul_pos fun a b ha hb ↦ by
    induction a using RealQuot.ind with | _ x => ?_
    induction b using RealQuot.ind with | _ y => ?_
    exact mk_lt_mk.2 (ModelReal.mul_pos (mk_lt_mk.1 ha) (mk_lt_mk.1 hb))

/-! ### The rationals and the natural numbers of the model -/

/-- The embedding of the rationals of `𝔐` as the constant reals, a ring homomorphism. -/
noncomputable def ofQ : QCode 𝔐.N →+* RealQuot 𝔐 where
  toFun q := mk (ModelReal.ofQ q)
  map_one' := rfl
  map_zero' := rfl
  map_add' q r := mk_eq_of (ModelReal.ofQ_add q r)
  map_mul' q r := mk_eq_of (ModelReal.ofQ_mul q r)

/-- `ofQ q` is the class of the constant real `q`. -/
lemma ofQ_apply (q : QCode 𝔐.N) : ofQ q = mk (ModelReal.ofQ q) := rfl

/-- `ofQ` preserves and reflects `<`. -/
@[simp] lemma ofQ_lt_ofQ {q r : QCode 𝔐.N} : (ofQ q : RealQuot 𝔐) < ofQ r ↔ q < r :=
  mk_lt_mk.trans ModelReal.ofQ_lt_ofQ

/-- `ofQ` preserves and reflects `≤`. -/
@[simp] lemma ofQ_le_ofQ {q r : QCode 𝔐.N} : (ofQ q : RealQuot 𝔐) ≤ ofQ r ↔ q ≤ r := by
  simp only [← not_lt, ofQ_lt_ofQ]

/-- `ofQ` is injective. -/
lemma ofQ_injective : Function.Injective (ofQ : QCode 𝔐.N → RealQuot 𝔐) := fun _ _ h ↦
  le_antisymm (ofQ_le_ofQ.1 h.le) (ofQ_le_ofQ.1 h.ge)

/-- The embedding of `𝔐.N` into the reals of `𝔐`, as a semiring homomorphism. -/
noncomputable def ofV : 𝔐.N →+* RealQuot 𝔐 := ofQ.comp QCode.ofV

/-- `ofV n` is the rational `ofV n` as a real. -/
lemma ofV_apply (n : 𝔐.N) : (ofV n : RealQuot 𝔐) = ofQ (QCode.ofV n) := rfl

/-- `ofV` preserves and reflects `≤`. -/
@[simp] lemma ofV_le_ofV {a b : 𝔐.N} : (ofV a : RealQuot 𝔐) ≤ ofV b ↔ a ≤ b := by
  rw [ofV_apply, ofV_apply, ofQ_le_ofQ, QCode.ofV_le_ofV]

/-- `ofV` preserves and reflects `<`. -/
@[simp] lemma ofV_lt_ofV {a b : 𝔐.N} : (ofV a : RealQuot 𝔐) < ofV b ↔ a < b := by
  rw [ofV_apply, ofV_apply, ofQ_lt_ofQ, QCode.ofV_lt_ofV]

/-! ### The Archimedean property -/

/-- **Archimedean property** relative to the model: every real is below `ofV n` for some
`n : 𝔐.N`. -/
theorem exists_lt_ofV (x : RealQuot 𝔐) : ∃ n : 𝔐.N, x < ofV n := by
  induction x using RealQuot.ind with | _ x => ?_
  obtain ⟨n, hn⟩ := ModelReal.exists_lt_ofV x
  exact ⟨n, mk_lt_mk.2 hn⟩

/-- Relative Archimedean property: for `y > 0`, every real is below `ofV n · y` for some
`n : 𝔐.N`. -/
theorem exists_lt_ofV_mul (x : RealQuot 𝔐) {y : RealQuot 𝔐} (hy : 0 < y) :
    ∃ n : 𝔐.N, x < ofV n * y := by
  obtain ⟨n, hn⟩ := exists_lt_ofV (x / y)
  exact ⟨n, (div_lt_iff₀ hy).1 hn⟩

/-- `ofV` of the `n`-th natural number of `𝔐` is the `n`-th natural number of the reals. -/
lemma ofV_natCast (n : ℕ) : (ofV (Nat.cast n : 𝔐.N) : RealQuot 𝔐) = n := map_natCast ofV n

/-- In an ω-model, `ofV` of the natural number `n` is the cast of `n`. -/
lemma ofV_eq_natCast {𝓢 : Set (Set ℕ)} [RCA₀ (Model.omega 𝓢)] (n : ℕ) :
    (ofV (𝔐 := Model.omega 𝓢) n : RealQuot (Model.omega 𝓢)) = n := by
  convert ofV_natCast (𝔐 := Model.omega 𝓢) n using 2
  simp

/-- The reals of an ω-model are Archimedean in Mathlib's sense, as its numbers are the standard
natural numbers. -/
instance instArchimedean {𝓢 : Set (Set ℕ)} [RCA₀ (Model.omega 𝓢)] :
    Archimedean (RealQuot (Model.omega 𝓢)) :=
  ⟨fun x _ hy ↦ by
    obtain ⟨n, hn⟩ := exists_lt_ofV_mul x hy
    exact ⟨n, by rw [nsmul_eq_mul, ← ofV_eq_natCast]; exact hn.le⟩⟩

end RealQuot

end ReverseMath
