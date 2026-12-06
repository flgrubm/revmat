module

public import ReverseMath.Meta.Definability
public import ReverseMath.Model.DefinableFn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The integers of a model of arithmetic

Simpson's coding of the integers ([Simpson2009], §II.4): an integer is a pair `⟪m, n⟫` of
numbers, meaning `m - n`, with the relations `=ℤ`, `<ℤ` and the operations `+ℤ`, `-ℤ`, `·ℤ` defined
on codes. This file defines them for any model `V` of `𝗜𝚺₁`, proves that they are bounded and
known to `rm_definability`, and builds the integers `ZCode V` as the quotient of the codes by `=ℤ`,
an ordered commutative ring.

## Main definitions

* `zEq`, `zLt`, `zLe`: `=ℤ`, `<ℤ`, `≤ℤ` on codes.
* `zAdd`, `zNeg`, `zMul`, `zAbs`, `zNat`: `+ℤ`, `-ℤ`, `·ℤ`, `|·|` and the code `⟪n, 0⟫` of a number.
* `ZCode V`: the codes modulo `=ℤ`; `ZCode.mk` takes a code to its class.
* `ZCode.ofV`: the embedding of `V` into `ZCode V` as a semiring homomorphism.

## Main results

* `ZCode.instCommRing`, `ZCode.instLinearOrder`, `ZCode.instIsStrictOrderedRing`: the integers
  of `V` are an ordered commutative ring, so Mathlib's `ring`, `abs`, `positivity` and its
  ordered-ring lemmas apply.
* `ZCode.mk_zAdd`, `mk_zMul`, `mk_zNeg`, `mk_zAbs`, `zEq_iff`, `zLt_iff`, `zLe_iff`: the
  code-level operations and relations are the ring operations and the order of `ZCode V`.
* `zAdd_definable` and its siblings: the code-level relations and operations are `Σ⁰₀`.
* `Model.DefinableFn.zAdd`, `Model.Definable.zEq`, …: rules of
  [`rm_definability`](##ReverseMath.Meta.Definability).

## Implementation notes

* The instances on `V` itself (`CommSemiring`, `IsStrictOrderedRing`, …) are Foundation's
  scoped instances of the namespace `FFL.FirstOrder.Arithmetic.PeanoMinus`; statements about
  `ZCode.ofV` need `open scoped FFL.FirstOrder.Arithmetic.PeanoMinus`.
* `=ℤ` is an equivalence relation, and the operations respect it, by cancellation in `V`.
* The order of `ZCode V` is `a ≤ b ↔ ∃ c : V, b = a + ofV c`; `zLe_iff` relates it to the
  `Σ⁰₀` formula `zLe`.

## See also

* [`Numbers.Rat`](##ReverseMath.Numbers.Rat): the rationals, as pairs of integer codes.

## References

* [Simpson2009], §II.4
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus FFL.FirstOrder.Bounding

section Codes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `=ℤ` on codes: `⟪m, n⟫ = ⟪m', n'⟫` as integers iff `m + n' = n + m'`. -/
def zEq (x y : V) : Prop := π₁ x + π₂ y = π₂ x + π₁ y

/-- `<ℤ` on codes: `m - n < m' - n'` iff `m + n' < m' + n`. -/
def zLt (x y : V) : Prop := π₁ x + π₂ y < π₁ y + π₂ x

/-- `≤ℤ` on codes. -/
def zLe (x y : V) : Prop := π₁ x + π₂ y ≤ π₁ y + π₂ x

/-- The code `⟪n, 0⟫` of the number `n` as an integer. -/
noncomputable def zNat (n : V) : V := ⟪n, 0⟫

/-- `+ℤ` on codes. -/
noncomputable def zAdd (x y : V) : V := ⟪π₁ x + π₁ y, π₂ x + π₂ y⟫

/-- `-ℤ` on codes: exchanges the components. -/
noncomputable def zNeg (x : V) : V := ⟪π₂ x, π₁ x⟫

/-- `·ℤ` on codes: `(m - n)(m' - n') = (m m' + n n') - (m n' + n m')`. -/
noncomputable def zMul (x y : V) : V :=
  ⟪π₁ x * π₁ y + π₂ x * π₂ y, π₁ x * π₂ y + π₂ x * π₁ y⟫

/-- `|·|` on codes: the code itself, or its negative if it is `<ℤ 0`. -/
noncomputable def zAbs (x : V) : V := open Classical in if π₁ x < π₂ x then zNeg x else x

/-- The first component of `zNat n` is `n`. -/
@[simp] lemma pi₁_zNat (n : V) : π₁ (zNat n) = n := pi₁_pair _ _
/-- The second component of `zNat n` is `0`. -/
@[simp] lemma pi₂_zNat (n : V) : π₂ (zNat n) = 0 := pi₂_pair _ _
/-- The first component of a sum. -/
@[simp] lemma pi₁_zAdd (x y : V) : π₁ (zAdd x y) = π₁ x + π₁ y := pi₁_pair _ _
/-- The second component of a sum. -/
@[simp] lemma pi₂_zAdd (x y : V) : π₂ (zAdd x y) = π₂ x + π₂ y := pi₂_pair _ _
/-- The first component of a negative. -/
@[simp] lemma pi₁_zNeg (x : V) : π₁ (zNeg x) = π₂ x := pi₁_pair _ _
/-- The second component of a negative. -/
@[simp] lemma pi₂_zNeg (x : V) : π₂ (zNeg x) = π₁ x := pi₂_pair _ _
/-- The first component of a product. -/
@[simp] lemma pi₁_zMul (x y : V) : π₁ (zMul x y) = π₁ x * π₁ y + π₂ x * π₂ y := pi₁_pair _ _
/-- The second component of a product. -/
@[simp] lemma pi₂_zMul (x y : V) : π₂ (zMul x y) = π₁ x * π₂ y + π₂ x * π₁ y := pi₂_pair _ _

/-- `=ℤ` is reflexive. -/
lemma zEq_refl (x : V) : zEq x x := add_comm _ _

/-- `=ℤ` is symmetric. -/
lemma zEq_symm {x y : V} (h : zEq x y) : zEq y x := by
  unfold zEq at *; linear_combination h.symm

/-- `=ℤ` is transitive (cancelling `π₂ y + π₁ y`). -/
lemma zEq_trans {x y z : V} (h₁ : zEq x y) (h₂ : zEq y z) : zEq x z := by
  unfold zEq at *
  refine add_right_cancel (b := π₂ y + π₁ y) ?_
  linear_combination h₁ + h₂

/-- `+ℤ` respects `=ℤ`. -/
lemma zEq_zAdd {x x' y y' : V} (hx : zEq x x') (hy : zEq y y') : zEq (zAdd x y) (zAdd x' y') := by
  unfold zEq at *; simp only [pi₁_zAdd, pi₂_zAdd]; linear_combination hx + hy

/-- `-ℤ` respects `=ℤ`. -/
lemma zEq_zNeg {x x' : V} (hx : zEq x x') : zEq (zNeg x) (zNeg x') := by
  unfold zEq at *; simp only [pi₁_zNeg, pi₂_zNeg]; linear_combination hx.symm

/-- `·ℤ` respects `=ℤ` in the first argument. -/
lemma zEq_zMul_left {x x' : V} (y : V) (hx : zEq x x') : zEq (zMul x y) (zMul x' y) := by
  unfold zEq at *; simp only [pi₁_zMul, pi₂_zMul]
  linear_combination π₁ y * hx + π₂ y * hx.symm

/-- `·ℤ` is commutative up to `=ℤ` (the codes are even equal). -/
lemma zMul_comm (x y : V) : zMul x y = zMul y x := by
  unfold zMul; congr 1 <;> ring

/-- `·ℤ` respects `=ℤ`. -/
lemma zEq_zMul {x x' y y' : V} (hx : zEq x x') (hy : zEq y y') :
    zEq (zMul x y) (zMul x' y') := by
  refine zEq_trans (zEq_zMul_left y hx) ?_
  rw [zMul_comm x' y, zMul_comm x' y']
  exact zEq_zMul_left x' hy

end Codes

/-! ### The quotient -/

/-- Unfolds `=ℤ` on the codes of ring expressions to an equation in `V` and proves it by `ring`. -/
local macro "zring" : tactic =>
  `(tactic| (simp only [zEq, pi₁_zAdd, pi₂_zAdd, pi₁_zMul, pi₂_zMul, pi₁_zNeg, pi₂_zNeg,
    pi₁_zNat, pi₂_zNat] <;> ring))

section Quotient

variable (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The setoid of codes modulo `=ℤ`. -/
def zSetoid : Setoid V := ⟨zEq, zEq_refl, zEq_symm, zEq_trans⟩

/-- The integers of the model `V`: codes of pairs `⟪m, n⟫`, meaning `m - n`, modulo `=ℤ`. -/
def ZCode : Type _ := Quotient (zSetoid V)

variable {V}

namespace ZCode

/-- The integer coded by `x`. -/
def mk (x : V) : ZCode V := Quotient.mk (zSetoid V) x

/-- Induction on the class of a code. -/
@[elab_as_elim] protected lemma ind {P : ZCode V → Prop} (h : ∀ x, P (mk x)) (a : ZCode V) :
    P a := Quotient.ind h a

/-- Two codes give the same integer iff they are `=ℤ`. -/
@[simp] lemma mk_eq_mk {x y : V} : mk x = mk y ↔ zEq x y := Quotient.eq (r := zSetoid V)

/-- `=ℤ`-equal codes give the same integer. -/
lemma mk_eq_of {x y : V} (h : zEq x y) : mk x = mk y := mk_eq_mk.2 h

/-- Every integer is coded by some `x`. -/
lemma exists_mk (a : ZCode V) : ∃ x, mk x = a := a.ind fun x ↦ ⟨x, rfl⟩

noncomputable instance : Zero (ZCode V) := ⟨mk (zNat 0)⟩
noncomputable instance : One (ZCode V) := ⟨mk (zNat 1)⟩
noncomputable instance : Add (ZCode V) :=
  ⟨Quotient.map₂ zAdd fun _ _ hx _ _ hy ↦ zEq_zAdd hx hy⟩
noncomputable instance : Neg (ZCode V) := ⟨Quotient.map zNeg fun _ _ hx ↦ zEq_zNeg hx⟩
noncomputable instance : Mul (ZCode V) :=
  ⟨Quotient.map₂ zMul fun _ _ hx _ _ hy ↦ zEq_zMul hx hy⟩

/-- The code `⟪0, 0⟫` is `0`. -/
lemma mk_zNat_zero : mk (zNat (0 : V)) = 0 := rfl
/-- The code `⟪1, 0⟫` is `1`. -/
lemma mk_zNat_one : mk (zNat (1 : V)) = 1 := rfl
/-- `+ℤ` on codes is addition. -/
@[simp] lemma mk_zAdd (x y : V) : mk (zAdd x y) = mk x + mk y := rfl
/-- `-ℤ` on codes is negation. -/
@[simp] lemma mk_zNeg (x : V) : mk (zNeg x) = -mk x := rfl
/-- `·ℤ` on codes is multiplication. -/
@[simp] lemma mk_zMul (x y : V) : mk (zMul x y) = mk x * mk y := rfl

noncomputable instance instCommRing : CommRing (ZCode V) where
  add_assoc a b c := by
    induction a using ZCode.ind; induction b using ZCode.ind; induction c using ZCode.ind
    exact mk_eq_of (by zring)
  zero_add a := by
    induction a using ZCode.ind
    exact mk_eq_of (by zring)
  add_zero a := by
    induction a using ZCode.ind
    exact mk_eq_of (by zring)
  add_comm a b := by
    induction a using ZCode.ind; induction b using ZCode.ind
    exact mk_eq_of (by zring)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    induction a using ZCode.ind
    exact mk_eq_of (by zring)
  mul_assoc a b c := by
    induction a using ZCode.ind; induction b using ZCode.ind; induction c using ZCode.ind
    exact mk_eq_of (by zring)
  one_mul a := by
    induction a using ZCode.ind
    exact mk_eq_of (by zring)
  mul_one a := by
    induction a using ZCode.ind
    exact mk_eq_of (by zring)
  zero_mul a := by
    induction a using ZCode.ind
    exact mk_eq_of (by zring)
  mul_zero a := by
    induction a using ZCode.ind
    exact mk_eq_of (by zring)
  left_distrib a b c := by
    induction a using ZCode.ind; induction b using ZCode.ind; induction c using ZCode.ind
    exact mk_eq_of (by zring)
  right_distrib a b c := by
    induction a using ZCode.ind; induction b using ZCode.ind; induction c using ZCode.ind
    exact mk_eq_of (by zring)
  mul_comm a b := by
    induction a using ZCode.ind; induction b using ZCode.ind
    exact mk_eq_of (by zring)

/-- The embedding of `V` into its integers, `n ↦ ⟪n, 0⟫`, as a semiring homomorphism. -/
noncomputable def ofV : V →+* ZCode V where
  toFun n := mk (zNat n)
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := mk_eq_of (by zring)
  map_mul' a b := mk_eq_of (by zring)

/-- `ofV n` is the integer coded by `⟪n, 0⟫`. -/
lemma ofV_apply (n : V) : ofV n = mk (zNat n) := rfl

/-- The embedding `ofV` is injective. -/
lemma ofV_injective : Function.Injective (ofV : V → ZCode V) := fun a b h ↦ by
  have := mk_eq_mk.1 h
  simpa [zEq] using this

/-- Numbers are equal iff their integers are. -/
@[simp] lemma ofV_inj {a b : V} : ofV a = ofV b ↔ a = b := ofV_injective.eq_iff

/-- The class of a code is `m - n`: `mk x = ofV (π₁ x) - ofV (π₂ x)`. -/
lemma mk_eq_sub (x : V) : mk x = ofV (π₁ x) - ofV (π₂ x) := by
  have h : mk x + ofV (π₂ x) = ofV (π₁ x) := mk_eq_of (by zring)
  rw [← h, add_sub_cancel_right]

/-- `=ℤ` is equality of integers. -/
lemma zEq_iff {x y : V} : zEq x y ↔ mk x = mk y := mk_eq_mk.symm

noncomputable instance : LE (ZCode V) := ⟨fun a b ↦ ∃ c : V, a + ofV c = b⟩

/-- `a ≤ b` iff `b - a` is a number: `∃ c : V, a + ofV c = b`. -/
lemma le_def {a b : ZCode V} : a ≤ b ↔ ∃ c : V, a + ofV c = b := Iff.rfl

/-- `≤ℤ` on codes is `≤` of the integers. -/
lemma zLe_iff {x y : V} : zLe x y ↔ mk x ≤ mk y := by
  rw [le_def, zLe, le_iff_exists_add]
  refine exists_congr fun c ↦ ?_
  rw [show mk x + ofV c = mk (zAdd x (zNat c)) from rfl, mk_eq_mk]
  simp only [zEq, pi₁_zAdd, pi₂_zAdd, pi₁_zNat, pi₂_zNat]
  constructor <;> intro h <;> linear_combination h.symm

/-- Every pair of integers is comparable. -/
lemma le_total' (a b : ZCode V) : a ≤ b ∨ b ≤ a := by
  induction a using ZCode.ind with | _ x => ?_
  induction b using ZCode.ind with | _ y => ?_
  rw [← zLe_iff, ← zLe_iff]
  exact le_total (π₁ x + π₂ y) (π₁ y + π₂ x) |>.imp id id

noncomputable instance instLinearOrder : LinearOrder (ZCode V) where
  le_refl a := ⟨0, by simp⟩
  le_trans a b c := by
    rintro ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, by rw [map_add, add_assoc]⟩
  le_antisymm a b := by
    rintro ⟨c₁, rfl⟩ ⟨c₂, h⟩
    have h0 : ofV (c₁ + c₂) = 0 := by
      have : a + ofV (c₁ + c₂) = a + 0 := by rw [map_add, ← add_assoc, h, add_zero]
      exact add_left_cancel this
    have hc : c₁ + c₂ = 0 := ofV_injective (by simpa using h0)
    have : c₁ = 0 := le_antisymm (le_self_add.trans hc.le) zero_le
    simp [this]
  le_total := le_total'
  toDecidableLE := Classical.decRel _

/-- `<ℤ` on codes is `<` of the integers. -/
lemma zLt_iff {x y : V} : zLt x y ↔ mk x < mk y := by
  rw [lt_iff_not_ge, ← zLe_iff, zLt, zLe, not_le]

/-- `x ≤ℤ y` iff not `y <ℤ x`. -/
lemma zLe_iff_not_zLt {x y : V} : zLe x y ↔ ¬zLt y x := by
  rw [zLt_iff, zLe_iff, not_lt]

/-- Addition on `ZCode V` is monotone. -/
noncomputable instance instIsOrderedAddMonoid : IsOrderedAddMonoid (ZCode V) where
  add_le_add_left a b := by
    rintro ⟨c, rfl⟩ d
    exact ⟨c, add_right_comm _ _ _⟩

/-- The integers, as numbers `ofV n`, are nonnegative. -/
lemma zero_le_ofV (n : V) : 0 ≤ ofV n := ⟨n, by simp⟩

/-- `ofV` is an order embedding. -/
@[simp] lemma ofV_le_ofV {a b : V} : ofV a ≤ ofV b ↔ a ≤ b := by
  rw [le_def, le_iff_exists_add]
  refine exists_congr fun c ↦ ?_
  rw [← map_add, ofV_inj, eq_comm]

/-- `ofV` is strictly monotone. -/
@[simp] lemma ofV_lt_ofV {a b : V} : ofV a < ofV b ↔ a < b := by
  simp only [lt_iff_not_ge, ofV_le_ofV]

/-- The product of two positive integers is positive. -/
lemma mul_pos' (a b : ZCode V) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  induction a using ZCode.ind with | _ x => ?_
  induction b using ZCode.ind with | _ y => ?_
  rw [← mk_zNat_zero, ← mk_zMul, ← zLt_iff, zLt]
  rw [← mk_zNat_zero, ← zLt_iff, zLt] at ha hb
  simp only [pi₁_zNat, pi₂_zNat, pi₁_zMul, pi₂_zMul, zero_add, add_zero] at ha hb ⊢
  generalize π₁ x = a at *
  generalize π₂ x = b at *
  generalize π₁ y = c at *
  generalize π₂ y = d at *
  obtain ⟨p, hp, rfl⟩ := lt_iff_exists_add.1 ha
  obtain ⟨q, hq, rfl⟩ := lt_iff_exists_add.1 hb
  calc (b + p) * d + b * (d + q) < (b + p) * d + b * (d + q) + p * q :=
        lt_add_of_pos_right _ (mul_pos hp hq)
    _ = (b + p) * (d + q) + b * d := by ring

/-- The integers of `V` are a strictly ordered ring. -/
noncomputable instance instIsStrictOrderedRing : IsStrictOrderedRing (ZCode V) :=
  haveI : ZeroLEOneClass (ZCode V) := ⟨⟨1, by simp⟩⟩
  haveI : Nontrivial (ZCode V) :=
    ⟨⟨0, 1, fun h ↦ (_root_.zero_lt_one : (0 : V) < 1).ne (ofV_injective (by simpa using h))⟩⟩
  IsStrictOrderedRing.of_mul_pos mul_pos'

/-- `|·|` on codes is the absolute value of the integer. -/
@[simp] lemma mk_zAbs (x : V) : mk (zAbs x) = |mk x| := by
  unfold zAbs
  by_cases h : π₁ x < π₂ x
  · have hx : mk x < 0 := by
      rw [← mk_zNat_zero, ← zLt_iff, zLt]; simpa using h
    simp only [h, ↓reduceIte]; rw [ abs_of_neg hx, mk_zNeg]
  · have hx : 0 ≤ mk x := by
      rw [← mk_zNat_zero, ← zLe_iff, zLe]; simpa using h
    simp only [h, ↓reduceIte]; rw [abs_of_nonneg hx]

/-- A positive integer is at least `1`. -/
lemma one_le_of_pos {a : ZCode V} (h : 0 < a) : 1 ≤ a := by
  induction a using ZCode.ind with | _ x => ?_
  rw [← mk_zNat_zero, ← zLt_iff, zLt] at h
  rw [← mk_zNat_one, ← zLe_iff, zLe]
  simp only [pi₁_zNat, pi₂_zNat, zero_add, add_zero] at h ⊢
  rw [add_comm]
  exact succ_le_iff_lt.mpr h

/-- The code of a number as an integer: `mk (zNat n) = ofV n`. -/
@[simp] lemma mk_zNat (n : V) : mk (zNat n) = ofV n := rfl

end ZCode

end Quotient

/-! ### Definability -/

section Bounds

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! A function that is bounded by a polynomial can be substituted into a bounded formula, so the
code-level operations are registered as bounded functions (`Arithmetic.Bounded`) for Foundation's
`definability`. -/

/-- The sum of bounded functions is bounded. -/
lemma bounded_add {k : ℕ} {f g : (Fin k → V) → V} (hf : Bounded f) (hg : Bounded g) :
    Bounded fun v ↦ f v + g v := Bounded₂.comp (f := (· + ·)) inferInstance hf hg

/-- The product of bounded functions is bounded. -/
lemma bounded_mul {k : ℕ} {f g : (Fin k → V) → V} (hf : Bounded f) (hg : Bounded g) :
    Bounded fun v ↦ f v * g v := Bounded₂.comp (f := (· * ·)) inferInstance hf hg

/-- `π₁` of a bounded function is bounded. -/
lemma bounded_pi₁ {k : ℕ} {f : (Fin k → V) → V} (hf : Bounded f) : Bounded fun v ↦ π₁ (f v) :=
  Bounded₁.comp inferInstance hf

/-- `π₂` of a bounded function is bounded. -/
lemma bounded_pi₂ {k : ℕ} {f : (Fin k → V) → V} (hf : Bounded f) : Bounded fun v ↦ π₂ (f v) :=
  Bounded₁.comp inferInstance hf

/-- The pair of bounded functions is bounded. -/
lemma bounded_pair {k : ℕ} {f g : (Fin k → V) → V} (hf : Bounded f) (hg : Bounded g) :
    Bounded fun v ↦ ⟪f v, g v⟫ := Bounded₂.comp (f := pair) inferInstance hf hg

/-- The code `⟪n, 0⟫` is bounded. -/
instance zNat_bounded : Bounded₁ (zNat : V → V) :=
  bounded_pair (Bounded.var 0) (Bounded.const 0)

/-- `+ℤ` is bounded. -/
instance zAdd_bounded : Bounded₂ (zAdd : V → V → V) :=
  bounded_pair (bounded_add (bounded_pi₁ (Bounded.var 0)) (bounded_pi₁ (Bounded.var 1)))
    (bounded_add (bounded_pi₂ (Bounded.var 0)) (bounded_pi₂ (Bounded.var 1)))

/-- `-ℤ` is bounded. -/
instance zNeg_bounded : Bounded₁ (zNeg : V → V) :=
  bounded_pair (bounded_pi₂ (Bounded.var 0)) (bounded_pi₁ (Bounded.var 0))

/-- `·ℤ` is bounded. -/
instance zMul_bounded : Bounded₂ (zMul : V → V → V) :=
  bounded_pair
    (bounded_add (bounded_mul (bounded_pi₁ (Bounded.var 0)) (bounded_pi₁ (Bounded.var 1)))
      (bounded_mul (bounded_pi₂ (Bounded.var 0)) (bounded_pi₂ (Bounded.var 1))))
    (bounded_add (bounded_mul (bounded_pi₁ (Bounded.var 0)) (bounded_pi₂ (Bounded.var 1)))
      (bounded_mul (bounded_pi₂ (Bounded.var 0)) (bounded_pi₁ (Bounded.var 1))))

/-- `|·|` on codes is bounded: it is at most the code or its negative. -/
instance zAbs_bounded : Bounded₁ (zAbs : V → V) := by
  obtain ⟨t, ht⟩ := bounded_add (V := V) (k := 1) (f := fun v ↦ zNeg (v 0)) (g := fun v ↦ v 0)
    inferInstance (Bounded.var 0)
  refine ⟨t, fun v ↦ le_trans ?_ (ht v)⟩
  unfold zAbs
  split_ifs
  · exact le_self_add
  · exact le_add_self

/-- `zNat` of a bounded function is bounded. -/
lemma bounded_zNat {k : ℕ} {f : (Fin k → V) → V} (hf : Bounded f) :
    Bounded fun v ↦ zNat (f v) := Bounded₁.comp inferInstance hf

/-- `zAdd` of bounded functions is bounded. -/
lemma bounded_zAdd {k : ℕ} {f g : (Fin k → V) → V} (hf : Bounded f) (hg : Bounded g) :
    Bounded fun v ↦ zAdd (f v) (g v) := Bounded₂.comp inferInstance hf hg

/-- `zNeg` of a bounded function is bounded. -/
lemma bounded_zNeg {k : ℕ} {f : (Fin k → V) → V} (hf : Bounded f) :
    Bounded fun v ↦ zNeg (f v) := Bounded₁.comp inferInstance hf

/-- `zMul` of bounded functions is bounded. -/
lemma bounded_zMul {k : ℕ} {f g : (Fin k → V) → V} (hf : Bounded f) (hg : Bounded g) :
    Bounded fun v ↦ zMul (f v) (g v) := Bounded₂.comp inferInstance hf hg

/-- `zAbs` of a bounded function is bounded. -/
lemma bounded_zAbs {k : ℕ} {f : (Fin k → V) → V} (hf : Bounded f) :
    Bounded fun v ↦ zAbs (f v) := Bounded₁.comp inferInstance hf

end Bounds

section Definability

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `=ℤ` is `Σ⁰₀` (bounded) in the codes. -/
instance zEq_definable : 𝚺ᴬ₀-Relation (zEq : V → V → Prop) := by
  unfold zEq; definability

/-- `<ℤ` is `Σ⁰₀` in the codes. -/
instance zLt_definable : 𝚺ᴬ₀-Relation (zLt : V → V → Prop) := by
  unfold zLt; definability

/-- `≤ℤ` is `Σ⁰₀` in the codes. -/
instance zLe_definable : 𝚺ᴬ₀-Relation (zLe : V → V → Prop) := by
  unfold zLe; definability

/-- `n ↦ ⟪n, 0⟫` is `Σ⁰₀` in the codes. -/
instance zNat_definable : 𝚺ᴬ₀-Function₁ (zNat : V → V) := by
  unfold zNat; definability

/-- `+ℤ` is `Σ⁰₀` in the codes. -/
instance zAdd_definable : 𝚺ᴬ₀-Function₂ (zAdd : V → V → V) := by
  unfold zAdd; definability

/-- `-ℤ` is `Σ⁰₀` in the codes. -/
instance zNeg_definable : 𝚺ᴬ₀-Function₁ (zNeg : V → V) := by
  unfold zNeg; definability

/-- `·ℤ` is `Σ⁰₀` in the codes. -/
instance zMul_definable : 𝚺ᴬ₀-Function₂ (zMul : V → V → V) := by
  unfold zMul; definability

/-- `|·|` on codes is `Σ⁰₀`: its graph is a bounded formula. -/
instance zAbs_definable : 𝚺ᴬ₀-Function₁ (zAbs : V → V) := by
  have : 𝚺ᴬ₀-Relation fun y x : V ↦ (π₁ x < π₂ x ∧ y = ⟪π₂ x, π₁ x⟫) ∨ (¬π₁ x < π₂ x ∧ y = x) := by
    definability
  refine this.of_iff fun v ↦ ?_
  by_cases h : π₁ (v 1) < π₂ (v 1) <;> simp [zAbs, zNeg, h]

end Definability

/-! ### Rules for `rm_definability`

The codes of integers are numbers of the model, so the code-level atoms are definable functions
and `Δ⁰₁` predicates of the model, built from `+`, `·`, `<`, `=` and the pairing function. -/

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N}

namespace DefinableFn

/-- The code `⟪n, 0⟫` of a definable number is definable. -/
lemma zNat (hf : DefinableFn f) : DefinableFn fun v ↦ ReverseMath.zNat (f v) :=
  pair hf (const 0)

/-- `+ℤ` of definable codes is definable. -/
lemma zAdd (hf : DefinableFn f) (hg : DefinableFn g) :
    DefinableFn fun v ↦ ReverseMath.zAdd (f v) (g v) :=
  pair ((pi₁ hf).add (pi₁ hg)) ((pi₂ hf).add (pi₂ hg))

/-- `-ℤ` of a definable code is definable. -/
lemma zNeg (hf : DefinableFn f) : DefinableFn fun v ↦ ReverseMath.zNeg (f v) :=
  pair (pi₂ hf) (pi₁ hf)

/-- `·ℤ` of definable codes is definable. -/
lemma zMul (hf : DefinableFn f) (hg : DefinableFn g) :
    DefinableFn fun v ↦ ReverseMath.zMul (f v) (g v) :=
  pair (((pi₁ hf).mul (pi₁ hg)).add ((pi₂ hf).mul (pi₂ hg)))
    (((pi₁ hf).mul (pi₂ hg)).add ((pi₂ hf).mul (pi₁ hg)))

end DefinableFn

namespace Definable

variable {c : FormulaClass}

/-- `=ℤ` of definable codes. -/
lemma zEq (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ ReverseMath.zEq (f v) (g v) :=
  eq_fn hc ((DefinableFn.pi₁ hf).add (DefinableFn.pi₂ hg))
    ((DefinableFn.pi₂ hf).add (DefinableFn.pi₁ hg))

/-- `<ℤ` of definable codes. -/
lemma zLt (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ ReverseMath.zLt (f v) (g v) :=
  lt_fn hc ((DefinableFn.pi₁ hf).add (DefinableFn.pi₂ hg))
    ((DefinableFn.pi₁ hg).add (DefinableFn.pi₂ hf))

/-- `≤ℤ` of definable codes. -/
lemma zLe (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ ReverseMath.zLe (f v) (g v) :=
  le_fn hc ((DefinableFn.pi₁ hf).add (DefinableFn.pi₂ hg))
    ((DefinableFn.pi₁ hg).add (DefinableFn.pi₂ hf))

end Definable

end Model

/-- `|·|` of a definable code is definable (case distinction on `π₁ x < π₂ x`). -/
lemma Model.DefinableFn.zAbs {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k : ℕ}
    {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : Model.DefinableFn f) :
    Model.DefinableFn fun v ↦ ReverseMath.zAbs (f v) := by
  have hP : 𝔐.DeltaDefinable 1 fun v ↦ π₁ (f v) < π₂ (f v) :=
    ⟨Model.Definable.lt_fn (by simp) hf.pi₁ hf.pi₂, Model.Definable.lt_fn (by simp) hf.pi₁ hf.pi₂⟩
  unfold ReverseMath.zAbs
  exact hf.zNeg.ite hP hf

attribute [rm_definability]
  Model.DefinableFn.zNat Model.DefinableFn.zAdd Model.DefinableFn.zNeg Model.DefinableFn.zMul
  Model.DefinableFn.zAbs Model.Definable.zEq Model.Definable.zLt Model.Definable.zLe

end ReverseMath
