module

public import ReverseMath.Numbers.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The rationals of a model of arithmetic

Simpson's coding of the rationals ([Simpson2009], §II.4): a rational is a pair `⟪a, b⟫` of integer
codes ([`Numbers.Int`](##ReverseMath.Numbers.Int)) with `b >ℤ 0`, meaning `a / b`. This file
defines `=ℚ`, `<ℚ`, `+`, `-`, `·`, `|·|` on codes for any model `V` of `𝗜𝚺₁`, shows that they
are bounded and known to `rm_definability`, and builds the rationals `QCode V` as the quotient of
the valid codes by `=ℚ`, an ordered field.

## Main definitions

* `qValid`: `⟪a, b⟫` is a rational code, `b >ℤ 0`.
* `qEq`, `qLt`, `qLe`: `=ℚ`, `<ℚ`, `≤ℚ` on codes.
* `qAdd`, `qNeg`, `qSub`, `qMul`, `qInv`, `qAbs`, `qOfZ`: `+`, unary `-`, binary `-`, `·`, `⁻¹`,
  `|·|` and the code `⟪z, 1⟫` of an integer code.
* `qInvPow2`: the code `⟪1, 2 ^ k⟫` of `2⁻ᵏ`.
* `QCode V`: the valid codes modulo `=ℚ`; `QCode.mk x hx` takes a valid code to its class.
* `QCode.ofZ`, `QCode.ofV`: the embeddings of the integers and of `V` as ring homomorphisms.
* `QCode.twoInvPow k`: the rational `2⁻ᵏ`.

## Main results

* `QCode.instField`, `QCode.instLinearOrder`, `QCode.instIsStrictOrderedRing`: the rationals of
  `V` are an ordered field, so `ring`, `field_simp`, `linarith`, `positivity`, `abs` and the
  ordered-field lemmas of Mathlib apply.
* `QCode.mk_qAdd`, `mk_qSub`, `mk_qMul`, `mk_qNeg`, `mk_qInv`, `mk_qAbs`, `qEq_iff`, `qLt_iff`,
  `qLe_iff`: the code-level operations and relations are those of `QCode V`.
* `QCode.twoInvPow_add`, `twoInvPow_succ`, `twoInvPow_pos`, `twoInvPow_antitone`,
  `exists_twoInvPow_lt`: the rationals `2⁻ᵏ` and that they get below every positive rational.
* `QCode.exists_forall_twoInvPow_lt`, `exists_forall_mul_twoInvPow_lt`,
  `le_of_forall_mul_twoInvPow`: limit arguments with `2⁻ᵐ`, used for the reals.
* `QCode.exists_ofV_lt`: every rational is below a number of `V`.
* `QCode.rep`: a valid code of a rational.
* `QCode.induction_on₂`, `induction_on₃`: induction on the classes of codes.
* `qAdd_definable` and its siblings: the code-level relations and operations are `Σ⁰₀`
  (`qInvPow2` is not: `2 ^ k` is not bounded by a polynomial in `k`; it is `Σ⁰₁`).
* `Model.DefinableFn.qAdd`, `Model.Definable.qLt`, …: rules of
  [`rm_definability`](##ReverseMath.Meta.Definability).

## Implementation notes

* A rational code is `⟪a, b⟫` with `a`, `b` integer codes; its numerator and denominator in the
  ring `ZCode V` are `qNum x` and `qDen x`. All code-level facts reduce to identities in the
  commutative ring `ZCode V`, proved by `ring`; cancelling a positive denominator is where
  validity is used.
* `=ℚ` is an equivalence relation only on valid codes, so `QCode V` is a quotient of the subtype
  of valid codes.
* The inverse of the field is chosen classically; `mk_qInv` shows that it is the code-level
  `qInv`.

## See also

* [`Numbers.Int`](##ReverseMath.Numbers.Int): the integers.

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

/-- `⟪a, b⟫` is a rational code: its denominator `b` is `>ℤ 0`. -/
def qValid (x : V) : Prop := zLt (zNat 0) (π₂ x)

/-- `=ℚ` on codes: `a / b = c / d` iff `a ·ℤ d =ℤ c ·ℤ b`. -/
def qEq (x y : V) : Prop := zEq (zMul (π₁ x) (π₂ y)) (zMul (π₁ y) (π₂ x))

/-- `<ℚ` on codes (for valid codes): `a / b < c / d` iff `a ·ℤ d <ℤ c ·ℤ b`. -/
def qLt (x y : V) : Prop := zLt (zMul (π₁ x) (π₂ y)) (zMul (π₁ y) (π₂ x))

/-- `≤ℚ` on codes (for valid codes). -/
def qLe (x y : V) : Prop := zLe (zMul (π₁ x) (π₂ y)) (zMul (π₁ y) (π₂ x))

/-- The code `⟪z, 1⟫` of the integer code `z` as a rational. -/
noncomputable def qOfZ (z : V) : V := ⟪z, zNat 1⟫

/-- `+` on codes: `a / b + c / d = (a d + c b) / (b d)`. -/
noncomputable def qAdd (x y : V) : V :=
  ⟪zAdd (zMul (π₁ x) (π₂ y)) (zMul (π₁ y) (π₂ x)), zMul (π₂ x) (π₂ y)⟫

/-- `-` on codes. -/
noncomputable def qNeg (x : V) : V := ⟪zNeg (π₁ x), π₂ x⟫

/-- Binary `-` on codes: `x + (-y)`. -/
noncomputable def qSub (x y : V) : V := qAdd x (qNeg y)

/-- `·` on codes. -/
noncomputable def qMul (x y : V) : V := ⟪zMul (π₁ x) (π₁ y), zMul (π₂ x) (π₂ y)⟫

/-- `|·|` on codes: the absolute value of the numerator. -/
noncomputable def qAbs (x : V) : V := ⟪zAbs (π₁ x), π₂ x⟫

/-- `⁻¹` on codes: `a / b ↦ b / a` or `(-b) / (-a)`, with the sign making the denominator
positive; `0` for `a = 0`. -/
noncomputable def qInv (x : V) : V :=
  open Classical in
  if zLt (zNat 0) (π₁ x) then ⟪π₂ x, π₁ x⟫
  else if zLt (π₁ x) (zNat 0) then ⟪zNeg (π₂ x), zNeg (π₁ x)⟫ else qOfZ (zNat 0)

/-- The code `⟪1, 2 ^ k⟫` of the rational `2⁻ᵏ`. -/
noncomputable def qInvPow2 (k : V) : V := ⟪zNat 1, zNat (Exp.exp k)⟫

/-- The numerator of `qOfZ z` is `z`. -/
@[simp] lemma pi₁_qOfZ (z : V) : π₁ (qOfZ z) = z := pi₁_pair _ _
/-- The denominator of `qOfZ z` is `1`. -/
@[simp] lemma pi₂_qOfZ (z : V) : π₂ (qOfZ z) = zNat 1 := pi₂_pair _ _
/-- The numerator of a sum. -/
@[simp] lemma pi₁_qAdd (x y : V) :
    π₁ (qAdd x y) = zAdd (zMul (π₁ x) (π₂ y)) (zMul (π₁ y) (π₂ x)) := pi₁_pair _ _
/-- The denominator of a sum. -/
@[simp] lemma pi₂_qAdd (x y : V) : π₂ (qAdd x y) = zMul (π₂ x) (π₂ y) := pi₂_pair _ _
/-- The numerator of a negative. -/
@[simp] lemma pi₁_qNeg (x : V) : π₁ (qNeg x) = zNeg (π₁ x) := pi₁_pair _ _
/-- The denominator of a negative. -/
@[simp] lemma pi₂_qNeg (x : V) : π₂ (qNeg x) = π₂ x := pi₂_pair _ _
/-- The numerator of a product. -/
@[simp] lemma pi₁_qMul (x y : V) : π₁ (qMul x y) = zMul (π₁ x) (π₁ y) := pi₁_pair _ _
/-- The denominator of a product. -/
@[simp] lemma pi₂_qMul (x y : V) : π₂ (qMul x y) = zMul (π₂ x) (π₂ y) := pi₂_pair _ _
/-- The numerator of an absolute value. -/
@[simp] lemma pi₁_qAbs (x : V) : π₁ (qAbs x) = zAbs (π₁ x) := pi₁_pair _ _
/-- The denominator of an absolute value. -/
@[simp] lemma pi₂_qAbs (x : V) : π₂ (qAbs x) = π₂ x := pi₂_pair _ _
/-- The numerator of `2⁻ᵏ` is `1`. -/
@[simp] lemma pi₁_qInvPow2 (k : V) : π₁ (qInvPow2 k) = zNat 1 := pi₁_pair _ _
/-- The denominator of `2⁻ᵏ` is `2 ^ k`. -/
@[simp] lemma pi₂_qInvPow2 (k : V) : π₂ (qInvPow2 k) = zNat (Exp.exp k) := pi₂_pair _ _

/-- The numerator of a rational code, as an element of the ring `ZCode V`. -/
noncomputable def qNum (x : V) : ZCode V := ZCode.mk (π₁ x)

/-- The denominator of a rational code, as an element of the ring `ZCode V`. -/
noncomputable def qDen (x : V) : ZCode V := ZCode.mk (π₂ x)

/-- The numerator of `qOfZ z`. -/
@[simp] lemma qNum_qOfZ (z : V) : qNum (qOfZ z) = ZCode.mk z := by simp [qNum]
/-- The denominator of `qOfZ z`. -/
@[simp] lemma qDen_qOfZ (z : V) : qDen (qOfZ z) = 1 := by simp [qDen]
/-- The numerator of a sum: `a / b + c / d = (a d + c b) / (b d)`. -/
@[simp] lemma qNum_qAdd (x y : V) : qNum (qAdd x y) = qNum x * qDen y + qNum y * qDen x := by
  simp [qNum, qDen]
/-- The denominator of a sum. -/
@[simp] lemma qDen_qAdd (x y : V) : qDen (qAdd x y) = qDen x * qDen y := by simp [qDen]
/-- The numerator of a negative. -/
@[simp] lemma qNum_qNeg (x : V) : qNum (qNeg x) = -qNum x := by simp [qNum]
/-- The denominator of a negative. -/
@[simp] lemma qDen_qNeg (x : V) : qDen (qNeg x) = qDen x := by simp [qDen]
/-- The numerator of a product. -/
@[simp] lemma qNum_qMul (x y : V) : qNum (qMul x y) = qNum x * qNum y := by simp [qNum]
/-- The denominator of a product. -/
@[simp] lemma qDen_qMul (x y : V) : qDen (qMul x y) = qDen x * qDen y := by simp [qDen]
/-- The numerator of an absolute value. -/
@[simp] lemma qNum_qAbs (x : V) : qNum (qAbs x) = |qNum x| := by simp [qNum]
/-- The denominator of an absolute value. -/
@[simp] lemma qDen_qAbs (x : V) : qDen (qAbs x) = qDen x := by simp [qDen]
/-- The numerator of `2⁻ᵏ`. -/
@[simp] lemma qNum_qInvPow2 (k : V) : qNum (qInvPow2 k) = 1 := by simp [qNum]
/-- The denominator of `2⁻ᵏ`. -/
@[simp] lemma qDen_qInvPow2 (k : V) : qDen (qInvPow2 k) = ZCode.ofV (Exp.exp k) := by simp [qDen]

/-- A code is valid iff its denominator is a positive integer. -/
lemma qValid_iff {x : V} : qValid x ↔ 0 < qDen x := by
  rw [qValid, ZCode.zLt_iff, ZCode.mk_zNat_zero]; rfl

/-- `=ℚ` is cross-multiplication in `ZCode V`. -/
lemma qEq_iff {x y : V} : qEq x y ↔ qNum x * qDen y = qNum y * qDen x := by
  rw [qEq, ZCode.zEq_iff, ZCode.mk_zMul, ZCode.mk_zMul]; rfl

/-- `<ℚ` is cross-multiplication in `ZCode V`. -/
lemma qLt_iff {x y : V} : qLt x y ↔ qNum x * qDen y < qNum y * qDen x := by
  rw [qLt, ZCode.zLt_iff, ZCode.mk_zMul, ZCode.mk_zMul]; rfl

/-- `≤ℚ` is cross-multiplication in `ZCode V`. -/
lemma qLe_iff {x y : V} : qLe x y ↔ qNum x * qDen y ≤ qNum y * qDen x := by
  rw [qLe, ZCode.zLe_iff, ZCode.mk_zMul, ZCode.mk_zMul]; rfl

/-- The code of an integer is valid. -/
lemma qValid_qOfZ (z : V) : qValid (qOfZ z) := qValid_iff.2 (by simp)

/-- Sums of valid codes are valid. -/
lemma qValid_qAdd {x y : V} (hx : qValid x) (hy : qValid y) : qValid (qAdd x y) :=
  qValid_iff.2 (by rw [qDen_qAdd]; exact mul_pos (qValid_iff.1 hx) (qValid_iff.1 hy))

/-- Negatives of valid codes are valid. -/
lemma qValid_qNeg {x : V} (hx : qValid x) : qValid (qNeg x) :=
  qValid_iff.2 (by rw [qDen_qNeg]; exact qValid_iff.1 hx)

/-- Differences of valid codes are valid. -/
lemma qValid_qSub {x y : V} (hx : qValid x) (hy : qValid y) : qValid (qSub x y) :=
  qValid_qAdd hx (qValid_qNeg hy)

/-- Products of valid codes are valid. -/
lemma qValid_qMul {x y : V} (hx : qValid x) (hy : qValid y) : qValid (qMul x y) :=
  qValid_iff.2 (by rw [qDen_qMul]; exact mul_pos (qValid_iff.1 hx) (qValid_iff.1 hy))

/-- Absolute values of valid codes are valid. -/
lemma qValid_qAbs {x : V} (hx : qValid x) : qValid (qAbs x) :=
  qValid_iff.2 (by rw [qDen_qAbs]; exact qValid_iff.1 hx)

/-- The code `2⁻ᵏ` is valid. -/
lemma qValid_qInvPow2 (k : V) : qValid (qInvPow2 k) :=
  qValid_iff.2 (by
    rw [qDen_qInvPow2, ← map_zero (ZCode.ofV (V := V)), ZCode.ofV_lt_ofV]
    exact exp_pos k)

/-- The inverse of a code is valid (whether or not the code is). -/
lemma qValid_qInv (x : V) : qValid (qInv x) := by
  unfold qInv
  split_ifs with h₁ h₂
  · simpa [qValid] using h₁
  · rw [qValid, pi₂_pair, ZCode.zLt_iff] at *
    simpa using h₂
  · exact qValid_qOfZ _

/-- `=ℚ` is reflexive. -/
lemma qEq_refl (x : V) : qEq x x := qEq_iff.2 rfl

/-- `=ℚ` is symmetric. -/
lemma qEq_symm {x y : V} (h : qEq x y) : qEq y x := qEq_iff.2 (qEq_iff.1 h).symm

/-- `=ℚ` is transitive on valid codes (cancelling the middle denominator). -/
lemma qEq_trans {x y z : V} (hy : qValid y) (h₁ : qEq x y) (h₂ : qEq y z) : qEq x z := by
  rw [qEq_iff] at *
  have hy' : qDen y ≠ 0 := (qValid_iff.1 hy).ne'
  refine mul_right_cancel₀ hy' ?_
  linear_combination qDen z * h₁ + qDen x * h₂

/-- `+` respects `=ℚ`. -/
lemma qEq_qAdd {x x' y y' : V} (hx : qEq x x') (hy : qEq y y') :
    qEq (qAdd x y) (qAdd x' y') := by
  rw [qEq_iff] at *
  simp only [qNum_qAdd, qDen_qAdd]
  linear_combination (qDen y * qDen y') * hx + (qDen x * qDen x') * hy

/-- `-` respects `=ℚ`. -/
lemma qEq_qNeg {x x' : V} (hx : qEq x x') : qEq (qNeg x) (qNeg x') := by
  rw [qEq_iff] at *
  simp only [qNum_qNeg, qDen_qNeg]
  linear_combination -hx

/-- `·` respects `=ℚ`. -/
lemma qEq_qMul {x x' y y' : V} (hx : qEq x x') (hy : qEq y y') :
    qEq (qMul x y) (qMul x' y') := by
  rw [qEq_iff] at *
  simp only [qNum_qMul, qDen_qMul]
  linear_combination (qNum y * qDen y') * hx + (qNum x' * qDen x) * hy

/-- `≤ℚ` respects `=ℚ` on valid codes, in one direction (the other is symmetric). -/
private lemma qLe_congr_aux {x x' y y' : V} (hx : qValid x) (hx' : qValid x') (hy : qValid y)
    (hy' : qValid y') (h₁ : qEq x x') (h₂ : qEq y y') (h : qLe x y) : qLe x' y' := by
  rw [qEq_iff] at h₁ h₂
  rw [qLe_iff] at *
  have pb := qValid_iff.1 hx
  have pb' := qValid_iff.1 hx'
  have pd := qValid_iff.1 hy
  have pd' := qValid_iff.1 hy'
  have h3 := mul_le_mul_of_nonneg_right h (mul_pos pb' pd').le
  refine le_of_mul_le_mul_right ?_ (mul_pos pb pd)
  calc qNum x' * qDen y' * (qDen x * qDen y)
      = qNum x * qDen y * (qDen x' * qDen y') := by
        linear_combination (-(qDen y * qDen y')) * h₁
    _ ≤ qNum y * qDen x * (qDen x' * qDen y') := h3
    _ = qNum y' * qDen x' * (qDen x * qDen y) := by
        linear_combination (qDen x * qDen x') * h₂

/-- `≤ℚ` respects `=ℚ` on valid codes. -/
lemma qLe_congr {x x' y y' : V} (hx : qValid x) (hx' : qValid x') (hy : qValid y)
    (hy' : qValid y') (h₁ : qEq x x') (h₂ : qEq y y') : qLe x y ↔ qLe x' y' :=
  ⟨qLe_congr_aux hx hx' hy hy' h₁ h₂, qLe_congr_aux hx' hx hy' hy (qEq_symm h₁) (qEq_symm h₂)⟩

/-- On valid codes, `x <ℚ y` iff not `y ≤ℚ x`. -/
lemma qLt_iff_not_qLe {x y : V} : qLt x y ↔ ¬qLe y x := by
  rw [qLt_iff, qLe_iff, not_le]

end Codes

/-! ### The quotient -/

/-- Unfolds `=ℚ` on the codes of field expressions to an equation in `ZCode V` and proves it by
`ring`. -/
local macro "qring" : tactic =>
  `(tactic| (rw [qEq_iff]; simp only [qNum_qAdd, qDen_qAdd, qNum_qMul, qDen_qMul, qNum_qNeg,
    qDen_qNeg, qNum_qOfZ, qDen_qOfZ, ZCode.mk_zNat_zero, ZCode.mk_zNat_one] <;> ring))

section Quotient

variable (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The setoid of valid rational codes modulo `=ℚ`. -/
def qSetoid : Setoid {x : V // qValid x} :=
  ⟨fun x y ↦ qEq x.1 y.1, fun x ↦ qEq_refl x.1, qEq_symm, fun {_ y _} h₁ h₂ ↦ qEq_trans y.2 h₁ h₂⟩

/-- The rationals of the model `V`: valid codes `⟪a, b⟫`, meaning `a / b`, modulo `=ℚ`. -/
def QCode : Type _ := Quotient (qSetoid V)

variable {V}

namespace QCode

/-- The rational coded by the valid code `x`. -/
def mk (x : V) (hx : qValid x) : QCode V := Quotient.mk (qSetoid V) ⟨x, hx⟩

/-- Induction on the class of a valid code. -/
@[elab_as_elim] protected lemma ind {P : QCode V → Prop} (h : ∀ x hx, P (mk x hx)) (a : QCode V) :
    P a := Quotient.ind (fun x ↦ h x.1 x.2) a

/-- Induction on the classes of two valid codes. -/
@[elab_as_elim] protected lemma induction_on₂ {P : QCode V → QCode V → Prop} (a b : QCode V)
    (h : ∀ x hx y hy, P (mk x hx) (mk y hy)) : P a b :=
  a.ind fun x hx ↦ b.ind fun y hy ↦ h x hx y hy

/-- Induction on the classes of three valid codes. -/
@[elab_as_elim] protected lemma induction_on₃ {P : QCode V → QCode V → QCode V → Prop}
    (a b c : QCode V) (h : ∀ x hx y hy z hz, P (mk x hx) (mk y hy) (mk z hz)) : P a b c :=
  a.ind fun x hx ↦ b.ind fun y hy ↦ c.ind fun z hz ↦ h x hx y hy z hz

/-- Two valid codes give the same rational iff they are `=ℚ`. -/
lemma mk_eq_mk {x y : V} {hx : qValid x} {hy : qValid y} : mk x hx = mk y hy ↔ qEq x y :=
  Quotient.eq (r := qSetoid V)

/-- `=ℚ`-equal valid codes give the same rational. -/
lemma mk_eq_of {x y : V} {hx : qValid x} {hy : qValid y} (h : qEq x y) : mk x hx = mk y hy :=
  mk_eq_mk.2 h

noncomputable instance : Zero (QCode V) := ⟨mk (qOfZ (zNat 0)) (qValid_qOfZ _)⟩
noncomputable instance : One (QCode V) := ⟨mk (qOfZ (zNat 1)) (qValid_qOfZ _)⟩
noncomputable instance : Add (QCode V) :=
  ⟨Quotient.map₂ (fun x y ↦ ⟨qAdd x.1 y.1, qValid_qAdd x.2 y.2⟩)
    fun _ _ hx _ _ hy ↦ qEq_qAdd hx hy⟩
noncomputable instance : Neg (QCode V) :=
  ⟨Quotient.map (fun x ↦ ⟨qNeg x.1, qValid_qNeg x.2⟩) fun _ _ hx ↦ qEq_qNeg hx⟩
noncomputable instance : Mul (QCode V) :=
  ⟨Quotient.map₂ (fun x y ↦ ⟨qMul x.1 y.1, qValid_qMul x.2 y.2⟩)
    fun _ _ hx _ _ hy ↦ qEq_qMul hx hy⟩

/-- The code `⟪0, 1⟫` is `0`. -/
lemma mk_qOfZ_zero : mk (qOfZ (zNat (0 : V))) (qValid_qOfZ _) = 0 := rfl
/-- The code `⟪1, 1⟫` is `1`. -/
lemma mk_qOfZ_one : mk (qOfZ (zNat (1 : V))) (qValid_qOfZ _) = 1 := rfl
/-- `+` on codes is addition. -/
@[simp] lemma mk_qAdd {x y : V} (hx : qValid x) (hy : qValid y) :
    mk (qAdd x y) (qValid_qAdd hx hy) = mk x hx + mk y hy := rfl
/-- `-` on codes is negation. -/
@[simp] lemma mk_qNeg {x : V} (hx : qValid x) : mk (qNeg x) (qValid_qNeg hx) = -mk x hx := rfl
/-- `·` on codes is multiplication. -/
@[simp] lemma mk_qMul {x y : V} (hx : qValid x) (hy : qValid y) :
    mk (qMul x y) (qValid_qMul hx hy) = mk x hx * mk y hy := rfl

/-- The ring laws hold on codes by `ring` in `ZCode V` (`qring`); each reads as the identity on
codes. -/
noncomputable instance instCommRing : CommRing (QCode V) where
  add_assoc a b c := QCode.induction_on₃ a b c fun _ _ _ _ _ _ ↦ mk_eq_of (by qring)
  zero_add a := a.ind fun _ _ ↦ mk_eq_of (by qring)
  add_zero a := a.ind fun _ _ ↦ mk_eq_of (by qring)
  add_comm a b := QCode.induction_on₂ a b fun _ _ _ _ ↦ mk_eq_of (by qring)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := a.ind fun _ _ ↦ mk_eq_of (by qring)
  mul_assoc a b c := QCode.induction_on₃ a b c fun _ _ _ _ _ _ ↦ mk_eq_of (by qring)
  one_mul a := a.ind fun _ _ ↦ mk_eq_of (by qring)
  mul_one a := a.ind fun _ _ ↦ mk_eq_of (by qring)
  zero_mul a := a.ind fun _ _ ↦ mk_eq_of (by qring)
  mul_zero a := a.ind fun _ _ ↦ mk_eq_of (by qring)
  left_distrib a b c := QCode.induction_on₃ a b c fun _ _ _ _ _ _ ↦ mk_eq_of (by qring)
  right_distrib a b c := QCode.induction_on₃ a b c fun _ _ _ _ _ _ ↦ mk_eq_of (by qring)
  mul_comm a b := QCode.induction_on₂ a b fun _ _ _ _ ↦ mk_eq_of (by qring)

/-- Binary `-` on codes is subtraction. -/
@[simp] lemma mk_qSub {x y : V} (hx : qValid x) (hy : qValid y) :
    mk (qSub x y) (qValid_qSub hx hy) = mk x hx - mk y hy := by
  change mk (qAdd x (qNeg y)) (qValid_qAdd hx (qValid_qNeg hy)) = _
  rw [mk_qAdd hx (qValid_qNeg hy), mk_qNeg hy, sub_eq_add_neg]

/-- A class `mk x hx` is `0` iff its numerator is `0`. -/
lemma mk_eq_zero_iff {x : V} {hx : qValid x} : mk x hx = 0 ↔ qNum x = 0 := by
  rw [← mk_qOfZ_zero, mk_eq_mk, qEq_iff]
  simp

/-- Not every rational is `0`. -/
instance : Nontrivial (QCode V) :=
  ⟨⟨0, 1, fun h ↦ by
    rw [← mk_qOfZ_zero, ← mk_qOfZ_one, mk_eq_mk, qEq_iff] at h
    simp at h⟩⟩

/-! #### Inverses -/

/-- `qInv` of a code with positive numerator. -/
lemma qInv_of_pos {x : V} (h : zLt (zNat 0) (π₁ x)) : qInv x = ⟪π₂ x, π₁ x⟫ := by
  simp [qInv, h]

/-- `qInv` of a code with negative numerator. -/
lemma qInv_of_neg {x : V} (h₁ : ¬zLt (zNat 0) (π₁ x)) (h₂ : zLt (π₁ x) (zNat 0)) :
    qInv x = ⟪zNeg (π₂ x), zNeg (π₁ x)⟫ := by
  simp [qInv, h₁, h₂]

/-- `qInv` of a code with numerator `0`. -/
lemma qInv_of_zero {x : V} (h₁ : ¬zLt (zNat 0) (π₁ x)) (h₂ : ¬zLt (π₁ x) (zNat 0)) :
    qInv x = qOfZ (zNat 0) := by
  simp [qInv, h₁, h₂]

/-- `qInv x` is an inverse of a valid code with nonzero numerator. -/
lemma qEq_qMul_qInv {x : V} (h : qNum x ≠ 0) :
    qEq (qMul x (qInv x)) (qOfZ (zNat 1)) := by
  rcases lt_trichotomy (qNum x) 0 with hl | hz | hg
  · have h₂ : zLt (π₁ x) (zNat 0) := by rw [ZCode.zLt_iff]; simpa [qNum] using hl
    have h₁ : ¬zLt (zNat 0) (π₁ x) := by
      rw [ZCode.zLt_iff]; simpa [qNum] using hl.le.not_gt
    rw [qEq_iff]
    simp only [qNum_qMul, qDen_qMul, qNum_qOfZ, qDen_qOfZ, ZCode.mk_zNat_one]
    rw [qInv_of_neg h₁ h₂]
    simp only [qNum, qDen, pi₁_pair, pi₂_pair, ZCode.mk_zNeg]
    ring
  · exact absurd hz h
  · have h₁ : zLt (zNat 0) (π₁ x) := by rw [ZCode.zLt_iff]; simpa [qNum] using hg
    rw [qEq_iff]
    simp only [qNum_qMul, qDen_qMul, qNum_qOfZ, qDen_qOfZ, ZCode.mk_zNat_one]
    rw [qInv_of_pos h₁]
    simp only [qNum, qDen, pi₁_pair, pi₂_pair]
    ring

/-- Every nonzero rational has an inverse. -/
lemma exists_mul_eq_one {a : QCode V} (h : a ≠ 0) : ∃ b, a * b = 1 := by
  induction a using QCode.ind with | _ x hx => ?_
  exact ⟨mk (qInv x) (qValid_qInv x), mk_eq_of (qEq_qMul_qInv (mk_eq_zero_iff.not.1 h))⟩

noncomputable instance : Inv (QCode V) :=
  ⟨fun a ↦ open Classical in if h : a = 0 then 0 else Classical.choose (exists_mul_eq_one h)⟩

noncomputable instance instField : Field (QCode V) where
  inv_zero := by
    change (open Classical in if h : (0 : QCode V) = 0 then 0 else _) = 0
    simp
  mul_inv_cancel a h := by
    change a * (open Classical in
      if h : a = 0 then 0 else Classical.choose (exists_mul_eq_one h)) = 1
    simp only [h, ↓reduceDIte]
    exact Classical.choose_spec (exists_mul_eq_one h)
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  qsmul := _
  qsmul_def := fun _ _ ↦ rfl

/-! #### Order -/

noncomputable instance : LE (QCode V) :=
  ⟨Quotient.lift₂ (fun x y ↦ qLe x.1 y.1) fun _ _ _ _ h₁ h₂ ↦
    propext (qLe_congr (Subtype.property _) (Subtype.property _) (Subtype.property _)
      (Subtype.property _) h₁ h₂)⟩

/-- `≤ℚ` on codes is `≤` of the rationals. -/
lemma mk_le_mk {x y : V} {hx : qValid x} {hy : qValid y} : mk x hx ≤ mk y hy ↔ qLe x y := Iff.rfl

noncomputable instance instLinearOrder : LinearOrder (QCode V) where
  le_refl a := a.ind fun _ _ ↦ qLe_iff.2 le_rfl
  le_trans a b c := QCode.induction_on₃ a b c fun x hx y hy z hz h₁ h₂ ↦ by
    -- multiply out by the positive denominators; cancel `qDen y`
    rw [mk_le_mk, qLe_iff] at *
    have pb := qValid_iff.1 hx
    have pd := qValid_iff.1 hy
    have pf := qValid_iff.1 hz
    refine le_of_mul_le_mul_right ?_ pd
    calc qNum x * qDen z * qDen y = qNum x * qDen y * qDen z := by ring
      _ ≤ qNum y * qDen x * qDen z := mul_le_mul_of_nonneg_right h₁ pf.le
      _ = qNum y * qDen z * qDen x := by ring
      _ ≤ qNum z * qDen y * qDen x := mul_le_mul_of_nonneg_right h₂ pb.le
      _ = qNum z * qDen x * qDen y := by ring
  le_antisymm a b := QCode.induction_on₂ a b fun _ _ _ _ h₁ h₂ ↦
    mk_eq_of (qEq_iff.2 (le_antisymm (qLe_iff.1 h₁) (qLe_iff.1 h₂)))
  le_total a b := QCode.induction_on₂ a b fun x _ y _ ↦
    (le_total (qNum x * qDen y) (qNum y * qDen x)).imp qLe_iff.2 qLe_iff.2
  toDecidableLE := Classical.decRel _

/-- `<ℚ` on codes is `<` of the rationals. -/
lemma mk_lt_mk {x y : V} {hx : qValid x} {hy : qValid y} : mk x hx < mk y hy ↔ qLt x y := by
  rw [lt_iff_not_ge, qLt_iff_not_qLe]; rfl

/-- A rational is positive iff its numerator is. -/
lemma zero_lt_mk_iff {x : V} {hx : qValid x} : 0 < mk x hx ↔ 0 < qNum x := by
  rw [← mk_qOfZ_zero, mk_lt_mk, qLt_iff]; simp

/-- A rational is nonnegative iff its numerator is. -/
lemma zero_le_mk_iff {x : V} {hx : qValid x} : 0 ≤ mk x hx ↔ 0 ≤ qNum x := by
  rw [← mk_qOfZ_zero, mk_le_mk, qLe_iff]; simp

/-- Addition on `QCode V` is monotone. -/
noncomputable instance instIsOrderedAddMonoid : IsOrderedAddMonoid (QCode V) where
  add_le_add_left a b hab c := by
    induction a, b, c using QCode.induction_on₃ with | _ x hx y hy z hz => ?_
    rw [← mk_qAdd hx hz, ← mk_qAdd hy hz, mk_le_mk, qLe_iff]
    have h := qLe_iff.1 hab
    have pf := qValid_iff.1 hz
    have := mul_nonneg (mul_self_nonneg (qDen z)) (sub_nonneg.2 h)
    simp only [qNum_qAdd, qDen_qAdd]
    linarith

/-- The rationals of `V` are a strictly ordered ring. -/
noncomputable instance instIsStrictOrderedRing : IsStrictOrderedRing (QCode V) :=
  haveI : ZeroLEOneClass (QCode V) := ⟨by
    rw [← mk_qOfZ_zero, ← mk_qOfZ_one, mk_le_mk, qLe_iff]; simp⟩
  IsStrictOrderedRing.of_mul_pos fun a b ha hb ↦ by
    induction a, b using QCode.induction_on₂ with | _ x hx y hy => ?_
    rw [← mk_qMul hx hy, zero_lt_mk_iff, qNum_qMul]
    exact mul_pos (zero_lt_mk_iff.1 ha) (zero_lt_mk_iff.1 hb)

/-- A rational is negative iff its numerator is. -/
lemma mk_lt_zero_iff {x : V} {hx : qValid x} : mk x hx < 0 ↔ qNum x < 0 := by
  rw [← mk_qOfZ_zero, mk_lt_mk, qLt_iff]; simp

/-! #### Embeddings of the integers and of `V` -/

/-- The embedding of the integers of `V`: `mk z ↦ ⟪z, 1⟫`. -/
noncomputable def ofZ : ZCode V →+* QCode V where
  toFun := Quotient.lift (fun z ↦ mk (qOfZ z) (qValid_qOfZ z)) fun z z' h ↦
    mk_eq_of (qEq_iff.2 (by simpa using ZCode.mk_eq_of h))
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by
    induction a using ZCode.ind with | _ z => ?_
    induction b using ZCode.ind with | _ z' => ?_
    exact mk_eq_of (qEq_iff.2 (by simp))
  map_mul' a b := by
    induction a using ZCode.ind with | _ z => ?_
    induction b using ZCode.ind with | _ z' => ?_
    exact mk_eq_of (qEq_iff.2 (by simp))

/-- The rational of an integer code. -/
lemma ofZ_mk (z : V) : ofZ (ZCode.mk z) = mk (qOfZ z) (qValid_qOfZ z) := rfl

/-- The embedding `ofZ` is an order embedding. -/
@[simp] lemma ofZ_le_ofZ {a b : ZCode V} : ofZ a ≤ ofZ b ↔ a ≤ b := by
  induction a using ZCode.ind with | _ z => ?_
  induction b using ZCode.ind with | _ z' => ?_
  rw [ofZ_mk, ofZ_mk, mk_le_mk, qLe_iff]; simp

/-- The embedding `ofZ` is strictly monotone. -/
@[simp] lemma ofZ_lt_ofZ {a b : ZCode V} : ofZ a < ofZ b ↔ a < b := by
  simp only [lt_iff_not_ge, ofZ_le_ofZ]

/-- The embedding of `V` into its rationals, as a semiring homomorphism. -/
noncomputable def ofV : V →+* QCode V := ofZ.comp ZCode.ofV

/-- `ofV n` is the rational `⟪⟪n, 0⟫, 1⟫`. -/
lemma ofV_apply (n : V) : ofV n = ofZ (ZCode.ofV n) := rfl

/-- `ofV` is an order embedding. -/
@[simp] lemma ofV_le_ofV {a b : V} : (ofV a : QCode V) ≤ ofV b ↔ a ≤ b := by
  rw [ofV_apply, ofV_apply, ofZ_le_ofZ, ZCode.ofV_le_ofV]

/-- `ofV` is strictly monotone. -/
@[simp] lemma ofV_lt_ofV {a b : V} : (ofV a : QCode V) < ofV b ↔ a < b := by
  rw [ofV_apply, ofV_apply, ofZ_lt_ofZ, ZCode.ofV_lt_ofV]

/-- A rational is its numerator over its denominator. -/
lemma mk_eq_div {x : V} (hx : qValid x) : mk x hx = ofZ (qNum x) / ofZ (qDen x) := by
  have hB : ofZ (qDen x) ≠ 0 := by
    rw [← map_zero (ofZ (V := V))]
    exact (ofZ_lt_ofZ.2 (qValid_iff.1 hx)).ne'
  rw [eq_div_iff hB]
  exact mk_eq_of (qEq_iff.2 (by simp [qNum, qDen]))

/-! #### Inverse, absolute value -/

/-- `⁻¹` on codes is inversion. -/
lemma mk_qInv {x : V} (hx : qValid x) : (mk x hx)⁻¹ = mk (qInv x) (qValid_qInv x) := by
  by_cases h : qNum x = 0
  · rw [mk_eq_zero_iff.2 h, inv_zero, ← mk_qOfZ_zero]
    refine mk_eq_of ?_
    have h₁ : ¬zLt (zNat 0) (π₁ x) := by
      rw [ZCode.zLt_iff]; simp [qNum] at h; simp [h]
    have h₂ : ¬zLt (π₁ x) (zNat 0) := by
      rw [ZCode.zLt_iff]; simp [qNum] at h; simp [h]
    rw [qInv_of_zero h₁ h₂]; exact qEq_refl _
  · refine inv_eq_of_mul_eq_one_right ?_
    rw [← mk_qMul hx (qValid_qInv x), ← mk_qOfZ_one]
    exact mk_eq_of (qEq_qMul_qInv h)

/-- `|·|` on codes is the absolute value. -/
lemma mk_qAbs {x : V} (hx : qValid x) : mk (qAbs x) (qValid_qAbs hx) = |mk x hx| := by
  rcases lt_or_ge (qNum x) 0 with h | h
  · rw [abs_of_neg (mk_lt_zero_iff.2 h), ← mk_qNeg hx]
    exact mk_eq_of (qEq_iff.2 (by simp [abs_of_neg h]))
  · rw [abs_of_nonneg (zero_le_mk_iff.2 h)]
    exact mk_eq_of (qEq_iff.2 (by simp [abs_of_nonneg h]))

/-! #### The rationals `2⁻ᵏ` -/

/-- The rational `2⁻ᵏ`, for a number `k` of the model. -/
noncomputable def twoInvPow (k : V) : QCode V := mk (qInvPow2 k) (qValid_qInvPow2 k)

/-- `2⁻ᵏ = (2 ^ k)⁻¹`. -/
lemma twoInvPow_eq_inv (k : V) : twoInvPow k = (ofV (Exp.exp k))⁻¹ := by
  rw [twoInvPow, mk_eq_div, ofV_apply]
  simp

/-- `2⁻⁰ = 1`. -/
@[simp] lemma twoInvPow_zero : twoInvPow (0 : V) = 1 := by
  simp [twoInvPow_eq_inv]

/-- `2⁻⁽ᵏ⁺¹⁾ = 2⁻ᵏ / 2`. -/
lemma twoInvPow_succ (k : V) : twoInvPow (k + 1) = twoInvPow k / 2 := by
  rw [twoInvPow_eq_inv, twoInvPow_eq_inv, exp_succ, map_mul, map_ofNat, mul_inv, div_eq_mul_inv,
    mul_comm]

/-- `2⁻⁽ʲ⁺ᵏ⁾ = 2⁻ʲ · 2⁻ᵏ`. -/
lemma twoInvPow_add (j k : V) : twoInvPow (j + k) = twoInvPow j * twoInvPow k := by
  rw [twoInvPow_eq_inv, twoInvPow_eq_inv, twoInvPow_eq_inv, exp_add, map_mul, mul_inv]

/-- `2⁻ᵏ > 0`. -/
lemma twoInvPow_pos (k : V) : 0 < twoInvPow k := by
  rw [twoInvPow_eq_inv, inv_pos, ← map_zero (ofV (V := V)), ofV_lt_ofV]
  exact exp_pos k

/-- `2⁻ᵏ` is decreasing in `k`. -/
lemma twoInvPow_antitone {j k : V} (h : j ≤ k) : twoInvPow k ≤ twoInvPow j := by
  rw [twoInvPow_eq_inv, twoInvPow_eq_inv]
  refine inv_anti₀ ?_ (ofV_le_ofV.2 (exp_monotone_le.2 h))
  rw [← map_zero (ofV (V := V)), ofV_lt_ofV]
  exact exp_pos j

/-- `2⁻ᵏ < 1 / k` for positive `k`. -/
lemma twoInvPow_lt_inv {k : V} (hk : 0 < k) : twoInvPow k < (ofV k)⁻¹ := by
  rw [twoInvPow_eq_inv]
  refine inv_strictAnti₀ ?_ (ofV_lt_ofV.2 (lt_exp k))
  rw [← map_zero (ofV (V := V)), ofV_lt_ofV]
  exact hk

/-- Every positive rational is above some `2⁻ᵏ`. -/
lemma exists_twoInvPow_lt {ε : QCode V} (hε : 0 < ε) : ∃ k : V, twoInvPow k < ε := by
  induction ε using QCode.ind with | _ x hx => ?_
  have hA : 1 ≤ qNum x := ZCode.one_le_of_pos (zero_lt_mk_iff.1 hε)
  have hB : 0 < qDen x := qValid_iff.1 hx
  -- `B = m - n ≤ m`, where `m` is the first component of the denominator
  have hBm : qDen x ≤ ZCode.ofV (π₁ (π₂ x)) := by
    rw [qDen, ZCode.mk_eq_sub]
    exact sub_le_self _ (ZCode.zero_le_ofV _)
  have hm : 0 < π₁ (π₂ x) := by
    have := hB.trans_le hBm
    rw [← map_zero (ZCode.ofV (V := V)), ZCode.ofV_lt_ofV] at this
    exact this
  refine ⟨π₁ (π₂ x), (twoInvPow_lt_inv hm).trans_le ?_⟩
  have hm' : (0 : QCode V) < ofV (π₁ (π₂ x)) := by
    rw [← map_zero (ofV (V := V)), ofV_lt_ofV]; exact hm
  rw [mk_eq_div hx, le_div_iff₀ (by rw [← map_zero (ofZ (V := V))]; exact ofZ_lt_ofZ.2 hB)]
  calc (ofV (π₁ (π₂ x)))⁻¹ * ofZ (qDen x)
      ≤ (ofV (π₁ (π₂ x)))⁻¹ * ofV (π₁ (π₂ x)) :=
        mul_le_mul_of_nonneg_left (ofZ_le_ofZ.2 hBm) (inv_nonneg.2 hm'.le)
    _ = 1 := inv_mul_cancel₀ hm'.ne'
    _ ≤ ofZ (qNum x) := by rw [← map_one (ofZ (V := V))]; exact ofZ_le_ofZ.2 hA

/-! #### Limit arguments with `2⁻ᵐ` -/

/-- Past some index, `2⁻ᵐ` is below any positive rational. -/
lemma exists_forall_twoInvPow_lt {ε : QCode V} (hε : 0 < ε) :
    ∃ J : V, ∀ m, J ≤ m → twoInvPow m < ε := by
  obtain ⟨k, hk⟩ := exists_twoInvPow_lt hε
  exact ⟨k, fun m hm ↦ (twoInvPow_antitone hm).trans_lt hk⟩

/-- Past some index, `c · 2⁻ᵐ` is below any positive rational. -/
lemma exists_forall_mul_twoInvPow_lt {c ε : QCode V} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ J : V, ∀ m, J ≤ m → c * twoInvPow m < ε := by
  obtain ⟨J, hJ⟩ := exists_forall_twoInvPow_lt (ε := ε / (c + 1)) (by positivity)
  refine ⟨J, fun m hm ↦ ?_⟩
  have h := hJ m hm
  rw [lt_div_iff₀ (by positivity)] at h
  nlinarith [twoInvPow_pos m]

/-- `a ≤ b` if `a ≤ b + c · 2⁻ᵐ` for all large `m`. -/
lemma le_of_forall_mul_twoInvPow {a b c : QCode V} (hc : 0 ≤ c) (N : V)
    (h : ∀ m, N ≤ m → a ≤ b + c * twoInvPow m) : a ≤ b := by
  by_contra hab
  push Not at hab
  obtain ⟨J, hJ⟩ := exists_forall_mul_twoInvPow_lt hc (sub_pos.2 hab)
  have h1 := h (max N J) (le_max_left _ _)
  have h2 := hJ (max N J) (le_max_right _ _)
  linarith

/-- Every rational is below some number of the model. -/
lemma exists_ofV_lt (q : QCode V) : ∃ n : V, q < ofV n := by
  induction q using QCode.ind with | _ x hx => ?_
  have hB : 1 ≤ qDen x := ZCode.one_le_of_pos (qValid_iff.1 hx)
  have hB' : (1 : QCode V) ≤ ofZ (qDen x) := by
    rw [← map_one (ofZ (V := V))]; exact ofZ_le_ofZ.2 hB
  have hA : qNum x ≤ ZCode.ofV (π₁ (π₁ x)) := by
    rw [qNum, ZCode.mk_eq_sub]; exact sub_le_self _ (ZCode.zero_le_ofV _)
  have hA' : ofZ (qNum x) ≤ ofV (π₁ (π₁ x)) := by
    rw [ofV_apply]; exact ofZ_le_ofZ.2 hA
  have h0 : (0 : QCode V) ≤ ofV (π₁ (π₁ x)) := by
    rw [← map_zero (ofV (V := V)), ofV_le_ofV]; simp
  refine ⟨π₁ (π₁ x) + 1, ?_⟩
  rw [map_add, map_one, mk_eq_div hx]
  have hBpos : (0 : QCode V) < ofZ (qDen x) := by linarith
  rcases le_total (ofZ (qNum x)) 0 with h | h
  · have : ofZ (qNum x) / ofZ (qDen x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hBpos.le
    linarith
  · have : ofZ (qNum x) / ofZ (qDen x) ≤ ofZ (qNum x) := div_le_self h hB'
    linarith

/-! #### Representatives and codes of constants -/

/-- A valid code of the rational `q`. -/
noncomputable def rep (q : QCode V) : V := (Quotient.out (s := qSetoid V) q).1

/-- `q.rep` is valid. -/
lemma valid_rep (q : QCode V) : qValid q.rep := (Quotient.out (s := qSetoid V) q).2

/-- `q.rep` codes `q`. -/
@[simp] lemma mk_rep (q : QCode V) : mk q.rep q.valid_rep = q :=
  Quotient.out_eq (s := qSetoid V) q

/-- The code `⟪b, 1⟫` of a number `b` of the model is the rational `b`. -/
lemma mk_qOfZ_zNat (b : V) : mk (qOfZ (zNat b)) (qValid_qOfZ _) = ofV b := by
  rw [← ofZ_mk, ZCode.mk_zNat, ← ofV_apply]

/-- The code of the rational `2`. -/
lemma mk_qOfZ_two : mk (qOfZ (zNat (2 : V))) (qValid_qOfZ _) = 2 := by
  rw [mk_qOfZ_zNat, map_ofNat]

/-- The code `qMul 2 (qInvPow2 k)` is the rational `2 · 2⁻ᵏ`. -/
lemma mk_two_mul_twoInvPow (k : V) :
    mk (qMul (qOfZ (zNat (2 : V))) (qInvPow2 k))
      (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k)) = 2 * twoInvPow k := by
  rw [mk_qMul (qValid_qOfZ _) (qValid_qInvPow2 k), mk_qOfZ_two]
  rfl

/-- The code `qAdd e (qMul 2 (qInvPow2 k))` is the rational `e + 2 · 2⁻ᵏ`, for a valid code `e`. -/
lemma mk_add_two_mul_twoInvPow {e : V} (he : qValid e) (k : V) :
    mk (qAdd e (qMul (qOfZ (zNat (2 : V))) (qInvPow2 k)))
      (qValid_qAdd he (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k))) =
      mk e he + 2 * twoInvPow k := by
  rw [mk_qAdd he (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k)), mk_two_mul_twoInvPow]

end QCode

end Quotient

/-! ### Definability -/

section Definability

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The code `⟪z, 1⟫` is bounded. -/
instance qOfZ_bounded : Bounded₁ (qOfZ : V → V) :=
  bounded_pair (Bounded.var 0) (bounded_zNat (Bounded.const 1))

/-- `+` is bounded. -/
instance qAdd_bounded : Bounded₂ (qAdd : V → V → V) :=
  bounded_pair
    (bounded_zAdd
      (bounded_zMul (bounded_pi₁ (Bounded.var 0)) (bounded_pi₂ (Bounded.var 1)))
      (bounded_zMul (bounded_pi₁ (Bounded.var 1)) (bounded_pi₂ (Bounded.var 0))))
    (bounded_zMul (bounded_pi₂ (Bounded.var 0)) (bounded_pi₂ (Bounded.var 1)))

/-- `-` is bounded. -/
instance qNeg_bounded : Bounded₁ (qNeg : V → V) :=
  bounded_pair (bounded_zNeg (bounded_pi₁ (Bounded.var 0))) (bounded_pi₂ (Bounded.var 0))

/-- `·` is bounded. -/
instance qMul_bounded : Bounded₂ (qMul : V → V → V) :=
  bounded_pair (bounded_zMul (bounded_pi₁ (Bounded.var 0)) (bounded_pi₁ (Bounded.var 1)))
    (bounded_zMul (bounded_pi₂ (Bounded.var 0)) (bounded_pi₂ (Bounded.var 1)))

/-- `|·|` on codes is bounded. -/
instance qAbs_bounded : Bounded₁ (qAbs : V → V) :=
  bounded_pair (bounded_zAbs (bounded_pi₁ (Bounded.var 0))) (bounded_pi₂ (Bounded.var 0))

/-- `⁻¹` on codes is bounded: it is at most the sum of the three cases. -/
instance qInv_bounded : Bounded₁ (qInv : V → V) := by
  have h₁ : Bounded fun v : Fin 1 → V ↦ ⟪π₂ (v 0), π₁ (v 0)⟫ :=
    bounded_pair (bounded_pi₂ (Bounded.var 0)) (bounded_pi₁ (Bounded.var 0))
  have h₂ : Bounded fun v : Fin 1 → V ↦ ⟪zNeg (π₂ (v 0)), zNeg (π₁ (v 0))⟫ :=
    bounded_pair (bounded_zNeg (bounded_pi₂ (Bounded.var 0)))
      (bounded_zNeg (bounded_pi₁ (Bounded.var 0)))
  have h₃ : Bounded fun _ : Fin 1 → V ↦ qOfZ (zNat (0 : V)) := Bounded.const _
  obtain ⟨t, ht⟩ := bounded_add (bounded_add h₁ h₂) h₃
  refine ⟨t, fun v ↦ le_trans ?_ (ht v)⟩
  unfold qInv
  split_ifs
  · exact le_self_add.trans le_self_add
  · exact le_add_self.trans le_self_add
  · exact le_add_self

/-- Validity of a rational code is `Σ⁰₀` (bounded). -/
instance qValid_definable : 𝚺ᴬ₀-Predicate (qValid : V → Prop) := by
  unfold qValid; definability

/-- `=ℚ` is `Σ⁰₀` in the codes. -/
instance qEq_definable : 𝚺ᴬ₀-Relation (qEq : V → V → Prop) := by
  unfold qEq; definability

/-- `<ℚ` is `Σ⁰₀` in the codes. -/
instance qLt_definable : 𝚺ᴬ₀-Relation (qLt : V → V → Prop) := by
  unfold qLt; definability

/-- `≤ℚ` is `Σ⁰₀` in the codes. -/
instance qLe_definable : 𝚺ᴬ₀-Relation (qLe : V → V → Prop) := by
  unfold qLe; definability

/-- `z ↦ ⟪z, 1⟫` is `Σ⁰₀` in the codes. -/
instance qOfZ_definable : 𝚺ᴬ₀-Function₁ (qOfZ : V → V) := by
  unfold qOfZ; definability

/-- `+` is `Σ⁰₀` in the codes. -/
instance qAdd_definable : 𝚺ᴬ₀-Function₂ (qAdd : V → V → V) := by
  unfold qAdd; definability

/-- `-` is `Σ⁰₀` in the codes. -/
instance qNeg_definable : 𝚺ᴬ₀-Function₁ (qNeg : V → V) := by
  unfold qNeg; definability

/-- Binary `-` is `Σ⁰₀` in the codes. -/
instance qSub_definable : 𝚺ᴬ₀-Function₂ (qSub : V → V → V) := by
  unfold qSub; definability

/-- `·` is `Σ⁰₀` in the codes. -/
instance qMul_definable : 𝚺ᴬ₀-Function₂ (qMul : V → V → V) := by
  unfold qMul; definability

/-- `|·|` on codes is `Σ⁰₀`. -/
instance qAbs_definable : 𝚺ᴬ₀-Function₁ (qAbs : V → V) := by
  unfold qAbs; definability

/-- `⁻¹` on codes is `Σ⁰₀`: its graph is a bounded formula. -/
instance qInv_definable : 𝚺ᴬ₀-Function₁ (qInv : V → V) := by
  have : 𝚺ᴬ₀-Relation fun y x : V ↦
      (zLt (zNat 0) (π₁ x) ∧ y = ⟪π₂ x, π₁ x⟫) ∨
      (¬zLt (zNat 0) (π₁ x) ∧ zLt (π₁ x) (zNat 0) ∧ y = ⟪zNeg (π₂ x), zNeg (π₁ x)⟫) ∨
      (¬zLt (zNat 0) (π₁ x) ∧ ¬zLt (π₁ x) (zNat 0) ∧ y = qOfZ (zNat 0)) := by
    definability
  refine this.of_iff fun v ↦ ?_
  by_cases h₁ : zLt (zNat 0) (π₁ (v 1)) <;> by_cases h₂ : zLt (π₁ (v 1)) (zNat 0) <;>
    simp [qInv, h₁, h₂]

end Definability

/-! ### Rules for `rm_definability`

The code-level atoms are definable functions and `Δ⁰₁` predicates of the model, built from the
rules for the integer codes ([`Numbers.Int`](##ReverseMath.Numbers.Int)). `qInvPow2` uses
exponentiation, so it is `Σ⁰₁` (not bounded) in `k`. -/

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N}

namespace DefinableFn

/-- The code `⟪z, 1⟫` of a definable integer code is definable. -/
lemma qOfZ (hf : DefinableFn f) : DefinableFn fun v ↦ ReverseMath.qOfZ (f v) :=
  pair hf (zNat (const 1))

/-- `+` of definable codes is definable. -/
lemma qAdd (hf : DefinableFn f) (hg : DefinableFn g) :
    DefinableFn fun v ↦ ReverseMath.qAdd (f v) (g v) :=
  pair (zAdd (zMul (pi₁ hf) (pi₂ hg)) (zMul (pi₁ hg) (pi₂ hf))) (zMul (pi₂ hf) (pi₂ hg))

/-- `-` of a definable code is definable. -/
lemma qNeg (hf : DefinableFn f) : DefinableFn fun v ↦ ReverseMath.qNeg (f v) :=
  pair (zNeg (pi₁ hf)) (pi₂ hf)

/-- Binary `-` of definable codes is definable. -/
lemma qSub (hf : DefinableFn f) (hg : DefinableFn g) :
    DefinableFn fun v ↦ ReverseMath.qSub (f v) (g v) :=
  qAdd hf (qNeg hg)

/-- `·` of definable codes is definable. -/
lemma qMul (hf : DefinableFn f) (hg : DefinableFn g) :
    DefinableFn fun v ↦ ReverseMath.qMul (f v) (g v) :=
  pair (zMul (pi₁ hf) (pi₁ hg)) (zMul (pi₂ hf) (pi₂ hg))

/-- `|·|` of a definable code is definable. -/
lemma qAbs (hf : DefinableFn f) : DefinableFn fun v ↦ ReverseMath.qAbs (f v) :=
  pair (zAbs (pi₁ hf)) (pi₂ hf)

/-- `⁻¹` of a definable code is definable (two case distinctions). -/
lemma qInv (hf : DefinableFn f) : DefinableFn fun v ↦ ReverseMath.qInv (f v) := by
  have hz : DefinableFn fun _ : Fin k → 𝔐.N ↦ ReverseMath.zNat (0 : 𝔐.N) := const _
  have hP₁ : 𝔐.DeltaDefinable 1 fun v ↦ ReverseMath.zLt (ReverseMath.zNat 0) (π₁ (f v)) :=
    ⟨Definable.zLt (by simp) hz (pi₁ hf), Definable.zLt (by simp) hz (pi₁ hf)⟩
  have hP₂ : 𝔐.DeltaDefinable 1 fun v ↦ ReverseMath.zLt (π₁ (f v)) (ReverseMath.zNat 0) :=
    ⟨Definable.zLt (by simp) (pi₁ hf) hz, Definable.zLt (by simp) (pi₁ hf) hz⟩
  classical
  unfold ReverseMath.qInv
  exact ite hP₁ (pair (pi₂ hf) (pi₁ hf))
    (ite hP₂ (pair (zNeg (pi₂ hf)) (zNeg (pi₁ hf))) (const _))

/-- `⟪1, 2 ^ k⟫` for a definable `k` is definable. -/
lemma qInvPow2 (hf : DefinableFn f) : DefinableFn fun v ↦ ReverseMath.qInvPow2 (f v) :=
  pair (zNat (const 1)) (zNat (exponential hf))

end DefinableFn

namespace Definable

variable {c : FormulaClass}

/-- Validity of a definable code. -/
lemma qValid (hc : c.ContainsDelta01) (hf : DefinableFn f) :
    𝔐.Definable c fun v ↦ ReverseMath.qValid (f v) :=
  zLt hc (DefinableFn.zNat (DefinableFn.const 0)) (DefinableFn.pi₂ hf)

/-- `=ℚ` of definable codes. -/
lemma qEq (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ ReverseMath.qEq (f v) (g v) :=
  zEq hc (DefinableFn.zMul (DefinableFn.pi₁ hf) (DefinableFn.pi₂ hg))
    (DefinableFn.zMul (DefinableFn.pi₁ hg) (DefinableFn.pi₂ hf))

/-- `<ℚ` of definable codes. -/
lemma qLt (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ ReverseMath.qLt (f v) (g v) :=
  zLt hc (DefinableFn.zMul (DefinableFn.pi₁ hf) (DefinableFn.pi₂ hg))
    (DefinableFn.zMul (DefinableFn.pi₁ hg) (DefinableFn.pi₂ hf))

/-- `≤ℚ` of definable codes. -/
lemma qLe (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ ReverseMath.qLe (f v) (g v) :=
  zLe hc (DefinableFn.zMul (DefinableFn.pi₁ hf) (DefinableFn.pi₂ hg))
    (DefinableFn.zMul (DefinableFn.pi₁ hg) (DefinableFn.pi₂ hf))

end Definable

end Model

attribute [rm_definability]
  Model.DefinableFn.qOfZ Model.DefinableFn.qAdd Model.DefinableFn.qNeg Model.DefinableFn.qSub
  Model.DefinableFn.qMul
  Model.DefinableFn.qAbs Model.DefinableFn.qInv Model.DefinableFn.qInvPow2
  Model.Definable.qValid Model.Definable.qEq Model.Definable.qLt Model.Definable.qLe

end ReverseMath
