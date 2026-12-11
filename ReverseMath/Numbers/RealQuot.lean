module

public import ReverseMath.Numbers.RealSeq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The real numbers of a model of `RCA₀` as an ordered field

[`Numbers.Real`](##ReverseMath.Numbers.Real) and
[`Numbers.RealOrder`](##ReverseMath.Numbers.RealOrder) prove the laws of an ordered field for the
reals of a model `𝔐` of [`RCA₀`](##ReverseMath.RCA₀) up to `=ℝ`. This file takes the quotient by
`=ℝ`: the type `RealQuot 𝔐` is a Mathlib `Field`, `LinearOrder` and `IsStrictOrderedRing`, so
`ring`, `field_simp`, `linarith`, `positivity` and the lemmas of Mathlib apply to it. The
rationals `QCode 𝔐.N` embed as an ordered subfield.

## Main definitions

* `RealQuot 𝔐`: the reals of `𝔐` modulo `=ℝ`; `RealQuot.mk x` is the class of a real `x`.
* `RealQuot.ofQ`: the embedding `QCode 𝔐.N →+* RealQuot 𝔐` of the rationals.
* `RealQuot.ofV`: the embedding `𝔐.N →+* RealQuot 𝔐` of the natural numbers of `𝔐`.

## Main results

* `ModelReal.REq.inv_congr`: `⁻¹` respects `=ℝ` also at reals `=ℝ 0`, where it takes the junk
  value `0` (`ModelReal.inv_of_rEq_zero`). So `⁻¹` descends to the quotient.
* `RealQuot.instField`, `RealQuot.instLinearOrder`, `RealQuot.instIsStrictOrderedRing`: the
  ordered field structure.
* `RealQuot.mk_add`, `mk_neg`, `mk_mul`, `mk_inv`, `mk_lt_mk`, `mk_le_mk`, `mk_eq_mk`: the
  operations and relations on reals are those of `RealQuot 𝔐`.
* `RealQuot.ofQ_le_ofQ`, `ofQ_lt_ofQ`, `ofQ_injective`: `ofQ` preserves and reflects the order.
* `RealQuot.exists_lt_ofV`, `RealQuot.exists_lt_ofV_mul`: the Archimedean property relative to
  the natural numbers of `𝔐`: every real is below `n` (and below `n · y` for `y > 0`) for some
  `n : 𝔐.N`.
* `RealQuot.exists_twoInvPow_lt`, `RealQuot.le_of_forall_mul_twoInvPow`: limits by powers of two:
  `2⁻ᵏ` is below any positive real for some `k : 𝔐.N`, and `a ≤ b` follows from
  `a ≤ b + c · 2⁻ᵐ` for all large `m`.
* `RealQuot.abs_mk_sub_val_le`: a real is within `2⁻ᵏ` of its `k`-th rational.
* `RealQuot.distLe_iff`: [`ModelReal.DistLe`](##ReverseMath.ModelReal.DistLe)` x y ε` says
  `|x - y| ≤ ε` in the field.

## Implementation notes

* `RealQuot 𝔐` is the `Quotient` of the setoid `ModelReal.setoid`; each field axiom reduces to
  the corresponding lemma up to `=ℝ` of `Numbers.Real` or `Numbers.RealOrder`.
* `RealQuot 𝔐` is Archimedean in Mathlib's sense (with respect to the metatheory's `ℕ`) only if
  the natural numbers of `𝔐` are standard: in a nonstandard model the infinite elements of
  `𝔐.N` give reals above every standard natural number. The relative statement
  `exists_lt_ofV` holds in every model; the instance for ω-models is in
  [`OmegaModel.Reals`](##ReverseMath.OmegaModel.Reals).
* The order is classical: `≤` is `¬ y < x`, and `LinearOrder` takes `Classical.decRel`.

## See also

* [`Numbers.Rat`](##ReverseMath.Numbers.Rat): the same construction for the rationals `QCode`.
* [`OmegaModel.Reals`](##ReverseMath.OmegaModel.Reals): `RealQuot` of an ω-model is Archimedean.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

namespace ModelReal

/-- A real `=ℝ 0` is not apart from `0`: it stays within `2⁻ᵏ` of `0` from index `k + 1` on. -/
lemma not_apart_of_rEq_zero {x : ModelReal 𝔐} (h : REq x 0) :
    ¬∃ k, ∀ m, k ≤ m → QCode.twoInvPow k < |x.val m| := by
  rintro ⟨k, hk⟩
  have h1 := hk (k + 1) (by simp)
  have h2 := h (k + 1)
  rw [val_zero, _root_.sub_zero, QCode.twoInvPow_succ] at h2
  have : 2 * (QCode.twoInvPow k / 2) = QCode.twoInvPow k := by ring
  linarith

/-- The junk value: `x⁻¹ = 0` for `x =ℝ 0`. -/
lemma inv_of_rEq_zero {x : ModelReal 𝔐} (h : REq x 0) : x⁻¹ = 0 := by
  change inv x = 0
  simp only [inv, not_apart_of_rEq_zero h, ↓reduceDIte]

/-- Inversion respects `=ℝ`, also at reals `=ℝ 0` (where `x⁻¹ = x'⁻¹ = 0`). -/
lemma REq.inv_congr {x x' : ModelReal 𝔐} (h : REq x x') : REq x⁻¹ x'⁻¹ := by
  by_cases hx : REq x 0
  · rw [inv_of_rEq_zero hx, inv_of_rEq_zero (h.symm.trans hx)]
    exact REq.refl _
  · exact REq.inv h hx

end ModelReal

/-- The real numbers of the model `𝔐` modulo `=ℝ`: an ordered field ([Simpson2009], Theorem
II.4.5). -/
def RealQuot (𝔐 : Model.{u}) [RCA₀ 𝔐] : Type u := Quotient (ModelReal.setoid (𝔐 := 𝔐))

namespace RealQuot

/-- The class of a real. -/
def mk (x : ModelReal 𝔐) : RealQuot 𝔐 := Quotient.mk _ x

/-- Induction on the class of a real. -/
@[elab_as_elim] protected lemma ind {P : RealQuot 𝔐 → Prop} (h : ∀ x, P (mk x))
    (a : RealQuot 𝔐) : P a := Quotient.ind h a

/-- Induction on the classes of two reals. -/
@[elab_as_elim] protected lemma induction_on₂ {P : RealQuot 𝔐 → RealQuot 𝔐 → Prop}
    (a b : RealQuot 𝔐) (h : ∀ x y, P (mk x) (mk y)) : P a b := a.ind fun x ↦ b.ind fun y ↦ h x y

/-- Induction on the classes of three reals. -/
@[elab_as_elim] protected lemma induction_on₃ {P : RealQuot 𝔐 → RealQuot 𝔐 → RealQuot 𝔐 → Prop}
    (a b c : RealQuot 𝔐) (h : ∀ x y z, P (mk x) (mk y) (mk z)) : P a b c :=
  a.ind fun x ↦ b.ind fun y ↦ c.ind fun z ↦ h x y z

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

/-- The class of a sum is the sum of the classes. -/
@[simp] lemma mk_add (x y : ModelReal 𝔐) : mk (x + y) = mk x + mk y := rfl
/-- The class of a negative is the negative of the class. -/
@[simp] lemma mk_neg (x : ModelReal 𝔐) : mk (-x) = -mk x := rfl
/-- The class of a product is the product of the classes. -/
@[simp] lemma mk_mul (x y : ModelReal 𝔐) : mk (x * y) = mk x * mk y := rfl
/-- The class of an inverse is the inverse of the class. -/
@[simp] lemma mk_inv (x : ModelReal 𝔐) : mk x⁻¹ = (mk x)⁻¹ := rfl

/-- Each ring law is the corresponding law up to `=ℝ` of
[`Numbers.Real`](##ReverseMath.Numbers.Real), on representatives. -/
noncomputable instance instCommRing : CommRing (RealQuot 𝔐) where
  add_assoc a b c := RealQuot.induction_on₃ a b c fun x y z ↦ mk_eq_of (x.add_assoc y z)
  zero_add a := a.ind fun x ↦ mk_eq_of x.zero_add
  add_zero a := a.ind fun x ↦ mk_eq_of x.add_zero
  add_comm a b := RealQuot.induction_on₂ a b fun x y ↦ mk_eq_of (x.add_comm y)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := a.ind fun x ↦ mk_eq_of ((ModelReal.add_comm _ x).trans x.add_neg_cancel)
  mul_assoc a b c := RealQuot.induction_on₃ a b c fun x y z ↦ mk_eq_of (x.mul_assoc y z)
  one_mul a := a.ind fun x ↦ mk_eq_of x.one_mul
  mul_one a := a.ind fun x ↦ mk_eq_of x.mul_one
  zero_mul a := a.ind fun x ↦ mk_eq_of x.zero_mul
  mul_zero a := a.ind fun x ↦ mk_eq_of x.mul_zero
  left_distrib a b c := RealQuot.induction_on₃ a b c fun x y z ↦ mk_eq_of (x.mul_add y z)
  right_distrib a b c := RealQuot.induction_on₃ a b c fun x y z ↦ mk_eq_of (x.add_mul y z)
  mul_comm a b := RealQuot.induction_on₂ a b fun x y ↦ mk_eq_of (x.mul_comm y)

/-- A class `mk x` is `0` iff `x =ℝ 0`. -/
lemma mk_eq_zero_iff {x : ModelReal 𝔐} : mk x = 0 ↔ ModelReal.REq x 0 := mk_eq_mk

/-- `0 ≠ 1` in `RealQuot 𝔐`. -/
instance : Nontrivial (RealQuot 𝔐) :=
  ⟨⟨0, 1, fun h ↦ by
    have := ModelReal.rEq_ofQ.1 (mk_eq_mk.1 h)
    exact zero_ne_one this⟩⟩

noncomputable instance instField : Field (RealQuot 𝔐) where
  inv_zero := congrArg mk (ModelReal.inv_of_rEq_zero (ModelReal.REq.refl 0))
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
  le_refl a := a.ind fun x ↦ ModelReal.le_refl x
  le_trans a b c := RealQuot.induction_on₃ a b c fun _ _ _ ↦ ModelReal.le_trans
  le_antisymm a b := RealQuot.induction_on₂ a b fun _ _ h₁ h₂ ↦
    mk_eq_of (ModelReal.rEq_of_le_of_le h₁ h₂)
  le_total a b := RealQuot.induction_on₂ a b ModelReal.le_total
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
    induction a, b, c using RealQuot.induction_on₃ with | _ x y z => ?_
    exact add_le_add_right_real z hab

/-- The reals of `𝔐` are a strictly ordered ring. -/
noncomputable instance instIsStrictOrderedRing : IsStrictOrderedRing (RealQuot 𝔐) :=
  haveI : ZeroLEOneClass (RealQuot 𝔐) := ⟨ModelReal.le_of_lt ModelReal.zero_lt_one⟩
  IsStrictOrderedRing.of_mul_pos fun a b ha hb ↦ by
    induction a, b using RealQuot.induction_on₂ with | _ x y => ?_
    exact mk_lt_mk.2 (ModelReal.mul_pos (mk_lt_mk.1 ha) (mk_lt_mk.1 hb))

/-! ### The rationals and the natural numbers of the model -/

/-- The embedding of the rationals of `𝔐` as the constant reals, a ring homomorphism. -/
noncomputable def ofQ : QCode 𝔐.N →+* RealQuot 𝔐 where
  toFun q := mk (ModelReal.ofQ q)
  map_one' := rfl
  map_zero' := rfl
  map_add' q r := mk_eq_of (ModelReal.ofQ_add q r)
  map_mul' q r := mk_eq_of (ModelReal.ofQ_mul q r)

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

/-! ### Powers of two and limits -/

/-- `ofQ` preserves absolute values. -/
@[simp] lemma ofQ_abs (q : QCode 𝔐.N) : (ofQ |q| : RealQuot 𝔐) = |ofQ q| := by
  rcases abs_cases q with h | h
  · rw [h.1, abs_of_nonneg]
    rw [← map_zero ofQ, ofQ_le_ofQ]
    exact h.2
  · rw [h.1, abs_of_neg, map_neg]
    rw [← map_zero ofQ, ofQ_lt_ofQ]
    exact h.2

/-- A rational is positive iff it is positive as a real. -/
lemma ofQ_pos {q : QCode 𝔐.N} : 0 < (ofQ q : RealQuot 𝔐) ↔ 0 < q := by
  rw [← map_zero ofQ, ofQ_lt_ofQ]

/-- `2⁻ᵏ > 0` in the reals. -/
lemma ofQ_twoInvPow_pos (k : 𝔐.N) : 0 < (ofQ (QCode.twoInvPow k) : RealQuot 𝔐) :=
  ofQ_pos.2 (QCode.twoInvPow_pos k)

/-- `2⁻⁽ᵏ⁺¹⁾ = 2⁻ᵏ / 2` in the reals. -/
lemma ofQ_twoInvPow_succ (k : 𝔐.N) :
    (ofQ (QCode.twoInvPow (k + 1)) : RealQuot 𝔐) = ofQ (QCode.twoInvPow k) / 2 := by
  rw [QCode.twoInvPow_succ, map_div₀, map_ofNat]

/-- `2⁻ᵏ ≤ 2⁻ʲ` for `j ≤ k` in the reals. -/
lemma ofQ_twoInvPow_antitone {j k : 𝔐.N} (h : j ≤ k) :
    (ofQ (QCode.twoInvPow k) : RealQuot 𝔐) ≤ ofQ (QCode.twoInvPow j) :=
  ofQ_le_ofQ.2 (QCode.twoInvPow_antitone h)

/-- Every positive real is above `2⁻ᵏ` for some `k : 𝔐.N`. -/
theorem exists_twoInvPow_lt {ε : RealQuot 𝔐} (hε : 0 < ε) :
    ∃ k : 𝔐.N, ofQ (QCode.twoInvPow k) < ε := by
  obtain ⟨n, hn⟩ := exists_lt_ofV_mul 1 hε
  have h1 : (1 : RealQuot 𝔐) < ofV (n + 1) * ε := by
    rw [map_add, map_one, add_mul, one_mul]; linarith
  have h2 := ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 (QCode.twoInvPow_lt_inv (k := n + 1) (by simp))
  rw [map_inv₀, ← ofV_apply] at h2
  have hpos : (0 : RealQuot 𝔐) < ofV (n + 1) := by
    rw [← map_zero ofV, ofV_lt_ofV]; simp
  refine ⟨n + 1, h2.trans ?_⟩
  rw [inv_lt_iff_one_lt_mul₀ hpos]
  linarith

/-- If `a ≤ b + c · 2⁻ᵐ` for all large `m`, then `a ≤ b`. -/
theorem le_of_forall_mul_twoInvPow {a b c : RealQuot 𝔐} (hc : 0 ≤ c) (N : 𝔐.N)
    (h : ∀ m, N ≤ m → a ≤ b + c * ofQ (QCode.twoInvPow m)) : a ≤ b := by
  by_contra hab
  obtain ⟨k, hk⟩ := exists_twoInvPow_lt (show 0 < (a - b) / (c + 1) from
    div_pos (by linarith) (by linarith))
  have h1 := h (max N k) (le_max_left _ _)
  have h2 := ofQ_twoInvPow_antitone (𝔐 := 𝔐) (le_max_right N k)
  have h3 := ofQ_twoInvPow_pos (𝔐 := 𝔐) (max N k)
  rw [lt_div_iff₀ (by linarith)] at hk
  nlinarith

/-- A real is within `2⁻ᵏ` of its `k`-th rational. -/
lemma abs_mk_sub_val_le (x : ModelReal 𝔐) (k : 𝔐.N) :
    |mk x - ofQ (x.val k)| ≤ ofQ (QCode.twoInvPow k) := by
  have key (m : 𝔐.N) (hm : k ≤ m) : x.val k ≤ x.val m + QCode.twoInvPow k ∧
      x.val m ≤ x.val k + QCode.twoInvPow k := by
    have := abs_le.1 (x.abs_sub_le hm)
    constructor <;> linarith [this.1, this.2]
  -- a strict inequality between `x` and a rational has a witness of any large index
  have h1 : ofQ (x.val k - QCode.twoInvPow k) ≤ mk x := by
    refine not_lt.1 fun h ↦ ?_
    obtain ⟨m, hm⟩ := ModelReal.lt_def.1 (mk_lt_mk.1 h)
    have hp := QCode.twoInvPow_pos m
    have hk := QCode.twoInvPow_pos k
    rw [ModelReal.val_ofQ] at hm
    rcases le_total k m with h' | h'
    · linarith [(key m h').1]
    · have := abs_le.1 (x.abs_sub_le h')
      linarith [this.1, this.2]
  have h2 : mk x ≤ ofQ (x.val k + QCode.twoInvPow k) := by
    refine not_lt.1 fun h ↦ ?_
    obtain ⟨m, hm⟩ := ModelReal.lt_def.1 (mk_lt_mk.1 h)
    have hp := QCode.twoInvPow_pos m
    have hk := QCode.twoInvPow_pos k
    rw [ModelReal.val_ofQ] at hm
    rcases le_total k m with h' | h'
    · linarith [(key m h').2]
    · have := abs_le.1 (x.abs_sub_le h')
      linarith [this.1, this.2]
  rw [map_sub] at h1
  rw [map_add] at h2
  rw [abs_le]
  constructor <;> linarith

/-- `DistLe x y ε` is `|x - y| ≤ ε` in the field of reals. -/
lemma distLe_iff {x y : ModelReal 𝔐} {ε : QCode 𝔐.N} :
    x.DistLe y ε ↔ |mk x - mk y| ≤ ofQ ε := by
  constructor
  · intro h
    refine le_of_forall_mul_twoInvPow (c := 4) (by norm_num) 0 fun m _ ↦ ?_
    have h1 := abs_le.1 (abs_mk_sub_val_le x m)
    have h2 := abs_le.1 (abs_mk_sub_val_le y m)
    have h3 := ofQ_le_ofQ (𝔐 := 𝔐) |>.2 (h m)
    rw [ofQ_abs, map_sub, map_add, map_mul, map_ofNat, abs_le] at h3
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · intro h m
    have h1 := abs_le.1 (abs_mk_sub_val_le x m)
    have h2 := abs_le.1 (abs_mk_sub_val_le y m)
    rw [abs_le] at h
    rw [← ofQ_le_ofQ (𝔐 := 𝔐), ofQ_abs, map_sub, map_add, map_mul, map_ofNat, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h.1, h.2]

end RealQuot

end ReverseMath
