module

public import ReverseMath.Numbers.SlowReal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The reals without a rate as an ordered field

Over [`RCA₀`](##ReverseMath.RCA₀) the reals without a rate
([`Numbers.SlowReal`](##ReverseMath.Numbers.SlowReal)), modulo equality, form an Archimedean ordered
field ([FreundPischkeUftring2026], Proposition 2.7). This file takes the quotient: `SlowRealQuot 𝔐`
is a Mathlib `Field`, `LinearOrder` and `IsStrictOrderedRing`, so the lemmas and tactics of Mathlib
for ordered fields apply to it.

## Main definitions

* `SlowRealQuot 𝔐`: the reals of `𝔐` without a rate, modulo equality; `SlowRealQuot.mk x` is the
  class of `x`.
* `SlowRealQuot.ofQ`, `SlowRealQuot.ofV`: the embeddings of the rationals and of the natural numbers
  of `𝔐`.

## Main results

* `SlowRealQuot.instField`, `instLinearOrder`, `instIsStrictOrderedRing`: the ordered field laws.
* `SlowRealQuot.mk_add`, `mk_mul`, `mk_inv`, `mk_abs`, `mk_le_mk`, `mk_lt_mk`, …: the operations and
  the order of the quotient are those of the reals.
* `SlowRealQuot.exists_lt_ofV`, `exists_lt_ofV_mul`: the Archimedean property, relative to the
  natural numbers of `𝔐`.
* `SlowRealQuot.exists_ofQ_lt`: below every positive real there is a positive rational.
* `SlowReal.exists_abs_mk_sub_ofQ_val_le`: a real is the limit of its rationals.
* `SlowReal.exists_rEq_mem_unit`: every real in `[0, 1]` is equal to one whose rationals are in
  `[0, 1]`.

## Implementation notes

* The Archimedean property holds relative to the numbers of `𝔐`: every real is below some `n : 𝔐.N`.
  Mathlib's `Archimedean` asks for an `n : ℕ`, a standard natural number, so it holds only if all
  numbers of `𝔐` are standard.

## See also

* [`Numbers.RealQuot`](##ReverseMath.Numbers.RealQuot): the same construction for the reals with a
  rate.

## References

* [FreundPischkeUftring2026]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

namespace SlowReal

variable {x x' y y' : SlowReal 𝔐}

/-- A pointwise inequality from some index on gives `x ≤ y`. -/
lemma le_of_eventually (N : 𝔐.N) (h : ∀ n, N ≤ n → x.val n ≤ y.val n) : x ≤ y :=
  fun ε hε ↦ ⟨N, fun n hn ↦ by linarith [h n hn]⟩

/-- Addition respects equality of reals. -/
lemma REq.add (hx : REq x x') (hy : REq y y') : REq (x + y) (x' + y') :=
  rEq_iff_near.2 ((rEq_iff_near.1 hx).add (rEq_iff_near.1 hy))

/-- Negation respects equality of reals. -/
lemma REq.neg (hx : REq x x') : REq (-x) (-x') := rEq_iff_near.2 (rEq_iff_near.1 hx).neg

/-- Multiplication respects equality of reals. -/
lemma REq.mul (hx : REq x x') (hy : REq y y') : REq (x * y) (x' * y') :=
  rEq_iff_near.2 ((rEq_iff_near.1 hx).mul (rEq_iff_near.1 hy) x.bdd y'.bdd)

/-- `x · x⁻¹ = 1` for a real `x ≠ 0`: the rationals `x_n` are eventually not `0`. -/
protected lemma mul_inv_cancel (h : ¬REq x 0) : REq (x * x⁻¹) 1 := by
  obtain ⟨δ, hδ, N, hN⟩ := exists_lt_abs_val h
  refine rEq_iff_near.2 fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩
  have hx : x.val n ≠ 0 := abs_pos.1 (hδ.trans (hN n hn))
  rw [val_mul, val_inv h, val_one, mul_inv_cancel₀ hx, _root_.sub_self, abs_zero]
  exact hε

/-- Addition is monotone. -/
protected lemma add_le_add_right (h : x ≤ y) (z : SlowReal 𝔐) : x + z ≤ y + z := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn ↦ by rw [val_add, val_add]; linarith [hN n hn]⟩

/-- A product of positive reals is positive: if `x_n > δ` and `y_n > δ'` for large `n`, then
`x_n y_n > δ δ'`. -/
protected lemma mul_pos (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  obtain ⟨δ, hδ, N, hN⟩ := lt_iff_exists.1 hx
  obtain ⟨δ', hδ', N', hN'⟩ := lt_iff_exists.1 hy
  refine lt_iff_exists.2 ⟨δ * δ', by positivity, max N N', fun n hn ↦ ?_⟩
  have h := hN n ((le_max_left _ _).trans hn)
  have h' := hN' n ((le_max_right _ _).trans hn)
  rw [val_zero, _root_.zero_add] at h h' ⊢
  exact mul_lt_mul'' h h' hδ.le hδ'.le

/-- The order of the rationals is that of the constant reals. -/
@[simp] lemma ofQ_le_ofQ {q r : QCode 𝔐.N} : (ofQ q : SlowReal 𝔐) ≤ ofQ r ↔ q ≤ r := by
  refine ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    simpa using hN N le_rfl
  · exact le_of_eventually 0 fun n _ ↦ by simpa using h

end SlowReal

/-- The reals of the model `𝔐` without a rate of convergence, modulo equality: an ordered field. -/
def SlowRealQuot (𝔐 : Model.{u}) [RCA₀ 𝔐] : Type u := Quotient (SlowReal.setoid (𝔐 := 𝔐))

namespace SlowRealQuot

/-- The class of a real. -/
def mk (x : SlowReal 𝔐) : SlowRealQuot 𝔐 := Quotient.mk _ x

/-- Induction on the class of a real. -/
@[elab_as_elim] protected lemma ind {P : SlowRealQuot 𝔐 → Prop} (h : ∀ x, P (mk x))
    (a : SlowRealQuot 𝔐) : P a := Quotient.ind h a

/-- Induction on the classes of two reals. -/
@[elab_as_elim] protected lemma induction_on₂ {P : SlowRealQuot 𝔐 → SlowRealQuot 𝔐 → Prop}
    (a b : SlowRealQuot 𝔐) (h : ∀ x y, P (mk x) (mk y)) : P a b :=
  a.ind fun x ↦ b.ind fun y ↦ h x y

/-- Induction on the classes of three reals. -/
@[elab_as_elim] protected lemma induction_on₃
    {P : SlowRealQuot 𝔐 → SlowRealQuot 𝔐 → SlowRealQuot 𝔐 → Prop}
    (a b c : SlowRealQuot 𝔐) (h : ∀ x y z, P (mk x) (mk y) (mk z)) : P a b c :=
  a.ind fun x ↦ b.ind fun y ↦ c.ind fun z ↦ h x y z

/-- Two reals have the same class iff they are equal. -/
lemma mk_eq_mk {x y : SlowReal 𝔐} : mk x = mk y ↔ SlowReal.REq x y :=
  Quotient.eq (r := SlowReal.setoid)

/-- Reals whose rationals agree have the same class. -/
lemma mk_eq_of_val_eq {x y : SlowReal 𝔐} (h : ∀ n, x.val n = y.val n) : mk x = mk y :=
  mk_eq_mk.2 (SlowReal.rEq_of_val_eq h)

noncomputable instance : Zero (SlowRealQuot 𝔐) := ⟨mk 0⟩
noncomputable instance : One (SlowRealQuot 𝔐) := ⟨mk 1⟩
noncomputable instance : Add (SlowRealQuot 𝔐) :=
  ⟨Quotient.map₂ (· + ·) fun _ _ hx _ _ hy ↦ SlowReal.REq.add hx hy⟩
noncomputable instance : Neg (SlowRealQuot 𝔐) :=
  ⟨Quotient.map (-·) fun _ _ hx ↦ SlowReal.REq.neg hx⟩
noncomputable instance : Mul (SlowRealQuot 𝔐) :=
  ⟨Quotient.map₂ (· * ·) fun _ _ hx _ _ hy ↦ SlowReal.REq.mul hx hy⟩

/-- The class of a sum is the sum of the classes. -/
@[simp] lemma mk_add (x y : SlowReal 𝔐) : mk (x + y) = mk x + mk y := rfl
/-- The class of a negative is the negative of the class. -/
@[simp] lemma mk_neg (x : SlowReal 𝔐) : mk (-x) = -mk x := rfl
/-- The class of a product is the product of the classes. -/
@[simp] lemma mk_mul (x y : SlowReal 𝔐) : mk (x * y) = mk x * mk y := rfl

/-- The reals without a rate are a commutative ring: the operations are pointwise, so the ring laws
of the rationals carry over. -/
noncomputable instance instCommRing : CommRing (SlowRealQuot 𝔐) where
  add_assoc a b c := SlowRealQuot.induction_on₃ a b c fun _ _ _ ↦
    mk_eq_of_val_eq fun _ ↦ by simp [_root_.add_assoc]
  zero_add a := a.ind fun _ ↦ mk_eq_of_val_eq fun _ ↦ by simp
  add_zero a := a.ind fun _ ↦ mk_eq_of_val_eq fun _ ↦ by simp
  add_comm a b := SlowRealQuot.induction_on₂ a b fun _ _ ↦
    mk_eq_of_val_eq fun _ ↦ by simp [_root_.add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := a.ind fun _ ↦ mk_eq_of_val_eq fun _ ↦ by simp
  mul_assoc a b c := SlowRealQuot.induction_on₃ a b c fun _ _ _ ↦
    mk_eq_of_val_eq fun _ ↦ by simp [_root_.mul_assoc]
  one_mul a := a.ind fun _ ↦ mk_eq_of_val_eq fun _ ↦ by simp
  mul_one a := a.ind fun _ ↦ mk_eq_of_val_eq fun _ ↦ by simp
  zero_mul a := a.ind fun _ ↦ mk_eq_of_val_eq fun _ ↦ by simp
  mul_zero a := a.ind fun _ ↦ mk_eq_of_val_eq fun _ ↦ by simp
  left_distrib a b c := SlowRealQuot.induction_on₃ a b c fun _ _ _ ↦
    mk_eq_of_val_eq fun _ ↦ by simp [_root_.mul_add]
  right_distrib a b c := SlowRealQuot.induction_on₃ a b c fun _ _ _ ↦
    mk_eq_of_val_eq fun _ ↦ by simp [_root_.add_mul]
  mul_comm a b := SlowRealQuot.induction_on₂ a b fun _ _ ↦
    mk_eq_of_val_eq fun _ ↦ by simp [_root_.mul_comm]

/-- The class of a difference is the difference of the classes. -/
@[simp] lemma mk_sub (x y : SlowReal 𝔐) : mk (x - y) = mk x - mk y :=
  (sub_eq_add_neg (mk x) (mk y)).symm

/-- A class is `0` iff the real is equal to `0`. -/
lemma mk_eq_zero_iff {x : SlowReal 𝔐} : mk x = 0 ↔ SlowReal.REq x 0 := mk_eq_mk

/-- Inversion respects equality of reals. For `x = x'` not equal to `0`,
`x⁻¹ = x⁻¹ (x' x'⁻¹) = (x⁻¹ x) x'⁻¹ = x'⁻¹`. -/
lemma mk_inv_congr {x x' : SlowReal 𝔐} (h : SlowReal.REq x x') : mk x⁻¹ = mk x'⁻¹ := by
  by_cases hx : SlowReal.REq x 0
  · rw [SlowReal.inv_of_rEq_zero hx, SlowReal.inv_of_rEq_zero (h.symm.trans hx)]
  · have hx' : ¬SlowReal.REq x' 0 := fun h' ↦ hx (h.trans h')
    have e₁ : mk x * mk x⁻¹ = 1 := mk_eq_mk.2 (SlowReal.mul_inv_cancel hx)
    have e₂ : mk x' * mk x'⁻¹ = 1 := mk_eq_mk.2 (SlowReal.mul_inv_cancel hx')
    rw [← mk_eq_mk.2 h] at e₂
    calc mk x⁻¹ = mk x⁻¹ * (mk x * mk x'⁻¹) := by rw [e₂, _root_.mul_one]
      _ = (mk x * mk x⁻¹) * mk x'⁻¹ := by ring
      _ = mk x'⁻¹ := by rw [e₁, _root_.one_mul]

noncomputable instance : Inv (SlowRealQuot 𝔐) :=
  ⟨Quotient.lift (fun x ↦ mk x⁻¹) fun _ _ h ↦ mk_inv_congr h⟩

/-- The class of an inverse is the inverse of the class. -/
@[simp] lemma mk_inv (x : SlowReal 𝔐) : mk x⁻¹ = (mk x)⁻¹ := rfl

/-! ### Order -/

instance : LE (SlowRealQuot 𝔐) :=
  ⟨Quotient.lift₂ (fun x y : SlowReal 𝔐 ↦ x ≤ y) fun _ _ _ _ h₁ h₂ ↦
    propext (SlowReal.le_congr h₁ h₂)⟩

/-- `≤` on classes is `≤` on reals. -/
@[simp] lemma mk_le_mk {x y : SlowReal 𝔐} : mk x ≤ mk y ↔ x ≤ y := Iff.rfl

noncomputable instance instLinearOrder : LinearOrder (SlowRealQuot 𝔐) where
  le_refl a := a.ind fun x ↦ mk_le_mk.2 le_rfl
  le_trans a b c := SlowRealQuot.induction_on₃ a b c fun _ _ _ h₁ h₂ ↦
    mk_le_mk.2 ((mk_le_mk.1 h₁).trans (mk_le_mk.1 h₂))
  le_antisymm a b := SlowRealQuot.induction_on₂ a b fun _ _ h₁ h₂ ↦ mk_eq_mk.2 ⟨h₁, h₂⟩
  le_total a b := SlowRealQuot.induction_on₂ a b SlowReal.le_total
  toDecidableLE := Classical.decRel _

/-- `<` on classes is `<` on reals. -/
@[simp] lemma mk_lt_mk {x y : SlowReal 𝔐} : mk x < mk y ↔ x < y := by
  rw [← not_le, mk_le_mk, SlowReal.not_le]

/-- The rationals `0 < 1` differ as reals. -/
instance : Nontrivial (SlowRealQuot 𝔐) :=
  ⟨⟨0, 1, fun h ↦ (zero_lt_one (α := QCode 𝔐.N)).not_ge
    (SlowReal.ofQ_le_ofQ.1 (mk_le_mk.1 h.ge))⟩⟩

/-- **The reals without a rate are a field.** -/
noncomputable instance instField : Field (SlowRealQuot 𝔐) where
  inv_zero := congrArg mk (SlowReal.inv_of_rEq_zero (SlowReal.REq.refl 0))
  mul_inv_cancel a h := by
    induction a using SlowRealQuot.ind with | _ x => ?_
    exact mk_eq_mk.2 (SlowReal.mul_inv_cancel (mk_eq_zero_iff.not.1 h))
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  qsmul := _
  qsmul_def := fun _ _ ↦ rfl

/-- Addition of reals is monotone. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (SlowRealQuot 𝔐) where
  add_le_add_left a b hab c := by
    induction a, b, c using SlowRealQuot.induction_on₃ with | _ x y z => ?_
    exact SlowReal.add_le_add_right (mk_le_mk.1 hab) z

/-- **The reals without a rate are an ordered field.** -/
instance instIsStrictOrderedRing : IsStrictOrderedRing (SlowRealQuot 𝔐) :=
  haveI : ZeroLEOneClass (SlowRealQuot 𝔐) :=
    ⟨(SlowReal.ofQ_le_ofQ (𝔐 := 𝔐)).2 zero_le_one⟩
  IsStrictOrderedRing.of_mul_pos fun a b ha hb ↦ by
    induction a, b using SlowRealQuot.induction_on₂ with | _ x y => ?_
    exact mk_lt_mk.2 (SlowReal.mul_pos (mk_lt_mk.1 ha) (mk_lt_mk.1 hb))

/-- The class of the absolute value is the absolute value of the class. For `x ≥ 0` the rationals
satisfy `x_n ≥ -ε` for large `n`, so `||x_n| - x_n| ≤ 2 ε`; the case `x ≤ 0` is symmetric. -/
@[simp] lemma mk_abs (x : SlowReal 𝔐) : mk x.abs = |mk x| := by
  have key (y : SlowReal 𝔐) (hy : 0 ≤ y) : mk y.abs = mk y := by
    refine mk_eq_mk.2 ⟨fun ε hε ↦ ?_, SlowReal.le_of_eventually 0 fun n _ ↦ ?_⟩
    · obtain ⟨N, hN⟩ := hy (ε / 2) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      have := hN n hn
      rw [SlowReal.val_zero] at this
      rw [SlowReal.val_abs]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [SlowReal.val_abs]
      exact le_abs_self _
  rcases _root_.le_total 0 (mk x) with h | h
  · rw [abs_of_nonneg h, key x (mk_le_mk.1 h)]
  · rw [abs_of_nonpos h, ← mk_neg, ← key (-x) (mk_le_mk.1 (by rw [mk_neg]; exact neg_nonneg.2 h))]
    exact mk_eq_of_val_eq fun n ↦ by simp

/-! ### The rationals and the natural numbers of the model -/

/-- The embedding of the rationals of `𝔐` as the constant sequences, a ring homomorphism. -/
noncomputable def ofQ : QCode 𝔐.N →+* SlowRealQuot 𝔐 where
  toFun q := mk (SlowReal.ofQ q)
  map_one' := rfl
  map_zero' := rfl
  map_add' q r := mk_eq_of_val_eq fun _ ↦ by simp
  map_mul' q r := mk_eq_of_val_eq fun _ ↦ by simp

/-- The class of the constant sequence `q, q, …`. -/
@[simp] lemma mk_ofQ (q : QCode 𝔐.N) : mk (SlowReal.ofQ q) = ofQ q := rfl

/-- `ofQ` preserves and reflects `≤`. -/
@[simp] lemma ofQ_le_ofQ {q r : QCode 𝔐.N} : (ofQ q : SlowRealQuot 𝔐) ≤ ofQ r ↔ q ≤ r :=
  SlowReal.ofQ_le_ofQ

/-- `ofQ` preserves and reflects `<`. -/
@[simp] lemma ofQ_lt_ofQ {q r : QCode 𝔐.N} : (ofQ q : SlowRealQuot 𝔐) < ofQ r ↔ q < r := by
  simp only [← not_le, ofQ_le_ofQ]

/-- The distance of two rationals is the same in the rationals and in the reals. -/
lemma abs_ofQ_sub_ofQ_lt {p q r : QCode 𝔐.N} :
    |(ofQ p : SlowRealQuot 𝔐) - ofQ q| < ofQ r ↔ |p - q| < r := by
  rw [← map_sub, abs_lt, ← map_neg, ofQ_lt_ofQ, ofQ_lt_ofQ, ← abs_lt]

/-- Two rationals at distance less than `c` and `d` from a real `x` have distance less than
`c + d`. -/
lemma abs_sub_lt_add_of_near {x : SlowRealQuot 𝔐} {p q c d : QCode 𝔐.N} (hp : |x - ofQ p| < ofQ c)
    (hq : |x - ofQ q| < ofQ d) : |p - q| < c + d := by
  rw [← abs_ofQ_sub_ofQ_lt (𝔐 := 𝔐), map_add]
  have := abs_sub_le (ofQ p) x (ofQ q)
  rw [abs_sub_comm (ofQ p) x] at this
  linarith

/-- A rational is positive iff it is positive as a real. -/
lemma ofQ_pos {q : QCode 𝔐.N} : 0 < (ofQ q : SlowRealQuot 𝔐) ↔ 0 < q := by
  rw [← map_zero ofQ, ofQ_lt_ofQ]

/-- The embedding of the natural numbers of `𝔐`, a semiring homomorphism. -/
noncomputable def ofV : 𝔐.N →+* SlowRealQuot 𝔐 := ofQ.comp QCode.ofV

/-- `ofV n` is the rational `n` as a real. -/
lemma ofV_apply (n : 𝔐.N) : (ofV n : SlowRealQuot 𝔐) = ofQ (QCode.ofV n) := rfl

/-- If the rationals of `x` are at most `q` from some index on, then `x ≤ q`. -/
lemma mk_le_ofQ_of_eventually {x : SlowReal 𝔐} {q : QCode 𝔐.N} (N : 𝔐.N)
    (h : ∀ n, N ≤ n → x.val n ≤ q) : mk x ≤ ofQ q :=
  SlowReal.le_of_eventually N fun n hn ↦ by simpa using h n hn

/-- If the rationals of `x` are at least `q` from some index on, then `q ≤ x`. -/
lemma ofQ_le_mk_of_eventually {x : SlowReal 𝔐} {q : QCode 𝔐.N} (N : 𝔐.N)
    (h : ∀ n, N ≤ n → q ≤ x.val n) : ofQ q ≤ mk x :=
  SlowReal.le_of_eventually N fun n hn ↦ by simpa using h n hn

/-- If `|x_n - q| ≤ ε` from some index on, then `|x - q| ≤ ε`. -/
lemma abs_mk_sub_ofQ_le_of_eventually {x : SlowReal 𝔐} {q ε : QCode 𝔐.N} (N : 𝔐.N)
    (h : ∀ n, N ≤ n → |x.val n - q| ≤ ε) : |mk x - ofQ q| ≤ ofQ ε := by
  have h₁ := mk_le_ofQ_of_eventually N fun n hn ↦
    show x.val n ≤ q + ε by linarith [(abs_le.1 (h n hn)).2]
  have h₂ := ofQ_le_mk_of_eventually N fun n hn ↦
    show q - ε ≤ x.val n by linarith [(abs_le.1 (h n hn)).1]
  rw [map_add] at h₁
  rw [map_sub] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Archimedean property** relative to the model: every real is below some `n : 𝔐.N`, since its
rationals are bounded. -/
theorem exists_lt_ofV (a : SlowRealQuot 𝔐) : ∃ n : 𝔐.N, a < ofV n := by
  induction a using SlowRealQuot.ind with | _ x => ?_
  obtain ⟨B, hB⟩ := x.bdd
  obtain ⟨n, hn⟩ := QCode.exists_ofV_lt B
  refine ⟨n, lt_of_le_of_lt (mk_le_ofQ_of_eventually 0 fun m _ ↦ (le_abs_self _).trans (hB m)) ?_⟩
  exact ofQ_lt_ofQ.2 hn

/-- Relative Archimedean property: for `b > 0`, every real is below `n · b` for some `n : 𝔐.N`. -/
theorem exists_lt_ofV_mul (a : SlowRealQuot 𝔐) {b : SlowRealQuot 𝔐} (hb : 0 < b) :
    ∃ n : 𝔐.N, a < ofV n * b := by
  obtain ⟨n, hn⟩ := exists_lt_ofV (a / b)
  exact ⟨n, (div_lt_iff₀ hb).1 hn⟩

/-- Below every positive real there is a positive rational. -/
theorem exists_ofQ_lt {a : SlowRealQuot 𝔐} (ha : 0 < a) :
    ∃ q : QCode 𝔐.N, 0 < q ∧ ofQ q < a := by
  induction a using SlowRealQuot.ind with | _ x => ?_
  obtain ⟨δ, hδ, N, hN⟩ := SlowReal.lt_iff_exists.1 (mk_lt_mk.1 ha)
  refine ⟨δ / 2, by positivity, lt_of_lt_of_le (ofQ_lt_ofQ.2 (half_lt_self hδ))
    (ofQ_le_mk_of_eventually N fun n hn ↦ ?_)⟩
  simpa using (hN n hn).le

/-- If `a ≤ b + ε` for every rational `ε > 0`, then `a ≤ b`. -/
theorem le_of_forall_le_add_ofQ {a b : SlowRealQuot 𝔐}
    (h : ∀ ε : QCode 𝔐.N, 0 < ε → a ≤ b + ofQ ε) : a ≤ b := by
  by_contra! hab
  obtain ⟨q, hq, hlt⟩ := exists_ofQ_lt (sub_pos.2 hab)
  linarith [h q hq]

end SlowRealQuot

/-- The rationals of a real `x` are eventually within every `ε > 0` of `x`. -/
lemma SlowReal.exists_abs_mk_sub_ofQ_val_le (x : SlowReal 𝔐) {ε : QCode 𝔐.N} (hε : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → |SlowRealQuot.mk x - SlowRealQuot.ofQ (x.val n)| ≤ SlowRealQuot.ofQ ε := by
  obtain ⟨N, hN⟩ := x.cauchy_val ε hε
  exact ⟨N, fun n hn ↦ SlowRealQuot.abs_mk_sub_ofQ_le_of_eventually N
    fun m hm ↦ (hN m n hm hn).le⟩

/-! ### Reals between `0` and `1` -/

open Classical in
/-- The code of the rational `max 0 (min 1 q)`, for the code `c` of a rational `q`. -/
private noncomputable def unitCode (c : 𝔐.N) : 𝔐.N :=
  if qLe c (qOfZ (zNat 0)) then qOfZ (zNat 0)
  else if qLe (qOfZ (zNat 1)) c then qOfZ (zNat 1) else c

private lemma qValid_unitCode {c : 𝔐.N} (hc : qValid c) : qValid (unitCode c) := by
  unfold unitCode
  split_ifs
  exacts [qValid_qOfZ _, qValid_qOfZ _, hc]

private lemma mk_unitCode {c : 𝔐.N} (hc : qValid c) :
    QCode.mk (unitCode c) (qValid_unitCode hc) = max 0 (min 1 (QCode.mk c hc)) := by
  have e0 : qLe c (qOfZ (zNat 0)) ↔ QCode.mk c hc ≤ 0 :=
    (QCode.mk_le_mk (hx := hc) (hy := qValid_qOfZ _)).symm
  have e1 : qLe (qOfZ (zNat 1)) c ↔ 1 ≤ QCode.mk c hc :=
    (QCode.mk_le_mk (hx := qValid_qOfZ _) (hy := hc)).symm
  by_cases h : qLe c (qOfZ (zNat 0))
  · simp only [unitCode, h, ↓reduceIte]
    rw [max_eq_left ((min_le_right _ _).trans (e0.1 h))]; rfl
  · by_cases h' : qLe (qOfZ (zNat 1)) c
    · simp only [unitCode, h, h', ↓reduceIte]
      rw [min_eq_left (e1.1 h'), max_eq_right zero_le_one]; rfl
    · simp only [unitCode, h, h', ↓reduceIte]
      rw [e0, _root_.not_le] at h
      rw [e1, _root_.not_le] at h'
      rw [min_eq_right h'.le, max_eq_right h.le]

/-- If `0 ≤ x ≤ 1`, then the rationals of `x`, replaced by `0` below `0` and by `1` above `1`, are
eventually close to those of `x`. -/
private lemma seqNear_max_min {x : SlowReal 𝔐} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    SeqNear (fun n ↦ max 0 (min 1 (x.val n))) x.val := by
  intro ε hε
  obtain ⟨N, hN⟩ := h0 (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := h1 (ε / 2) (half_pos hε)
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have h₁ := hN n ((le_max_left _ _).trans hn)
  have h₂ := hM n ((le_max_right _ _).trans hn)
  rw [SlowReal.val_zero] at h₁
  rw [SlowReal.val_one] at h₂
  beta_reduce
  rw [abs_lt]
  rcases le_total (x.val n) 0 with h | h
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    constructor <;> linarith
  · rw [max_eq_right (le_min zero_le_one h)]
    rcases le_total 1 (x.val n) with h' | h'
    · rw [min_eq_left h']; constructor <;> linarith
    · rw [min_eq_right h']; constructor <;> linarith

/-- The real `x` with its rationals replaced by `0` below `0` and by `1` above `1`. -/
private noncomputable def unitReal (x : SlowReal 𝔐) (h0 : 0 ≤ x) (h1 : x ≤ 1) : SlowReal 𝔐 where
  seq n := unitCode (x.seq n)
  valid n := qValid_unitCode (x.valid n)
  mem_funs := by
    have := x.mem_funs
    unfold unitCode
    exact RCA₀.fun_mem
  cauchy := by
    simp only [fun n ↦ mk_unitCode (x.valid n)]
    exact (x.cauchy_val).of_near (seqNear_max_min h0 h1)

private lemma val_unitReal {x : SlowReal 𝔐} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : 𝔐.N) :
    (unitReal x h0 h1).val n = max 0 (min 1 (x.val n)) := by
  simp only [SlowReal.val, unitReal]
  exact mk_unitCode (x.valid n)

/-- Every real `x` with `0 ≤ x ≤ 1` is equal to a real whose rationals are all between `0` and `1`.
They are the rationals of `x`, with those below `0` replaced by `0` and those above `1` by `1`. -/
lemma SlowReal.exists_rEq_mem_unit {x : SlowReal 𝔐} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ y, SlowReal.REq x y ∧ ∀ n, 0 ≤ y.val n ∧ y.val n ≤ 1 := by
  have e : (unitReal x h0 h1).val = fun n ↦ max 0 (min 1 (x.val n)) := funext (val_unitReal h0 h1)
  refine ⟨unitReal x h0 h1, SlowReal.REq.symm ?_, fun n ↦ ?_⟩
  · rw [SlowReal.rEq_iff_near, e]
    exact seqNear_max_min h0 h1
  rw [val_unitReal]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

end ReverseMath
