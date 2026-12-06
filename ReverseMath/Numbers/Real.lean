module

public import ReverseMath.Numbers.Rat
public import ReverseMath.RCA0.Functions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The real numbers of a model of `RCA₀`

Simpson's real numbers ([Simpson2009], §II.4): a real number of a model `𝔐` of
[`RCA₀`](##ReverseMath.RCA₀) is a function `k ↦ q_k` of the model whose values are rational codes
([`Numbers.Rat`](##ReverseMath.Numbers.Rat)) with `|q_k - q_(k+i)| ≤ 2⁻ᵏ` for all `k`, `i`.
Two reals are equal (`=ℝ`) when `|q_k - q'_k| ≤ 2⁻ᵏ⁺¹` for all `k`, and `x <ℝ y` when
`q_k + 2⁻ᵏ⁺¹ < q'_k` for some `k`. This file defines the ordered field operations on reals,
proves that they respect `=ℝ`, and proves the laws of an ordered field up to `=ℝ`.

## Main definitions

* `ModelReal 𝔐`: the reals of `𝔐`, a bundled sequence `seq` with its Cauchy modulus.
* `ModelReal.val x k`: the rational `q_k` as an element of `QCode 𝔐.N`.
* `ModelReal.REq`, `ModelReal.lt`: `=ℝ` and `<ℝ`; `≤ℝ` is `¬ y <ℝ x`.
* `+`, `-`, `·`, `⁻¹` on `ModelReal 𝔐`: `x + y` is `⟨q_(k+1) + q'_(k+1)⟩`, `-x` is `⟨-q_k⟩`,
  `x · y` is `⟨q_(n+k) · q'_(n+k)⟩` for `n` with `|q_0| + |q'_0| + 2 ≤ 2ⁿ`, and `x⁻¹` is
  `⟨1 / q_(k+2j)⟩` for `x` apart from `0` from index `j` on (and `0` for `x =ℝ 0`).
* `ModelReal.ofQ`: a rational as a (constant) real.
* `ModelReal.ofCode`: a real from a function of the model with the Cauchy condition on codes
  (`ModelReal.cauchy_code` is the converse).

## Main results

* `ModelReal.REq.refl`, `symm`, `trans`: `=ℝ` is an equivalence relation.
* `ModelReal.REq.add`, `neg`, `mul`, `inv`: the operations respect `=ℝ`; their sequences are
  functions of the model by `RCA₀.fun_mem`, i.e. by `Δ⁰₁` comprehension.
* `ModelReal.add_comm`, `add_assoc`, `add_zero`, `add_neg_cancel`, `mul_comm`, `mul_assoc`,
  `one_mul`, `mul_add`, `mul_inv_cancel`: the field laws up to `=ℝ`.
* `ModelReal.lt_irrefl`, `lt_trans`, `lt_congr`, `lt_trichotomy`: `<ℝ` is a strict linear order up
  to `=ℝ`; `ModelReal.REq_iff_not_lt` and `le_iff_lt_or_REq` relate `=ℝ`, `<ℝ` and `≤ℝ`.
* `ModelReal.add_lt_add_right`, `mul_pos`, `mul_lt_mul_of_pos_left`: order and arithmetic agree.
* `ModelReal.lt_definable`, `REq_definable`: `<ℝ` is `Σ⁰₁` and `=ℝ` is `Π⁰₁`.
* `ModelReal.exists_lt_ofV`: the Archimedean property.

## Implementation notes

* All proofs reduce to the ordered field `QCode 𝔐.N` of rationals. The central tool is
  `SeqNear`: two sequences of rationals are eventually within any positive distance of each other.
  `x =ℝ y` is equivalent to `SeqNear x.val y.val` (`ModelReal.REq_iff_near`), and each operation
  is eventually close to the pointwise operation on the sequences (`ModelReal.near_add`,
  `near_neg`, `near_mul`), so each law reduces to the pointwise law.
* `x <ℝ y` holds iff `q_m + d ≤ q'_m` for a fixed `d > 0` and all large `m`
  (`ModelReal.lt_iff_gap`); this form gives transitivity and congruence without limits.
* The trichotomy `x <ℝ y ∨ x =ℝ y ∨ y <ℝ x` uses classical logic in the metatheory, as `=ℝ` is
  `Π⁰₁`.
* `x⁻¹` is a total function for convenience: for `x =ℝ 0` it is `0`.
* `ModelReal 𝔐` is a type of bundled sequences, not a quotient; the laws hold up to `=ℝ`, which is
  also a `Setoid`.

## See also

* [`Numbers.Int`](##ReverseMath.Numbers.Int), [`Numbers.Rat`](##ReverseMath.Numbers.Rat): the
  integer and rational codes.
* [`RCA0.Functions`](##ReverseMath.RCA0.Functions): functions of a model and `RCA₀.fun_mem`.
* [`Numbers.RealQuot`](##ReverseMath.Numbers.RealQuot): the quotient by `=ℝ`, a Mathlib ordered
  field.

## References

* [Simpson2009], §II.4
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

section Rational

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace QCode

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

/-- A valid code of the rational `q`. -/
noncomputable def rep (q : QCode V) : V := (Quotient.out (s := qSetoid V) q).1

/-- `q.rep` is valid. -/
lemma valid_rep (q : QCode V) : qValid q.rep := (Quotient.out (s := qSetoid V) q).2

/-- `q.rep` codes `q`. -/
@[simp] lemma mk_rep (q : QCode V) : mk q.rep q.valid_rep = q :=
  Quotient.out_eq (s := qSetoid V) q

/-- Every rational is below some natural number of the model. -/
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

end QCode

/-! ### Sequences of rationals that are eventually close -/

/-- The sequences `a` and `b` of rationals are eventually within any positive distance of each
other. -/
def SeqNear (a b : V → QCode V) : Prop := ∀ ε > 0, ∃ N : V, ∀ m, N ≤ m → |a m - b m| < ε

/-- A sequence of rationals is bounded. -/
def SeqBdd (a : V → QCode V) : Prop := ∃ B : QCode V, ∀ m, |a m| ≤ B

namespace SeqNear

variable {a b c a' b' : V → QCode V}

/-- `SeqNear` is reflexive. -/
lemma refl (a : V → QCode V) : SeqNear a a := fun ε hε ↦ ⟨0, fun m _ ↦ by simpa using hε⟩

/-- `SeqNear` is symmetric. -/
lemma symm (h : SeqNear a b) : SeqNear b a := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun m hm ↦ by rw [abs_sub_comm]; exact hN m hm⟩

/-- `SeqNear` is transitive. -/
lemma trans (h₁ : SeqNear a b) (h₂ : SeqNear b c) : SeqNear a c := fun ε hε ↦ by
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  have h₁ := hN₁ m ((le_max_left _ _).trans hm)
  have h₂ := hN₂ m ((le_max_right _ _).trans hm)
  calc |a m - c m| = |(a m - b m) + (b m - c m)| := by ring_nf
    _ ≤ |a m - b m| + |b m - c m| := abs_add_le _ _
    _ < ε := by linarith

/-- Sums of eventually close sequences are eventually close. -/
lemma add (h₁ : SeqNear a a') (h₂ : SeqNear b b') :
    SeqNear (fun m ↦ a m + b m) (fun m ↦ a' m + b' m) := fun ε hε ↦ by
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  have h₁ := hN₁ m ((le_max_left _ _).trans hm)
  have h₂ := hN₂ m ((le_max_right _ _).trans hm)
  calc |a m + b m - (a' m + b' m)| = |(a m - a' m) + (b m - b' m)| := by ring_nf
    _ ≤ |a m - a' m| + |b m - b' m| := abs_add_le _ _
    _ < ε := by linarith

/-- Negatives of eventually close sequences are eventually close. -/
lemma neg (h : SeqNear a a') : SeqNear (fun m ↦ -a m) (fun m ↦ -a' m) := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [show -a m - -a' m = -(a m - a' m) by ring, abs_neg]
  exact hN m hm

/-- Products of eventually close sequences are eventually close, if `a` and `b'` are bounded. -/
lemma mul (h₁ : SeqNear a a') (h₂ : SeqNear b b') (ha : SeqBdd a) (hb : SeqBdd b') :
    SeqNear (fun m ↦ a m * b m) (fun m ↦ a' m * b' m) := fun ε hε ↦ by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hpos : 0 < A + B + 1 := by positivity
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / (A + B + 1) / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / (A + B + 1) / 2) (by positivity)
  refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
  have h₁ := hN₁ m ((le_max_left _ _).trans hm)
  have h₂ := hN₂ m ((le_max_right _ _).trans hm)
  have hAm := hA m
  have hBm := hB m
  have key : |a m * b m - a' m * b' m| ≤ A * |b m - b' m| + B * |a m - a' m| := by
    calc |a m * b m - a' m * b' m| = |a m * (b m - b' m) + b' m * (a m - a' m)| := by ring_nf
      _ ≤ |a m * (b m - b' m)| + |b' m * (a m - a' m)| := abs_add_le _ _
      _ = |a m| * |b m - b' m| + |b' m| * |a m - a' m| := by rw [abs_mul, abs_mul]
      _ ≤ A * |b m - b' m| + B * |a m - a' m| := by
        gcongr
  have e : ε = (A + B + 1) * (ε / (A + B + 1) / 2 + ε / (A + B + 1) / 2) := by
    field_simp
    ring
  calc |a m * b m - a' m * b' m| ≤ A * |b m - b' m| + B * |a m - a' m| := key
    _ < (A + B + 1) * (ε / (A + B + 1) / 2 + ε / (A + B + 1) / 2) := by
      nlinarith [abs_nonneg (b m - b' m), abs_nonneg (a m - a' m)]
    _ = ε := e.symm

/-- Pointwise equal sequences are eventually close. -/
lemma of_eq (h : ∀ m, a m = b m) : SeqNear a b := by
  have : a = b := funext h
  exact this ▸ SeqNear.refl a

end SeqNear

instance : @Trans (V → QCode V) (V → QCode V) (V → QCode V) SeqNear SeqNear SeqNear :=
  ⟨SeqNear.trans⟩

end Rational

/-! ### Real numbers -/

section Reals

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- A real number of the model `𝔐` ([Simpson2009], §II.4): a function `k ↦ q_k` of the
model (`seq ∈ 𝔐.funs`) whose values are rational codes with `|q_k - q_(k+i)| ≤ 2⁻ᵏ` for all
`k` and `i`. -/
structure ModelReal (𝔐 : Model.{u}) [RCA₀ 𝔐] where
  /-- The codes `q_k` of the rationals approximating the real. -/
  seq : 𝔐.N → 𝔐.N
  /-- Each `q_k` is a valid rational code. -/
  valid : ∀ k, qValid (seq k)
  /-- The sequence is a function of the model. -/
  mem_funs : seq ∈ 𝔐.funs
  /-- The Cauchy condition with modulus `2⁻ᵏ`. -/
  cauchy : ∀ k i, |QCode.mk (seq k) (valid k) - QCode.mk (seq (k + i)) (valid (k + i))| ≤
    QCode.twoInvPow k

namespace ModelReal

variable (x y z : ModelReal 𝔐)

/-! #### Sequences and equality -/

/-- The Cauchy condition of Simpson's definition at the level of codes, which `rm_definability`
treats as a `Π⁰₁` condition on `seq`. -/
lemma cauchy_code (k i : 𝔐.N) :
    qLe (qAbs (qAdd (x.seq k) (qNeg (x.seq (k + i))))) (qInvPow2 k) := by
  have hd := qValid_qAdd (x.valid k) (qValid_qNeg (x.valid (k + i)))
  refine (QCode.mk_le_mk (hx := qValid_qAbs hd) (hy := qValid_qInvPow2 k)).1 ?_
  rw [QCode.mk_qAbs hd, QCode.mk_qAdd (x.valid k) (qValid_qNeg (x.valid (k + i))),
    QCode.mk_qNeg (x.valid (k + i)), ← sub_eq_add_neg]
  exact x.cauchy k i

/-- A real from a function `f` of the model with valid codes `f k` satisfying the Cauchy
condition `|f k - f (k + i)| ≤ 2⁻ᵏ` stated on codes. -/
noncomputable def ofCode (f : 𝔐.N → 𝔐.N) (hf : f ∈ 𝔐.funs) (hv : ∀ n, qValid (f n))
    (hc : ∀ k i, qLe (qAbs (qAdd (f k) (qNeg (f (k + i))))) (qInvPow2 k)) : ModelReal 𝔐 where
  seq := f
  valid := hv
  mem_funs := hf
  cauchy k i := by
    have hd := qValid_qAdd (hv k) (qValid_qNeg (hv (k + i)))
    have := (QCode.mk_le_mk (hx := qValid_qAbs hd) (hy := qValid_qInvPow2 k)).2 (hc k i)
    rwa [QCode.mk_qAbs hd, QCode.mk_qAdd (hv k) (qValid_qNeg (hv (k + i))),
      QCode.mk_qNeg (hv (k + i)), ← sub_eq_add_neg] at this

/-- The rational `q_k`. -/
def val (k : 𝔐.N) : QCode 𝔐.N := QCode.mk (x.seq k) (x.valid k)

/-- `|q_k - q_m| ≤ 2⁻ᵏ` for `k ≤ m`. -/
lemma abs_sub_le {k m : 𝔐.N} (h : k ≤ m) : |x.val k - x.val m| ≤ QCode.twoInvPow k := by
  obtain ⟨i, rfl⟩ := le_iff_exists_add.1 h
  exact x.cauchy k i

/-- `|q_m| ≤ |q₀| + 1`. -/
lemma abs_val_le (m : 𝔐.N) : |x.val m| ≤ |x.val 0| + 1 := by
  have h := x.abs_sub_le (zero_le : (0 : 𝔐.N) ≤ m)
  rw [QCode.twoInvPow_zero] at h
  calc |x.val m| = |x.val 0 - (x.val 0 - x.val m)| := by ring_nf
    _ ≤ |x.val 0| + |x.val 0 - x.val m| := abs_sub _ _
    _ ≤ |x.val 0| + 1 := by linarith

/-- The sequence of a real is bounded. -/
lemma bdd : SeqBdd x.val := ⟨|x.val 0| + 1, x.abs_val_le⟩

/-- Equality `=ℝ` of reals: `|q_k - q'_k| ≤ 2⁻ᵏ⁺¹` for all `k`
([Simpson2009], §II.4). -/
def REq (x y : ModelReal 𝔐) : Prop := ∀ k, |x.val k - y.val k| ≤ 2 * QCode.twoInvPow k

/-- `<ℝ`: `q_k + 2⁻ᵏ⁺¹ < q'_k` for some `k` ([Simpson2009], §II.4). -/
def lt (x y : ModelReal 𝔐) : Prop := ∃ k, x.val k + 2 * QCode.twoInvPow k < y.val k

instance : LT (ModelReal 𝔐) := ⟨lt⟩

/-- `≤ℝ`: not `y <ℝ x`. -/
instance : LE (ModelReal 𝔐) := ⟨fun x y ↦ ¬y < x⟩

/-! #### Arithmetic -/

/-- The sum of two reals: `q_(k+1) + q'_(k+1)`. -/
noncomputable def add (x y : ModelReal 𝔐) : ModelReal 𝔐 where
  seq k := qAdd (x.seq (k + 1)) (y.seq (k + 1))
  valid k := qValid_qAdd (x.valid _) (y.valid _)
  mem_funs := by
    have := x.mem_funs
    have := y.mem_funs
    exact RCA₀.fun_mem
  cauchy k i := by
    have h := x.abs_sub_le (k := k + 1) (m := k + i + 1) (by simp)
    have h' := y.abs_sub_le (k := k + 1) (m := k + i + 1) (by simp)
    rw [QCode.twoInvPow_succ] at h h'
    change |(x.val (k + 1) + y.val (k + 1)) - (x.val (k + i + 1) + y.val (k + i + 1))| ≤ _
    calc _ = |(x.val (k + 1) - x.val (k + i + 1)) + (y.val (k + 1) - y.val (k + i + 1))| := by
          ring_nf
      _ ≤ |x.val (k + 1) - x.val (k + i + 1)| + |y.val (k + 1) - y.val (k + i + 1)| :=
          abs_add_le _ _
      _ ≤ _ := by linarith

/-- The negative of a real: `-q_k`. -/
noncomputable def neg (x : ModelReal 𝔐) : ModelReal 𝔐 where
  seq k := qNeg (x.seq k)
  valid k := qValid_qNeg (x.valid _)
  mem_funs := by
    have := x.mem_funs
    exact RCA₀.fun_mem
  cauchy k i := by
    have h := x.cauchy k i
    change |-x.val k - -x.val (k + i)| ≤ _
    rwa [show -x.val k - -x.val (k + i) = -(x.val k - x.val (k + i)) by ring, abs_neg]

/-- An exponent `n` with `|q₀| + |q'₀| + 2 ≤ 2ⁿ`, as used in the product of reals. -/
lemma exists_mul_index (x y : ModelReal 𝔐) :
    ∃ n : 𝔐.N, (|x.val 0| + |y.val 0| + 2) * QCode.twoInvPow n ≤ 1 := by
  have hB : 0 < |x.val 0| + |y.val 0| + 2 := by positivity
  obtain ⟨n, hn⟩ := QCode.exists_twoInvPow_lt (inv_pos.2 hB)
  refine ⟨n, ?_⟩
  calc (|x.val 0| + |y.val 0| + 2) * QCode.twoInvPow n
      ≤ (|x.val 0| + |y.val 0| + 2) * (|x.val 0| + |y.val 0| + 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hn.le hB.le
    _ = 1 := mul_inv_cancel₀ hB.ne'

/-- The exponent `n` used in the product `x * y`. -/
noncomputable def mulIdx (x y : ModelReal 𝔐) : 𝔐.N := Classical.choose (exists_mul_index x y)

/-- `|q₀| + |q'₀| + 2 ≤ 2ⁿ` for `n = mulIdx x y`. -/
lemma mulIdx_spec (x y : ModelReal 𝔐) :
    (|x.val 0| + |y.val 0| + 2) * QCode.twoInvPow (mulIdx x y) ≤ 1 :=
  Classical.choose_spec (exists_mul_index x y)

/-- The product of two reals: `q_(n+k) · q'_(n+k)` for `n = mulIdx x y`. -/
noncomputable def mul (x y : ModelReal 𝔐) : ModelReal 𝔐 where
  seq k := qMul (x.seq (mulIdx x y + k)) (y.seq (mulIdx x y + k))
  valid k := qValid_qMul (x.valid _) (y.valid _)
  mem_funs := by
    have := x.mem_funs
    have := y.mem_funs
    generalize mulIdx x y = n
    exact RCA₀.fun_mem
  cauchy k i := by
    set n := mulIdx x y with hn
    have e : n + (k + i) = n + k + i := (add_assoc _ _ _).symm
    have h := x.abs_sub_le (k := n + k) (m := n + k + i) (by simp)
    have h' := y.abs_sub_le (k := n + k) (m := n + k + i) (by simp)
    have hx := x.abs_val_le (n + k + i)
    have hy := y.abs_val_le (n + k + i)
    have hx' := x.abs_val_le (n + k)
    have hspec := mulIdx_spec x y
    rw [← hn] at hspec
    rw [QCode.twoInvPow_add] at h h'
    change |x.val (n + k) * y.val (n + k) - x.val (n + (k + i)) * y.val (n + (k + i))| ≤ _
    rw [e]
    have ht := QCode.twoInvPow_pos n
    have ht' := QCode.twoInvPow_pos k
    calc |x.val (n + k) * y.val (n + k) - x.val (n + k + i) * y.val (n + k + i)|
        = |x.val (n + k) * (y.val (n + k) - y.val (n + k + i)) +
            y.val (n + k + i) * (x.val (n + k) - x.val (n + k + i))| := by ring_nf
      _ ≤ |x.val (n + k)| * |y.val (n + k) - y.val (n + k + i)| +
            |y.val (n + k + i)| * |x.val (n + k) - x.val (n + k + i)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (|x.val 0| + 1) * (QCode.twoInvPow n * QCode.twoInvPow k) +
            (|y.val 0| + 1) * (QCode.twoInvPow n * QCode.twoInvPow k) := by
          gcongr
      _ = ((|x.val 0| + |y.val 0| + 2) * QCode.twoInvPow n) * QCode.twoInvPow k := by ring
      _ ≤ 1 * QCode.twoInvPow k := by gcongr
      _ = _ := one_mul _

noncomputable instance : Add (ModelReal 𝔐) := ⟨add⟩
noncomputable instance : Neg (ModelReal 𝔐) := ⟨neg⟩
noncomputable instance : Mul (ModelReal 𝔐) := ⟨mul⟩
noncomputable instance : Sub (ModelReal 𝔐) := ⟨fun x y ↦ x + -y⟩

/-- The sum is the sum of the shifted sequences. -/
@[simp] lemma val_add (k : 𝔐.N) : (x + y).val k = x.val (k + 1) + y.val (k + 1) := rfl

/-- The negative is the negative of the sequence. -/
@[simp] lemma val_neg (k : 𝔐.N) : (-x).val k = -x.val k := rfl

/-- The product is the product of shifted sequences. -/
@[simp] lemma val_mul (k : 𝔐.N) :
    (x * y).val k = x.val (mulIdx x y + k) * y.val (mulIdx x y + k) := rfl

/-- The sequence of a real is eventually close to a shift of itself. -/
lemma near_shift (s : 𝔐.N → 𝔐.N) (hs : ∀ m, m ≤ s m) : SeqNear (fun m ↦ x.val (s m)) x.val :=
  fun ε hε ↦ by
  obtain ⟨J, hJ⟩ := QCode.exists_forall_twoInvPow_lt hε
  refine ⟨J, fun m hm ↦ ?_⟩
  rw [abs_sub_comm]
  exact (x.abs_sub_le (hs m)).trans_lt (hJ m hm)

/-- `SeqNear` characterizes `=ℝ`. -/
lemma REq_iff_near : REq x y ↔ SeqNear x.val y.val := by
  constructor
  · intro h ε hε
    obtain ⟨J, hJ⟩ := QCode.exists_forall_mul_twoInvPow_lt (c := 2) (by norm_num) hε
    exact ⟨J, fun m hm ↦ (h m).trans_lt (hJ m hm)⟩
  · intro h k
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := h δ hδ
    have h₁ := hN (max N k) (le_max_left _ _)
    have h₂ := x.abs_sub_le (le_max_right N k)
    have h₃ := y.abs_sub_le (le_max_right N k)
    calc |x.val k - y.val k|
        = |(x.val k - x.val (max N k)) + (x.val (max N k) - y.val (max N k)) +
            (y.val (max N k) - y.val k)| := by ring_nf
      _ ≤ |x.val k - x.val (max N k)| + |x.val (max N k) - y.val (max N k)| +
            |y.val (max N k) - y.val k| := by
          refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
          exact abs_add_le _ _
      _ ≤ 2 * QCode.twoInvPow k + δ := by
          rw [abs_sub_comm (y.val _)]
          linarith

/-- `=ℝ` is reflexive. -/
protected lemma REq.refl (x : ModelReal 𝔐) : REq x x := (REq_iff_near x x).2 (SeqNear.refl _)

/-- `=ℝ` is symmetric. -/
protected lemma REq.symm {x y : ModelReal 𝔐} (h : REq x y) : REq y x :=
  (REq_iff_near y x).2 (((REq_iff_near x y).1 h).symm)

/-- `=ℝ` is transitive. -/
protected lemma REq.trans {x y z : ModelReal 𝔐} (h₁ : REq x y) (h₂ : REq y z) : REq x z :=
  (REq_iff_near x z).2 (((REq_iff_near x y).1 h₁).trans ((REq_iff_near y z).1 h₂))

instance : @Trans (ModelReal 𝔐) (ModelReal 𝔐) (ModelReal 𝔐) REq REq REq := ⟨REq.trans⟩

/-- `=ℝ` as a setoid on `ModelReal 𝔐`. -/
instance setoid : Setoid (ModelReal 𝔐) := ⟨REq, REq.refl, REq.symm, REq.trans⟩

/-- The real `x + y` is eventually close to the sum of the sequences. -/
lemma near_add : SeqNear (x + y).val fun m ↦ x.val m + y.val m :=
  SeqNear.add (x.near_shift (· + 1) fun m ↦ by simp) (y.near_shift (· + 1) fun m ↦ by simp)

/-- The real `-x` has the negative sequence. -/
lemma near_neg : SeqNear (-x).val fun m ↦ -x.val m := SeqNear.refl _

/-- The real `x * y` is eventually close to the product of the sequences. -/
lemma near_mul : SeqNear (x * y).val fun m ↦ x.val m * y.val m :=
  SeqNear.mul (x.near_shift (mulIdx x y + ·) fun m ↦ by simp)
    (y.near_shift (mulIdx x y + ·) fun m ↦ by simp)
    ⟨|x.val 0| + 1, fun m ↦ x.abs_val_le _⟩ y.bdd

/-- The real number given by a constant sequence, for a rational `q`. -/
noncomputable def ofQ (q : QCode 𝔐.N) : ModelReal 𝔐 where
  seq _ := q.rep
  valid _ := q.valid_rep
  mem_funs := by
    generalize q.rep = r
    exact RCA₀.fun_mem
  cauchy k i := by
    rw [QCode.mk_rep, _root_.sub_self, abs_zero]
    exact (QCode.twoInvPow_pos k).le

/-- The sequence of `ofQ q` is constant. -/
@[simp] lemma val_ofQ (q : QCode 𝔐.N) (k : 𝔐.N) : (ofQ q).val k = q := QCode.mk_rep q

noncomputable instance : Zero (ModelReal 𝔐) := ⟨ofQ 0⟩
noncomputable instance : One (ModelReal 𝔐) := ⟨ofQ 1⟩

/-- The sequence of `0`. -/
@[simp] lemma val_zero (k : 𝔐.N) : (0 : ModelReal 𝔐).val k = 0 := val_ofQ _ _

/-- The sequence of `1`. -/
@[simp] lemma val_one (k : 𝔐.N) : (1 : ModelReal 𝔐).val k = 1 := val_ofQ _ _

/-- `+` respects `=ℝ`. -/
lemma REq.add {x x' y y' : ModelReal 𝔐} (hx : REq x x') (hy : REq y y') :
    REq (x + y) (x' + y') :=
  (REq_iff_near _ _).2 <| (near_add x y).trans <|
    (((REq_iff_near _ _).1 hx).add ((REq_iff_near _ _).1 hy)).trans (near_add x' y').symm

/-- `-` respects `=ℝ`. -/
lemma REq.neg {x x' : ModelReal 𝔐} (hx : REq x x') : REq (-x) (-x') :=
  (REq_iff_near _ _).2 <| (near_neg x).trans <|
    (((REq_iff_near _ _).1 hx).neg).trans (near_neg x').symm

/-- `·` respects `=ℝ`. -/
lemma REq.mul {x x' y y' : ModelReal 𝔐} (hx : REq x x') (hy : REq y y') :
    REq (x * y) (x' * y') :=
  (REq_iff_near _ _).2 <| (near_mul x y).trans <|
    (SeqNear.mul ((REq_iff_near _ _).1 hx) ((REq_iff_near _ _).1 hy) x.bdd y'.bdd).trans
      (near_mul x' y').symm

/-- `x + y =ℝ y + x`. -/
lemma add_comm (x y : ModelReal 𝔐) : REq (x + y) (y + x) :=
  (REq_iff_near _ _).2 <| (near_add x y).trans <|
    (SeqNear.of_eq fun _ ↦ _root_.add_comm _ _).trans (near_add y x).symm

/-- `(x + y) + z =ℝ x + (y + z)`. -/
lemma add_assoc (x y z : ModelReal 𝔐) : REq (x + y + z) (x + (y + z)) :=
  (REq_iff_near _ _).2 <| (near_add (x + y) z).trans <|
    ((SeqNear.add (near_add x y) (SeqNear.refl z.val)).trans <|
      (SeqNear.of_eq fun _ ↦ _root_.add_assoc _ _ _).trans <|
      (SeqNear.add (SeqNear.refl x.val) (near_add y z).symm).trans (near_add x (y + z)).symm)

/-- `x + 0 =ℝ x`. -/
lemma add_zero (x : ModelReal 𝔐) : REq (x + 0) x :=
  (REq_iff_near _ _).2 <| (near_add x 0).trans <| SeqNear.of_eq fun _ ↦ by simp

/-- `0 + x =ℝ x`. -/
lemma zero_add (x : ModelReal 𝔐) : REq (0 + x) x := (add_comm 0 x).trans (add_zero x)

/-- `x + -x =ℝ 0`. -/
lemma add_neg_cancel (x : ModelReal 𝔐) : REq (x + -x) 0 :=
  (REq_iff_near _ _).2 <| (near_add x (-x)).trans <| SeqNear.of_eq fun _ ↦ by simp

/-- `x · 0 =ℝ 0`. -/
lemma mul_zero (x : ModelReal 𝔐) : REq (x * 0) 0 :=
  (REq_iff_near _ _).2 <| (near_mul x 0).trans <| SeqNear.of_eq fun _ ↦ by simp

/-- `x · y =ℝ y · x`. -/
lemma mul_comm (x y : ModelReal 𝔐) : REq (x * y) (y * x) :=
  (REq_iff_near _ _).2 <| (near_mul x y).trans <|
    (SeqNear.of_eq fun _ ↦ _root_.mul_comm _ _).trans (near_mul y x).symm

/-- `0 · x =ℝ 0`. -/
lemma zero_mul (x : ModelReal 𝔐) : REq (0 * x) 0 := (mul_comm 0 x).trans (mul_zero x)

/-- `(x · y) · z =ℝ x · (y · z)`. -/
lemma mul_assoc (x y z : ModelReal 𝔐) : REq (x * y * z) (x * (y * z)) :=
  (REq_iff_near _ _).2 <| (near_mul (x * y) z).trans <|
    ((SeqNear.mul (near_mul x y) (SeqNear.refl z.val) (x * y).bdd z.bdd).trans <|
      (SeqNear.of_eq fun _ ↦ _root_.mul_assoc _ _ _).trans <|
      (SeqNear.mul (SeqNear.refl x.val) (near_mul y z).symm x.bdd (y * z).bdd).trans
        (near_mul x (y * z)).symm)

/-- `x · (y + z) =ℝ x · y + x · z`. -/
lemma mul_add (x y z : ModelReal 𝔐) : REq (x * (y + z)) (x * y + x * z) :=
  (REq_iff_near _ _).2 <| (near_mul x (y + z)).trans <|
    ((SeqNear.mul (SeqNear.refl x.val) (near_add y z) x.bdd
        ⟨|y.val 0| + 1 + (|z.val 0| + 1), fun m ↦ (abs_add_le _ _).trans
          (add_le_add (y.abs_val_le m) (z.abs_val_le m))⟩).trans <|
      (SeqNear.of_eq fun _ ↦ _root_.mul_add _ _ _).trans <|
      (SeqNear.add (near_mul x y).symm (near_mul x z).symm).trans (near_add (x * y) (x * z)).symm)

/-- `1 · x =ℝ x`. -/
lemma one_mul (x : ModelReal 𝔐) : REq (1 * x) x :=
  (REq_iff_near _ _).2 <| (near_mul 1 x).trans <| SeqNear.of_eq fun _ ↦ by simp

/-- `x · 1 =ℝ x`. -/
lemma mul_one (x : ModelReal 𝔐) : REq (x * 1) x := (mul_comm x 1).trans (one_mul x)

/-- `(x + y) · z =ℝ x · z + y · z`. -/
lemma add_mul (x y z : ModelReal 𝔐) : REq ((x + y) * z) (x * z + y * z) :=
  (mul_comm _ _).trans ((mul_add z x y).trans (REq.add (mul_comm z x) (mul_comm z y)))

/-! #### Order -/

/-- Unfolds `x <ℝ y`. -/
lemma lt_def {x y : ModelReal 𝔐} : x < y ↔ ∃ k, x.val k + 2 * QCode.twoInvPow k < y.val k :=
  Iff.rfl

/-- `x <ℝ y` iff `q_m + d ≤ q'_m` for a fixed `d > 0` and all large `m`. -/
lemma lt_iff_gap {x y : ModelReal 𝔐} :
    x < y ↔ ∃ d > 0, ∃ N : 𝔐.N, ∀ m, N ≤ m → x.val m + d ≤ y.val m := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨y.val k - x.val k - 2 * QCode.twoInvPow k, by linarith, k, fun m hm ↦ ?_⟩
    have h₁ := abs_le.1 (x.abs_sub_le hm)
    have h₂ := abs_le.1 (y.abs_sub_le hm)
    linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · rintro ⟨d, hd, N, hN⟩
    obtain ⟨J, hJ⟩ := QCode.exists_forall_mul_twoInvPow_lt (c := 2) (by norm_num) hd
    refine ⟨max N J, ?_⟩
    have h₁ := hN (max N J) (le_max_left _ _)
    have h₂ := hJ (max N J) (le_max_right _ _)
    linarith

/-- `<ℝ` is irreflexive. -/
lemma lt_irrefl (x : ModelReal 𝔐) : ¬x < x := by
  rintro ⟨k, hk⟩
  have := QCode.twoInvPow_pos k
  linarith

/-- `<ℝ` is transitive. -/
lemma lt_trans {x y z : ModelReal 𝔐} (h₁ : x < y) (h₂ : y < z) : x < z := by
  obtain ⟨d, hd, N₁, hN₁⟩ := lt_iff_gap.1 h₁
  obtain ⟨e, he, N₂, hN₂⟩ := lt_iff_gap.1 h₂
  refine lt_iff_gap.2 ⟨d + e, by positivity, max N₁ N₂, fun m hm ↦ ?_⟩
  have := hN₁ m ((le_max_left _ _).trans hm)
  have := hN₂ m ((le_max_right _ _).trans hm)
  linarith

/-- If sequences `a`, `b` are eventually close to those of `x`, `y` and eventually `a + d ≤ b`
for some `d > 0`, then `x <ℝ y`. -/
lemma lt_of_near_gap {x y : ModelReal 𝔐} {a b : 𝔐.N → QCode 𝔐.N} (ha : SeqNear a x.val)
    (hb : SeqNear b y.val) {d : QCode 𝔐.N} (hd : 0 < d) {N : 𝔐.N}
    (h : ∀ m, N ≤ m → a m + d ≤ b m) : x < y := by
  obtain ⟨N₁, hN₁⟩ := ha (d / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hb (d / 4) (by positivity)
  refine lt_iff_gap.2 ⟨d / 2, by positivity, max N (max N₁ N₂), fun m hm ↦ ?_⟩
  have h₀ := h m ((le_max_left _ _).trans hm)
  have h₁ := abs_lt.1 (hN₁ m ((le_max_left _ _).trans ((le_max_right _ _).trans hm)))
  have h₂ := abs_lt.1 (hN₂ m ((le_max_right _ _).trans ((le_max_right _ _).trans hm)))
  linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- `<ℝ` respects `=ℝ`. -/
lemma lt_congr {x x' y y' : ModelReal 𝔐} (hx : REq x x') (hy : REq y y') (h : x < y) :
    x' < y' := by
  obtain ⟨d, hd, N, hN⟩ := lt_iff_gap.1 h
  exact lt_of_near_gap ((REq_iff_near _ _).1 hx) ((REq_iff_near _ _).1 hy) hd hN

/-- Trichotomy: `x <ℝ y`, `x =ℝ y` or `y <ℝ x`. -/
lemma lt_trichotomy (x y : ModelReal 𝔐) : x < y ∨ REq x y ∨ y < x := by
  by_cases h : REq x y
  · exact Or.inr (Or.inl h)
  · unfold REq at h
    push Not at h
    obtain ⟨k, hk⟩ := h
    rcases lt_abs.1 hk with h | h
    · exact Or.inr (Or.inr ⟨k, by linarith⟩)
    · exact Or.inl ⟨k, by linarith⟩

/-- `x =ℝ y` iff neither `x <ℝ y` nor `y <ℝ x`. -/
lemma REq_iff_not_lt {x y : ModelReal 𝔐} : REq x y ↔ ¬x < y ∧ ¬y < x := by
  constructor
  · intro h
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have := abs_le.1 (h k)
      linarith [this.1, this.2]
    · have := abs_le.1 (h k)
      linarith [this.1, this.2]
  · rintro ⟨h₁, h₂⟩
    rcases lt_trichotomy x y with h | h | h
    · exact absurd h h₁
    · exact h
    · exact absurd h h₂

/-- `x ≤ℝ y` is `¬ y <ℝ x`. -/
lemma le_def {x y : ModelReal 𝔐} : x ≤ y ↔ ¬y < x := Iff.rfl

/-- `x ≤ℝ y` iff `x <ℝ y` or `x =ℝ y`. -/
lemma le_iff_lt_or_REq {x y : ModelReal 𝔐} : x ≤ y ↔ x < y ∨ REq x y := by
  rw [le_def]
  constructor
  · intro h
    rcases lt_trichotomy x y with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact absurd h' h
  · rintro (h | h) h'
    · exact lt_irrefl _ (lt_trans h h')
    · exact (REq_iff_not_lt.1 h).2 h'

/-- `≤ℝ` is reflexive. -/
lemma le_refl (x : ModelReal 𝔐) : x ≤ x := lt_irrefl x

/-- `<ℝ` implies `≤ℝ`. -/
lemma le_of_lt {x y : ModelReal 𝔐} (h : x < y) : x ≤ y := le_iff_lt_or_REq.2 (Or.inl h)

/-- `=ℝ` implies `≤ℝ`. -/
lemma le_of_REq {x y : ModelReal 𝔐} (h : REq x y) : x ≤ y := le_iff_lt_or_REq.2 (Or.inr h)

/-- `x <ℝ y ≤ℝ z` implies `x <ℝ z`. -/
lemma lt_of_lt_of_le {x y z : ModelReal 𝔐} (h₁ : x < y) (h₂ : y ≤ z) : x < z := by
  rcases lt_trichotomy x z with h | h | h
  · exact h
  · exact absurd (lt_congr h (REq.refl y) h₁) h₂
  · exact absurd (lt_trans h h₁) h₂

/-- `x ≤ℝ y <ℝ z` implies `x <ℝ z`. -/
lemma lt_of_le_of_lt {x y z : ModelReal 𝔐} (h₁ : x ≤ y) (h₂ : y < z) : x < z := by
  rcases lt_trichotomy x z with h | h | h
  · exact h
  · exact absurd (lt_congr (REq.refl y) h.symm h₂) h₁
  · exact absurd (lt_trans h₂ h) h₁

/-- `≤ℝ` is transitive. -/
lemma le_trans {x y z : ModelReal 𝔐} (h₁ : x ≤ y) (h₂ : y ≤ z) : x ≤ z :=
  fun h ↦ h₂ (lt_of_lt_of_le h h₁)

/-- `≤ℝ` is antisymmetric up to `=ℝ`. -/
lemma REq_of_le_of_le {x y : ModelReal 𝔐} (h₁ : x ≤ y) (h₂ : y ≤ x) : REq x y :=
  REq_iff_not_lt.2 ⟨h₂, h₁⟩

/-- `≤ℝ` is total. -/
lemma le_total (x y : ModelReal 𝔐) : x ≤ y ∨ y ≤ x := by
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inl (le_of_lt h)
  · exact Or.inl (le_of_REq h)
  · exact Or.inr (le_of_lt h)

/-- `≤ℝ` respects `=ℝ`. -/
lemma le_congr {x x' y y' : ModelReal 𝔐} (hx : REq x x') (hy : REq y y') (h : x ≤ y) :
    x' ≤ y' := fun h' ↦ h (lt_congr hy.symm hx.symm h')

/-- `x <ℝ y` implies `x + z <ℝ y + z`. -/
lemma add_lt_add_right {x y : ModelReal 𝔐} (z : ModelReal 𝔐) (h : x < y) : x + z < y + z := by
  obtain ⟨d, hd, N, hN⟩ := lt_iff_gap.1 h
  refine lt_iff_gap.2 ⟨d, hd, N, fun m hm ↦ ?_⟩
  have := hN (m + 1) (hm.trans (by simp))
  simp only [val_add]
  linarith

/-- `x <ℝ y` implies `-y <ℝ -x`. -/
lemma neg_lt_neg {x y : ModelReal 𝔐} (h : x < y) : -y < -x := by
  obtain ⟨d, hd, N, hN⟩ := lt_iff_gap.1 h
  refine lt_iff_gap.2 ⟨d, hd, N, fun m hm ↦ ?_⟩
  have := hN m hm
  simp only [val_neg]
  linarith

/-- `x <ℝ y` implies `z + x <ℝ z + y`. -/
lemma add_lt_add_left {x y : ModelReal 𝔐} (z : ModelReal 𝔐) (h : x < y) : z + x < z + y :=
  lt_congr (add_comm x z) (add_comm y z) (add_lt_add_right z h)

/-- `0 <ℝ 1`. -/
lemma zero_lt_one : (0 : ModelReal 𝔐) < 1 :=
  lt_iff_gap.2 ⟨1, one_pos, 0, fun _ _ ↦ by simp⟩

/-- `0 <ℝ x` and `y <ℝ z` imply `x · y <ℝ x · z`. -/
lemma mul_lt_mul_of_pos_left {x y z : ModelReal 𝔐} (hx : 0 < x) (h : y < z) :
    x * y < x * z := by
  obtain ⟨d, hd, N₁, hN₁⟩ := lt_iff_gap.1 hx
  obtain ⟨e, he, N₂, hN₂⟩ := lt_iff_gap.1 h
  refine lt_of_near_gap (near_mul x y).symm (near_mul x z).symm (mul_pos hd he)
    (N := max N₁ N₂) fun m hm ↦ ?_
  have h₁ := hN₁ m ((le_max_left _ _).trans hm)
  have h₂ := hN₂ m ((le_max_right _ _).trans hm)
  simp only [val_zero, _root_.zero_add] at h₁
  have := mul_le_mul h₁ (show e ≤ z.val m - y.val m by linarith) he.le (hd.le.trans h₁)
  nlinarith

/-- `0 <ℝ x` and `0 <ℝ y` imply `0 <ℝ x · y`. -/
lemma mul_pos {x y : ModelReal 𝔐} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  have := mul_lt_mul_of_pos_left hx hy
  exact lt_congr (mul_zero x) (REq.refl _) this

/-! #### Definability -/

/-- The code of the rational `2`. -/
lemma mk_qOfZ_two : QCode.mk (qOfZ (zNat (2 : 𝔐.N))) (qValid_qOfZ _) = 2 := by
  rw [← QCode.ofZ_mk, ZCode.mk_zNat, ← QCode.ofV_apply, map_ofNat]

/-- The code `2 · 2⁻ᵏ` of `2⁻ᵏ⁺¹`. -/
lemma mk_two_mul_twoInvPow (k : 𝔐.N) :
    QCode.mk (qMul (qOfZ (zNat (2 : 𝔐.N))) (qInvPow2 k))
      (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k)) = 2 * QCode.twoInvPow k := by
  rw [QCode.mk_qMul (qValid_qOfZ _) (qValid_qInvPow2 k), mk_qOfZ_two]
  rfl

/-- `<ℝ` at the level of codes: this form is `Σ⁰₁`. -/
lemma lt_iff_code {x y : ModelReal 𝔐} :
    x < y ↔ ∃ k, qLt (qAdd (x.seq k) (qMul (qOfZ (zNat 2)) (qInvPow2 k))) (y.seq k) := by
  refine exists_congr fun k ↦ ?_
  rw [← QCode.mk_lt_mk (hx := qValid_qAdd (x.valid k)
    (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k))) (hy := y.valid k),
    QCode.mk_qAdd (x.valid k) (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k)),
    mk_two_mul_twoInvPow]
  rfl

/-- `=ℝ` at the level of codes: this form is `Π⁰₁`. -/
lemma REq_iff_code {x y : ModelReal 𝔐} :
    REq x y ↔ ∀ k, qLe (qAbs (qAdd (x.seq k) (qNeg (y.seq k))))
      (qMul (qOfZ (zNat 2)) (qInvPow2 k)) := by
  refine forall_congr' fun k ↦ ?_
  have hd := qValid_qAdd (x.valid k) (qValid_qNeg (y.valid k))
  rw [← QCode.mk_le_mk (hx := qValid_qAbs hd)
    (hy := qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k)), QCode.mk_qAbs hd,
    QCode.mk_qAdd (x.valid k) (qValid_qNeg (y.valid k)),
    QCode.mk_qNeg (y.valid k), mk_two_mul_twoInvPow]
  rfl

/-- `<ℝ` is `Σ⁰₁`: as a sentence with the sequences of `x` and `y` as parameters. -/
theorem lt_definable (x y : ModelReal 𝔐) : 𝔐.Definable (𝚺⁰ 1) fun _ : Fin 0 → 𝔐.N ↦ x < y := by
  have := x.mem_funs
  have := y.mem_funs
  have h : 𝔐.Definable (𝚺⁰ 1) fun _ : Fin 0 → 𝔐.N ↦
      ∃ k, qLt (qAdd (x.seq k) (qMul (qOfZ (zNat 2)) (qInvPow2 k))) (y.seq k) := by
    rm_definability
  exact h.of_iff fun _ ↦ lt_iff_code.symm

/-- `=ℝ` is `Π⁰₁`. -/
theorem REq_definable (x y : ModelReal 𝔐) :
    𝔐.Definable (𝚷⁰ 1) fun _ : Fin 0 → 𝔐.N ↦ REq x y := by
  have := x.mem_funs
  have := y.mem_funs
  have h : 𝔐.Definable (𝚷⁰ 1) fun _ : Fin 0 → 𝔐.N ↦
      ∀ k, qLe (qAbs (qAdd (x.seq k) (qNeg (y.seq k)))) (qMul (qOfZ (zNat 2)) (qInvPow2 k)) := by
    rm_definability
  exact h.of_iff fun _ ↦ REq_iff_code.symm

/-- `≤ℝ` is `Π⁰₁`. -/
theorem le_definable (x y : ModelReal 𝔐) :
    𝔐.Definable (𝚷⁰ 1) fun _ : Fin 0 → 𝔐.N ↦ x ≤ y :=
  Model.Definable.not_pi (lt_definable y x)

/-! #### Rationals as reals -/

/-- `ofQ` respects `+`. -/
lemma ofQ_add (q r : QCode 𝔐.N) : REq (ofQ (q + r)) (ofQ q + ofQ r) :=
  (REq_iff_near _ _).2 <| (SeqNear.of_eq (b := fun m ↦ (ofQ q).val m + (ofQ r).val m)
    fun _ ↦ by simp).trans (near_add _ _).symm

/-- `ofQ` respects `-`. -/
lemma ofQ_neg (q : QCode 𝔐.N) : REq (ofQ (-q)) (-ofQ q) :=
  (REq_iff_near _ _).2 <| (SeqNear.of_eq (b := fun m ↦ -(ofQ q).val m) fun _ ↦ by simp).trans
    (near_neg _).symm

/-- `ofQ` respects `·`. -/
lemma ofQ_mul (q r : QCode 𝔐.N) : REq (ofQ (q * r)) (ofQ q * ofQ r) :=
  (REq_iff_near _ _).2 <| (SeqNear.of_eq (b := fun m ↦ (ofQ q).val m * (ofQ r).val m)
    fun _ ↦ by simp).trans (near_mul _ _).symm

/-- `ofQ` is an order embedding. -/
lemma ofQ_lt_ofQ {q r : QCode 𝔐.N} : ofQ q < ofQ r ↔ q < r := by
  constructor
  · intro h
    obtain ⟨d, hd, N, hN⟩ := lt_iff_gap.1 h
    have := hN N le_rfl
    simp only [val_ofQ] at this
    linarith
  · intro h
    exact lt_iff_gap.2 ⟨r - q, sub_pos.2 h, 0, fun m _ ↦ by simp⟩

/-- Two rationals are `=ℝ` as reals iff they are equal. -/
lemma REq_ofQ {q r : QCode 𝔐.N} : REq (ofQ q) (ofQ r) ↔ q = r := by
  constructor
  · intro h
    have : |q - r| ≤ 0 := QCode.le_of_forall_mul_twoInvPow (c := 2) (by norm_num) 0 fun m _ ↦ by
      simpa using h m
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  · rintro rfl
    exact REq.refl _

/-- **Archimedean property**: every real is below some natural number of the model. -/
theorem exists_lt_ofV (x : ModelReal 𝔐) : ∃ n : 𝔐.N, x < ofQ (QCode.ofV n) := by
  obtain ⟨n, hn⟩ := QCode.exists_ofV_lt (x.val 0 + 2)
  refine ⟨n, 0, ?_⟩
  rw [QCode.twoInvPow_zero, val_ofQ]
  linarith

/-! #### Multiplicative inverses -/

/-- `x` stays at distance more than `2⁻ᵏ` from `0` from index `k` on. -/
lemma exists_apart {x : ModelReal 𝔐} (hx : ¬REq x 0) :
    ∃ k, ∀ m, k ≤ m → QCode.twoInvPow k < |x.val m| := by
  rcases lt_trichotomy x 0 with h | h | h
  · obtain ⟨k, hk⟩ := h
    rw [val_zero] at hk
    refine ⟨k, fun m hm ↦ ?_⟩
    have := abs_le.1 (x.abs_sub_le hm)
    exact _root_.lt_of_lt_of_le (b := -x.val m) (by linarith [this.1, this.2])
      (neg_le_abs (x.val m))
  · exact absurd h hx
  · obtain ⟨k, hk⟩ := h
    rw [val_zero] at hk
    refine ⟨k, fun m hm ↦ ?_⟩
    have := abs_le.1 (x.abs_sub_le hm)
    exact _root_.lt_of_lt_of_le (b := x.val m) (by linarith [this.1, this.2])
      (le_abs_self (x.val m))

/-- The inverse of a real that stays away from `0` from index `k` on: `1 / q_(m+2k)`. -/
noncomputable def invAux (x : ModelReal 𝔐) (k : 𝔐.N)
    (hk : ∀ m, k ≤ m → QCode.twoInvPow k < |x.val m|) : ModelReal 𝔐 where
  seq m := qInv (x.seq (m + k + k))
  valid _ := qValid_qInv _
  mem_funs := by
    have := x.mem_funs
    generalize k = j
    exact RCA₀.fun_mem
  cauchy m i := by
    have e : m + i + k + k = m + k + k + i := by ring
    have h := x.abs_sub_le (k := m + k + k) (m := m + i + k + k) (by rw [e]; simp)
    have ha := hk (m + k + k) (by simp)
    have hb := hk (m + i + k + k) (by simp)
    have ht := QCode.twoInvPow_pos k
    have ht' := QCode.twoInvPow_pos m
    rw [QCode.twoInvPow_add, QCode.twoInvPow_add] at h
    have key (a : 𝔐.N) :
        QCode.mk (qInv (x.seq a)) (qValid_qInv (x.seq a)) = (x.val a)⁻¹ :=
      (QCode.mk_qInv (x.valid a)).symm
    simp only [key]
    have ha0 : x.val (m + k + k) ≠ 0 := abs_pos.1 (ht.trans ha)
    have hb0 : x.val (m + i + k + k) ≠ 0 := abs_pos.1 (ht.trans hb)
    rw [inv_sub_inv ha0 hb0, abs_div, abs_mul, div_le_iff₀ (by positivity)]
    rw [abs_sub_comm] at h
    calc |x.val (m + i + k + k) - x.val (m + k + k)|
        ≤ QCode.twoInvPow m * QCode.twoInvPow k * QCode.twoInvPow k := h
      _ = QCode.twoInvPow m * (QCode.twoInvPow k * QCode.twoInvPow k) := by ring
      _ ≤ QCode.twoInvPow m * (|x.val (m + k + k)| * |x.val (m + i + k + k)|) := by
          gcongr
/-- The inverse of a real: `invAux` if `x` is apart from `0` (`x ≠ℝ 0`), and `0` otherwise. -/
noncomputable def inv (x : ModelReal 𝔐) : ModelReal 𝔐 :=
  open Classical in
  if h : ∃ k, ∀ m, k ≤ m → QCode.twoInvPow k < |x.val m| then invAux x h.choose h.choose_spec
  else 0

noncomputable instance : Inv (ModelReal 𝔐) := ⟨inv⟩

/-- The sequence of `invAux`. -/
lemma val_invAux (x : ModelReal 𝔐) (k : 𝔐.N) (hk : ∀ m, k ≤ m → QCode.twoInvPow k < |x.val m|)
    (m : 𝔐.N) : (invAux x k hk).val m = (x.val (m + k + k))⁻¹ :=
  (QCode.mk_qInv (x.valid _)).symm

/-- `x · invAux x k _ =ℝ 1`. -/
lemma mul_invAux_cancel (x : ModelReal 𝔐) (k : 𝔐.N)
    (hk : ∀ m, k ≤ m → QCode.twoInvPow k < |x.val m|) : REq (x * invAux x k hk) 1 := by
  have hz : SeqBdd (invAux x k hk).val := ⟨(QCode.twoInvPow k)⁻¹, fun m ↦ by
    rw [val_invAux, abs_inv]
    exact inv_anti₀ (QCode.twoInvPow_pos k) (hk _ (by simp)).le⟩
  refine (REq_iff_near _ _).2 <| (near_mul x (invAux x k hk)).trans ?_
  refine (SeqNear.mul (x.near_shift (· + k + k) fun m ↦ by simp).symm
    (SeqNear.refl (invAux x k hk).val) x.bdd hz).trans (SeqNear.of_eq fun m ↦ ?_)
  have hne : x.val (m + k + k) ≠ 0 :=
    abs_pos.1 ((QCode.twoInvPow_pos k).trans (hk _ (by simp)))
  simp [val_invAux, hne]

/-- **Multiplicative inverse**: `x · x⁻¹ =ℝ 1` for `x ≠ℝ 0`. -/
lemma mul_inv_cancel {x : ModelReal 𝔐} (hx : ¬REq x 0) : REq (x * x⁻¹) 1 := by
  have h := exists_apart hx
  have hinv : x⁻¹ = invAux x h.choose h.choose_spec := by
    change inv x = _
    simp only [inv, h, ↓reduceDIte]
  rw [hinv]
  exact mul_invAux_cancel _ _ _

/-- `x · x⁻¹ =ℝ 1` for `x ≠ℝ 0`, in the other order. -/
lemma inv_mul_cancel {x : ModelReal 𝔐} (hx : ¬REq x 0) : REq (x⁻¹ * x) 1 :=
  (mul_comm _ _).trans (mul_inv_cancel hx)

/-- Inversion respects `=ℝ` on reals that are `≠ℝ 0`. -/
lemma REq.inv {x x' : ModelReal 𝔐} (h : REq x x') (hx : ¬REq x 0) : REq x⁻¹ x'⁻¹ := by
  have hx' : ¬REq x' 0 := fun h0 ↦ hx (h.trans h0)
  calc REq x⁻¹ (x⁻¹ * 1) := (mul_one _).symm
    REq _ (x⁻¹ * (x' * x'⁻¹)) := REq.mul (REq.refl _) (mul_inv_cancel hx').symm
    REq _ (x⁻¹ * (x * x'⁻¹)) := REq.mul (REq.refl _) (REq.mul h.symm (REq.refl _))
    REq _ ((x⁻¹ * x) * x'⁻¹) := (mul_assoc _ _ _).symm
    REq _ ((x * x⁻¹) * x'⁻¹) := REq.mul (mul_comm _ _) (REq.refl _)
    REq _ (1 * x'⁻¹) := REq.mul (mul_inv_cancel hx) (REq.refl _)
    REq _ x'⁻¹ := one_mul _

end ModelReal

end Reals

end ReverseMath
