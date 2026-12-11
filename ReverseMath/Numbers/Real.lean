module

public import ReverseMath.Numbers.RatDefinable
public import ReverseMath.RCA0.Functions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The real numbers of a model of `RCA₀`

Simpson's real numbers ([Simpson2009], Definition II.4.4): a real number of a model `𝔐` of
[`RCA₀`](##ReverseMath.RCA₀) is a function `k ↦ q_k` of the model whose values are rational codes
([`Numbers.Rat`](##ReverseMath.Numbers.Rat)) with `|q_k - q_(k+i)| ≤ 2⁻ᵏ` for all `k`, `i`. Two
reals are equal (`=ℝ`) when `|q_k - q'_k| ≤ 2 · 2⁻ᵏ` for all `k`, and `x <ℝ y` when
`q_k + 2 · 2⁻ᵏ < q'_k` for some `k`. This file defines the ordered field operations on reals, proves
that they respect `=ℝ`, and proves the ring laws up to `=ℝ`. The order, definability and inverses
are in [`Numbers.RealOrder`](##ReverseMath.Numbers.RealOrder).

## Main definitions

* `ModelReal 𝔐`: the reals of `𝔐`, a bundled sequence `seq` with its Cauchy modulus.
* `ModelReal.val x k`: the rational `q_k` as an element of `QCode 𝔐.N`.
* `ModelReal.REq`, `ModelReal.lt`: `=ℝ` and `<ℝ`; `≤ℝ` is `¬ y <ℝ x`.
* `+`, `-`, `·` on `ModelReal 𝔐`: `x + y` is `⟨q_(k+1) + q'_(k+1)⟩`, `-x` is `⟨-q_k⟩` and
  `x · y` is `⟨q_(n+k) · q'_(n+k)⟩` for `n` with `|q_0| + |q'_0| + 2 ≤ 2ⁿ`.
* `ModelReal.ofQ`: a rational as a (constant) real.
* `SeqNear a b`: the sequences of rationals `a`, `b` are eventually within any positive distance.

## Main results

* `ModelReal.REq.refl`, `symm`, `trans`: `=ℝ` is an equivalence relation.
* `ModelReal.rEq_iff_near`: `x =ℝ y` iff `SeqNear x.val y.val`.
* `ModelReal.REq.add`, `neg`, `mul`: the operations respect `=ℝ`; their sequences are
  functions of the model by `RCA₀.fun_mem`, i.e. by `Δ⁰₁` comprehension.
* `ModelReal.add_comm`, `add_assoc`, `add_zero`, `add_neg_cancel`, `mul_comm`, `mul_assoc`,
  `one_mul`, `mul_add`: the ring laws up to `=ℝ`.

## Implementation notes

* Layout: `SeqNear` for sequences of rationals; the structure `ModelReal` and `=ℝ`; the
  operations and the ring laws.
* The laws reuse Mathlib's names (`add_comm`, `lt_trans`, …) and are `protected`: they are
  written `ModelReal.add_comm`.
* All proofs reduce to the ordered field `QCode 𝔐.N` of rationals. The central tool is
  `SeqNear`: two sequences of rationals are eventually within any positive distance of each other.
  `x =ℝ y` is equivalent to `SeqNear x.val y.val` (`ModelReal.rEq_iff_near`), and each operation
  is eventually close to the pointwise operation on the sequences (`ModelReal.near_add`,
  `near_neg`, `near_mul`), so each law reduces to the pointwise law.
* `ModelReal 𝔐` is a type of bundled sequences, not a quotient; the laws hold up to `=ℝ`, which is
  also a `Setoid`.

## See also

* [`Numbers.Int`](##ReverseMath.Numbers.Int), [`Numbers.Rat`](##ReverseMath.Numbers.Rat): the
  integer and rational codes.
* [`RCA0.Functions`](##ReverseMath.RCA0.Functions): functions of a model and `RCA₀.fun_mem`.
* [`Numbers.RealOrder`](##ReverseMath.Numbers.RealOrder): the order, definability, the
  Archimedean property and inverses.
* [`Numbers.RealQuot`](##ReverseMath.Numbers.RealQuot): the quotient by `=ℝ`, a Mathlib ordered
  field.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

section Rational

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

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

/-- A real number of the model `𝔐` ([Simpson2009], Definition II.4.4): a function `k ↦ q_k` of the
model (`seq ∈ 𝔐.funs`) whose values are rational codes with `|q_k - q_(k+i)| ≤ 2⁻ᵏ` for all `k` and
`i`. -/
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

/-- The rational `q_k`. -/
def val (k : 𝔐.N) : QCode 𝔐.N := QCode.mk (x.seq k) (x.valid k)

/-- `|q_k - q_m| ≤ 2⁻ᵏ` for `k ≤ m`. -/
protected lemma abs_sub_le {k m : 𝔐.N} (h : k ≤ m) : |x.val k - x.val m| ≤ QCode.twoInvPow k := by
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

/-- Equality `=ℝ` of reals: `|q_k - q'_k| ≤ 2 · 2⁻ᵏ` for all `k` ([Simpson2009], Definition
II.4.4). -/
def REq (x y : ModelReal 𝔐) : Prop := ∀ k, |x.val k - y.val k| ≤ 2 * QCode.twoInvPow k

/-- `<ℝ`: `q_k + 2 · 2⁻ᵏ < q'_k` for some `k` ([Simpson2009], §II.4). -/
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

/-- The product of two reals: `q_(n+k) · q'_(n+k)` for `n = mulIdx x y`. The Cauchy condition
follows from `q q' - r r' = q (q' - r') + r' (q - r)`, with `|q|, |r'| ≤ |q₀| + 1` and
`|q' - r'|, |q - r| ≤ 2⁻ⁿ 2⁻ᵏ`, so the difference is at most `(|q₀| + |q'₀| + 2) 2⁻ⁿ 2⁻ᵏ ≤ 2⁻ᵏ`. -/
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

/-- The sequence of a real is eventually close to a shift of itself. -/
lemma near_shift (s : 𝔐.N → 𝔐.N) (hs : ∀ m, m ≤ s m) : SeqNear (fun m ↦ x.val (s m)) x.val :=
  fun ε hε ↦ by
  obtain ⟨J, hJ⟩ := QCode.exists_forall_twoInvPow_lt hε
  refine ⟨J, fun m hm ↦ ?_⟩
  rw [abs_sub_comm]
  exact (x.abs_sub_le (hs m)).trans_lt (hJ m hm)

/-- `SeqNear` characterizes `=ℝ`. -/
lemma rEq_iff_near : REq x y ↔ SeqNear x.val y.val := by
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
protected lemma REq.refl (x : ModelReal 𝔐) : REq x x := (rEq_iff_near x x).2 (SeqNear.refl _)

/-- `=ℝ` is symmetric. -/
protected lemma REq.symm {x y : ModelReal 𝔐} (h : REq x y) : REq y x :=
  (rEq_iff_near y x).2 (((rEq_iff_near x y).1 h).symm)

/-- `=ℝ` is transitive. -/
protected lemma REq.trans {x y z : ModelReal 𝔐} (h₁ : REq x y) (h₂ : REq y z) : REq x z :=
  (rEq_iff_near x z).2 (((rEq_iff_near x y).1 h₁).trans ((rEq_iff_near y z).1 h₂))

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
  (rEq_iff_near _ _).2 <| (near_add x y).trans <|
    (((rEq_iff_near _ _).1 hx).add ((rEq_iff_near _ _).1 hy)).trans (near_add x' y').symm

/-- `-` respects `=ℝ`. -/
lemma REq.neg {x x' : ModelReal 𝔐} (hx : REq x x') : REq (-x) (-x') :=
  (rEq_iff_near _ _).2 <| (near_neg x).trans <|
    (((rEq_iff_near _ _).1 hx).neg).trans (near_neg x').symm

/-- `·` respects `=ℝ`. -/
lemma REq.mul {x x' y y' : ModelReal 𝔐} (hx : REq x x') (hy : REq y y') :
    REq (x * y) (x' * y') :=
  (rEq_iff_near _ _).2 <| (near_mul x y).trans <|
    (SeqNear.mul ((rEq_iff_near _ _).1 hx) ((rEq_iff_near _ _).1 hy) x.bdd y'.bdd).trans
      (near_mul x' y').symm

/-- `x + y =ℝ y + x`. -/
protected lemma add_comm (x y : ModelReal 𝔐) : REq (x + y) (y + x) :=
  (rEq_iff_near _ _).2 <| (near_add x y).trans <|
    (SeqNear.of_eq fun _ ↦ add_comm _ _).trans (near_add y x).symm

/-- `(x + y) + z =ℝ x + (y + z)`. -/
protected lemma add_assoc (x y z : ModelReal 𝔐) : REq (x + y + z) (x + (y + z)) :=
  (rEq_iff_near _ _).2 <| (near_add (x + y) z).trans <|
    ((SeqNear.add (near_add x y) (SeqNear.refl z.val)).trans <|
      (SeqNear.of_eq fun _ ↦ add_assoc _ _ _).trans <|
      (SeqNear.add (SeqNear.refl x.val) (near_add y z).symm).trans (near_add x (y + z)).symm)

/-- `x + 0 =ℝ x`. -/
protected lemma add_zero (x : ModelReal 𝔐) : REq (x + 0) x :=
  (rEq_iff_near _ _).2 <| (near_add x 0).trans <| SeqNear.of_eq fun _ ↦ by simp

/-- `0 + x =ℝ x`. -/
protected lemma zero_add (x : ModelReal 𝔐) : REq (0 + x) x :=
  (ModelReal.add_comm 0 x).trans (ModelReal.add_zero x)

/-- `x + -x =ℝ 0`. -/
protected lemma add_neg_cancel (x : ModelReal 𝔐) : REq (x + -x) 0 :=
  (rEq_iff_near _ _).2 <| (near_add x (-x)).trans <| SeqNear.of_eq fun _ ↦ by simp

/-- `x · 0 =ℝ 0`. -/
protected lemma mul_zero (x : ModelReal 𝔐) : REq (x * 0) 0 :=
  (rEq_iff_near _ _).2 <| (near_mul x 0).trans <| SeqNear.of_eq fun _ ↦ by simp

/-- `x · y =ℝ y · x`. -/
protected lemma mul_comm (x y : ModelReal 𝔐) : REq (x * y) (y * x) :=
  (rEq_iff_near _ _).2 <| (near_mul x y).trans <|
    (SeqNear.of_eq fun _ ↦ mul_comm _ _).trans (near_mul y x).symm

/-- `0 · x =ℝ 0`. -/
protected lemma zero_mul (x : ModelReal 𝔐) : REq (0 * x) 0 :=
  (ModelReal.mul_comm 0 x).trans (ModelReal.mul_zero x)

/-- `(x · y) · z =ℝ x · (y · z)`. -/
protected lemma mul_assoc (x y z : ModelReal 𝔐) : REq (x * y * z) (x * (y * z)) :=
  (rEq_iff_near _ _).2 <| (near_mul (x * y) z).trans <|
    ((SeqNear.mul (near_mul x y) (SeqNear.refl z.val) (x * y).bdd z.bdd).trans <|
      (SeqNear.of_eq fun _ ↦ mul_assoc _ _ _).trans <|
      (SeqNear.mul (SeqNear.refl x.val) (near_mul y z).symm x.bdd (y * z).bdd).trans
        (near_mul x (y * z)).symm)

/-- `x · (y + z) =ℝ x · y + x · z`. -/
protected lemma mul_add (x y z : ModelReal 𝔐) : REq (x * (y + z)) (x * y + x * z) :=
  (rEq_iff_near _ _).2 <| (near_mul x (y + z)).trans <|
    ((SeqNear.mul (SeqNear.refl x.val) (near_add y z) x.bdd
        ⟨|y.val 0| + 1 + (|z.val 0| + 1), fun m ↦ (abs_add_le _ _).trans
          (add_le_add (y.abs_val_le m) (z.abs_val_le m))⟩).trans <|
      (SeqNear.of_eq fun _ ↦ mul_add _ _ _).trans <|
      (SeqNear.add (near_mul x y).symm (near_mul x z).symm).trans (near_add (x * y) (x * z)).symm)

/-- `1 · x =ℝ x`. -/
protected lemma one_mul (x : ModelReal 𝔐) : REq (1 * x) x :=
  (rEq_iff_near _ _).2 <| (near_mul 1 x).trans <| SeqNear.of_eq fun _ ↦ by simp

/-- `x · 1 =ℝ x`. -/
protected lemma mul_one (x : ModelReal 𝔐) : REq (x * 1) x :=
  (ModelReal.mul_comm x 1).trans (ModelReal.one_mul x)

/-- `(x + y) · z =ℝ x · z + y · z`. -/
protected lemma add_mul (x y z : ModelReal 𝔐) : REq ((x + y) * z) (x * z + y * z) :=
  (ModelReal.mul_comm _ _).trans <| (ModelReal.mul_add z x y).trans <|
    REq.add (ModelReal.mul_comm z x) (ModelReal.mul_comm z y)

end ModelReal

end Reals

end ReverseMath
