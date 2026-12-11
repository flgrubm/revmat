module

public import ReverseMath.Numbers.RealOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Expansions of finite sequences in base `d + 1`

The value of a finite sequence `s` of digits `0` and `1` read as the digits `0` and `d` of a number
in base `d + 1`: for `d = 1` the binary expansion `∑ s_i 2⁻⁽ⁱ⁺¹⁾`, giving the dyadic intervals
`[v / 2ᵏ, (v + 1) / 2ᵏ]`; for `d = 2` the ternary expansion with digits `0` and `2`, giving the
intervals of the Cantor set ([Simpson2009], proof of Theorem IV.1.2). The values of the first `k`
digits of `s` are numbers of the model `𝔐`, computed by recursion, and the rationals `v / (d + 1)ᵏ`
are rationals of the model ([`Numbers.Rat`](##ReverseMath.Numbers.Rat)).

## Main definitions

* `pw d k`: the number `(d + 1) ^ k` of the model (`pw 1 k = 2 ^ k`, `Exp.exp k`).
* `digitVal d s k`: the value `∑_{i < k} d · s_i · (d + 1)^(k - 1 - i)` of the first `k` entries of
  `s`, defined by `digitVal d s 0 = 0` and
  `digitVal d s (k + 1) = (d + 1) · digitVal d s k + d · s_k`.
* `dyad d s k`: the rational `digitVal d s k / pw d k`, the left end of the interval of `s ↾ k`.
* `qFrac a b`: the code `⟪a, b⟫` of the rational `a / b` for numbers `a`, `b` of the model.

## Main results

* `digitVal_congr`: `digitVal d s k` depends only on the entries below `k`.
* `digitVal_nested`: the intervals of the initial segments of a binary sequence are nested.
* `digitVal_separated`: binary sequences that differ below `k` have values that differ by at
  least `d`, so the intervals of length `1 / pw d k` of different sequences are disjoint when
  `d ≥ 2`.
* `mk_qFrac`: the class of `qFrac a b` is `a / b`.

## Implementation notes

* `digitVal` is a function of the model of the pair `⟪s, k⟫`, by
  [`RCA₀.exists_rec₂`](##ReverseMath.RCA₀.exists_rec₂): the sequence `s` is a parameter.
* Facts about numbers of the model are proved by induction. Inequalities are proved after
  casting to the ordered field of rationals of the model, where `linarith` applies.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

section Codes

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The code `⟪a, b⟫` of the rational `a / b` for numbers `a`, `b` of the model. -/
noncomputable def qFrac (a b : V) : V := ⟪zNat a, zNat b⟫

/-- `qFrac a b` is a rational code when `b > 0`. -/
lemma qValid_qFrac {a b : V} (hb : 0 < b) : qValid (qFrac a b) := by
  rw [qValid_iff]
  simp only [qDen, qFrac, pi₂_pair]
  rw [ZCode.mk_zNat, ← map_zero (ZCode.ofV (V := V)), ZCode.ofV_lt_ofV]
  exact hb

/-- The class of `qFrac a b` is the rational `a / b`. -/
lemma mk_qFrac {a b : V} (hb : 0 < b) :
    QCode.mk (qFrac a b) (qValid_qFrac hb) = QCode.ofV a / QCode.ofV b := by
  rw [QCode.mk_eq_div]
  simp only [qNum, qDen, qFrac, pi₁_pair, pi₂_pair, ZCode.mk_zNat, QCode.ofV_apply]

end Codes

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N}

namespace DefinableFn

/-- `qFrac a b` of definable numbers is definable. -/
lemma qFrac (hf : DefinableFn f) (hg : DefinableFn g) :
    DefinableFn fun v ↦ ReverseMath.qFrac (f v) (g v) :=
  pair (zNat hf) (zNat hg)

end DefinableFn

end Model

attribute [rm_definability] Model.DefinableFn.qFrac


/-! ### Powers and values of digit sequences -/

section Digits

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

namespace RCA₀

/-- Powers: a function `p` of the model with `p 0 = 1` and `p (k + 1) = r * p k`. -/
theorem exists_pow (r : 𝔐.N) : ∃ p ∈ 𝔐.funs, p 0 = 1 ∧ ∀ k, p (k + 1) = r * p k :=
  RCA₀.primrec 1 (g := fun _ u ↦ r * u)

/-- Values of digit sequences: a function `S` of the model with `S ⟪s, 0⟫ = 0` and
`S ⟪s, k + 1⟫ = (d + 1) * S ⟪s, k⟫ + d * znth s k`. -/
theorem exists_digitVal (d : 𝔐.N) :
    ∃ S ∈ 𝔐.funs, (∀ s, S ⟪s, 0⟫ = 0) ∧
      ∀ s k, S ⟪s, k + 1⟫ = (d + 1) * S ⟪s, k⟫ + d * znth s k :=
  RCA₀.exists_rec₂ (fun _ ↦ 0) (g := fun s k u ↦ (d + 1) * u + d * znth s k)

end RCA₀

/-- The number `(d + 1) ^ k` of the model: `pw d 0 = 1` and `pw d (k + 1) = (d + 1) * pw d k`. -/
noncomputable def pw (d k : 𝔐.N) : 𝔐.N := (RCA₀.exists_pow (d + 1)).choose k

/-- `k ↦ pw d k` is a function of the model. -/
lemma pw_mem_funs (d : 𝔐.N) : pw d ∈ 𝔐.funs := (RCA₀.exists_pow (d + 1)).choose_spec.1

/-- `(d + 1) ^ 0 = 1`. -/
@[simp] lemma pw_zero (d : 𝔐.N) : pw d 0 = 1 := (RCA₀.exists_pow (d + 1)).choose_spec.2.1

/-- `(d + 1) ^ (k + 1) = (d + 1) * (d + 1) ^ k`. -/
lemma pw_succ (d k : 𝔐.N) : pw d (k + 1) = (d + 1) * pw d k :=
  (RCA₀.exists_pow (d + 1)).choose_spec.2.2 k

/-- The value of the first `k` entries of `s`, read as digits in base `d + 1`:
`digitVal d s 0 = 0` and `digitVal d s (k + 1) = (d + 1) * digitVal d s k + d * s_k`. -/
noncomputable def digitVal (d s k : 𝔐.N) : 𝔐.N := (RCA₀.exists_digitVal d).choose ⟪s, k⟫

/-- `digitVal d s 0 = 0`. -/
@[simp] lemma digitVal_zero (d s : 𝔐.N) : digitVal d s 0 = 0 :=
  (RCA₀.exists_digitVal d).choose_spec.2.1 s

/-- `digitVal d s (k + 1) = (d + 1) * digitVal d s k + d * znth s k`. -/
lemma digitVal_succ (d s k : 𝔐.N) :
    digitVal d s (k + 1) = (d + 1) * digitVal d s k + d * znth s k :=
  (RCA₀.exists_digitVal d).choose_spec.2.2 s k

namespace Model

/-- `pw d` is a definable function. -/
lemma DefinableFn.pw (d : 𝔐.N) {k : ℕ} {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : DefinableFn f) :
    DefinableFn fun v ↦ ReverseMath.pw d (f v) := by
  have := DefinableFn.of_mem_funs (pw_mem_funs d)
  exact DefinableFn.comp₁ (g := fun x ↦ ReverseMath.pw d x) this hf

/-- `digitVal d` is a definable function. -/
lemma DefinableFn.digitVal (d : 𝔐.N) {k : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N} (hf : DefinableFn f)
    (hg : DefinableFn g) : DefinableFn fun v ↦ ReverseMath.digitVal d (f v) (g v) := by
  have := DefinableFn.of_mem_funs (RCA₀.exists_digitVal d).choose_spec.1
  unfold ReverseMath.digitVal
  rm_definability

end Model

attribute [rm_definability] Model.DefinableFn.pw Model.DefinableFn.digitVal

/-! ### Facts about the values -/

/-- `(d + 1) ^ k > 0`. -/
lemma pw_pos (d k : 𝔐.N) : 0 < pw d k := by
  refine RCA₀.induction (P := fun k ↦ 0 < pw d k) (by simp) (fun k ih ↦ ?_) k
  rw [pw_succ]
  exact mul_pos (by simp) ih

/-- `2 ^ k` is `pw 1 k`. -/
lemma pw_one (k : 𝔐.N) : pw 1 k = Exp.exp k := by
  refine RCA₀.induction (P := fun k ↦ pw 1 k = Exp.exp k) (by simp) (fun k ih ↦ ?_) k
  rw [pw_succ, ih, exp_succ]
  ring

/-- The value of the first `k` entries depends only on these entries. -/
lemma digitVal_congr {d s t k : 𝔐.N} (h : ∀ i < k, znth s i = znth t i) :
    digitVal d s k = digitVal d t k := by
  refine (RCA₀.induction (P := fun k ↦ (∀ i < k, znth s i = znth t i) →
    digitVal d s k = digitVal d t k) (fun _ ↦ by simp) (fun k ih hk ↦ ?_) k) h
  rw [digitVal_succ, digitVal_succ, ih fun i hi ↦ hk i (hi.trans (lt_add_one k)),
    hk k (lt_add_one k)]

/-- The entries of `s` below `k` are digits `0` and `1`. -/
def Digits01 (s k : 𝔐.N) : Prop := ∀ i < k, znth s i = 0 ∨ znth s i = 1

/-- **Nested intervals**: for digits `0` and `1`, the value of the first `j + i` entries lies in
`[(d+1)ⁱ v, (d+1)ⁱ (v + 1) - 1]` for `v` the value of the first `j` entries. -/
lemma digitVal_nested {d s k j i : 𝔐.N} (hb : Digits01 s k) (hk : j + i ≤ k) :
    pw d i * digitVal d s j ≤ digitVal d s (j + i) ∧
      digitVal d s (j + i) + 1 ≤ pw d i * (digitVal d s j + 1) := by
  refine (RCA₀.induction (P := fun i ↦ j + i ≤ k → pw d i * digitVal d s j ≤ digitVal d s (j + i) ∧
    digitVal d s (j + i) + 1 ≤ pw d i * (digitVal d s j + 1)) (fun _ ↦ by simp)
    (fun i ih hi ↦ ?_) i) hk
  have hi' : j + i < k := by
    rw [← add_assoc] at hi
    exact lt_of_lt_of_le (lt_add_one _) hi
  obtain ⟨h₁, h₂⟩ := ih hi'.le
  have hdb : d * znth s (j + i) ≤ d := by
    rcases hb (j + i) hi' with h | h <;> rw [h] <;> simp
  rw [← add_assoc, digitVal_succ, pw_succ]
  constructor
  · calc (d + 1) * pw d i * digitVal d s j = (d + 1) * (pw d i * digitVal d s j) := by ring
      _ ≤ (d + 1) * digitVal d s (j + i) := by gcongr
      _ ≤ _ := le_self_add
  · calc (d + 1) * digitVal d s (j + i) + d * znth s (j + i) + 1
        ≤ (d + 1) * digitVal d s (j + i) + d + 1 := by gcongr
      _ = (d + 1) * (digitVal d s (j + i) + 1) := by ring
      _ ≤ (d + 1) * (pw d i * (digitVal d s j + 1)) := by gcongr
      _ = _ := by ring

private lemma ofV_nonneg (a : 𝔐.N) : (0 : QCode 𝔐.N) ≤ QCode.ofV a := by
  rw [← map_zero (QCode.ofV (V := 𝔐.N)), QCode.ofV_le_ofV]
  exact zero_le

/-- **Separation**: binary sequences with different entries below `k` have values that differ by at
least `d`. -/
lemma digitVal_separated {d : 𝔐.N} (hd : 1 ≤ d) (k : 𝔐.N) :
    ∀ s t : 𝔐.N, Digits01 s k → Digits01 t k → (∃ i < k, znth s i ≠ znth t i) →
      digitVal d s k + d ≤ digitVal d t k ∨ digitVal d t k + d ≤ digitVal d s k := by
  refine RCA₀.pi01_induction (P := fun k ↦ ∀ s t : 𝔐.N, Digits01 s k → Digits01 t k →
    (∃ i < k, znth s i ≠ znth t i) →
      digitVal d s k + d ≤ digitVal d t k ∨ digitVal d t k + d ≤ digitVal d s k)
    (fun s t _ _ ⟨i, hi, _⟩ ↦ absurd hi (not_neg i)) (fun k ih s t hs ht ⟨i, hi, hne⟩ ↦ ?_) k
  have hd1 : (1 : QCode 𝔐.N) ≤ QCode.ofV d := by
    simpa using QCode.ofV_le_ofV.2 hd
  have hsj := hs k (lt_add_one k)
  have htj := ht k (lt_add_one k)
  have hs' : Digits01 s k := fun i hi ↦ hs i (hi.trans (lt_add_one k))
  have ht' : Digits01 t k := fun i hi ↦ ht i (hi.trans (lt_add_one k))
  rw [digitVal_succ, digitVal_succ]
  by_cases hex : ∃ i < k, znth s i ≠ znth t i
  · rcases ih s t hs' ht' hex with h | h <;> [left; right] <;>
    · rw [← QCode.ofV_le_ofV]
      have h' := QCode.ofV_le_ofV.2 h
      simp only [map_add, map_mul, map_one] at h' ⊢
      rcases hsj with hb | hb <;> rcases htj with hc | hc <;> rw [hb, hc] <;>
        simp only [map_zero, map_one] <;> nlinarith [ofV_nonneg d]
  · push Not at hex
    have hij : i = k := by
      rcases (lt_succ_iff_le.1 hi).lt_or_eq with h | h
      · exact absurd (hex i h) hne
      · exact h
    subst hij
    have hv := digitVal_congr (d := d) hex
    rw [hv]
    rcases hsj with hb | hb <;> rcases htj with hc | hc <;> rw [hb, hc] at hne ⊢
    · exact absurd rfl hne
    · left; rw [← QCode.ofV_le_ofV]; simp only [map_add, map_mul, map_one, map_zero]; linarith
    · right; rw [← QCode.ofV_le_ofV]; simp only [map_add, map_mul, map_one, map_zero]; linarith
    · exact absurd rfl hne

/-! ### The rationals of the intervals -/

/-- The length `1 / (d + 1) ^ k` of the interval of a sequence of length `k`. -/
noncomputable def pwInv (d k : 𝔐.N) : QCode 𝔐.N := (QCode.ofV (pw d k))⁻¹

/-- The left end `digitVal d s k / (d + 1) ^ k` of the interval of the first `k` entries of
`s`. -/
noncomputable def dyad (d s k : 𝔐.N) : QCode 𝔐.N := QCode.ofV (digitVal d s k) * pwInv d k

/-- `ofV a > 0` for `a > 0`. -/
lemma ofV_pos {a : 𝔐.N} (h : 0 < a) : (0 : QCode 𝔐.N) < QCode.ofV a := by
  rw [← map_zero (QCode.ofV (V := 𝔐.N)), QCode.ofV_lt_ofV]
  exact h

/-- `(d + 1) ^ k > 0` in the rationals. -/
lemma pwQ_pos (d k : 𝔐.N) : (0 : QCode 𝔐.N) < QCode.ofV (pw d k) := ofV_pos (pw_pos d k)

/-- `1 / (d + 1) ^ k > 0`. -/
lemma pwInv_pos (d k : 𝔐.N) : 0 < pwInv d k := inv_pos.2 (pwQ_pos d k)

/-- `1 / 2 ^ k` is `twoInvPow k`. -/
lemma pwInv_one (k : 𝔐.N) : pwInv 1 k = QCode.twoInvPow k := by
  rw [pwInv, pw_one, QCode.twoInvPow_eq_inv]

/-- `(d + 1) ^ (j + i) = (d + 1) ^ j * (d + 1) ^ i`. -/
lemma pw_add (d j i : 𝔐.N) : pw d (j + i) = pw d j * pw d i := by
  refine RCA₀.induction (P := fun i ↦ pw d (j + i) = pw d j * pw d i) (by simp)
    (fun i ih ↦ ?_) i
  rw [← add_assoc, pw_succ, pw_succ, ih]
  ring

/-- `1 / (d + 1) ^ (k + 1) = 1 / (d + 1) ^ k / (d + 1)`. -/
lemma pwInv_succ (d k : 𝔐.N) :
    pwInv d (k + 1) = pwInv d k / (QCode.ofV d + 1) := by
  have h := pwQ_pos d k
  have hd := ofV_nonneg d
  rw [pwInv, pwInv, pw_succ]
  simp only [map_mul, map_add, map_one]
  field_simp

/-- The left end of the empty sequence is `0`. -/
@[simp] lemma dyad_zero (d s : 𝔐.N) : dyad d s 0 = 0 := by simp [dyad]

/-- The left end of the interval depends only on the entries below `k`. -/
lemma dyad_congr {d s t k : 𝔐.N} (h : ∀ i < k, znth s i = znth t i) : dyad d s k = dyad d t k := by
  rw [dyad, dyad, digitVal_congr h]

/-- One more digit `0` leaves the left end unchanged. -/
lemma dyad_succ_of_zero {d s k : 𝔐.N} (h : znth s k = 0) : dyad d s (k + 1) = dyad d s k := by
  have hp := pwQ_pos d k
  have hd := ofV_nonneg d
  rw [dyad, dyad, digitVal_succ, h, pwInv_succ, pwInv]
  simp only [mul_zero, add_zero, map_mul, map_add, map_one]
  field_simp

/-- One more digit `1` adds `d / (d + 1) ^ (k + 1)` to the left end. -/
lemma dyad_succ_of_one {d s k : 𝔐.N} (h : znth s k = 1) :
    dyad d s (k + 1) = dyad d s k + QCode.ofV d * pwInv d (k + 1) := by
  have hp := pwQ_pos d k
  have hd := ofV_nonneg d
  rw [dyad, dyad, digitVal_succ, h, pwInv_succ, pwInv]
  simp only [mul_one, map_mul, map_add, map_one]
  field_simp

/-- The left ends of the initial segments of a binary sequence are increasing, and the right
ends `dyad + pwInv` decreasing: the intervals are nested. -/
lemma dyad_nested {d s k j m : 𝔐.N} (hb : Digits01 s k) (hjm : j ≤ m) (hmk : m ≤ k) :
    dyad d s j ≤ dyad d s m ∧ dyad d s m + pwInv d m ≤ dyad d s j + pwInv d j := by
  obtain ⟨i, rfl⟩ := le_iff_exists_add.1 hjm
  obtain ⟨h₁, h₂⟩ := digitVal_nested (d := d) hb hmk
  have h₁' := QCode.ofV_le_ofV.2 h₁
  have h₂' := QCode.ofV_le_ofV.2 h₂
  simp only [map_add, map_mul, map_one] at h₁' h₂'
  have hj := pwQ_pos d j
  have hi := pwQ_pos d i
  have hm : QCode.ofV (pw d (j + i)) = QCode.ofV (pw d j) * QCode.ofV (pw d i) := by
    rw [pw_add, map_mul]
  have hinv : pwInv d (j + i) = pwInv d j * pwInv d i := by
    rw [pwInv, pwInv, pwInv, hm, mul_inv]
  have hiv : QCode.ofV (pw d i) * pwInv d i = 1 := mul_inv_cancel₀ hi.ne'
  have hjv : QCode.ofV (pw d j) * pwInv d j = 1 := mul_inv_cancel₀ hj.ne'
  have pj := pwInv_pos d j
  have pi := pwInv_pos d i
  unfold dyad
  rw [hinv]
  constructor
  · calc QCode.ofV (digitVal d s j) * pwInv d j
        = QCode.ofV (pw d i) * QCode.ofV (digitVal d s j) * (pwInv d j * pwInv d i) := by
          linear_combination (-(QCode.ofV (digitVal d s j) * pwInv d j)) * hiv
      _ ≤ _ := by gcongr
  · calc QCode.ofV (digitVal d s (j + i)) * (pwInv d j * pwInv d i) + pwInv d j * pwInv d i
        = (QCode.ofV (digitVal d s (j + i)) + 1) * (pwInv d j * pwInv d i) := by ring
      _ ≤ (QCode.ofV (pw d i) * (QCode.ofV (digitVal d s j) + 1)) * (pwInv d j * pwInv d i) := by
          gcongr
      _ = QCode.ofV (digitVal d s j) * pwInv d j + pwInv d j := by
          linear_combination (QCode.ofV (digitVal d s j) * pwInv d j + pwInv d j) * hiv

/-- The left ends of the intervals of two binary sequences that differ below `k` are at least
`d / (d + 1) ^ k` apart. -/
lemma dyad_separated {d s t k : 𝔐.N} (hd : 1 ≤ d) (hs : Digits01 s k) (ht : Digits01 t k)
    (h : ∃ i < k, znth s i ≠ znth t i) :
    dyad d s k + QCode.ofV d * pwInv d k ≤ dyad d t k ∨
      dyad d t k + QCode.ofV d * pwInv d k ≤ dyad d s k := by
  have hp := pwInv_pos d k
  rcases digitVal_separated hd k s t hs ht h with h | h <;> [left; right] <;>
  · have h' := QCode.ofV_le_ofV.2 h
    simp only [map_add] at h'
    unfold dyad
    nlinarith

/-- The left end `dyad d s k` is nonnegative. -/
lemma dyad_nonneg (d s k : 𝔐.N) : 0 ≤ dyad d s k :=
  mul_nonneg (ofV_nonneg _) (pwInv_pos d k).le

/-- For a binary sequence, the interval `[dyad d s k, dyad d s k + pwInv d k]` is inside
`[0, 1]`. -/
lemma dyad_add_pwInv_le_one {d s k m : 𝔐.N} (hb : Digits01 s k) (hm : m ≤ k) :
    dyad d s m + pwInv d m ≤ 1 := by
  have := (dyad_nested (d := d) hb (zero_le : (0 : 𝔐.N) ≤ m) hm).2
  simpa [pwInv] using this

/-- The left end of the interval is the class of the code `qFrac` of its numerator and
denominator. -/
lemma dyad_eq_mk (d s k : 𝔐.N) :
    dyad d s k = QCode.mk (qFrac (digitVal d s k) (pw d k)) (qValid_qFrac (pw_pos d k)) := by
  rw [mk_qFrac (pw_pos d k), dyad, pwInv, div_eq_mul_inv]

/-- The right end `dyad + pwInv` is the class of the code of `(v + 1) / (d + 1) ^ k`. -/
lemma dyad_add_pwInv_eq_mk (d s k : 𝔐.N) :
    dyad d s k + pwInv d k =
      QCode.mk (qFrac (digitVal d s k + 1) (pw d k)) (qValid_qFrac (pw_pos d k)) := by
  rw [mk_qFrac (pw_pos d k), dyad, pwInv, div_eq_mul_inv]
  simp only [map_add, map_one]
  ring

/-- The left end `dyad d s m` of a longer initial segment is at most `dyad d s j + pwInv d (j + 1)`
when entry `j` is `0`, and at least `dyad d s j + d * pwInv d (j + 1)` when it is `1`: the
interval of `s ↾ m` lies in the lower or in the upper `d`-th of the interval of `s ↾ j`. -/
lemma dyad_cases {d s j m : 𝔐.N} (hb : Digits01 s m) (hj : j < m) :
    dyad d s m ≤ dyad d s j + pwInv d (j + 1) ∨
      dyad d s j + QCode.ofV d * pwInv d (j + 1) ≤ dyad d s m := by
  have hn := dyad_nested (d := d) hb (succ_le_iff_lt.2 hj : j + 1 ≤ m) le_rfl
  have hp := pwInv_pos d m
  rcases hb j hj with h | h
  · left
    rw [dyad_succ_of_zero h] at hn
    linarith [hn.2]
  · right
    rw [dyad_succ_of_one h] at hn
    linarith [hn.1]

/-- Binary sequences `s`, `t` that differ below `j`, with `j ≤ m`: the left end of the interval of
`s ↾ m` is at least `pwInv d j` below that of `t ↾ j`, or at least `d * pwInv d j` above it. -/
lemma dyad_apart {d s t j m : 𝔐.N} (hd : 2 ≤ d) (hs : Digits01 s m) (ht : Digits01 t j)
    (hjm : j ≤ m) (h : ∃ i < j, znth s i ≠ znth t i) :
    dyad d s m + pwInv d j ≤ dyad d t j ∨ dyad d t j + QCode.ofV d * pwInv d j ≤ dyad d s m := by
  have hs' : Digits01 s j := fun i hi ↦ hs i (hi.trans_le hjm)
  have hn := dyad_nested (d := d) hs hjm le_rfl
  have hp := pwInv_pos d m
  have hq := pwInv_pos d j
  have hd2 : (2 : QCode 𝔐.N) ≤ QCode.ofV d := by
    have := QCode.ofV_le_ofV.2 hd
    rwa [map_ofNat] at this
  rcases dyad_separated (d := d) (by exact le_trans (by simp) hd) hs' ht h with h | h
  · left
    nlinarith [hn.2]
  · right
    linarith [hn.1]

/-- Appending the digit `0` does not change the left end of the interval. -/
lemma dyad_seqCons_of_zero {d s b : 𝔐.N} (hs : Seq s) (hb : b = 0) :
    dyad d (s ⁀' b) (lh s + 1) = dyad d s (lh s) := by
  rw [dyad_succ_of_zero (by rw [hs.znth_seqCons_lh, hb])]
  exact dyad_congr fun i hi ↦ hs.znth_seqCons_of_lt hi

/-- Appending the digit `1` adds `d / (d + 1) ^ (k + 1)` to the left end of the interval. -/
lemma dyad_seqCons_of_one {d s b : 𝔐.N} (hs : Seq s) (hb : b = 1) :
    dyad d (s ⁀' b) (lh s + 1) = dyad d s (lh s) + QCode.ofV d * pwInv d (lh s + 1) := by
  rw [dyad_succ_of_one (by rw [hs.znth_seqCons_lh, hb])]
  rw [dyad_congr (t := s) fun i hi ↦ hs.znth_seqCons_of_lt hi]

/-! ### The real number of a chain of binary sequences -/

namespace ModelReal

/-- The real number whose `k`-th rational is the left end `dyad 1 (p k) k` of the dyadic interval
of the binary sequence `p k` of length `k`; the sequences `p k` form a chain (`p m` extends `p k`
for `k ≤ m`), a function of the model. This is the real `∑ b_i 2⁻⁽ⁱ⁺¹⁾` of the binary expansion
`b_i` given by the chain. -/
noncomputable def ofChain (p : 𝔐.N → 𝔐.N) (hp : p ∈ 𝔐.funs) (hb : ∀ k, Digits01 (p k) k)
    (hagree : ∀ k m, k ≤ m → ∀ i < k, znth (p k) i = znth (p m) i) : ModelReal 𝔐 where
  seq k := qFrac (digitVal 1 (p k) k) (pw 1 k)
  valid k := qValid_qFrac (pw_pos 1 k)
  mem_funs := by
    have := Model.DefinableFn.of_mem_funs hp
    exact RCA₀.fun_mem
  cauchy k i := by
    have h := dyad_nested (d := 1) (hb (k + i)) (le_self_add : k ≤ k + i) le_rfl
    have h0 : dyad 1 (p (k + i)) k = dyad 1 (p k) k :=
      (dyad_congr fun m hm ↦ (hagree k (k + i) le_self_add m hm).symm)
    rw [h0] at h
    have h1 := pwInv_pos 1 (k + i)
    rw [← dyad_eq_mk, ← dyad_eq_mk, abs_le, ← pwInv_one k]
    constructor <;> linarith [h.1, h.2]

section OfChain

variable {p : 𝔐.N → 𝔐.N} {hp : p ∈ 𝔐.funs} {hb : ∀ k, Digits01 (p k) k}
  {hagree : ∀ k m, k ≤ m → ∀ i < k, znth (p k) i = znth (p m) i}

/-- The `k`-th rational of `ofChain p` is `dyad 1 (p k) k`. -/
lemma val_ofChain (k : 𝔐.N) : (ofChain p hp hb hagree).val k = dyad 1 (p k) k :=
  (dyad_eq_mk 1 (p k) k).symm

/-- **Nested intervals**: `val j ≤ val m` and `val m + 2⁻ᵐ ≤ val j + 2⁻ʲ` for `j ≤ m`. -/
lemma val_ofChain_nested {j m : 𝔐.N} (h : j ≤ m) :
    (ofChain p hp hb hagree).val j ≤ (ofChain p hp hb hagree).val m ∧
      (ofChain p hp hb hagree).val m + QCode.twoInvPow m ≤
        (ofChain p hp hb hagree).val j + QCode.twoInvPow j := by
  have hn := dyad_nested (d := 1) (hb m) h le_rfl
  have h0 : dyad 1 (p m) j = dyad 1 (p j) j :=
    (dyad_congr fun i hi ↦ (hagree j m h i hi).symm)
  rw [h0] at hn
  simpa only [val_ofChain, pwInv_one] using hn

/-- The real `ofChain p` is in `[0, 1]`. -/
lemma zero_le_ofChain : (0 : ModelReal 𝔐) ≤ ofChain p hp hb hagree := by
  rw [ModelReal.le_def, lt_def]
  rintro ⟨m, hm⟩
  have := dyad_nonneg 1 (p m) m
  have := QCode.twoInvPow_pos m
  simp only [val_ofChain, val_zero] at hm
  linarith

/-- The real `ofChain p` is at most `1`. -/
lemma ofChain_le_one : ofChain p hp hb hagree ≤ 1 := by
  rw [ModelReal.le_def, lt_def]
  rintro ⟨m, hm⟩
  have h1 := dyad_add_pwInv_le_one (d := 1) (hb m) le_rfl
  have := QCode.twoInvPow_pos m
  rw [pwInv_one] at h1
  simp only [val_ofChain, val_one] at hm
  linarith

/-- If `a < x`, then `a < x_k` from some index on. -/
lemma exists_forall_lt_val_ofChain {a : QCode 𝔐.N} (h : ofQ a < ofChain p hp hb hagree) :
    ∃ m, ∀ k, m ≤ k → a < (ofChain p hp hb hagree).val k := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun k hk ↦ ?_⟩
  have := (val_ofChain_nested (hp := hp) (hb := hb) (hagree := hagree) hk).1
  have := QCode.twoInvPow_pos m
  simp only [val_ofQ] at hm
  linarith

/-- If `x < b`, then `x_k + 2⁻ᵏ < b` from some index on. -/
lemma exists_forall_val_ofChain_lt {b : QCode 𝔐.N} (h : ofChain p hp hb hagree < ofQ b) :
    ∃ m, ∀ k, m ≤ k → (ofChain p hp hb hagree).val k + QCode.twoInvPow k < b := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun k hk ↦ ?_⟩
  have := (val_ofChain_nested (hp := hp) (hb := hb) (hagree := hagree) hk).2
  have := QCode.twoInvPow_pos m
  simp only [val_ofQ] at hm
  linarith

end OfChain

end ModelReal

end Digits

end ReverseMath
