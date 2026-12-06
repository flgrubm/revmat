module

public import ReverseMath.Numbers.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Order, rationals and inverses of the real numbers of a model of `RCA₀`

The order `<ℝ` on the reals of [`Numbers.Real`](##ReverseMath.Numbers.Real) ([Simpson2009],
§II.4) and what depends on it: the `Σ⁰₁` and `Π⁰₁` definability of `<ℝ`, `=ℝ`, `≤ℝ`, the
embedding of the rationals, the Archimedean property and multiplicative inverses.

## Main results

* `ModelReal.lt_irrefl`, `lt_trans`, `lt_congr`, `lt_trichotomy`: `<ℝ` is a strict linear order up
  to `=ℝ`; `ModelReal.rEq_iff_not_lt` and `le_iff_lt_or_rEq` relate `=ℝ`, `<ℝ` and `≤ℝ`.
* `ModelReal.lt_iff_gap`: `x <ℝ y` iff `q_m + d ≤ q'_m` for a fixed `d > 0` and all large `m`.
* `ModelReal.add_lt_add_right`, `mul_pos`, `mul_lt_mul_of_pos_left`: order and arithmetic agree.
* `ModelReal.lt_definable`, `rEq_definable`, `le_definable`: `<ℝ` is `Σ⁰₁`; `=ℝ` and `≤ℝ` are
  `Π⁰₁`.
* `ModelReal.ofQ_add`, `ofQ_mul`, `ofQ_lt_ofQ`, `rEq_ofQ`: the rationals embed as an ordered
  subfield up to `=ℝ`.
* `ModelReal.exists_lt_ofV`: the Archimedean property.
* `ModelReal.mul_inv_cancel`, `REq.inv`: `x · x⁻¹ =ℝ 1` for `x ≠ℝ 0`, and inversion respects `=ℝ`.
  Here `x⁻¹` is `⟨1 / q_(k+2j)⟩` for `x` apart from `0` from index `j` on, and `0` for `x =ℝ 0`.

## Implementation notes

* Layout: the order; code-level forms and definability; `ofQ` and the Archimedean property;
  inverses.
* The trichotomy `x <ℝ y ∨ x =ℝ y ∨ y <ℝ x` uses classical logic in the metatheory, as `=ℝ` is
  `Π⁰₁`.
* `x⁻¹` is a total function for convenience: for `x =ℝ 0` it is `0`.

## See also

* [`Numbers.Real`](##ReverseMath.Numbers.Real): the reals, their arithmetic and ring laws.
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

section Reals

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

namespace ModelReal

variable (x y z : ModelReal 𝔐)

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
protected lemma lt_irrefl (x : ModelReal 𝔐) : ¬x < x := by
  rintro ⟨k, hk⟩
  have := QCode.twoInvPow_pos k
  linarith

/-- `<ℝ` is transitive. -/
protected lemma lt_trans {x y z : ModelReal 𝔐} (h₁ : x < y) (h₂ : y < z) : x < z := by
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
protected lemma lt_congr {x x' y y' : ModelReal 𝔐} (hx : REq x x') (hy : REq y y') (h : x < y) :
    x' < y' := by
  obtain ⟨d, hd, N, hN⟩ := lt_iff_gap.1 h
  exact lt_of_near_gap ((rEq_iff_near _ _).1 hx) ((rEq_iff_near _ _).1 hy) hd hN

/-- Trichotomy: `x <ℝ y`, `x =ℝ y` or `y <ℝ x`. -/
protected lemma lt_trichotomy (x y : ModelReal 𝔐) : x < y ∨ REq x y ∨ y < x := by
  by_cases h : REq x y
  · exact Or.inr (Or.inl h)
  · unfold REq at h
    push Not at h
    obtain ⟨k, hk⟩ := h
    rcases lt_abs.1 hk with h | h
    · exact Or.inr (Or.inr ⟨k, by linarith⟩)
    · exact Or.inl ⟨k, by linarith⟩

/-- `x =ℝ y` iff neither `x <ℝ y` nor `y <ℝ x`. -/
lemma rEq_iff_not_lt {x y : ModelReal 𝔐} : REq x y ↔ ¬x < y ∧ ¬y < x := by
  constructor
  · intro h
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have := abs_le.1 (h k)
      linarith [this.1, this.2]
    · have := abs_le.1 (h k)
      linarith [this.1, this.2]
  · rintro ⟨h₁, h₂⟩
    rcases ModelReal.lt_trichotomy x y with h | h | h
    · exact absurd h h₁
    · exact h
    · exact absurd h h₂

/-- `x ≤ℝ y` is `¬ y <ℝ x`. -/
lemma le_def {x y : ModelReal 𝔐} : x ≤ y ↔ ¬y < x := Iff.rfl

/-- `x ≤ℝ y` iff `x <ℝ y` or `x =ℝ y`. -/
lemma le_iff_lt_or_rEq {x y : ModelReal 𝔐} : x ≤ y ↔ x < y ∨ REq x y := by
  rw [le_def]
  constructor
  · intro h
    rcases ModelReal.lt_trichotomy x y with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact absurd h' h
  · rintro (h | h) h'
    · exact ModelReal.lt_irrefl _ (ModelReal.lt_trans h h')
    · exact (rEq_iff_not_lt.1 h).2 h'

/-- `≤ℝ` is reflexive. -/
protected lemma le_refl (x : ModelReal 𝔐) : x ≤ x := ModelReal.lt_irrefl x

/-- `<ℝ` implies `≤ℝ`. -/
protected lemma le_of_lt {x y : ModelReal 𝔐} (h : x < y) : x ≤ y := le_iff_lt_or_rEq.2 (Or.inl h)

/-- `=ℝ` implies `≤ℝ`. -/
lemma le_of_rEq {x y : ModelReal 𝔐} (h : REq x y) : x ≤ y := le_iff_lt_or_rEq.2 (Or.inr h)

/-- `x <ℝ y ≤ℝ z` implies `x <ℝ z`. -/
protected lemma lt_of_lt_of_le {x y z : ModelReal 𝔐} (h₁ : x < y) (h₂ : y ≤ z) : x < z := by
  rcases ModelReal.lt_trichotomy x z with h | h | h
  · exact h
  · exact absurd (ModelReal.lt_congr h (REq.refl y) h₁) h₂
  · exact absurd (ModelReal.lt_trans h h₁) h₂

/-- `x ≤ℝ y <ℝ z` implies `x <ℝ z`. -/
protected lemma lt_of_le_of_lt {x y z : ModelReal 𝔐} (h₁ : x ≤ y) (h₂ : y < z) : x < z := by
  rcases ModelReal.lt_trichotomy x z with h | h | h
  · exact h
  · exact absurd (ModelReal.lt_congr (REq.refl y) h.symm h₂) h₁
  · exact absurd (ModelReal.lt_trans h₂ h) h₁

/-- `≤ℝ` is transitive. -/
protected lemma le_trans {x y z : ModelReal 𝔐} (h₁ : x ≤ y) (h₂ : y ≤ z) : x ≤ z :=
  fun h ↦ h₂ (ModelReal.lt_of_lt_of_le h h₁)

/-- `≤ℝ` is antisymmetric up to `=ℝ`. -/
lemma rEq_of_le_of_le {x y : ModelReal 𝔐} (h₁ : x ≤ y) (h₂ : y ≤ x) : REq x y :=
  rEq_iff_not_lt.2 ⟨h₂, h₁⟩

/-- `≤ℝ` is total. -/
protected lemma le_total (x y : ModelReal 𝔐) : x ≤ y ∨ y ≤ x := by
  rcases ModelReal.lt_trichotomy x y with h | h | h
  · exact Or.inl (ModelReal.le_of_lt h)
  · exact Or.inl (le_of_rEq h)
  · exact Or.inr (ModelReal.le_of_lt h)

/-- `≤ℝ` respects `=ℝ`. -/
protected lemma le_congr {x x' y y' : ModelReal 𝔐} (hx : REq x x') (hy : REq y y') (h : x ≤ y) :
    x' ≤ y' := fun h' ↦ h (ModelReal.lt_congr hy.symm hx.symm h')

/-- `x <ℝ y` implies `x + z <ℝ y + z`. -/
protected lemma add_lt_add_right {x y : ModelReal 𝔐} (z : ModelReal 𝔐) (h : x < y) :
    x + z < y + z := by
  obtain ⟨d, hd, N, hN⟩ := lt_iff_gap.1 h
  refine lt_iff_gap.2 ⟨d, hd, N, fun m hm ↦ ?_⟩
  have := hN (m + 1) (hm.trans (by simp))
  simp only [val_add]
  linarith

/-- `0 <ℝ 1`. -/
protected lemma zero_lt_one : (0 : ModelReal 𝔐) < 1 :=
  lt_iff_gap.2 ⟨1, one_pos, 0, fun _ _ ↦ by simp⟩

/-- `0 <ℝ x` and `y <ℝ z` imply `x · y <ℝ x · z`. -/
protected lemma mul_lt_mul_of_pos_left {x y z : ModelReal 𝔐} (hx : 0 < x) (h : y < z) :
    x * y < x * z := by
  obtain ⟨d, hd, N₁, hN₁⟩ := lt_iff_gap.1 hx
  obtain ⟨e, he, N₂, hN₂⟩ := lt_iff_gap.1 h
  refine lt_of_near_gap (near_mul x y).symm (near_mul x z).symm (mul_pos hd he)
    (N := max N₁ N₂) fun m hm ↦ ?_
  have h₁ := hN₁ m ((le_max_left _ _).trans hm)
  have h₂ := hN₂ m ((le_max_right _ _).trans hm)
  simp only [val_zero, zero_add] at h₁
  have := mul_le_mul h₁ (show e ≤ z.val m - y.val m by linarith) he.le (hd.le.trans h₁)
  nlinarith

/-- `0 <ℝ x` and `0 <ℝ y` imply `0 <ℝ x · y`. -/
protected lemma mul_pos {x y : ModelReal 𝔐} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  have := ModelReal.mul_lt_mul_of_pos_left hx hy
  exact ModelReal.lt_congr (ModelReal.mul_zero x) (REq.refl _) this

/-! #### Definability -/

/-- `<ℝ` at the level of codes: this form is `Σ⁰₁`. -/
lemma lt_iff_code {x y : ModelReal 𝔐} :
    x < y ↔ ∃ k, qLt (qAdd (x.seq k) (qMul (qOfZ (zNat 2)) (qInvPow2 k))) (y.seq k) := by
  refine exists_congr fun k ↦ ?_
  rw [← QCode.mk_lt_mk (hx := qValid_qAdd (x.valid k)
    (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k))) (hy := y.valid k),
    QCode.mk_add_two_mul_twoInvPow]
  rfl

/-- `=ℝ` at the level of codes: this form is `Π⁰₁`. -/
lemma rEq_iff_code {x y : ModelReal 𝔐} :
    REq x y ↔ ∀ k, qLe (qAbs (qSub (x.seq k) (y.seq k))) (qMul (qOfZ (zNat 2)) (qInvPow2 k)) := by
  refine forall_congr' fun k ↦ ?_
  have hd := qValid_qSub (x.valid k) (y.valid k)
  rw [← QCode.mk_le_mk (hx := qValid_qAbs hd)
    (hy := qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k)), QCode.mk_qAbs hd,
    QCode.mk_qSub (x.valid k) (y.valid k), QCode.mk_two_mul_twoInvPow]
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
theorem rEq_definable (x y : ModelReal 𝔐) :
    𝔐.Definable (𝚷⁰ 1) fun _ : Fin 0 → 𝔐.N ↦ REq x y := by
  have := x.mem_funs
  have := y.mem_funs
  have h : 𝔐.Definable (𝚷⁰ 1) fun _ : Fin 0 → 𝔐.N ↦
      ∀ k, qLe (qAbs (qSub (x.seq k) (y.seq k))) (qMul (qOfZ (zNat 2)) (qInvPow2 k)) := by
    rm_definability
  exact h.of_iff fun _ ↦ rEq_iff_code.symm

/-- `≤ℝ` is `Π⁰₁`. -/
theorem le_definable (x y : ModelReal 𝔐) :
    𝔐.Definable (𝚷⁰ 1) fun _ : Fin 0 → 𝔐.N ↦ x ≤ y :=
  Model.Definable.not_pi (lt_definable y x)

/-! #### Rationals as reals -/

/-- `ofQ` respects `+`. -/
lemma ofQ_add (q r : QCode 𝔐.N) : REq (ofQ (q + r)) (ofQ q + ofQ r) :=
  (rEq_iff_near _ _).2 <| (SeqNear.of_eq (b := fun m ↦ (ofQ q).val m + (ofQ r).val m)
    fun _ ↦ by simp).trans (near_add _ _).symm

/-- `ofQ` respects `·`. -/
lemma ofQ_mul (q r : QCode 𝔐.N) : REq (ofQ (q * r)) (ofQ q * ofQ r) :=
  (rEq_iff_near _ _).2 <| (SeqNear.of_eq (b := fun m ↦ (ofQ q).val m * (ofQ r).val m)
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
lemma rEq_ofQ {q r : QCode 𝔐.N} : REq (ofQ q) (ofQ r) ↔ q = r := by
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
  rcases ModelReal.lt_trichotomy x 0 with h | h | h
  · obtain ⟨k, hk⟩ := h
    rw [val_zero] at hk
    refine ⟨k, fun m hm ↦ ?_⟩
    have := abs_le.1 (x.abs_sub_le hm)
    exact lt_of_lt_of_le (b := -x.val m) (by linarith [this.1, this.2])
      (neg_le_abs (x.val m))
  · exact absurd h hx
  · obtain ⟨k, hk⟩ := h
    rw [val_zero] at hk
    refine ⟨k, fun m hm ↦ ?_⟩
    have := abs_le.1 (x.abs_sub_le hm)
    exact lt_of_lt_of_le (b := x.val m) (by linarith [this.1, this.2])
      (le_abs_self (x.val m))

/-- The inverse of a real that stays away from `0` from index `k` on: `1 / q_(m+2k)`. The Cauchy
condition follows from `|1/a - 1/b| = |a - b| / (|a| |b|)` with `|a|, |b| > 2⁻ᵏ` and
`|a - b| ≤ 2⁻ᵐ 2⁻ᵏ 2⁻ᵏ`. -/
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
  refine (rEq_iff_near _ _).2 <| (near_mul x (invAux x k hk)).trans ?_
  refine (SeqNear.mul (x.near_shift (· + k + k) fun m ↦ by simp).symm
    (SeqNear.refl (invAux x k hk).val) x.bdd hz).trans (SeqNear.of_eq fun m ↦ ?_)
  have hne : x.val (m + k + k) ≠ 0 :=
    abs_pos.1 ((QCode.twoInvPow_pos k).trans (hk _ (by simp)))
  simp [val_invAux, hne]

/-- **Multiplicative inverse**: `x · x⁻¹ =ℝ 1` for `x ≠ℝ 0`. -/
protected lemma mul_inv_cancel {x : ModelReal 𝔐} (hx : ¬REq x 0) : REq (x * x⁻¹) 1 := by
  have h := exists_apart hx
  have hinv : x⁻¹ = invAux x h.choose h.choose_spec := by
    change inv x = _
    simp only [inv, h, ↓reduceDIte]
  rw [hinv]
  exact mul_invAux_cancel _ _ _

/-- `x · x⁻¹ =ℝ 1` for `x ≠ℝ 0`, in the other order. -/
protected lemma inv_mul_cancel {x : ModelReal 𝔐} (hx : ¬REq x 0) : REq (x⁻¹ * x) 1 :=
  (ModelReal.mul_comm _ _).trans (ModelReal.mul_inv_cancel hx)

/-- Inversion respects `=ℝ` on reals that are `≠ℝ 0`. -/
lemma REq.inv {x x' : ModelReal 𝔐} (h : REq x x') (hx : ¬REq x 0) : REq x⁻¹ x'⁻¹ := by
  have hx' : ¬REq x' 0 := fun h0 ↦ hx (h.trans h0)
  calc REq x⁻¹ (x⁻¹ * 1) := (ModelReal.mul_one _).symm
    REq _ (x⁻¹ * (x' * x'⁻¹)) := REq.mul (REq.refl _) (ModelReal.mul_inv_cancel hx').symm
    REq _ (x⁻¹ * (x * x'⁻¹)) := REq.mul (REq.refl _) (REq.mul h.symm (REq.refl _))
    REq _ ((x⁻¹ * x) * x'⁻¹) := (ModelReal.mul_assoc _ _ _).symm
    REq _ ((x * x⁻¹) * x'⁻¹) := REq.mul (ModelReal.mul_comm _ _) (REq.refl _)
    REq _ (1 * x'⁻¹) := REq.mul (ModelReal.mul_inv_cancel hx) (REq.refl _)
    REq _ x'⁻¹ := ModelReal.one_mul _


end ModelReal

end Reals

end ReverseMath
