module

public import ReverseMath.Numbers.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real numbers as Cauchy sequences without a rate

A second notion of real number for a model of [`RCA₀`](##ReverseMath.RCA₀): **any** Cauchy sequence
of rationals is a real ([FreundPischkeUftring2026], Definition 2.1), as in an analysis course. The
reals of [`Numbers.Real`](##ReverseMath.Numbers.Real), Simpson's reals, also have a rate of
convergence: their `k`-th rational is within `2⁻ᵏ` of all later ones. In this library `SlowReal`
always means a real without a rate, and `ModelReal` a real with the rate `2⁻ᵏ`.

Over `RCA₀` the two notions differ, because finding a rate for a given Cauchy sequence takes
arithmetical comprehension ([`Principles.SlowRealRate`](##ReverseMath.Principles.SlowRealRate)). For
example, let `f` be an injective function of the model. The partial sums of `∑ᵢ 2^(-f i)` are
bounded and increasing, so they are a Cauchy sequence, and `RCA₀` proves this. A rate for them
gives, for every `k`, an index from which on `f` no longer takes the value `k`. So it decides which
numbers are values of `f`, and the set of these numbers need not be in a model of `RCA₀`.

The second notion shows where the strength of a theorem comes from. Dropping the rate changes it in
two ways.

* **The conclusion asks for less.** A theorem that produces a real with a rate has to find the rate
  as well as the real. For monotone convergence the rate accounts for all of the strength: without
  it, `RCA₀` proves the theorem. For Bolzano–Weierstrass it accounts for a part
  ([`Principles.SlowBolzanoWeierstrass`](##ReverseMath.Principles.SlowBolzanoWeierstrass)): without
  it, the cohesive principle [`COH`](##ReverseMath.COH) and the bounding scheme `BΣ⁰₂` are still
  needed.
* **The hypotheses say less.** With a rate, a search confirms that a real is in an open interval, or
  that a continuous function is negative at a point. Without a rate, these are `Σ⁰₂` conditions,
  which no search confirms. So the intermediate value theorem needs `BΣ⁰₂`
  ([`Principles.SlowIntermediateValue`](##ReverseMath.Principles.SlowIntermediateValue)), and the
  Heine–Borel theorem needs `COH` and `BΣ⁰₂`
  ([`Principles.SlowHeineBorel`](##ReverseMath.Principles.SlowHeineBorel)), where `COH` does not
  follow from weak König's lemma ([`not_wkl₀_entails_coh`](##ReverseMath.not_wkl₀_entails_coh)).

| | with a rate, `ModelReal` | without a rate, `SlowReal` |
|---|---|---|
| Cauchy | within `2⁻ᵏ` from index `k` on (`Π⁰₁`) | within every `ε > 0` eventually (`Π⁰₃`) |
| `x < y` | `Σ⁰₁` | `Σ⁰₂` |
| `x ≤ y` | `Π⁰₁` | `Π⁰₂` |
| bounded increasing sequences of these reals converge | equivalent to `ACA` | provable in `RCA₀` |
| Bolzano–Weierstrass for these reals | equivalent to `ACA` | equivalent to `COH` and `BΣ⁰₂` |
| Heine–Borel for these reals | equivalent to `WKL` | equivalent to `COH` and `BΣ⁰₂` |
| intermediate value theorem for these reals | provable in `RCA₀` | equivalent to `BΣ⁰₂` |

## Main definitions

* `SeqCauchy a`: the sequence `a` of rationals is Cauchy.
* `SlowReal 𝔐`: the reals of `𝔐` without a rate, a function of the model with values in the rational
  codes that is a Cauchy sequence. `SlowReal.val x k` is the `k`-th rational.
* `x ≤ y`: for every rational `ε > 0`, `x_n ≤ y_n + ε` for all large `n`. `SlowReal.REq x y`, the
  equality of reals, is `x ≤ y` and `y ≤ x`, and `x < y` is `x ≤ y` and not `y ≤ x`.
* `x + y`, `-x`, `x - y`, `x * y`, `x⁻¹`, `SlowReal.abs x`: the operations act on each rational
  separately. Here `x⁻¹ = 0` if `x` equals `0`.
* `SlowReal.ofQ q`: the rational `q` as a constant sequence.

## Main results

* `SlowReal.le_total`: the order is total.
* `SlowReal.lt_iff_exists`: `x < y` iff `x_n + δ < y_n` for some rational `δ > 0` and all large `n`.
* `SlowReal.bdd`: the rationals of a real are bounded.

## Implementation notes

* The quantifiers over `ε` range over the rationals `QCode 𝔐.N` of the model, and those over `N`,
  `n` over the numbers of the model.
* The definition of `x ≤ y` reads as a `Π⁰₃` formula. It is equivalent to a `Π⁰₂` formula, the
  negation of the `Σ⁰₂` formula for `y < x` in `SlowReal.lt_iff_exists`, since the order is total.
* The sum of two reals with a rate needs a shift of the index to keep the rate; without a rate the
  operations are pointwise, and the ring laws of the rationals carry over unchanged.

## See also

* [`Numbers.SlowRealQuot`](##ReverseMath.Numbers.SlowRealQuot): the ordered field laws.
* [`Numbers.SlowRealSeq`](##ReverseMath.Numbers.SlowRealSeq): sequences of reals without a rate.

## References

* [FreundPischkeUftring2026]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

section Rational

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Cauchy sequences of rationals and their order -/

/-- The sequence `a` of rationals is a Cauchy sequence: for every rational `ε > 0` there is `N` with
`|a_i - a_j| < ε` for all `i, j ≥ N`. No rate of convergence is asked for: the model need not
contain a function that gives `N` from `ε`. -/
def SeqCauchy (a : V → QCode V) : Prop :=
  ∀ ε > 0, ∃ N : V, ∀ i j, N ≤ i → N ≤ j → |a i - a j| < ε

/-- The sequence `a` of rationals is eventually at most `b + ε`, for every rational `ε > 0`. -/
def SeqLe (a b : V → QCode V) : Prop := ∀ ε > 0, ∃ N : V, ∀ n, N ≤ n → a n ≤ b n + ε

variable {a b c : V → QCode V}

/-- Two sequences are eventually close iff each is eventually below the other. -/
lemma seqNear_iff_seqLe : SeqNear a b ↔ SeqLe a b ∧ SeqLe b a := by
  constructor
  · intro h
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩ <;>
    · obtain ⟨N, hN⟩ := h ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have := abs_lt.1 (hN n hn)
      linarith [this.1, this.2]
  · rintro ⟨h₁, h₂⟩ ε hε
    obtain ⟨N₁, hN₁⟩ := h₁ (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := h₂ (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun n hn ↦ abs_lt.2 ?_⟩
    have h₁ := hN₁ n ((le_max_left _ _).trans hn)
    have h₂ := hN₂ n ((le_max_right _ _).trans hn)
    constructor <;> linarith

namespace SeqLe

/-- `SeqLe` is reflexive. -/
lemma refl (a : V → QCode V) : SeqLe a a := fun _ hε ↦ ⟨0, fun _ _ ↦ by linarith⟩

/-- `SeqLe` is transitive. -/
lemma trans (h₁ : SeqLe a b) (h₂ : SeqLe b c) : SeqLe a c := fun ε hε ↦ by
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h₁ := hN₁ n ((le_max_left _ _).trans hn)
  have h₂ := hN₂ n ((le_max_right _ _).trans hn)
  linarith

end SeqLe

namespace SeqCauchy

/-- A constant sequence is Cauchy. -/
lemma const (q : QCode V) : SeqCauchy fun _ : V ↦ q := fun ε hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa⟩

/-- A sequence eventually close to a Cauchy sequence is Cauchy. -/
lemma of_near (h : SeqNear a b) (hb : SeqCauchy b) : SeqCauchy a := fun ε hε ↦ by
  obtain ⟨N₁, hN₁⟩ := h (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hb (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun i j hi hj ↦ ?_⟩
  have h₁ := abs_lt.1 (hN₁ i ((le_max_left _ _).trans hi))
  have h₂ := abs_lt.1 (hN₁ j ((le_max_left _ _).trans hj))
  have h₃ := abs_lt.1 (hN₂ i j ((le_max_right _ _).trans hi) ((le_max_right _ _).trans hj))
  refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

/-- The pointwise sum of Cauchy sequences is Cauchy. -/
lemma add (ha : SeqCauchy a) (hb : SeqCauchy b) : SeqCauchy fun n ↦ a n + b n := fun ε hε ↦ by
  obtain ⟨N₁, hN₁⟩ := ha (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hb (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun i j hi hj ↦ ?_⟩
  have h₁ := hN₁ i j ((le_max_left _ _).trans hi) ((le_max_left _ _).trans hj)
  have h₂ := hN₂ i j ((le_max_right _ _).trans hi) ((le_max_right _ _).trans hj)
  calc |a i + b i - (a j + b j)| = |(a i - a j) + (b i - b j)| := by ring_nf
    _ ≤ |a i - a j| + |b i - b j| := abs_add_le _ _
    _ < ε := by linarith

/-- The pointwise negative of a Cauchy sequence is Cauchy. -/
lemma neg (ha : SeqCauchy a) : SeqCauchy fun n ↦ -a n := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun i j hi hj ↦ ?_⟩
  rw [show -a i - -a j = -(a i - a j) by ring, abs_neg]
  exact hN i j hi hj

/-- The pointwise absolute value of a Cauchy sequence is Cauchy. -/
lemma abs (ha : SeqCauchy a) : SeqCauchy fun n ↦ |a n| := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := ha ε hε
  exact ⟨N, fun i j hi hj ↦ (abs_abs_sub_abs_le _ _).trans_lt (hN i j hi hj)⟩

/-- The pointwise product of bounded Cauchy sequences is Cauchy:
`a_i b_i - a_j b_j = a_i (b_i - b_j) + b_j (a_i - a_j)`. -/
lemma mul (ha : SeqCauchy a) (hb : SeqCauchy b) (hA : SeqBdd a) (hB : SeqBdd b) :
    SeqCauchy fun n ↦ a n * b n := fun ε hε ↦ by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set δ := ε / (A + B + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have e : (A + B + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨N₁, hN₁⟩ := ha δ hδ0
  obtain ⟨N₂, hN₂⟩ := hb δ hδ0
  refine ⟨max N₁ N₂, fun i j hi hj ↦ ?_⟩
  have h₁ := hN₁ i j ((le_max_left _ _).trans hi) ((le_max_left _ _).trans hj)
  have h₂ := hN₂ i j ((le_max_right _ _).trans hi) ((le_max_right _ _).trans hj)
  calc |a i * b i - a j * b j| = |a i * (b i - b j) + b j * (a i - a j)| := by ring_nf
    _ ≤ |a i| * |b i - b j| + |b j| * |a i - a j| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ A * δ + B * δ := by gcongr <;> first | exact hA i | exact hB j
    _ < ε := by rw [← e]; linarith

/-- **The order of Cauchy sequences is total, with a gap**: if `b` is not eventually below `a`, then
`a_n + δ < b_n` for some rational `δ > 0` and all large `n`. Some `ε > 0` has `b_n > a_n + ε` for
arbitrarily large `n`; by the Cauchy conditions, `δ = ε / 2` works from some index on. -/
lemma exists_add_lt (ha : SeqCauchy a) (hb : SeqCauchy b) (h : ¬SeqLe b a) :
    ∃ δ > 0, ∃ N, ∀ n, N ≤ n → a n + δ < b n := by
  unfold SeqLe at h
  push Not at h
  obtain ⟨ε, hε, hn⟩ := h
  obtain ⟨N₁, hN₁⟩ := ha (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hb (ε / 4) (by positivity)
  obtain ⟨n, hNn, hlt⟩ := hn (max N₁ N₂)
  refine ⟨ε / 2, by positivity, max N₁ N₂, fun m hm ↦ ?_⟩
  have h₁ := abs_lt.1 (hN₁ m n ((le_max_left _ _).trans hm) ((le_max_left _ _).trans hNn))
  have h₂ := abs_lt.1 (hN₂ m n ((le_max_right _ _).trans hm) ((le_max_right _ _).trans hNn))
  linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The pointwise inverse of a Cauchy sequence that is bounded away from `0` is Cauchy:
`|1 / a_i - 1 / a_j| = |a_i - a_j| / (|a_i| |a_j|)`. -/
lemma inv (ha : SeqCauchy a) {δ : QCode V} (hδ : 0 < δ) {N : V} (hN : ∀ n, N ≤ n → δ < |a n|) :
    SeqCauchy fun n ↦ (a n)⁻¹ := fun ε hε ↦ by
  obtain ⟨M, hM⟩ := ha (ε * (δ * δ)) (by positivity)
  refine ⟨max N M, fun i j hi hj ↦ ?_⟩
  have hi' := hN i ((le_max_left _ _).trans hi)
  have hj' := hN j ((le_max_left _ _).trans hj)
  have hd := hM i j ((le_max_right _ _).trans hi) ((le_max_right _ _).trans hj)
  have hai : a i ≠ 0 := abs_pos.1 (hδ.trans hi')
  have haj : a j ≠ 0 := abs_pos.1 (hδ.trans hj')
  have hpos : 0 < |a i| * |a j| := mul_pos (hδ.trans hi') (hδ.trans hj')
  have hprod : δ * δ ≤ |a i| * |a j| := mul_le_mul hi'.le hj'.le hδ.le (abs_nonneg _)
  rw [inv_sub_inv hai haj, abs_div, abs_mul, div_lt_iff₀ hpos, abs_sub_comm]
  exact hd.trans_le (mul_le_mul_of_nonneg_left hprod hε.le)

end SeqCauchy

end Rational

section Reals

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### Boundedness -/

/-- The rationals coded by a function of the model are bounded on every initial segment, by
induction on its length. -/
lemma RCA₀.exists_forall_lt_abs_le {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (hv : ∀ n, qValid (f n))
    (N : 𝔐.N) : ∃ B : 𝔐.N, ∀ n < N, |QCode.mk (f n) (hv n)| ≤ QCode.ofV B := by
  have hcode (n B : 𝔐.N) :
      |QCode.mk (f n) (hv n)| ≤ QCode.ofV B ↔ qLe (qAbs (f n)) (qOfZ (zNat B)) := by
    rw [← QCode.mk_le_mk (hx := qValid_qAbs (hv n)) (hy := qValid_qOfZ _), QCode.mk_qAbs,
      QCode.mk_qOfZ_zNat]
  simp only [hcode]
  refine RCA₀.induction (P := fun N ↦ ∃ B : 𝔐.N, ∀ n < N, qLe (qAbs (f n)) (qOfZ (zNat B)))
    ⟨0, fun n hn ↦ absurd hn (not_neg n)⟩ (fun N ⟨B, hB⟩ ↦ ?_) N
  simp only [← hcode] at hB ⊢
  obtain ⟨C, hC⟩ := QCode.exists_ofV_lt |QCode.mk (f N) (hv N)|
  refine ⟨max B C, fun n hn ↦ ?_⟩
  rcases (lt_succ_iff_le.1 hn).lt_or_eq with hn | hn
  · exact (hB n hn).trans (QCode.ofV_le_ofV.2 (le_max_left _ _))
  · subst hn
    exact hC.le.trans (QCode.ofV_le_ofV.2 (le_max_right _ _))

/-! ### Real numbers without a rate -/

/-- A real number of the model `𝔐` given by a Cauchy sequence of rationals **without a rate of
convergence**: a function `k ↦ q_k` of the model (`seq ∈ 𝔐.funs`) whose values are rational codes,
such that for every rational `ε > 0` there is `N` with `|q_i - q_j| < ε` for all `i, j ≥ N`. -/
structure SlowReal (𝔐 : Model.{u}) [RCA₀ 𝔐] where
  /-- The codes `q_k` of the rationals approximating the real. -/
  seq : 𝔐.N → 𝔐.N
  /-- Each `q_k` is a valid rational code. -/
  valid : ∀ k, qValid (seq k)
  /-- The sequence is a function of the model. -/
  mem_funs : seq ∈ 𝔐.funs
  /-- The Cauchy condition, without a rate. -/
  cauchy : SeqCauchy fun k ↦ QCode.mk (seq k) (valid k)

namespace SlowReal

variable (x y z : SlowReal 𝔐)

/-- The rational `q_k`. -/
def val (k : 𝔐.N) : QCode 𝔐.N := QCode.mk (x.seq k) (x.valid k)

/-- The sequence of rationals of a real is Cauchy. -/
lemma cauchy_val : SeqCauchy x.val := x.cauchy

/-- The sequence of rationals of a real is bounded: by `1` around its value at some index from
there on, and by a common bound of the finitely many values before. -/
lemma bdd : SeqBdd x.val := by
  obtain ⟨N, hN⟩ := x.cauchy 1 one_pos
  obtain ⟨B, hB⟩ := RCA₀.exists_forall_lt_abs_le x.mem_funs x.valid N
  refine ⟨max (QCode.ofV B) (|x.val N| + 1), fun m ↦ ?_⟩
  rcases lt_or_ge m N with hm | hm
  · exact (hB m hm).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have h : |x.val m - x.val N| < 1 := hN m N hm le_rfl
    calc |x.val m| = |(x.val m - x.val N) + x.val N| := by ring_nf
      _ ≤ |x.val m - x.val N| + |x.val N| := abs_add_le _ _
      _ ≤ |x.val N| + 1 := by linarith

/-! #### Order and equality -/

/-- The order of the reals: `x ≤ y` when for every rational `ε > 0` there is `N` with
`x_n ≤ y_n + ε` for all `n ≥ N`. -/
instance : LE (SlowReal 𝔐) := ⟨fun x y ↦ ∀ ε > 0, ∃ N, ∀ n, N ≤ n → x.val n ≤ y.val n + ε⟩

/-- The strict order of the reals: `x < y` when `x ≤ y` and not `y ≤ x`. -/
instance : LT (SlowReal 𝔐) := ⟨fun x y ↦ x ≤ y ∧ ¬y ≤ x⟩

/-- The order of the reals is reflexive and transitive. -/
instance : Preorder (SlowReal 𝔐) where
  le_refl x := SeqLe.refl x.val
  le_trans _ _ _ h₁ h₂ := SeqLe.trans h₁ h₂

/-- The order of the reals, unfolded. -/
lemma le_def {x y : SlowReal 𝔐} : x ≤ y ↔ ∀ ε > 0, ∃ N, ∀ n, N ≤ n → x.val n ≤ y.val n + ε :=
  Iff.rfl

/-- Equality of reals: `x ≤ y` and `y ≤ x`. Equal reals can have different sequences of
rationals. -/
def REq (x y : SlowReal 𝔐) : Prop := x ≤ y ∧ y ≤ x

variable {x y z}

/-- Two reals are equal iff `|x_n - y_n|` is eventually below every rational `ε > 0`. -/
lemma rEq_iff_near : REq x y ↔ SeqNear x.val y.val := seqNear_iff_seqLe.symm

/-- The order is total. -/
protected lemma le_total (x y : SlowReal 𝔐) : x ≤ y ∨ y ≤ x := by
  by_contra! h
  obtain ⟨δ, hδ, N, hN⟩ := x.cauchy_val.exists_add_lt y.cauchy_val h.2
  exact h.1 fun ε hε ↦ ⟨N, fun n hn ↦ by linarith [hN n hn]⟩

/-- `x < y` iff `y ≤ x` fails. -/
protected lemma not_le : ¬y ≤ x ↔ x < y :=
  ⟨fun h ↦ ⟨(SlowReal.le_total x y).resolve_right h, h⟩, fun h ↦ h.2⟩

/-- `x < y` iff `x ≤ y` and `x`, `y` are not equal. -/
protected lemma lt_iff_le_and_not_rEq : x < y ↔ x ≤ y ∧ ¬REq x y :=
  ⟨fun h ↦ ⟨h.1, fun h' ↦ h.2 h'.2⟩, fun h ↦ ⟨h.1, fun h' ↦ h.2 ⟨h.1, h'⟩⟩⟩

/-- **The strict order**: `x < y` iff there are a rational `δ > 0` and an `N` with `x_n + δ < y_n`
for all `n ≥ N`. -/
lemma lt_iff_exists : x < y ↔ ∃ δ > 0, ∃ N, ∀ n, N ≤ n → x.val n + δ < y.val n := by
  refine ⟨fun h ↦ x.cauchy_val.exists_add_lt y.cauchy_val h.2, ?_⟩
  rintro ⟨δ, hδ, N, hN⟩
  refine SlowReal.not_le.1 fun h ↦ ?_
  obtain ⟨M, hM⟩ := h δ hδ
  have h₁ := hN (max N M) (le_max_left _ _)
  have h₂ := hM (max N M) (le_max_right _ _)
  linarith

/-- Equality of reals is reflexive. -/
protected lemma REq.refl (x : SlowReal 𝔐) : REq x x := ⟨le_rfl, le_rfl⟩

/-- Equality of reals is symmetric. -/
protected lemma REq.symm (h : REq x y) : REq y x := ⟨h.2, h.1⟩

/-- Equality of reals is transitive. -/
protected lemma REq.trans (h₁ : REq x y) (h₂ : REq y z) : REq x z :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Equality of reals as a setoid on `SlowReal 𝔐`. -/
instance setoid : Setoid (SlowReal 𝔐) := ⟨REq, REq.refl, REq.symm, REq.trans⟩

/-- The order respects equality of reals. -/
lemma le_congr {x' y' : SlowReal 𝔐} (hx : REq x x') (hy : REq y y') : x ≤ y ↔ x' ≤ y' :=
  ⟨fun h ↦ hx.2.trans (h.trans hy.1), fun h ↦ hx.1.trans (h.trans hy.2)⟩

/-- Reals whose rationals agree are equal. -/
lemma rEq_of_val_eq (h : ∀ n, x.val n = y.val n) : REq x y :=
  rEq_iff_near.2 (SeqNear.of_eq h)

/-! #### Arithmetic -/

/-- The sum of two reals: `x_k + y_k`. -/
noncomputable instance : Add (SlowReal 𝔐) where
  add x y :=
    { seq := fun k ↦ qAdd (x.seq k) (y.seq k)
      valid := fun k ↦ qValid_qAdd (x.valid k) (y.valid k)
      mem_funs := by
        have := x.mem_funs
        have := y.mem_funs
        exact RCA₀.fun_mem
      cauchy := x.cauchy.add y.cauchy }

/-- The negative of a real: `-x_k`. -/
noncomputable instance : Neg (SlowReal 𝔐) where
  neg x :=
    { seq := fun k ↦ qNeg (x.seq k)
      valid := fun k ↦ qValid_qNeg (x.valid k)
      mem_funs := by
        have := x.mem_funs
        exact RCA₀.fun_mem
      cauchy := x.cauchy.neg }

/-- The difference of two reals: `x - y = x + -y`. -/
noncomputable instance : Sub (SlowReal 𝔐) := ⟨fun x y ↦ x + -y⟩

/-- The product of two reals: `x_k · y_k`. -/
noncomputable instance : Mul (SlowReal 𝔐) where
  mul x y :=
    { seq := fun k ↦ qMul (x.seq k) (y.seq k)
      valid := fun k ↦ qValid_qMul (x.valid k) (y.valid k)
      mem_funs := by
        have := x.mem_funs
        have := y.mem_funs
        exact RCA₀.fun_mem
      cauchy := x.cauchy.mul y.cauchy x.bdd y.bdd }

/-- The absolute value of a real: `|x_k|`. -/
protected noncomputable def abs (x : SlowReal 𝔐) : SlowReal 𝔐 where
  seq k := qAbs (x.seq k)
  valid k := qValid_qAbs (x.valid k)
  mem_funs := by
    have := x.mem_funs
    exact RCA₀.fun_mem
  cauchy := by
    have h := x.cauchy.abs
    simp only [← QCode.mk_qAbs] at h
    exact h

/-- The rational `q` as a real: the constant sequence `q, q, …`. -/
noncomputable def ofQ (q : QCode 𝔐.N) : SlowReal 𝔐 where
  seq _ := q.rep
  valid _ := q.valid_rep
  mem_funs := by
    generalize q.rep = r
    exact RCA₀.fun_mem
  cauchy := SeqCauchy.const _

noncomputable instance : Zero (SlowReal 𝔐) := ⟨ofQ 0⟩
noncomputable instance : One (SlowReal 𝔐) := ⟨ofQ 1⟩

variable (x y)

/-- The rationals of a sum. -/
@[simp] lemma val_add (k : 𝔐.N) : (x + y).val k = x.val k + y.val k := rfl

/-- The rationals of a negative. -/
@[simp] lemma val_neg (k : 𝔐.N) : (-x).val k = -x.val k := rfl

/-- The rationals of a difference. -/
@[simp] lemma val_sub (k : 𝔐.N) : (x - y).val k = x.val k - y.val k :=
  (sub_eq_add_neg (x.val k) (y.val k)).symm

/-- The rationals of a product. -/
@[simp] lemma val_mul (k : 𝔐.N) : (x * y).val k = x.val k * y.val k := rfl

/-- The rationals of an absolute value. -/
@[simp] lemma val_abs (k : 𝔐.N) : x.abs.val k = |x.val k| := QCode.mk_qAbs _

/-- The rationals of the real `q` are all `q`. -/
@[simp] lemma val_ofQ (q : QCode 𝔐.N) (k : 𝔐.N) : (ofQ q).val k = q := QCode.mk_rep q

/-- The rationals of the real `0` are all `0`. -/
@[simp] lemma val_zero (k : 𝔐.N) : (0 : SlowReal 𝔐).val k = 0 := val_ofQ _ _

/-- The rationals of the real `1` are all `1`. -/
@[simp] lemma val_one (k : 𝔐.N) : (1 : SlowReal 𝔐).val k = 1 := val_ofQ _ _

variable {x y}

/-- A real that is not `0` is eventually bounded away from `0`: there are a rational `δ > 0` and an
`N` with `|x_n| > δ` for all `n ≥ N`. -/
lemma exists_lt_abs_val (h : ¬REq x 0) : ∃ δ > 0, ∃ N, ∀ n, N ≤ n → δ < |x.val n| := by
  have h' : ¬x ≤ 0 ∨ ¬0 ≤ x := not_and_or.1 h
  rcases h' with h | h
  · obtain ⟨δ, hδ, N, hN⟩ := lt_iff_exists.1 (SlowReal.not_le.1 h)
    refine ⟨δ, hδ, N, fun n hn ↦ lt_of_lt_of_le ?_ (le_abs_self _)⟩
    simpa using hN n hn
  · obtain ⟨δ, hδ, N, hN⟩ := lt_iff_exists.1 (SlowReal.not_le.1 h)
    refine ⟨δ, hδ, N, fun n hn ↦ lt_of_lt_of_le ?_ (neg_le_abs _)⟩
    have := hN n hn
    rw [val_zero] at this
    linarith

open Classical in
/-- The inverse of a real: `1 / x_k`, where `1 / 0 = 0`, if `x` is not equal to `0`, and `0` if `x`
is equal to `0`. -/
noncomputable instance : Inv (SlowReal 𝔐) where
  inv x := if h : REq x 0 then 0 else
    { seq := fun k ↦ qInv (x.seq k)
      valid := fun k ↦ qValid_qInv (x.seq k)
      mem_funs := by
        have := x.mem_funs
        exact RCA₀.fun_mem
      cauchy := by
        obtain ⟨δ, hδ, N, hN⟩ := exists_lt_abs_val h
        simpa only [QCode.mk_qInv] using x.cauchy.inv hδ hN }

/-- The rationals of the inverse of a real that is not `0`. -/
lemma val_inv (h : ¬REq x 0) (k : 𝔐.N) : x⁻¹.val k = (x.val k)⁻¹ := by
  simp only [Inv.inv, h, ↓reduceDIte]
  exact (QCode.mk_qInv _).symm

/-- The inverse of a real equal to `0` is `0`. -/
lemma inv_of_rEq_zero (h : REq x 0) : x⁻¹ = 0 := by simp only [Inv.inv, h, ↓reduceDIte]

end SlowReal

end Reals

end ReverseMath
