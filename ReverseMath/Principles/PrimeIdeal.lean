module

public import ReverseMath.Algebra.Ideal
public import ReverseMath.Principles.FiniteApproximations
public import ReverseMath.Principles.SigmaSep
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import ReverseMath.Algebra.Localization
import ReverseMath.Algebra.Polynomial
import ReverseMath.Algebra.Rational

/-!
# Prime ideals and weak König's lemma

Over [`RCA₀`](##ReverseMath.RCA₀), the theorem that every countable commutative ring has a prime
ideal is equivalent to weak König's lemma ([`WKL`](##ReverseMath.WKL)). An ideal is *radical* if it
contains every element of which it contains a power. Prime ideals are radical, and the existence of
radical ideals that do not contain `1` is already equivalent to `WKL` ([Simpson2009], Theorem
IV.6.4, due to Friedman, Simpson and Smith).

* **`WKL` proves the theorem** ([Simpson2009], Lemma IV.6.2). The usual proof finds a maximal ideal,
  which is prime; this does not work here, because maximal ideals need arithmetical comprehension
  ([`Principles.MaximalIdeal`](##ReverseMath.Principles.MaximalIdeal)). Instead, the prime ideal is
  found from finite approximations
  ([`WKL₀.exists_set_of_approx`](##ReverseMath.WKL₀.exists_set_of_approx)). An approximation below
  `n` is a finite set that satisfies the conditions of a prime ideal as far as they concern only
  numbers below `n`. There is one for every `n`: a maximal set of ring elements below `n` that does
  not generate `1`.
* **The theorem proves `WKL`** (the *reversal*). It is enough to prove `Σ⁰₁` separation
  ([`Sigma01Sep`](##ReverseMath.Sigma01Sep)), because this is equivalent to `WKL`
  ([`RCA₀.wkl_iff_sigma01Sep`](##ReverseMath.RCA₀.wkl_iff_sigma01Sep)): for disjoint `Σ⁰₁`
  properties `A` and `B`, there is a set that contains every `k` with `A k` and no `k` with `B k`.
  `RCA₀` constructs a ring from `A` and `B` such that every prime ideal of it computes such a set.

## The ring of the reversal

Take the polynomials over the integers in variables `x₀, x₁, …`. Make some power of `xₖ` equal to
`0` if `A k`, and make `xₖ` invertible if `B k`. Let `P` be a prime ideal of this ring.

* If `A k`, then `P` contains `xₖ`, because it contains a power of `xₖ`, namely `0`.
* If `B k`, then `P` does not contain `xₖ`, because it would then contain `1`.

So the `k` with `xₖ ∈ P` separate `A` from `B`. The argument uses only that `P` is radical and does
not contain `1`.

The relation `xₖ = 0` for `A k`, instead of a power, would be of no use: `RCA₀` must decide which
elements of the ring are equal ([`Algebra.Presentation`](##ReverseMath.Algebra.Presentation)), and
to decide whether `xₖ = 0` would be to decide `A k`. The docstring of
`RCA₀.sigma01Sep_of_radicalIdeal` says how the power is chosen.

## Main definitions

* `PrimeIdeal`: every countable commutative ring has a prime ideal.
* `RadicalIdeal`: every countable commutative ring has a radical ideal that does not contain `1`.

## Main results

* `WKL₀.primeIdeal`: `WKL₀` proves `PrimeIdeal`.
* `RingCode.IsCoded.mem_of_pow_mem`: if a radical ideal that is a set of the model contains a power
  of `a`, then it contains `a`, even if the exponent is nonstandard.
* `RCA₀.sigma01Sep_of_radicalIdeal`: over `RCA₀`, `RadicalIdeal` proves `Σ⁰₁` separation.
* `RCA₀.primeIdeal_iff_wkl`, `RCA₀.radicalIdeal_iff_wkl`: over `RCA₀`, each of the two principles is
  equivalent to `WKL`.
* `wkl₀_iff_primeIdeal`: `WKL₀` is `RCA₀` plus `PrimeIdeal`.

## Implementation notes

* [Simpson2009] uses weak König's lemma twice: first to enumerate a prime ideal, then to find one
  that is a set. The enumeration serves to show that the second tree is infinite. Here the maximal
  sets show this directly, so the second use is enough.
* In the definition of a radical ideal in [Simpson2009], Definition IV.6.3, the exponent `n` of a
  power `aⁿ` is any number of the model. `RadicalIdeal` uses Mathlib's `Ideal.IsRadical`, where `n`
  is a standard number. For ideals that are sets of the model this makes no difference
  (`RingCode.IsCoded.mem_of_pow_mem`).
* For the reversal, [Simpson2009] makes `xₖ` invertible by a relation that sets a power of it equal
  to `1`. Here `xₖ` is invertible because the ring is a ring of fractions
  ([`Algebra.Localization`](##ReverseMath.Algebra.Localization)).

## References

* [Simpson2009], §IV.6
* [FriedmanSimpsonSmith1983]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

/-- Every countable commutative ring (with `0 ≠ 1`) has a prime ideal that is a set of the model
([Simpson2009], Theorem IV.6.4 (2)). -/
def PrimeIdeal (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ R : RingCode 𝔐, ∃ I : Ideal R.Elem, RingCode.IsCoded I ∧ I.IsPrime

/-- Every countable commutative ring (with `0 ≠ 1`) has a radical ideal that is a set of the model
and does not contain `1` ([Simpson2009], Theorem IV.6.4 (3)). -/
def RadicalIdeal (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ R : RingCode 𝔐, ∃ I : Ideal R.Elem, RingCode.IsCoded I ∧ I ≠ ⊤ ∧ I.IsRadical

variable {𝔐 : Model.{u}}

/-- Let `I` be a radical ideal that is a set of the model and does not contain `1`. If `I` contains
the power `p n` of `a`, then it contains `a`. Here `n` is any number of the model, possibly
nonstandard, and the powers are given by the recursion `p 0 = 1`, `p (n + 1) = p n · a`.

Let `m` be the least number with `p m ∈ I`. It is not `0`, because `p 0 = 1` is not in `I`. If
`m = l + 2`, then the square of `p (l + 1)` is `p l · p (l + 2)`, which is in `I`. As `I` is
radical, it contains `p (l + 1)`, which contradicts the choice of `m`. Hence `m = 1`, and
`p 1 = a`. -/
lemma RingCode.IsCoded.mem_of_pow_mem [RCA₀ 𝔐] {R : RingCode 𝔐} {I : Ideal R.Elem}
    (hI : RingCode.IsCoded I) (hne : I ≠ ⊤) (hrad : I.IsRadical) {a : R.Elem} {p : 𝔐.N → R.Elem}
    (h0 : p 0 = 1) (hS : ∀ n, p (n + 1) = p n * a) {n : 𝔐.N} (h : p n ∈ I)
    (hp : Model.DefinableFn (k := 1) fun v ↦ (p (v 0)).code := by rm_definability) : a ∈ I := by
  have : 𝔐.DefinablePred (𝚺⁰ 1) fun n ↦ p n ∈ I := .mem_ideal hI one_pos hp
  have : 𝔐.DefinablePred (𝚷⁰ 1) fun n ↦ p n ∈ I := .mem_ideal hI one_pos hp
  obtain ⟨m, hm, hmin⟩ := RCA₀.least_number (P := fun n ↦ p n ∈ I) h
  rcases zero_or_succ m with rfl | ⟨m, rfl⟩
  · exact absurd ((Ideal.eq_top_iff_one I).2 (h0 ▸ hm)) hne
  rcases zero_or_succ m with rfl | ⟨l, rfl⟩
  · rwa [hS, h0, _root_.one_mul] at hm
  refine absurd (hrad ⟨2, ?_⟩) (hmin (l + 1) (lt_add_one _))
  have hsq : p (l + 1) ^ 2 = p l * p (l + 1 + 1) := by
    rw [hS (l + 1), hS l]
    ring
  rw [hsq]
  exact I.mul_mem_left _ hm

/-- The finite set `y` approximates a prime ideal of `R` below `n`: it satisfies the conditions that
define a prime ideal, as far as they concern only numbers below `n`. These are conditions (i)–(iii)
in the second part of the proof of [Simpson2009], Lemma IV.6.2. -/
private structure IsPrimeBelow [RCA₀ 𝔐] (R : RingCode 𝔐) (n y : 𝔐.N) : Prop where
  mem_carrier : ∀ i < n, i ∈ y → i ∈ R.carrier
  zero_mem : R.zero < n → R.zero ∈ y
  one_notMem : R.one < n → R.one ∉ y
  add_mem : ∀ i < n, ∀ j < n, i ∈ y → j ∈ y → R.add i j < n → R.add i j ∈ y
  mul_mem : ∀ i < n, ∀ j < n, i ∈ R.carrier → j ∈ y → R.mul i j < n → R.mul i j ∈ y
  mem_or : ∀ i < n, ∀ j < n, i ∈ R.carrier → j ∈ R.carrier → R.mul i j < n → R.mul i j ∈ y →
    i ∈ y ∨ j ∈ y

namespace IsPrimeBelow

variable [RCA₀ 𝔐] {R : RingCode 𝔐}

private lemma iff {n y : 𝔐.N} : IsPrimeBelow R n y ↔
    (∀ i < n, i ∈ y → i ∈ R.carrier) ∧ (R.zero < n → R.zero ∈ y) ∧ (R.one < n → R.one ∉ y) ∧
    (∀ i < n, ∀ j < n, i ∈ y → j ∈ y → R.add i j < n → R.add i j ∈ y) ∧
    (∀ i < n, ∀ j < n, i ∈ R.carrier → j ∈ y → R.mul i j < n → R.mul i j ∈ y) ∧
    ∀ i < n, ∀ j < n, i ∈ R.carrier → j ∈ R.carrier → R.mul i j < n → R.mul i j ∈ y →
      i ∈ y ∨ j ∈ y :=
  ⟨fun ⟨a, b, c, d, e, f⟩ ↦ ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ ↦ ⟨a, b, c, d, e, f⟩⟩

private lemma mono {m n y z : 𝔐.N} (hmn : m ≤ n) (h : ∀ i < m, i ∈ z ↔ i ∈ y)
    (hy : IsPrimeBelow R n y) : IsPrimeBelow R m z where
  mem_carrier i hi hz := hy.mem_carrier i (hi.trans_le hmn) ((h i hi).1 hz)
  zero_mem h0 := (h _ h0).2 (hy.zero_mem (h0.trans_le hmn))
  one_notMem h1 hz := hy.one_notMem (h1.trans_le hmn) ((h _ h1).1 hz)
  add_mem i hi j hj hiz hjz hij := (h _ hij).2 (hy.add_mem i (hi.trans_le hmn) j (hj.trans_le hmn)
    ((h i hi).1 hiz) ((h j hj).1 hjz) (hij.trans_le hmn))
  mul_mem i hi j hj hiR hjz hij := (h _ hij).2 (hy.mul_mem i (hi.trans_le hmn) j
    (hj.trans_le hmn) hiR ((h j hj).1 hjz) (hij.trans_le hmn))
  mem_or i hi j hj hiR hjR hij hijz := (hy.mem_or i (hi.trans_le hmn) j (hj.trans_le hmn) hiR hjR
    (hij.trans_le hmn) ((h _ hij).1 hijz)).imp (h i hi).2 (h j hj).2

/-- For every `n` there is a finite approximation `y` to a prime ideal below `n`: a maximal set of
elements of `R` below `n` that does not generate `1`.

By maximality, an element below `n` is in `y` if adding it to `y` does not generate `1`. This holds
for the elements of the ideal generated by `y` (`hspan`), so below `n` the set `y` satisfies the
closure conditions of an ideal. If `a b ∈ y`, it holds for `a` or for `b`
(`RingCode.InSpan.not_one_insert_or`), so `a ∈ y` or `b ∈ y`. -/
private lemma exists_isPrimeBelow (R : RingCode 𝔐) (n : 𝔐.N) : ∃ y, IsPrimeBelow R n y := by
  have hcar := R.carrier_mem
  have hdef := RingCode.definable_inSpan (R := R)
  let G (y : 𝔐.N) : Prop := (∀ i < y, i ∈ y → i < n ∧ i ∈ R.carrier) ∧ ¬R.InSpan y R.one
  obtain ⟨y, hy, hmax⟩ := RCA₀.exists_maximal (G := G) (n := n) (a := ∅)
    ⟨fun i _ hi ↦ absurd hi (by simp), RingCode.InSpan.not_one_empty⟩
    fun y hy i hi ↦ (hy.1 i (lt_of_mem hi) hi).1
  have hins (a : R.Elem) (han : a.code < n) (hone : ¬R.InSpan (insert a.code y) R.one) :
      a.code ∈ y := by
    by_contra hay
    refine hmax _ hay ⟨fun i _ hi ↦ ?_, hone⟩
    rcases mem_bitInsert_iff.1 hi with rfl | hi
    exacts [⟨han, a.code_mem⟩, hy.1 i (lt_of_mem hi) hi]
  -- elements of the ideal generated by `y` are in `y`
  have hspan (a : R.Elem) (han : a.code < n) (ha : R.InSpan y a.code) : a.code ∈ y := by
    refine hins a han fun h ↦ hy.2 ?_
    obtain ⟨c, r, hc, h1⟩ := RingCode.InSpan.exists_of_insert (a := 1) h
    have := hc.add (ha.mul r)
    rwa [← h1] at this
  have hmem {i : 𝔐.N} (hi : i ∈ y) : i ∈ R.carrier := (hy.1 i (lt_of_mem hi) hi).2
  refine ⟨y, fun i _ ↦ hmem, fun h ↦ hspan 0 h .zero, fun _ h ↦ hy.2 (.of_mem (a := 1) h),
    fun i _ j _ hi hj hij ↦ ?_, fun i _ j _ hi hj hij ↦ ?_, fun i hi j hj hiR hjR hij hijy ↦ ?_⟩
  · exact hspan (R.elem i (hmem hi) + R.elem j (hmem hj)) hij
      (.add (.of_mem (a := R.elem i _) hi) (.of_mem (a := R.elem j _) hj))
  · exact hspan (R.elem i hi * R.elem j (hmem hj)) hij (.mul _ (.of_mem (a := R.elem j _) hj))
  · exact (RingCode.InSpan.not_one_insert_or (a := R.elem i hiR) (b := R.elem j hjR)
      (.of_mem hijy) hy.2).imp (hins (R.elem i hiR) hi) (hins (R.elem j hjR) hj)

end IsPrimeBelow

/-- **[Simpson2009], Lemma IV.6.2** (Friedman, Simpson and Smith): `WKL₀` proves that every
countable commutative ring has a prime ideal. -/
theorem WKL₀.primeIdeal [WKL₀ 𝔐] : PrimeIdeal 𝔐 := by
  intro R
  have hcar := R.carrier_mem
  obtain ⟨X, hX, hXn⟩ := WKL₀.exists_set_of_approx (Q := fun n y ↦ IsPrimeBelow R n y)
    (fun _ _ _ _ ↦ IsPrimeBelow.mono) (IsPrimeBelow.exists_isPrimeBelow R)
    (by simp only [IsPrimeBelow.iff]; rm_definability)
    (by simp only [IsPrimeBelow.iff]; rm_definability)
  -- The closure conditions hold for `X`, because each concerns only finitely many numbers.
  let I : Ideal R.Elem :=
    { carrier := {a | a.code ∈ X}
      add_mem' := by
        intro a b ha hb
        obtain ⟨n, h₁, h₂, h₃⟩ := exists_gt₃ a.code b.code (a + b).code
        obtain ⟨y, hy, hyX⟩ := hXn n
        exact (hyX _ h₃).1 (hy.add_mem _ h₁ _ h₂ ((hyX _ h₁).2 ha) ((hyX _ h₂).2 hb) h₃)
      zero_mem' := by
        obtain ⟨n, h₁, -, -⟩ := exists_gt₃ R.zero 0 0
        obtain ⟨y, hy, hyX⟩ := hXn n
        exact (hyX _ h₁).1 (hy.zero_mem h₁)
      smul_mem' := by
        intro a b hb
        obtain ⟨n, h₁, h₂, h₃⟩ := exists_gt₃ a.code b.code (a * b).code
        obtain ⟨y, hy, hyX⟩ := hXn n
        exact (hyX _ h₃).1 (hy.mul_mem _ h₁ _ h₂ a.code_mem ((hyX _ h₂).2 hb) h₃) }
  refine ⟨I, ?_, ⟨fun h ↦ ?_, fun {a b} hab ↦ ?_⟩⟩
  · have : {x | ∃ a ∈ I, a.code = x} = X := by
      ext x
      refine ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hx ↦ ?_⟩
      obtain ⟨n, h₁, -, -⟩ := exists_gt₃ x 0 0
      obtain ⟨y, hy, hyX⟩ := hXn n
      exact ⟨R.elem x (hy.mem_carrier x h₁ ((hyX _ h₁).2 hx)), hx, rfl⟩
    rw [RingCode.IsCoded, this]
    exact hX
  · have h1 : (1 : R.Elem).code ∈ X := (Ideal.eq_top_iff_one I).1 h
    obtain ⟨n, h₁, -, -⟩ := exists_gt₃ R.one 0 0
    obtain ⟨y, hy, hyX⟩ := hXn n
    exact hy.one_notMem h₁ ((hyX _ h₁).2 h1)
  · obtain ⟨n, h₁, h₂, h₃⟩ := exists_gt₃ a.code b.code (a * b).code
    obtain ⟨y, hy, hyX⟩ := hXn n
    exact (hy.mem_or _ h₁ _ h₂ a.code_mem b.code_mem h₃ ((hyX _ h₃).2 hab)).imp
      (hyX _ h₁).1 (hyX _ h₂).1

/-! ### The reversal -/

section Reversal

variable [RCA₀ 𝔐] {Θ : Set 𝔐.N} {A B : 𝔐.N → Prop} {C : RingCode 𝔐}

/-- The monomial `n` is to be `0` in the ring of the reversal: it is divisible by a power `d > m` of
a variable `xₖ` with `⟪k, m⟫ ∈ Θ`. In the reversal, `⟪k, m⟫ ∈ Θ` says that `m` is a witness for the
`Σ⁰₁` condition `A k`. The monomials `n` and `d` are given by their indices
([`Algebra.Monomial`](##ReverseMath.Algebra.Monomial)). -/
private def Vanishes (Θ : Set 𝔐.N) (n : 𝔐.N) : Prop :=
  ∃ k d m, m < d ∧ ⟪k, m⟫ ∈ Θ ∧ IsPow k d ∧ d + 1 ∣ n + 1

namespace Vanishes

/-- `Vanishes` is decidable: `k`, `m` and `d` are at most `n`, so the search for them is bounded. -/
private lemma iff_bounded {n : 𝔐.N} : Vanishes Θ n ↔ ∃ k < n + 1, ∃ d < n + 1, ∃ m < d,
    ⟪k, m⟫ ∈ Θ ∧ IsPow k d ∧ d + 1 ∣ n + 1 := by
  refine ⟨fun ⟨k, d, m, hm, hk, hd, hdn⟩ ↦ ?_, fun ⟨k, _, d, _, m, h⟩ ↦ ⟨k, d, m, h⟩⟩
  have hdn' : d + 1 ≤ n + 1 := le_of_dvd (by simp) hdn
  refine ⟨k, lt_of_lt_of_le ?_ hdn', d, succ_le_iff_lt.1 hdn', m, hm, hk, hd, hdn⟩
  rcases hd.eq_zero_or with rfl | ⟨j, -, -, rfl⟩
  · exact absurd hm (by simp)
  · refine lt_succ_iff_le.2 ((le_varIdx k).trans ?_)
    simpa [mulIdx_comm _ 0] using mulIdx_le (le_refl (varIdx k)) (zero_le (a := j))

/-- Multiples of a monomial that vanishes vanish. -/
private lemma mul {i : 𝔐.N} (h : Vanishes Θ i) (j : 𝔐.N) : Vanishes Θ (mulIdx i j) := by
  obtain ⟨k, d, m, hm, hk, hd, hdi⟩ := h
  exact ⟨k, d, m, hm, hk, hd, by rw [mulIdx_add_one]; exact hdi.mul_right _⟩

/-- The monomial `1`, which has the index `0`, does not vanish. -/
private lemma not_zero : ¬Vanishes Θ 0 := by
  rintro ⟨k, d, m, hm, -, -, hd⟩
  have : d = 0 := add_right_cancel (b := 1)
    ((dvd_one_iff.1 (by simpa using hd)).trans (_root_.zero_add 1).symm)
  exact absurd (this ▸ hm) (by simp)

/-- If the product of the monomials `n` and `i` vanishes, and `n` contains no variable `xₖ` with
`⟪k, m⟫ ∈ Θ` for some `m`, then `i` vanishes. -/
private lemma of_mul {i n : 𝔐.N} (hn : ∀ k m, ⟪k, m⟫ ∈ Θ → ¬varIdx k + 1 ∣ n + 1)
    (h : Vanishes Θ (mulIdx n i)) : Vanishes Θ i := by
  obtain ⟨k, d, m, hm, hk, hd, hdi⟩ := h
  rw [mulIdx_comm, mulIdx_add_one] at hdi
  exact ⟨k, d, m, hm, hk, hd, hd.dvd_of_dvd_mul (hn k m hk) i hdi⟩

end Vanishes

/-- The ideal of the polynomials all of whose monomials vanish. The quotient by this ideal is the
ring in which a power of `xₖ` is `0` if `A k`. -/
private def vanishingIdeal (C : RingCode 𝔐) (Θ : Set 𝔐.N) : Ideal (Poly C) where
  carrier := {a | ∀ i, a.coeff i ≠ 0 → Vanishes Θ i}
  zero_mem' i h := absurd rfl h
  add_mem' {a b} ha hb i hi := by
    by_cases h : a.coeff i = 0
    · exact hb i fun h' ↦ hi (by rw [Poly.coeff_add, h, h', _root_.add_zero])
    · exact ha i h
  smul_mem' r a ha n hn := by
    by_contra h
    refine hn (Poly.coeff_mul_eq_zero fun i j _ hj hij ↦ h ?_)
    rw [← hij, mulIdx_comm]
    exact (ha j hj).mul i

/-- Equality in the quotient by `vanishingIdeal` is decidable: the pairs of names of polynomials
with the same class form a set of the model. Two polynomials have the same class iff every monomial
at which their coefficients differ vanishes. Only the monomials below the bounds of the two
polynomials have to be checked. -/
private lemma mk_eq_mem_sets (hΘ : Θ ∈ 𝔐.sets) :
    {p | Ideal.Quotient.mk (vanishingIdeal C Θ) ((Poly.pres C).val (π₁ p)) =
      Ideal.Quotient.mk (vanishingIdeal C Θ) ((Poly.pres C).val (π₂ p))} ∈ 𝔐.sets := by
  have h (a b : Poly C) : Ideal.Quotient.mk (vanishingIdeal C Θ) a = Ideal.Quotient.mk _ b ↔
      ∀ i < a.bound + b.bound, a.coeff i ≠ b.coeff i →
        ∃ k < i + 1, ∃ d < i + 1, ∃ m < d, ⟪k, m⟫ ∈ Θ ∧ IsPow k d ∧ d + 1 ∣ i + 1 := by
    simp only [← Vanishes.iff_bounded, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    refine ⟨fun h i _ hi ↦ h i (by rwa [Poly.coeff_sub, sub_ne_zero]), fun h i hi ↦ ?_⟩
    rw [Poly.coeff_sub, sub_ne_zero] at hi
    refine h i ?_ hi
    by_cases h0 : a.coeff i = 0
    · exact (Poly.lt_bound (h0 ▸ hi.symm)).trans_le (le_add_left le_rfl)
    · exact (Poly.lt_bound h0).trans_le (le_add_right le_rfl)
  simp only [h]
  exact RCA₀.setOf_mem

/-- The presentation of the ring in which the monomials that vanish are `0`. -/
private noncomputable def quotientPres (C : RingCode 𝔐) (hΘ : Θ ∈ 𝔐.sets) :
    Presentation 𝔐 (Poly C ⧸ vanishingIdeal C Θ) :=
  (Poly.pres C).map (Ideal.Quotient.mk (vanishingIdeal C Θ)) Ideal.Quotient.mk_surjective
    (mk_eq_mem_sets hΘ)

/-- The elements of the quotient that are made invertible: the classes of the monomials all of whose
variables `xₖ` have the property `B`. -/
private def unitMonomials (C : RingCode 𝔐) (Θ : Set 𝔐.N) (B : 𝔐.N → Prop) :
    Submonoid (Poly C ⧸ vanishingIdeal C Θ) where
  carrier := {a | ∃ n, VarsIn B n ∧ Ideal.Quotient.mk _ (Poly.mono C n) = a}
  one_mem' := ⟨0, varsIn_zero, by rw [Poly.mono_zero, map_one]⟩
  mul_mem' := by
    rintro _ _ ⟨n, hn, rfl⟩ ⟨m, hm, rfl⟩
    exact ⟨mulIdx n m, varsIn_mulIdx.2 ⟨hn, hm⟩, by rw [← map_mul, Poly.mono_mul_mono]⟩

/-- The classes in `unitMonomials` are not zero divisors. If `n a = 0` for a monomial `n`, then all
monomials of `n a` vanish. As `n` contains no variable `xₖ` with `⟪k, m⟫ ∈ Θ`, all monomials of `a`
vanish (`Vanishes.of_mul`), so `a = 0`. -/
private lemma unitMonomials_le (hB : ∀ k m, ⟪k, m⟫ ∈ Θ → ¬B k) :
    unitMonomials C Θ B ≤ nonZeroDivisors _ := by
  rintro _ ⟨n, hn, rfl⟩
  refine mem_nonZeroDivisors_iff_left.2 fun a h ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
  refine Ideal.Quotient.eq_zero_iff_mem.2 fun i hi ↦ ?_
  refine Vanishes.of_mul (n := n) (fun k m hk ↦ ?_) (h _ (by rwa [Poly.coeff_mono_mul]))
  exact hn.not_dvd (A := fun k ↦ ∃ m, ⟪k, m⟫ ∈ Θ) (fun k ⟨m, hk⟩ ↦ hB k m hk) ⟨m, hk⟩

/-- If a family of monomials is definable, so are the codes of their classes. -/
private lemma code_mk_mono (hΘ : Θ ∈ 𝔐.sets) {k : ℕ} {f : (Fin k → 𝔐.N) → 𝔐.N}
    (hf : Model.DefinableFn f) :
    Model.DefinableFn fun v ↦ (quotientPres C hΘ).code
      (Ideal.Quotient.mk _ (Poly.mono C (f v))) :=
  Presentation.definableFn_code_map (P := Poly.pres _) (.code_mono hf)

/-- Whether a number names an element of `unitMonomials` is a `Σ⁰₁` condition. -/
private lemma definable_mem_unitMonomials (hΘ : Θ ∈ 𝔐.sets) (hB : 𝔐.DefinablePred (𝚺⁰ 1) B) :
    𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ (quotientPres C hΘ).val x ∈ unitMonomials C Θ B := by
  have h : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ ∃ n, VarsIn B n ∧
      (quotientPres C hΘ).code (Ideal.Quotient.mk _ (Poly.mono C n)) =
        (quotientPres C hΘ).code ((quotientPres C hΘ).val x) :=
    .exs one_pos (.and (.varsIn hB (.var 0))
      (.eq_fn one_pos (code_mk_mono hΘ (.var 0)) (.code_val (.var 1))))
  exact h.of_iff fun v ↦ exists_congr fun n ↦ and_congr_right fun _ ↦
    (Presentation.code_injective _).eq_iff

/-- In the ring of fractions, `0 ≠ 1`, because the monomial `1` does not vanish. -/
private lemma nontrivial_localization (hB : ∀ k m, ⟪k, m⟫ ∈ Θ → ¬B k) :
    Nontrivial (Localization (unitMonomials C Θ B)) := by
  refine ⟨⟨.mk 1 1, .mk 0 1, fun h ↦ ?_⟩⟩
  rw [Presentation.mk_eq_mk_iff (unitMonomials_le hB), mul_zero, OneMemClass.coe_one, one_mul,
    ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, ← Poly.mono_zero] at h
  exact Vanishes.not_zero (h 0 (by rw [Poly.coeff_mono_self]; exact one_ne_zero))

/-- Let `y` be a multiplicative map from the monomials to a ring, and `I` a radical ideal that does
not contain `1`. If `I` contains `y d` for a power `d` of `xₖ`, then it contains `y xₖ`.

The proof is by induction on `d`. Let `d = xₖ j`, where `j` is a smaller power of `xₖ`. If `j = 1`,
then `d = xₖ`. Otherwise `j = xₖ l` for some `l`, so the square of `y j` is `y l · y d`, which is in
`I`. As `I` is radical, it contains `y j`, and the induction hypothesis applies to `j`. -/
private lemma mem_of_isPow {R : RingCode 𝔐} {I : Ideal R.Elem} (hI : RingCode.IsCoded I)
    (hne : I ≠ ⊤) (hrad : I.IsRadical) {y : 𝔐.N → R.Elem}
    (hy : Model.DefinableFn (k := 1) fun v ↦ (y (v 0)).code) (hy0 : y 0 = 1)
    (hymul : ∀ n m, y n * y m = y (mulIdx n m)) {k d : 𝔐.N} (hd : IsPow k d) (h : y d ∈ I) :
    y (varIdx k) ∈ I := by
  have : 𝔐.DefinablePred (𝚺⁰ 1) fun n ↦ y n ∈ I := .mem_ideal hI one_pos hy
  have : 𝔐.DefinablePred (𝚷⁰ 1) fun n ↦ y n ∈ I := .mem_ideal hI one_pos hy
  refine RCA₀.strong_induction (P := fun d ↦ IsPow k d ∧ y d ∈ I → y (varIdx k) ∈ I)
    (fun d ih ⟨hd, h⟩ ↦ ?_) d (by rm_definability) ⟨hd, h⟩
  rcases hd.eq_zero_or with rfl | ⟨j, hj, hpow, rfl⟩
  · exact absurd ((Ideal.eq_top_iff_one I).2 (hy0 ▸ h)) hne
  rcases hpow.eq_zero_or with rfl | ⟨l, -, -, hl⟩
  · rwa [mulIdx_comm, zero_mulIdx] at h
  refine ih j hj ⟨hpow, hrad ⟨2, ?_⟩⟩
  have : y j ^ 2 = y l * y (mulIdx (varIdx k) j) := by
    rw [pow_two]
    nth_rewrite 1 [hl]
    rw [← hymul, ← hymul]
    ring
  rw [this]
  exact I.mul_mem_left _ h

/-- **[Simpson2009], Theorem IV.6.4**, (3) → (1) (Friedman, Simpson and Smith): if every countable
commutative ring has a radical ideal that does not contain `1`, then `Σ⁰₁` separation holds.

Let `A` and `B` be disjoint `Σ⁰₁` properties. Take the polynomials over the integers in variables
`x₀, x₁, …`, make a power of `xₖ` equal to `0` if `A k`, and make `xₖ` invertible if `B k`. Equality
in this ring must be decidable. So a power of `xₖ` is made `0` only if its index, the number that
codes it, is greater than a witness `m` for `A k`. Then only finitely many `k` and `m` have to be
checked for each monomial.

A radical ideal that does not contain `1` contains `xₖ` if `A k`, because it contains a power of
`xₖ` (`mem_of_isPow`). It does not contain `xₖ` if `B k`, because `xₖ` is invertible. So the `k`
with `xₖ` in the ideal separate `A` from `B`. -/
theorem RCA₀.sigma01Sep_of_radicalIdeal (h : RadicalIdeal 𝔐) : Sigma01Sep 𝔐 := by
  intro A B hA hB hAB
  obtain ⟨Θ, hΘ, hAΘ⟩ := RCA₀.exists_set_proj hA
  have hΘB (k m : 𝔐.N) (hk : ⟪k, m⟫ ∈ Θ) : ¬B k := hAB k ((hAΘ k).2 ⟨m, hk⟩)
  have hP : (quotientPres (intRing 𝔐) hΘ).HasRingOps := Poly.hasRingOps.map
  have := nontrivial_localization (C := intRing 𝔐) hΘB
  obtain ⟨R, e, he⟩ := (Presentation.hasRingOps_localization (hP := hP)
    (hS := unitMonomials_le hΘB) (hdef := definable_mem_unitMonomials hΘ hB)).exists_ringCode
  obtain ⟨I, hI, hne, hrad⟩ := h R
  -- the image in `R` of the monomial with index `n`; it is a multiplicative function of `n`
  let y (n : 𝔐.N) : R.Elem := e (.mk (Ideal.Quotient.mk _ (Poly.mono _ n)) 1)
  have hy : Model.DefinableFn (k := 1) fun v ↦ (y (v 0)).code := by
    simp only [y, he]
    exact Presentation.definableFn_code_mk (code_mk_mono hΘ (.var 0)) (.const _)
  have hymul (n m : 𝔐.N) : y n * y m = y (mulIdx n m) := by
    rw [← map_mul, Localization.mk_mul, one_mul, ← map_mul, Poly.mono_mul_mono]
  have hy0 : y 0 = 1 := by
    simp only [y, Poly.mono_zero, map_one, Localization.mk_one]
  have : 𝔐.DefinablePred (𝚺⁰ 1) fun n ↦ y n ∈ I := .mem_ideal hI one_pos hy
  have : 𝔐.DefinablePred (𝚷⁰ 1) fun n ↦ y n ∈ I := .mem_ideal hI one_pos hy
  refine ⟨{k | y (varIdx k) ∈ I}, RCA₀.setOf_mem, fun k hk ↦ ?_, fun k hk hkI ↦ ?_⟩
  · -- if `A k`, a power `d` of `xₖ` is `0`
    obtain ⟨m, hm⟩ := (hAΘ k).1 hk
    obtain ⟨d, hmd, hd⟩ := exists_isPow_ge k (m + 1)
    refine mem_of_isPow hI hne hrad hy hy0 hymul hd ?_
    have : Ideal.Quotient.mk (vanishingIdeal (intRing 𝔐) Θ) (Poly.mono _ d) = 0 := by
      refine Ideal.Quotient.eq_zero_iff_mem.2 fun i hi ↦ ?_
      obtain rfl : i = d := by
        by_contra h
        exact hi (Poly.coeff_mono_of_ne h)
      exact ⟨k, i, m, succ_le_iff_lt.1 hmd, hm, hd, dvd_rfl⟩
    simp only [y, this, Localization.mk_zero, map_zero]
    exact I.zero_mem
  · -- if `B k`, `xₖ` is invertible
    exact hne (I.eq_top_of_isUnit_mem hkI
      ((Presentation.isUnit_mk (S := unitMonomials (intRing 𝔐) Θ B)
        ⟨_, varsIn_varIdx.2 hk, rfl⟩ 1).map e))

/-- Over `RCA₀`, the existence of radical ideals in countable commutative rings is equivalent to
weak König's lemma ([Simpson2009], Theorem IV.6.4, (1) ↔ (3)). -/
theorem RCA₀.radicalIdeal_iff_wkl : RadicalIdeal 𝔐 ↔ WKL 𝔐 := by
  refine ⟨fun h ↦ wkl_iff_sigma01Sep.2 (sigma01Sep_of_radicalIdeal h), fun h R ↦ ?_⟩
  have : WKL₀ 𝔐 := (wkl₀_iff_of_rca₀ 𝔐).2 h
  obtain ⟨I, hI, hprime⟩ := WKL₀.primeIdeal R
  exact ⟨I, hI, hprime.ne_top, hprime.isRadical⟩

/-- Over `RCA₀`, the existence of prime ideals in countable commutative rings is equivalent to weak
König's lemma ([Simpson2009], Theorem IV.6.4, (1) ↔ (2)). -/
theorem RCA₀.primeIdeal_iff_wkl : PrimeIdeal 𝔐 ↔ WKL 𝔐 := by
  refine ⟨fun h ↦ radicalIdeal_iff_wkl.1 fun R ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨I, hI, hprime⟩ := h R
    exact ⟨I, hI, hprime.ne_top, hprime.isRadical⟩
  · have : WKL₀ 𝔐 := (wkl₀_iff_of_rca₀ 𝔐).2 h
    exact WKL₀.primeIdeal

end Reversal

/-- `WKL₀` is `RCA₀` plus the existence of prime ideals in countable commutative rings
([Simpson2009], Theorem IV.6.4). -/
theorem wkl₀_iff_primeIdeal (𝔐 : Model.{u}) :
    WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, PrimeIdeal 𝔐 :=
  ⟨fun _ ↦ ⟨inferInstance, WKL₀.primeIdeal⟩,
    fun ⟨_, h⟩ ↦ (wkl₀_iff_of_rca₀ 𝔐).2 (RCA₀.primeIdeal_iff_wkl.1 h)⟩

end ReverseMath
