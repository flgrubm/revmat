module

public import ReverseMath.Model.DefinableFn
public import ReverseMath.Theories.RCA0Star
import Mathlib.Tactic.Ring

/-!
# Prime numbers in models of `RCA₀*`

In a model of [`RCA₀*`](##ReverseMath.RCA₀Star), and so in every model of
[`RCA₀`](##ReverseMath.RCA₀), prime numbers have their usual description by divisors, they form a
set, and every number greater than `1` has a prime divisor. The numbers of the model may be
nonstandard, so these facts do not follow from those about `ℕ` and have to be proved in the model.
The proofs are Euclid's. They take the least number with a property that is defined by a bounded
formula (each number quantifier ranges only over the numbers below some bound), and so need only
bounded (`Σ⁰₀`) induction.

`Prime` is Mathlib's notion for the semiring of numbers of the model: `p` is prime if it is neither
`0` nor a unit, and divides a product only if it divides one of the factors. The only unit here is
`1`.

## Main results

* `RCA₀Star.prime_iff`: `p` is prime iff `p > 1` and its only divisors are `1` and `p`. Divisors of
  `p` are at most `p`, so this is a bounded formula.
* `RCA₀Star.setOf_prime_mem`, `Model.Definable.prime`: the prime numbers form a set of the model,
  and so it is decidable whether a number is prime.
* `RCA₀Star.exists_prime_dvd`: every number greater than `1` has a prime divisor.

## See also

* [`Principles.InfinitelyManyPrimes`](##ReverseMath.Principles.InfinitelyManyPrimes): there are
  infinitely many primes.
* [`Algebra.Monomial`](##ReverseMath.Algebra.Monomial): numbers as monomials, with the primes as
  variables.

## References

* [Simpson2009], §II.2 and §X.4
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀Star 𝔐] {k : ℕ}

namespace RCA₀Star

/-! ### Prime numbers -/

/-- Divisibility is a bounded relation. -/
lemma definableRel_dvd : 𝔐.DefinableRel (𝚺⁰ 0) fun x y ↦ x ∣ y :=
  .of_firstOrder (by definability)

private lemma isPrime_iff {p : 𝔐.N} : IsPrime p ↔ 1 < p ∧ ∀ b ≤ p, b ∣ p → b = 1 ∨ b = p := Iff.rfl

/-- If `p` divides `a b` and has no divisors besides `1` and `p`, it divides `a` or `b`. Let `c` be
the least positive number such that `p` divides `c b`. Then `c` divides both `p` and `a`. If
`c = 1`, then `p` divides `b`, and if `c = p`, then `p` divides `a`. -/
private lemma dvd_or_dvd_of_dvd_mul {p a b : 𝔐.N} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hdvd := definableRel_dvd (𝔐 := 𝔐)
  obtain ⟨c, ⟨hc, hcb⟩, hmin⟩ := least_number (P := fun c ↦ 0 < c ∧ p ∣ c * b) (a := p)
    ⟨_root_.zero_lt_one.trans hp.1, dvd_mul_right p b⟩
  -- `c` divides every `x` such that `p` divides `x b`
  have key (x : 𝔐.N) (hx : p ∣ x * b) : c ∣ x := by
    rw [← mod_eq_zero_iff_dvd]
    by_contra hr
    refine hmin (x % c) (mod_lt x hc) ⟨pos_iff_ne_zero.2 hr, ?_⟩
    have hx' : p ∣ c * b * (x / c) + x % c * b := by
      have : c * b * (x / c) + x % c * b = (c * (x / c) + x % c) * b := by ring
      rwa [this, div_add_mod]
    rwa [← mod_eq_zero_iff_dvd, mod_add_remove_left_of_dvd (hcb.mul_right _)
      (_root_.zero_lt_one.trans hp.1), mod_eq_zero_iff_dvd] at hx'
  rcases hp.2 c (le_of_dvd (_root_.zero_lt_one.trans hp.1) (key p (dvd_mul_right p b)))
    (key p (dvd_mul_right p b)) with rfl | rfl
  · exact .inr (by simpa using hcb)
  · exact .inl (key a h)

/-- A number is prime iff it is greater than `1` and divisible only by `1` and itself. -/
theorem prime_iff {p : 𝔐.N} : Prime p ↔ 1 < p ∧ ∀ b ≤ p, b ∣ p → b = 1 ∨ b = p := by
  refine ⟨fun hp ↦ ⟨?_, fun b _ hb ↦ eq_one_or_eq_of_dvd_of_prime hp hb⟩, fun hp ↦
    ⟨(_root_.zero_lt_one.trans hp.1).ne', fun h ↦ hp.1.ne' (unit_iff_eq_one.1 h),
      fun a b h ↦ dvd_or_dvd_of_dvd_mul hp h⟩⟩
  exact lt_of_le_of_ne (pos_iff_one_le.1 (pos_iff_ne_zero.2 hp.ne_zero)) fun h ↦
    hp.not_isUnit (unit_iff_eq_one.2 h.symm)

/-- The set of prime numbers is a set of the model: by `RCA₀Star.prime_iff`, a bounded formula
defines it. -/
theorem setOf_prime_mem : {p : 𝔐.N | Prime p} ∈ 𝔐.sets := by
  have hdvd := definableRel_dvd (𝔐 := 𝔐)
  simp only [prime_iff]
  exact setOf_mem

/-- It is decidable whether a number is prime. -/
@[rm_definability] lemma _root_.ReverseMath.Model.Definable.prime {c : FormulaClass}
    (hc : c.ContainsDelta01) {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : Model.DefinableFn f) :
    𝔐.Definable c fun v ↦ Prime (f v) :=
  (Model.Definable.mem_fn setOf_prime_mem hc hf).of_iff fun _ ↦ Iff.rfl

/-- Every number greater than `1` has a prime divisor, namely its least divisor greater than `1`. -/
theorem exists_prime_dvd {n : 𝔐.N} (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  have hdvd := definableRel_dvd (𝔐 := 𝔐)
  obtain ⟨p, ⟨hp, hpn⟩, hmin⟩ := least_number (P := fun p ↦ 1 < p ∧ p ∣ n) (a := n) ⟨hn, dvd_rfl⟩
  refine ⟨p, prime_iff.2 ⟨hp, fun b hb hbp ↦ ?_⟩, hpn⟩
  by_contra! h
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact (_root_.zero_lt_one.trans hp).ne' (zero_dvd_iff.1 hbp)
  exact hmin b (lt_of_le_of_ne hb h.2)
    ⟨lt_of_le_of_ne (pos_iff_one_le.1 (pos_iff_ne_zero.2 hb0)) h.1.symm, hbp.trans hpn⟩

end RCA₀Star

end ReverseMath
