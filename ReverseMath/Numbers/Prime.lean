module

public import ReverseMath.RCA0.Functions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Prime numbers in models of `RCA₀`

In a model of [`RCA₀`](##ReverseMath.RCA₀), every number greater than `1` has a prime factor, and
there are arbitrarily large primes. The numbers of the model may be nonstandard, so these facts do
not follow from those about `ℕ` and have to be proved in the model. The proofs are Euclid's, with
`Σ⁰₁` induction.

`Prime` is Mathlib's notion for the semiring of numbers of the model: `p` is prime if it is neither
`0` nor a unit, and divides a product only if it divides one of the factors.

## Main results

* `RCA₀.prime_iff`: `p` is prime iff `p > 1` and its only divisors are `1` and `p`. Divisors of `p`
  are at most `p`, so the model can decide whether a number is prime (`Model.Definable.prime`).
* `RCA₀.exists_prime_dvd`: every number greater than `1` has a prime factor.
* `RCA₀.exists_prime_gt`: there are arbitrarily large primes.

## See also

* [`Algebra.Monomial`](##ReverseMath.Algebra.Monomial): numbers as monomials, with the primes as
  variables.

## References

* [Simpson2009], §II.2
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {k : ℕ}

namespace RCA₀

/-! ### Prime numbers -/

private lemma isPrime_iff {p : 𝔐.N} : IsPrime p ↔ 1 < p ∧ ∀ b ≤ p, b ∣ p → b = 1 ∨ b = p := Iff.rfl

/-- If `p` divides `a b` and has no divisors besides `1` and `p`, it divides `a` or `b`. Let `c` be
the least positive number such that `p` divides `c b`. Then `c` divides both `p` and `a`. If
`c = 1`, then `p` divides `b`, and if `c = p`, then `p` divides `a`. -/
private lemma dvd_or_dvd_of_dvd_mul {p a b : 𝔐.N} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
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

/-- It is decidable whether a number is prime. -/
@[rm_definability] lemma _root_.ReverseMath.Model.Definable.prime {c : FormulaClass}
    (hc : c.ContainsDelta01) {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : Model.DefinableFn f) :
    𝔐.Definable c fun v ↦ Prime (f v) :=
  (Model.Definable.mem_fn (X := {p | Prime p}) (by
    simp only [prime_iff]
    exact setOf_mem) hc hf).of_iff fun _ ↦ Iff.rfl

/-- Every number greater than `1` has a prime divisor, namely its least divisor greater than `1`. -/
theorem exists_prime_dvd {n : 𝔐.N} (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  obtain ⟨p, ⟨hp, hpn⟩, hmin⟩ := least_number (P := fun p ↦ 1 < p ∧ p ∣ n) (a := n) ⟨hn, dvd_rfl⟩
  refine ⟨p, prime_iff.2 ⟨hp, fun b hb hbp ↦ ?_⟩, hpn⟩
  by_contra! h
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact (_root_.zero_lt_one.trans hp).ne' (zero_dvd_iff.1 hbp)
  exact hmin b (lt_of_le_of_ne hb h.2)
    ⟨lt_of_le_of_ne (pos_iff_one_le.1 (pos_iff_ne_zero.2 hb0)) h.1.symm, hbp.trans hpn⟩

/-- For every `n` there is a prime greater than `n`. Take a positive `M` that is divisible by all
numbers from `1` to `n`, which exists by induction on `n`. Then every prime divisor of `M + 1` is
greater than `n`. -/
theorem exists_prime_gt (n : 𝔐.N) : ∃ p, n < p ∧ Prime p := by
  obtain ⟨M, hM, hdvd⟩ : ∃ M, 0 < M ∧ ∀ i ≤ n, 0 < i → i ∣ M := by
    refine induction (P := fun n ↦ ∃ M, 0 < M ∧ ∀ i ≤ n, 0 < i → i ∣ M)
      ⟨1, _root_.zero_lt_one, fun i hi hi' ↦ absurd hi hi'.not_ge⟩ (fun n ⟨M, hM, h⟩ ↦ ?_) n
    refine ⟨M * (n + 1), by positivity, fun i hi hi' ↦ ?_⟩
    rcases hi.eq_or_lt with rfl | hi
    · exact dvd_mul_left _ _
    · exact (h i (lt_succ_iff_le.1 hi) hi').mul_right _
  obtain ⟨p, hp, hpM⟩ := exists_prime_dvd (n := M + 1) (lt_add_of_pos_left 1 hM)
  refine ⟨p, lt_of_not_ge fun hpn ↦ ?_, hp⟩
  have h := hdvd p hpn (pos_iff_ne_zero.2 hp.ne_zero)
  rw [← mod_eq_zero_iff_dvd, mod_add_remove_left_of_dvd h (pos_iff_ne_zero.2 hp.ne_zero),
    mod_eq_zero_iff_dvd] at hpM
  exact hp.not_isUnit (isUnit_of_dvd_one hpM)

end RCA₀

end ReverseMath
