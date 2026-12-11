module

public import ReverseMath.Numbers.Prime
public import ReverseMath.Principles.Trees
import Mathlib.Tactic.Positivity

/-!
# `RCA₀*` proves that there are infinitely many primes

The system [`RCA₀*`](##ReverseMath.RCA₀Star) is `RCA₀` with `Σ⁰₁` induction weakened to bounded
(`Σ⁰₀`) induction, together with the axiom that `2ˣ` exists for every `x` ([SimpsonSmith1986];
[Simpson2009], Definition X.4.1). Bounded induction is induction for formulas in which every number
quantifier ranges only over the numbers below some bound. This file proves in `RCA₀*` that there are
infinitely many primes.

Euclid's proof takes a positive number `N` that is divisible by all of `1, …, n`, for example `n!`.
Every prime divisor of `N + 1` is then greater than `n`. That such an `N` exists is proved by
induction on `n`. The statement "there is an `N`" gives no bound for `N`. It is `Σ⁰₁`, so `RCA₀` can
prove it by induction. In `RCA₀*` the number `N` needs a bound that is known in advance. Since
`n! ≤ 2^(n²)`, exponentiation provides one, and the induction becomes bounded.

Does bounded induction alone, without exponentiation, prove that there are infinitely many primes?
[ParisWilkieWoods1988] ask this question, and as far as is known it is still open. They show that
bounded induction suffices together with a weak form of the pigeonhole principle for bounded
formulas. This form holds if `x^(log x)` exists for every `x`, which is less than exponentiation.

## Main results

* `RCA₀Star.exists_prime_gt`: for every `n` there is a prime `p > n`.
* `RCA₀Star.isInfinite_setOf_prime`: the set of primes is infinite. It is a set of the model
  ([`RCA₀Star.setOf_prime_mem`](##ReverseMath.RCA₀Star.setOf_prime_mem)).

## Implementation notes

`Prime` is Mathlib's notion for the semiring of numbers of the model: `p` is prime if it is neither
`0` nor a unit, and divides a product only if it divides one of the factors. By
[`RCA₀Star.prime_iff`](##ReverseMath.RCA₀Star.prime_iff), `p` is prime iff `p > 1` and its only
divisors are `1` and `p`.

The graph of `2ˣ` is Foundation's bounded formula `Exponential x y`, read "`y = 2ˣ`".

## See also

* [`Numbers.Prime`](##ReverseMath.Numbers.Prime): prime numbers and prime divisors in `RCA₀*`.
* [`Theories.RCA0Star`](##ReverseMath.Theories.RCA0Star): the system `RCA₀*`.
* [`Principles.IncreasingEnumeration`](##ReverseMath.Principles.IncreasingEnumeration): a theorem
  that `RCA₀*` does not prove.

## References

* [ParisWilkieWoods1988]
* [Simpson2009], §X.4
* [SimpsonSmith1986]
-/

public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀Star 𝔐]

namespace RCA₀Star

/-- Some positive number is divisible by all of `1, …, n`.

Proof: let `B = 2^(n²)`. By induction on `k ≤ n`, some `N ≤ 2^(n k)` with `0 < N` is divisible by
`1, …, k`. For `k + 1` take `N (k + 1) ≤ 2^(n k) · 2ⁿ`. All numbers in the induction statement are
at most `B`, so bounded induction suffices. -/
private lemma exists_pos_forall_dvd (n : 𝔐.N) : ∃ N : 𝔐.N, 0 < N ∧ ∀ i ≤ n, 0 < i → i ∣ N := by
  have hdvd := definableRel_dvd (𝔐 := 𝔐)
  have hexp : 𝔐.DefinableRel (𝚺⁰ 0) fun x y ↦ Exponential x y := .of_firstOrder (by definability)
  obtain ⟨B, hB⟩ := exp_total (n * n)
  obtain ⟨E, hE⟩ := exp_total n
  have key : ∀ k, k ≤ n → ∃ e ≤ B, Exponential (n * k) e ∧
      ∃ N ≤ e, 0 < N ∧ ∀ i ≤ k, 0 < i → i ∣ N := by
    intro k
    refine induction (P := fun k ↦ k ≤ n → ∃ e ≤ B, Exponential (n * k) e ∧
      ∃ N ≤ e, 0 < N ∧ ∀ i ≤ k, 0 < i → i ∣ N) (fun _ ↦ ?_) (fun k ih hk ↦ ?_) k
    · exact ⟨1, pos_iff_one_le.1 hB.range_pos, by simp, 1, le_rfl, _root_.zero_lt_one,
        fun i hi hi' ↦ absurd hi hi'.not_ge⟩
    · obtain ⟨e, -, he, N, hNe, hN, h⟩ := ih (le_self_add.trans hk)
      have he' : Exponential (n * (k + 1)) (e * E) := by
        simpa only [mul_add, mul_one] using he.add_mul hE
      refine ⟨e * E, Exponential.monotone_le he' hB (mul_le_mul_right hk n), he', N * (k + 1),
        mul_le_mul' hNe (hk.trans hE.lt.le), by positivity, fun i hi hi' ↦ ?_⟩
      rcases hi.eq_or_lt with rfl | hi
      · exact dvd_mul_left _ _
      · exact (h i (lt_succ_iff_le.1 hi) hi').mul_right _
  obtain ⟨-, -, -, N, -, hN, h⟩ := key n le_rfl
  exact ⟨N, hN, h⟩

/-- **`RCA₀*` proves that there are infinitely many primes**: for every `n` there is a prime greater
than `n`.

Proof: let `N > 0` be divisible by all of `1, …, n`. A prime divisor `p` of `N + 1` is greater than
`n`, because otherwise `p` divides both `N` and `N + 1`. -/
theorem exists_prime_gt (n : 𝔐.N) : ∃ p, n < p ∧ Prime p := by
  obtain ⟨N, hN, hdvd⟩ := exists_pos_forall_dvd n
  obtain ⟨p, hp, hpN⟩ := exists_prime_dvd (n := N + 1) (lt_add_of_pos_left 1 hN)
  refine ⟨p, lt_of_not_ge fun hpn ↦ ?_, hp⟩
  have hpos : 0 < p := pos_iff_ne_zero.2 hp.ne_zero
  rw [← mod_eq_zero_iff_dvd, mod_add_remove_left_of_dvd (hdvd p hpn hpos) hpos,
    mod_eq_zero_iff_dvd] at hpN
  exact hp.not_isUnit (isUnit_of_dvd_one hpN)

/-- The set of primes is infinite, in every model of `RCA₀*`. By
[`RCA₀Star.setOf_prime_mem`](##ReverseMath.RCA₀Star.setOf_prime_mem) it is a set of the model. -/
theorem isInfinite_setOf_prime : IsInfinite {p : 𝔐.N | Prime p} := fun n ↦
  let ⟨p, hnp, hp⟩ := exists_prime_gt n
  ⟨p, hp, hnp⟩

end RCA₀Star

end ReverseMath
