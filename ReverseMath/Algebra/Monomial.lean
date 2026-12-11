module

public import ReverseMath.Numbers.Prime
public import ReverseMath.RCA0.Functions
import ReverseMath.Principles.InfinitelyManyPrimes
import ReverseMath.RCA0.Finite
import Mathlib.Tactic.Ring

/-!
# Monomials in countably many variables

A monomial such as `x₀² x₃` is a finite product of variables `x₀, x₁, x₂, …`. Reversals about rings
and fields use polynomials in these variables
([`Algebra.Polynomial`](##ReverseMath.Algebra.Polynomial)), so the monomials must be coded by the
numbers of a model of [`RCA₀`](##ReverseMath.RCA₀), and their multiplication must be definable.

The coding uses prime numbers. Infinitely many primes `p₀ < p₁ < …` serve as the variables, and a
monomial is the product of the primes of its variables. For example, if `p₀ = 2` and `p₃ = 7`, then
the monomial `x₀² x₃` is the number `2² · 7 = 28`. So the product of two monomials is the product of
the two numbers, and by the unique factorization into primes, different monomials are different
numbers.

The coefficients of a polynomial are indexed by all numbers, including `0`, while monomials are
positive numbers. So the *index* of a monomial is the number minus `1`: the monomial with index `i`
is the number `i + 1`. In the example, the index is `27`, and the monomial `1` always has the index
`0`. Docstrings often say "the monomial `i`" for the monomial with index `i`. Monomials are compared
by their indices.

Not every prime has to be one of the `pₖ`. The other primes are further variables that the
constructions do not use.

## Main definitions

* `mulIdx i j`: the index of the product of the monomials with the indices `i` and `j`, so
  `mulIdx i j + 1 = (i + 1) (j + 1)`.
* `varIdx k`: the index of the variable `xₖ`, so `pₖ = varIdx k + 1`.
* `VarsIn A i`: all variables `xₖ` of the monomial with index `i` have the property `A`, and no
  other primes divide it.
* `IsPow k i`: the monomial with index `i` is a power of `xₖ`.
* `IsParity B N s`: for the monomials `n ≤ N`, the finite set `s` says whether the number of
  variables with the property `B` in `n`, counted with multiplicity, is odd.

## Main results

* `eq_of_mulIdx_eq`: if `i ≤ I`, `j ≤ J`, and `i j` and `I J` are the same monomial, then `i = I`
  and `j = J`. So the product of the greatest monomials of two polynomials cannot cancel.
* `varsIn_mulIdx`: `VarsIn A` holds for a product iff it holds for both factors.
* `Model.Definable.varsIn`: if `A` is `Σ⁰₁`, so is `VarsIn A`.
* `exists_isParity`: for every bound `N` and every `Σ⁰₁` property `B` there is a parity set.

## See also

* [`Numbers.Prime`](##ReverseMath.Numbers.Prime): prime numbers in models of `RCA₀*`, and so
  of `RCA₀`.
* [`Principles.InfinitelyManyPrimes`](##ReverseMath.Principles.InfinitelyManyPrimes): there are
  infinitely many primes.

## References

* [Simpson2009], §§III.5, IV.4, IV.6
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {k : ℕ}

/-- The index of the product of the monomials with indices `i` and `j`. The monomial with index `i`
is the number `i + 1`, so this is `(i + 1) (j + 1) - 1`. -/
def mulIdx (i j : 𝔐.N) : 𝔐.N := i * j + i + j

omit [RCA₀ 𝔐] in
/-- The index of the product of two monomials is definable. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.mulIdx {f g : (Fin k → 𝔐.N) → 𝔐.N}
    (hf : Model.DefinableFn f) (hg : Model.DefinableFn g) :
    Model.DefinableFn fun v ↦ ReverseMath.mulIdx (f v) (g v) := by
  unfold ReverseMath.mulIdx
  rm_definability

/-- The monomial with index `mulIdx i j` is the product of the monomials with indices `i`, `j`. -/
lemma mulIdx_add_one (i j : 𝔐.N) : mulIdx i j + 1 = (i + 1) * (j + 1) := by
  unfold mulIdx
  ring

/-- The product of monomials is commutative. -/
lemma mulIdx_comm (i j : 𝔐.N) : mulIdx i j = mulIdx j i := by
  unfold mulIdx
  ring

/-- The product of monomials is associative. -/
lemma mulIdx_assoc (i j l : 𝔐.N) : mulIdx (mulIdx i j) l = mulIdx i (mulIdx j l) := by
  unfold mulIdx
  ring

/-- The monomial with index `0` is `1`, so multiplication by it changes nothing. -/
@[simp] lemma zero_mulIdx (i : 𝔐.N) : mulIdx 0 i = i := by simp [mulIdx]

/-- The product of monomials is monotone in both factors. -/
lemma mulIdx_le {i i' j j' : 𝔐.N} (hi : i ≤ i') (hj : j ≤ j') : mulIdx i j ≤ mulIdx i' j' :=
  add_le_add (add_le_add (mul_le_mul' hi hj) hi) hj

/-- The product of monomials is strictly monotone in the first factor. -/
lemma mulIdx_lt {i i' j j' : 𝔐.N} (hi : i < i') (hj : j ≤ j') : mulIdx i j < mulIdx i' j' :=
  add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (mul_le_mul' hi.le hj) hi) hj

/-- The product of monomials is strictly monotone in the second factor. -/
lemma mulIdx_lt' {i i' j j' : 𝔐.N} (hi : i ≤ i') (hj : j < j') : mulIdx i j < mulIdx i' j' := by
  rw [mulIdx_comm i, mulIdx_comm i']
  exact mulIdx_lt hj hi

/-- If `i ≤ I`, `j ≤ J`, and the products `i j` and `I J` are the same monomial, then `i = I` and
`j = J`. -/
lemma eq_of_mulIdx_eq {i j I J : 𝔐.N} (hi : i ≤ I) (hj : j ≤ J) (h : mulIdx i j = mulIdx I J) :
    i = I ∧ j = J := by
  refine ⟨hi.eq_of_not_lt fun hlt ↦ (mulIdx_lt hlt hj).ne h, hj.eq_of_not_lt fun hlt ↦ ?_⟩
  rw [mulIdx_comm i, mulIdx_comm I] at h
  exact (mulIdx_lt hlt hi).ne h

/-- A common factor of two products of monomials can be cancelled. -/
lemma mulIdx_left_cancel {i j J : 𝔐.N} (h : mulIdx i j = mulIdx i J) : j = J := by
  rcases le_total j J with hj | hj
  · exact (eq_of_mulIdx_eq le_rfl hj h).2
  · exact (eq_of_mulIdx_eq le_rfl hj h.symm).2.symm

/-- The monomial `i` divides the monomial `n` iff `n` is a product `i j`. -/
lemma add_one_dvd_iff {i n : 𝔐.N} : i + 1 ∣ n + 1 ↔ ∃ j, n = mulIdx i j := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨j + 1, by rw [hj, mulIdx_add_one]⟩⟩
  obtain ⟨j, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.2 (show c ≠ 0 by
    rintro rfl
    simp at hc))
  exact ⟨j, add_right_cancel (b := 1) (by rw [hc, mulIdx_add_one])⟩

/-! ### Variables

The variable `xₖ` is the monomial with index `varIdx k`, which is a prime number. -/

/-- There is a strictly increasing function of the model such that `i + 1` is prime for all its
values `i`. Not every such `i` has to be a value. -/
lemma exists_varIdx : ∃ f ∈ 𝔐.funs, StrictMono f ∧ ∀ k, Prime (f k + 1) := by
  obtain ⟨f, hf, hmono, h⟩ := RCA₀.exists_strictMono_mem (𝔐 := 𝔐)
    (W := {x | Prime (π₂ x + 1)}) RCA₀.setOf_mem fun k s ↦ by
      obtain ⟨p, hp, hp'⟩ := RCA₀Star.exists_prime_gt (s + 1)
      obtain ⟨n, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.2 hp'.ne_zero)
      exact ⟨n, lt_of_add_lt_add_right hp, by simpa using hp'⟩
  exact ⟨f, hf, hmono, fun k ↦ by simpa using h k⟩

/-- The index of the variable `xₖ`. The variable itself is the number `varIdx k + 1`, which is
prime. Different variables have different indices. -/
noncomputable def varIdx : 𝔐.N → 𝔐.N := exists_varIdx.choose

/-- The index of the variable `xₖ` is definable from `k`. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.varIdx {f : (Fin k → 𝔐.N) → 𝔐.N}
    (hf : Model.DefinableFn f) : Model.DefinableFn fun v ↦ ReverseMath.varIdx (f v) :=
  (Model.DefinableFn.of_mem_funs exists_varIdx.choose_spec.1).comp₁ hf

/-- The indices of the variables `x₀, x₁, …` are strictly increasing. So different variables have
different indices. -/
lemma varIdx_strictMono : StrictMono (varIdx (𝔐 := 𝔐)) := exists_varIdx.choose_spec.2.1

/-- The number of a variable is prime. -/
lemma prime_varIdx (k : 𝔐.N) : Prime (varIdx k + 1) := exists_varIdx.choose_spec.2.2 k

/-- A variable is not the monomial `1`. -/
lemma varIdx_pos (k : 𝔐.N) : 0 < varIdx k :=
  pos_iff_ne_zero.2 fun h0 ↦ (prime_varIdx k).not_isUnit (unit_iff_eq_one.2 (by simp [h0]))

/-- The index of the variable `xₖ` is at least `k`. -/
lemma le_varIdx (k : 𝔐.N) : k ≤ varIdx k :=
  RCA₀.induction (P := fun k ↦ k ≤ varIdx k) zero_le
    (fun k hk ↦ succ_le_iff_lt.2 (hk.trans_lt (varIdx_strictMono (lt_add_one k)))) k

/-- All variables of the monomial `i` have the property `A`: every prime divisor of `i + 1` is the
number of a variable `xₖ` with `A k`. -/
def VarsIn (A : 𝔐.N → Prop) (i : 𝔐.N) : Prop :=
  ∀ q < i + 1, Prime (q + 1) → q + 1 ∣ i + 1 → ∃ k, varIdx k = q ∧ A k

variable {A B : 𝔐.N → Prop} {i j n : 𝔐.N}

/-- The bound `q < i + 1` in the definition of `VarsIn` can be omitted. It is there to make the
condition `Σ⁰₁` (`Model.Definable.varsIn`). -/
lemma varsIn_iff : VarsIn A i ↔ ∀ q, Prime (q + 1) → q + 1 ∣ i + 1 → ∃ k, varIdx k = q ∧ A k :=
  ⟨fun h q hq hqi ↦ h q (succ_le_iff_lt.1 (le_of_dvd (by simp) hqi)) hq hqi,
    fun h q _ ↦ h q⟩

/-- The monomial `1` has no variables. -/
@[simp] lemma varsIn_zero : VarsIn A 0 :=
  varsIn_iff.2 fun _ hq h ↦ absurd (isUnit_of_dvd_one (by simpa using h)) hq.not_isUnit

/-- All variables of a product have the property `A` iff all variables of both factors have it. -/
lemma varsIn_mulIdx : VarsIn A (mulIdx i j) ↔ VarsIn A i ∧ VarsIn A j := by
  simp only [varsIn_iff, mulIdx_add_one]
  refine ⟨fun h ↦ ⟨fun q hq hqi ↦ h q hq (hqi.mul_right _), fun q hq hqj ↦
    h q hq (hqj.mul_left _)⟩, fun h q hq hqij ↦ ?_⟩
  exact (hq.dvd_or_dvd hqij).elim (h.1 q hq) (h.2 q hq)

/-- The only variable of the monomial `xₖ` is `xₖ`, so `VarsIn A` holds for it iff `A k`. -/
@[simp] lemma varsIn_varIdx {k : 𝔐.N} : VarsIn A (varIdx k) ↔ A k := by
  refine varsIn_iff.trans ⟨fun h ↦ ?_, fun h q hq hqk ↦ ⟨k, ?_, h⟩⟩
  · obtain ⟨k', hk', h⟩ := h _ (prime_varIdx k) dvd_rfl
    exact varIdx_strictMono.injective hk' ▸ h
  · rcases eq_one_or_eq_of_dvd_of_prime (prime_varIdx k) hqk with h | h
    · exact absurd (unit_iff_eq_one.2 h) hq.not_isUnit
    · exact (add_right_cancel h).symm

/-- `VarsIn A` is `Σ⁰₁` if `A` is. -/
@[rm_definability] lemma _root_.ReverseMath.Model.Definable.varsIn (hA : 𝔐.DefinablePred (𝚺⁰ 1) A)
    {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : Model.DefinableFn f) :
    𝔐.Definable (𝚺⁰ 1) fun v ↦ VarsIn A (f v) := by
  have h : 𝔐.DefinablePred (𝚺⁰ 1) fun i ↦ VarsIn A i := by
    unfold VarsIn
    rm_definability
  exact h.compFn one_pos (t := fun _ ↦ f) fun _ ↦ hf

/-- Let `A` and `B` be disjoint properties. A variable `xₖ` with `A k` does not divide a monomial
all of whose variables have the property `B`. -/
lemma VarsIn.not_dvd (hAB : ∀ k, A k → ¬B k) (hi : VarsIn B i) {k : 𝔐.N} (hk : A k) :
    ¬varIdx k + 1 ∣ i + 1 := fun h ↦ by
  obtain ⟨k', hk', hB⟩ := varsIn_iff.1 hi _ (prime_varIdx k) h
  exact hAB k hk (varIdx_strictMono.injective hk' ▸ hB)

/-- A variable is not a product of two monomials other than `1`. -/
lemma varIdx_ne_mulIdx (hi : i ≠ 0) (hj : j ≠ 0) (k : 𝔐.N) : varIdx k ≠ mulIdx i j := fun h ↦ by
  have h' : varIdx k + 1 = (i + 1) * (j + 1) := by rw [h, mulIdx_add_one]
  rcases (prime_varIdx k).irreducible.isUnit_or_isUnit h' with h | h <;>
  · have := unit_iff_eq_one.1 h
    simp_all

/-! ### Powers of a variable -/

/-- The monomial `i` is a power of the variable `xₖ`: no prime other than `varIdx k + 1` divides
`i + 1`. In particular, the monomial `1` is a power of every variable. -/
def IsPow (k i : 𝔐.N) : Prop := ∀ q < i + 1, Prime (q + 1) → q + 1 ∣ i + 1 → q = varIdx k

/-- A monomial is a power of `xₖ` iff it has no other variables than `xₖ`. -/
lemma isPow_iff_varsIn {k : 𝔐.N} : IsPow k i ↔ VarsIn (· = k) i := by
  simp [IsPow, VarsIn, eq_comm]

/-- It is decidable whether a monomial is a power of a variable. -/
@[rm_definability] lemma _root_.ReverseMath.Model.Definable.isPow {c : FormulaClass}
    (hc : c.ContainsDelta01) {f g : (Fin k → 𝔐.N) → 𝔐.N} (hf : Model.DefinableFn f)
    (hg : Model.DefinableFn g) : 𝔐.Definable c fun v ↦ IsPow (f v) (g v) :=
  (Model.Definable.mem_fn (X := {x | IsPow (π₁ x) (π₂ x)}) (by
    unfold IsPow
    exact RCA₀.setOf_mem) hc (hf.pair hg)).of_iff fun _ ↦ by simp

/-- A power of `xₖ` is `1` or the product of `xₖ` and a power of `xₖ`. -/
lemma IsPow.eq_zero_or {k : 𝔐.N} (h : IsPow k i) :
    i = 0 ∨ ∃ j < i, IsPow k j ∧ i = mulIdx (varIdx k) j := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact .inl rfl
  obtain ⟨p, hp, hpi⟩ := RCA₀Star.exists_prime_dvd (n := i + 1)
    (lt_add_of_pos_left 1 (pos_iff_ne_zero.2 hi))
  obtain ⟨q, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.2 hp.ne_zero)
  obtain rfl := h q (succ_le_iff_lt.1 (le_of_dvd (by simp) hpi)) hp hpi
  obtain ⟨j, rfl⟩ := add_one_dvd_iff.1 hpi
  refine .inr ⟨j, ?_, isPow_iff_varsIn.2 (varsIn_mulIdx.1 (isPow_iff_varsIn.1 h)).2, rfl⟩
  simpa using mulIdx_lt (varIdx_pos k) (le_refl j)

/-- Multiplying a power of `xₖ` by `xₖ` gives a power of `xₖ`. -/
lemma IsPow.mul {k : 𝔐.N} (h : IsPow k i) : IsPow k (mulIdx (varIdx k) i) :=
  isPow_iff_varsIn.2 (varsIn_mulIdx.2 ⟨varsIn_varIdx.2 rfl, isPow_iff_varsIn.1 h⟩)

/-- The powers of a variable are unbounded. -/
lemma exists_isPow_ge (k m : 𝔐.N) : ∃ i, m ≤ i ∧ IsPow k i := by
  refine RCA₀.induction (P := fun m ↦ ∃ i, m ≤ i ∧ IsPow k i)
    ⟨0, le_rfl, isPow_iff_varsIn.2 varsIn_zero⟩ (fun m ⟨i, hi, h⟩ ↦ ?_) m
  refine ⟨_, succ_le_iff_lt.2 (hi.trans_lt ?_), h.mul⟩
  simpa using mulIdx_lt (varIdx_pos k) (le_refl i)

/-- Let `d` be a power of `xₖ`, and let `n` not be divisible by `xₖ`. If `d` divides `i n`, then it
divides `i`. The proof is by induction on `d`: the prime `xₖ` divides `i n` but not `n`, so it
divides `i`, and one factor `xₖ` can be cancelled from `d` and `i`. -/
lemma IsPow.dvd_of_dvd_mul {k d n : 𝔐.N} (hd : IsPow k d) (hn : ¬varIdx k + 1 ∣ n + 1) (i : 𝔐.N)
    (h : d + 1 ∣ (i + 1) * (n + 1)) : d + 1 ∣ i + 1 := by
  refine RCA₀.pi01_strong_induction (P := fun d ↦ ∀ i, IsPow k d → d + 1 ∣ (i + 1) * (n + 1) →
    d + 1 ∣ i + 1) (fun d ih i hd h ↦ ?_) d (by rm_definability) i hd h
  rcases hd.eq_zero_or with rfl | ⟨d', hd', hpow, rfl⟩
  · simp
  rw [mulIdx_add_one] at h ⊢
  obtain ⟨i', hi'⟩ := ((prime_varIdx k).dvd_or_dvd ((dvd_mul_right _ _).trans h)).resolve_right hn
  obtain ⟨j, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.2 (show i' ≠ 0 by
    rintro rfl
    simp at hi'))
  rw [hi', _root_.mul_assoc] at h
  rw [hi']
  exact mul_dvd_mul_left _ (ih d' hd' j hpow ((mul_dvd_mul_iff_left (prime_varIdx k).ne_zero).1 h))

/-! ### Parity

The reversal for orderings of fields
([`Principles.RealFieldReversal`](##ReverseMath.Principles.RealFieldReversal)) distinguishes the
monomials that contain an even number of variables with a given property from those that contain an
odd number. -/

/-- The finite set `s` is a *parity set* up to `N` for the property `B` of variables: for a monomial
`n ≤ N` in the variables `xₖ`, `n ∈ s` says that the number of variables `xₖ` with `B k` in `n`,
counted with multiplicity, is odd. The definition does not say how primes that are not one of the
`xₖ` are counted: each of them may be even or odd. -/
structure IsParity (B : 𝔐.N → Prop) (N s : 𝔐.N) : Prop where
  /-- The parity of a product is the sum of the parities. -/
  mul : ∀ i j, mulIdx i j ≤ N → (mulIdx i j ∈ s ↔ ¬(i ∈ s ↔ j ∈ s))
  /-- The parity of a variable is odd iff the variable has the property `B`. -/
  var : ∀ k, varIdx k ≤ N → (varIdx k ∈ s ↔ B k)

/-- The first factor of a product of monomials is at most the product. -/
lemma le_mulIdx_left (i j : 𝔐.N) : i ≤ mulIdx i j := by
  simpa [mulIdx_comm _ 0] using mulIdx_le (le_refl i) (zero_le (a := j))

/-- The second factor of a product of monomials is at most the product. -/
lemma le_mulIdx_right (i j : 𝔐.N) : j ≤ mulIdx i j := mulIdx_comm i j ▸ le_mulIdx_left j i

namespace IsParity

variable {N s : 𝔐.N}

/-- The monomial `1`, which has the index `0`, is even. -/
private lemma zero_notMem (hs : IsParity B N s) : 0 ∉ s := fun h ↦
  (hs.mul 0 0 (by simp)).1 (by simpa using h) Iff.rfl

/-- If a product of two monomials other than `1` is at most `N + 1`, both factors are at most
`N`. -/
private lemma le_of_mulIdx_le {i j : 𝔐.N} (hi : i ≠ 0) (hj : j ≠ 0) (h : mulIdx i j ≤ N + 1) :
    i ≤ N ∧ j ≤ N := by
  refine ⟨lt_succ_iff_le.1 (lt_of_lt_of_le ?_ h), lt_succ_iff_le.1 (lt_of_lt_of_le ?_ h)⟩
  · simpa [mulIdx_comm _ 0] using mulIdx_lt' (le_refl i) (pos_iff_ne_zero.2 hj)
  · simpa using mulIdx_lt (pos_iff_ne_zero.2 hi) (le_refl j)

/-- The parity does not depend on how a monomial `≤ N + 1` is written as a product. If
`i j = i' j'`, a variable of `i` divides `i'` or `j'` and can be cancelled. -/
private lemma congr (hs : IsParity B N s) {i j i' j' : 𝔐.N} (hi : i ≠ 0)
    (hN : mulIdx i j ≤ N + 1) (hiN : i ≤ N) (hiN' : i' ≤ N) (hjN' : j' ≤ N)
    (h : mulIdx i j = mulIdx i' j') : (i ∈ s ↔ j ∈ s) ↔ (i' ∈ s ↔ j' ∈ s) := by
  obtain ⟨p, hp, hpi⟩ := RCA₀Star.exists_prime_dvd (n := i + 1)
    (lt_add_of_pos_left 1 (pos_iff_ne_zero.2 hi))
  obtain ⟨q, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.2 hp.ne_zero)
  have hq0 : 0 < q := pos_iff_ne_zero.2 fun h0 ↦ hp.not_isUnit (unit_iff_eq_one.2 (by simp [h0]))
  obtain ⟨i₁, rfl⟩ := add_one_dvd_iff.1 hpi
  have hdvd : q + 1 ∣ (i' + 1) * (j' + 1) := by
    rw [← mulIdx_add_one, ← h, mulIdx_add_one]
    exact hpi.mul_right _
  wlog hqi : q + 1 ∣ i' + 1 generalizing i' j'
  · exact (this hjN' hiN' (by rw [h, mulIdx_comm]) (by rwa [_root_.mul_comm])
      ((hp.dvd_or_dvd hdvd).resolve_left hqi)).trans iff_comm
  obtain ⟨i₂, rfl⟩ := add_one_dvd_iff.1 hqi
  rw [mulIdx_assoc, mulIdx_assoc] at h
  have h' := mulIdx_left_cancel h
  have hN' : mulIdx i₁ j ≤ N := by
    refine lt_succ_iff_le.1 (lt_of_lt_of_le ?_ hN)
    rw [mulIdx_assoc]
    simpa using mulIdx_lt hq0 (le_refl (mulIdx i₁ j))
  have h₁ := hs.mul i₁ j hN'
  have h₂ := hs.mul i₂ j' (h' ▸ hN')
  have h₃ := hs.mul q i₁ hiN
  have h₄ := hs.mul q i₂ hiN'
  rw [h'] at h₁
  rw [h₃, h₄]
  have h₅ := h₁.symm.trans h₂
  by_cases i₁ ∈ s <;> by_cases i₂ ∈ s <;> by_cases j ∈ s <;> by_cases j' ∈ s <;>
    by_cases q ∈ s <;> simp_all

/-- A parity set `s` up to `N` extends to a parity set `t` up to `N + 1`. The monomial `N + 1` is
added to `s` if it is a variable with the property `B`, or a product `i j` of smaller monomials
exactly one of which is in `s` (`D`). By `IsParity.congr`, the choice of `i` and `j` does not
matter. -/
private lemma succ (hs : IsParity B N s) (hB : ∀ i ∈ s, i ≤ N) :
    ∃ t, IsParity B (N + 1) t ∧ ∀ i ∈ t, i ≤ N + 1 := by
  classical
  -- the parity of `N + 1`
  let D : Prop := (∃ i j, i ≠ 0 ∧ j ≠ 0 ∧ mulIdx i j = N + 1 ∧ ¬(i ∈ s ↔ j ∈ s)) ∨
    ∃ k, varIdx k = N + 1 ∧ B k
  obtain ⟨t, ht, htD, htN⟩ : ∃ t, (∀ i ≤ N, i ∈ t ↔ i ∈ s) ∧ (N + 1 ∈ t ↔ D) ∧
      ∀ i ∈ t, i ≤ N + 1 := by
    have hN : N + 1 ∉ s := fun h ↦ absurd (hB _ h) (by simp)
    by_cases hD : D
    · refine ⟨insert (N + 1) s, fun i hi ↦ ?_, by simp [hD], fun i hi ↦ ?_⟩
      · simp [(lt_succ_iff_le.2 hi).ne]
      · rcases mem_bitInsert_iff.1 hi with rfl | hi
        exacts [le_rfl, (hB i hi).trans (by simp)]
    · exact ⟨s, fun _ _ ↦ Iff.rfl, by simp [hD, hN], fun i hi ↦ (hB i hi).trans (by simp)⟩
  have h0 := hs.zero_notMem
  have h0t : 0 ∉ t := fun h ↦ h0 ((ht 0 zero_le).1 h)
  refine ⟨t, ⟨fun i j hij ↦ ?_, fun k hk ↦ ?_⟩, htN⟩
  · rcases eq_or_ne i 0 with rfl | hi
    · simp [h0t]
    rcases eq_or_ne j 0 with rfl | hj
    · simp [h0t, mulIdx_comm i 0]
    obtain ⟨hiN, hjN⟩ := le_of_mulIdx_le hi hj hij
    rw [ht i hiN, ht j hjN]
    rcases hij.lt_or_eq with hij' | hij'
    · have hij' := lt_succ_iff_le.1 hij'
      rw [ht _ hij', hs.mul i j hij']
    rw [hij', htD]
    refine ⟨?_, fun h ↦ .inl ⟨i, j, hi, hj, hij', h⟩⟩
    rintro (⟨i', j', hi', hj', hij'', h⟩ | ⟨k, hk, -⟩)
    · obtain ⟨hiN', hjN'⟩ := le_of_mulIdx_le hi' hj' hij''.le
      exact fun h' ↦ h ((hs.congr hi hij hiN hiN' hjN' (hij'.trans hij''.symm)).1 h')
    · exact absurd (hk.trans hij'.symm) (varIdx_ne_mulIdx hi hj k)
  · rcases hk.lt_or_eq with hk' | hk'
    · have hk' := lt_succ_iff_le.1 hk'
      rw [ht _ hk', hs.var k hk']
    rw [hk', htD]
    refine ⟨?_, fun h ↦ .inr ⟨k, hk', h⟩⟩
    rintro (⟨i, j, hi, hj, hij, -⟩ | ⟨k', h, hB⟩)
    · exact absurd (hk'.trans hij.symm) (varIdx_ne_mulIdx hi hj k)
    · rwa [← varIdx_strictMono.injective (h.trans hk'.symm)]

/-- The quantifiers in the definition of `IsParity` can be bounded by `N`. -/
private lemma iff_bounded : IsParity B N s ↔
    (∀ i < N + 1, ∀ j < N + 1, mulIdx i j ≤ N → (mulIdx i j ∈ s ↔ ¬(i ∈ s ↔ j ∈ s))) ∧
      ∀ k < N + 1, ReverseMath.varIdx k ≤ N → (ReverseMath.varIdx k ∈ s ↔ B k) :=
  ⟨fun h ↦ ⟨fun i _ j _ ↦ h.mul i j, fun k _ ↦ h.var k⟩, fun h ↦
    ⟨fun i j hij ↦ h.1 i (lt_succ_iff_le.2 ((le_mulIdx_left i j).trans hij)) j
      (lt_succ_iff_le.2 ((le_mulIdx_right i j).trans hij)) hij,
      fun k hk ↦ h.2 k (lt_succ_iff_le.2 ((le_varIdx k).trans hk)) hk⟩⟩

end IsParity

/-- For every `N`, a `Σ⁰₁` property `B` of variables has a parity set up to `N`. Only the variables
`xₖ` with `k ≤ N` matter, so `B` can be replaced by a finite set `b`. The parity set is then
constructed by induction on `N`: the parity of a product `i j` is determined by those of `i` and
`j`. -/
lemma exists_isParity (hB : 𝔐.DefinablePred (𝚺⁰ 1) B) (N : 𝔐.N) : ∃ s, IsParity B N s := by
  obtain ⟨b, hb⟩ := RCA₀.exists_code_of_sigma01 (φ := B) (N + 1)
  have zero : IsParity (· ∈ b) 0 0 := by
    refine ⟨fun i j _ ↦ ?_, fun k hk ↦ absurd ((varIdx_pos k).trans_le hk) (by simp)⟩
    simp [← emptyset_def]
  obtain ⟨s, hs, -⟩ : ∃ s, IsParity (· ∈ b) N s ∧ ∀ i < s, i ∈ s → i ≤ N := by
    refine RCA₀.induction (P := fun n ↦ ∃ s, IsParity (· ∈ b) n s ∧ ∀ i < s, i ∈ s → i ≤ n)
      ⟨0, zero, fun i hi ↦ absurd hi (by simp)⟩ (fun n ⟨s, hs, hsn⟩ ↦ ?_) N
      (by simp only [IsParity.iff_bounded]; rm_definability)
    obtain ⟨t, ht, htn⟩ := hs.succ fun i hi ↦ hsn i (lt_of_mem hi) hi
    exact ⟨t, ht, fun i _ ↦ htn i⟩
  exact ⟨s, hs.mul, fun k hk ↦ (hs.var k hk).trans ((hb k).trans
    (and_iff_right (lt_succ_iff_le.2 ((le_varIdx k).trans hk))))⟩

end ReverseMath
