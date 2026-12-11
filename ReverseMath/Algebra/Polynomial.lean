module

public import ReverseMath.Algebra.FiniteSupport
public import ReverseMath.Algebra.Monomial

/-!
# Polynomials in countably many variables

This file defines the polynomial ring `C[x₀, x₁, …]` over a coded ring `C`, inside a model of
[`RCA₀`](##ReverseMath.RCA₀). The reversals for maximal ideals, prime ideals and orderings
([`Principles.MaximalIdeal`](##ReverseMath.Principles.MaximalIdeal),
[`Principles.PrimeIdeal`](##ReverseMath.Principles.PrimeIdeal),
[`Principles.RealFieldReversal`](##ReverseMath.Principles.RealFieldReversal)) apply a theorem to a
ring built from such polynomials. In these rings, the variable `xₖ` encodes the question whether `k`
has a given `Σ⁰₁` property.

A polynomial is a family of coefficients in `C`, one for each monomial, of which only finitely many
are not `0`. With the addition of coefficients, the polynomials are the free module of
[`Algebra.FiniteSupport`](##ReverseMath.Algebra.FiniteSupport), whose generators are now the
monomials. The coefficient of a product `a b` at the monomial `n` is the sum of `aᵢ bⱼ` over all
pairs of monomials `i`, `j` with the product `n`.

Mathlib's polynomials cannot be used, because in a nonstandard model a polynomial may have a
nonstandard number of terms.

## Main definitions

* `Poly C`: the polynomials, a commutative ring.
* `Poly.pres C`: its presentation, which names the polynomials by numbers
  ([`Algebra.Presentation`](##ReverseMath.Algebra.Presentation)).
* `Poly.coeff a i`: the coefficient of `a` at the monomial with index `i`
  ([`Algebra.Monomial`](##ReverseMath.Algebra.Monomial)).
* `Poly.mono C n`, `Poly.term c n`: the monomial with index `n`, and its product with `c`.
* `Poly.bound a`: a number from which on the coefficients of `a` are `0`.

## Main results

* `Poly.hasRingOps`: addition, negation and multiplication are definable on codes.
* `Poly.coeff_mul_mulIdx`: if only one pair of monomials contributes to a coefficient of a product,
  the coefficient is the product of two coefficients.
* `Poly.coeff_mul_induction`: a `Σ⁰₁` property holds for a coefficient of a product if it holds for
  `0` and the products `aᵢ bⱼ`, and is preserved by sums.
* `Poly.exists_coeff_mul_ne_zero`: let `C` be an integral domain, and `D` a `Σ⁰₁` property of
  monomials that holds for a product iff it holds for both factors. If `a` and `b` have monomials
  with this property, so has `a b`.
* If `C` is an integral domain, so is `Poly C`.

## Implementation notes

* The laws of the ring, such as `(a b) c = a (b c)`, are equations between nested sums. Comparing
  coefficients would mean reordering these sums. Instead, the proofs use the sums `∑ aᵢ φ(i)` for
  functions `φ` from monomials to `C` (`RingCode.pairing`). A polynomial is determined by these sums
  (`RingCode.ext_pairing`), and for a product they are `∑ ∑ aᵢ bⱼ φ(i j)`
  (`RingCode.pairing_polyMul`). So the associativity of the product of polynomials follows from that
  of the product of monomials.

## References

* [Simpson2009], §§III.5, IV.4, IV.6
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {C : RingCode 𝔐} {k : ℕ}

namespace RingCode

/-! ### Sums with the coefficients of a polynomial -/

/-- The sum `∑ a i · φ i` over the numbers `i` where the function `a` of finite support is not `0`.
The sum is taken up to the bound of `a`. -/
noncomputable def pairing (a : C.finSupp) (φ : 𝔐.N → C.Elem) : C.Elem :=
  C.sum (fun i ↦ a.1 i * φ i) (bound a)

/-- `∑ a i · φ i` is definable if `a` and `φ` are. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_pairing
    {a : (Fin k → 𝔐.N) → C.finSupp} {φ : (Fin k → 𝔐.N) → 𝔐.N → C.Elem}
    (ha : Model.DefinableFn fun v ↦ C.finSuppPres.code (a v))
    (hφ : Model.DefinableFn fun w : Fin (k + 1) → 𝔐.N ↦ (φ (fun i ↦ w i.succ) (w 0)).code) :
    Model.DefinableFn fun v ↦ (pairing (a v) (φ v)).code :=
  .code_sum (.code_mul (.code_finSupp_apply (ha.comp_var Fin.succ) (.var 0)) hφ)
    (.finSupp_bound ha)

variable {a b c : C.finSupp} {φ ψ : 𝔐.N → C.Elem}

/-- The sum can be taken up to any number that is at least the bound. -/
lemma pairing_eq_sum {n : 𝔐.N} (h : bound a ≤ n)
    (hφ : Model.DefinableFn (k := 1) fun v ↦ (φ (v 0)).code := by rm_definability) :
    pairing a φ = C.sum (fun i ↦ a.1 i * φ i) n :=
  (AbGroupCode.sum_of_le h fun i hi _ ↦ by rw [apply_of_bound_le hi, zero_mul]).symm

/-- The sums for `φ` and `ψ` are equal if `φ` and `ψ` agree where `a` is not `0`. -/
lemma pairing_congr (h : ∀ i, a.1 i ≠ 0 → φ i = ψ i)
    (hφ : Model.DefinableFn (k := 1) fun v ↦ (φ (v 0)).code := by rm_definability)
    (hψ : Model.DefinableFn (k := 1) fun v ↦ (ψ (v 0)).code := by rm_definability) :
    pairing a φ = pairing a ψ :=
  AbGroupCode.sum_congr fun i _ ↦ by
    by_cases hi : a.1 i = 0
    · rw [hi, zero_mul, zero_mul]
    · rw [h i hi]

/-- The sum is `0` if `φ i = 0` for all `i` with `a i ≠ 0`. -/
lemma pairing_eq_zero (h : ∀ i, a.1 i ≠ 0 → φ i = 0)
    (hφ : Model.DefinableFn (k := 1) fun v ↦ (φ (v 0)).code := by rm_definability) :
    pairing a φ = 0 := by
  rw [pairing_congr (ψ := fun _ ↦ 0) h]
  exact AbGroupCode.sum_eq_zero fun i _ ↦ mul_zero _

/-- If at most the term with index `n` is not `0`, the sum is this term. -/
lemma pairing_eq_single (n : 𝔐.N) (h : ∀ i, a.1 i ≠ 0 → i ≠ n → φ i = 0)
    (hφ : Model.DefinableFn (k := 1) fun v ↦ (φ (v 0)).code := by rm_definability) :
    pairing a φ = a.1 n * φ n := by
  rw [pairing_eq_sum (n := bound a + n + 1) ((le_add_right le_rfl).trans (le_add_right le_rfl))]
  refine AbGroupCode.sum_eq_single n (lt_succ_iff_le.2 (le_add_left le_rfl)) fun i _ hi ↦ ?_
  by_cases h0 : a.1 i = 0
  · rw [h0, zero_mul]
  · rw [h i h0 hi, mul_zero]

/-- The sum is additive in `a`. -/
lemma pairing_add (a b : C.finSupp)
    (hφ : Model.DefinableFn (k := 1) fun v ↦ (φ (v 0)).code := by rm_definability) :
    pairing (a + b) φ = pairing a φ + pairing b φ := by
  have h₁ : bound a ≤ bound a + bound b + bound (a + b) :=
    (le_add_right le_rfl).trans (le_add_right le_rfl)
  have h₂ : bound b ≤ bound a + bound b + bound (a + b) :=
    (le_add_left le_rfl).trans (le_add_right le_rfl)
  rw [pairing_eq_sum h₁, pairing_eq_sum h₂, pairing_eq_sum (le_add_left le_rfl),
    ← AbGroupCode.sum_add]
  exact AbGroupCode.sum_congr fun i _ ↦ add_mul _ _ _

/-- The sum for the generator with index `n` is `φ n`. -/
@[simp] lemma pairing_gen (n : 𝔐.N)
    (hφ : Model.DefinableFn (k := 1) fun v ↦ (φ (v 0)).code := by rm_definability) :
    pairing (C.gen n) φ = φ n := by
  have h : n < bound (C.gen n) := lt_bound (by rw [gen_self]; exact one_ne_zero)
  rw [pairing, AbGroupCode.sum_eq_single n h fun i _ hi ↦ by rw [gen_of_ne hi, zero_mul],
    gen_self, _root_.one_mul]

open Classical in
/-- The value of `a` at `n` is the sum for the function that is `1` at `n` and `0` elsewhere. -/
lemma apply_eq_pairing (a : C.finSupp) (n : 𝔐.N) :
    a.1 n = pairing a fun i ↦ if i = n then 1 else 0 := by
  rw [pairing_eq_sum (n := bound a + n + 1) ((le_add_right le_rfl).trans (le_add_right le_rfl)),
    AbGroupCode.sum_eq_single n (lt_succ_iff_le.2 (le_add_left le_rfl))
      fun i _ hi ↦ by rw [ite_eq_right hi, mul_zero], ite_eq_left rfl, mul_one]

/-- The order of two sums can be exchanged. -/
lemma pairing_comm {φ : 𝔐.N → 𝔐.N → C.Elem} (a b : C.finSupp)
    (hφ : Model.DefinableFn (k := 2) fun v ↦ (φ (v 0) (v 1)).code := by rm_definability) :
    pairing a (fun i ↦ pairing b fun j ↦ φ i j) = pairing b fun j ↦ pairing a fun i ↦ φ i j := by
  unfold pairing
  calc C.sum (fun i ↦ a.1 i * C.sum (fun j ↦ b.1 j * φ i j) (bound b)) (bound a)
      = C.sum (fun i ↦ C.sum (fun j ↦ a.1 i * (b.1 j * φ i j)) (bound b)) (bound a) :=
        AbGroupCode.sum_congr fun i _ ↦ mul_sum _ _
    _ = C.sum (fun j ↦ C.sum (fun i ↦ a.1 i * (b.1 j * φ i j)) (bound a)) (bound b) :=
        AbGroupCode.sum_comm _ _
    _ = _ := AbGroupCode.sum_congr fun j _ ↦ by
        rw [mul_sum]
        exact AbGroupCode.sum_congr fun i _ ↦ by ring

/-! ### The product -/

open Classical in
/-- The product of two polynomials: its value at `n` is the sum of `a i · b j` over all `i`, `j` for
which the product of the monomials with indices `i` and `j` has the index `n`. -/
noncomputable def polyMul (a b : C.finSupp) : C.finSupp :=
  ⟨fun n ↦ pairing a fun i ↦ pairing b fun j ↦ if mulIdx i j = n then 1 else 0,
    by rm_definability, mulIdx (bound a) (bound b), fun n hn ↦ by
    refine pairing_eq_zero fun i hi ↦ pairing_eq_zero fun j hj ↦ ite_eq_right ?_
    exact ((mulIdx_lt (lt_bound hi) (lt_bound hj).le).trans_le hn).ne⟩

/-- Products of polynomials are definable. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_polyMul
    {f g : (Fin k → 𝔐.N) → C.finSupp} (hf : Model.DefinableFn fun v ↦ C.finSuppPres.code (f v))
    (hg : Model.DefinableFn fun v ↦ C.finSuppPres.code (g v)) :
    Model.DefinableFn fun v ↦ C.finSuppPres.code (polyMul (f v) (g v)) := by
  classical
  refine .code_finSupp (b := fun v ↦ mulIdx (bound (f v)) (bound (g v))) ?_ (by rm_definability)
    fun v n hn ↦ ?_
  · refine .code_pairing (hf.comp_var Fin.succ) (.code_pairing (hg.comp_var fun i ↦ i.succ.succ) ?_)
    exact .code_ite ⟨by rm_definability, by rm_definability⟩ (.const _) (.const _)
  · refine pairing_eq_zero fun i hi ↦ pairing_eq_zero fun j hj ↦ ite_eq_right ?_
    exact ((mulIdx_lt (lt_bound hi) (lt_bound hj).le).trans_le hn).ne

/-- The sum `∑ c n · φ n` for a product `c = a b` is the double sum `∑ ∑ a i · b j · φ (i j)`, where
`i j` stands for the index of the product of the two monomials.

The coefficient `c n` is itself a double sum over `i` and `j`. Exchanging the order of summation
(`pairing_comm`) moves the sum over `n` to the inside, where only the term with `n = i j` is left.
For this, `φ` is first replaced by a function of finite support that agrees with it on all indices
that occur. -/
lemma pairing_polyMul (a b : C.finSupp)
    (hφ : Model.DefinableFn (k := 1) fun v ↦ (φ (v 0)).code := by rm_definability) :
    pairing (polyMul a b) φ = pairing a fun i ↦ pairing b fun j ↦ φ (mulIdx i j) := by
  classical
  -- `φ`, cut off at a number above all indices that occur
  let N := bound (polyMul a b) + mulIdx (bound a) (bound b)
  let c : C.finSupp := ⟨fun n ↦ if n < N then φ n else 0, by rm_definability, N, fun i hi ↦
    ite_eq_right hi.not_gt⟩
  have hc (n : 𝔐.N) (hn : n < N) : c.1 n = φ n := ite_eq_left hn
  calc pairing (polyMul a b) φ
      = pairing c fun n ↦ (polyMul a b).1 n := by
        rw [pairing_eq_sum (n := N + bound c) ((le_add_right le_rfl).trans (le_add_right le_rfl)),
          pairing_eq_sum (a := c) (n := N + bound c) (le_add_left le_rfl)]
        refine AbGroupCode.sum_congr fun n _ ↦ ?_
        rcases lt_or_ge n N with hn | hn
        · rw [hc n hn, _root_.mul_comm]
        · rw [apply_of_bound_le ((le_add_right le_rfl).trans hn), zero_mul, mul_zero]
    _ = pairing a fun i ↦ pairing c fun n ↦ pairing b fun j ↦ if mulIdx i j = n then 1 else 0 :=
        pairing_comm c a
    _ = pairing a fun i ↦ pairing b fun j ↦ φ (mulIdx i j) := by
        refine pairing_congr fun i hi ↦ (pairing_comm c b).trans (pairing_congr fun j hj ↦ ?_)
        rw [← hc _ (((mulIdx_lt (lt_bound hi) (lt_bound hj).le)).trans_le (le_add_left le_rfl)),
          apply_eq_pairing]
        simp only [eq_comm]

/-- Two polynomials are equal if they have the same sums `∑ a i · φ i` for all definable `φ`. -/
lemma ext_pairing (h : ∀ φ : 𝔐.N → C.Elem, (Model.DefinableFn (k := 1) fun v ↦ (φ (v 0)).code) →
    pairing a φ = pairing b φ) : a = b := by
  classical
  refine Subtype.ext (funext fun n ↦ ?_)
  rw [apply_eq_pairing, apply_eq_pairing]
  exact h _ (by rm_definability)

private lemma polyMul_comm (a b : C.finSupp) : polyMul a b = polyMul b a := by
  refine ext_pairing fun φ hφ ↦ ?_
  rw [pairing_polyMul, pairing_polyMul, pairing_comm]
  simp only [mulIdx_comm]

private lemma polyMul_assoc (a b c : C.finSupp) :
    polyMul (polyMul a b) c = polyMul a (polyMul b c) := by
  refine ext_pairing fun φ hφ ↦ ?_
  rw [pairing_polyMul, pairing_polyMul, pairing_polyMul]
  refine pairing_congr fun i _ ↦ ?_
  rw [pairing_polyMul]
  simp only [mulIdx_assoc]

private lemma one_polyMul (a : C.finSupp) : polyMul (C.gen 0) a = a := by
  refine ext_pairing fun φ hφ ↦ ?_
  rw [pairing_polyMul, pairing_gen]
  simp only [zero_mulIdx]

private lemma add_polyMul (a b c : C.finSupp) :
    polyMul (a + b) c = polyMul a c + polyMul b c := by
  refine ext_pairing fun φ hφ ↦ ?_
  rw [pairing_polyMul, pairing_add, pairing_add, pairing_polyMul, pairing_polyMul]

private lemma polyMul_one (a : C.finSupp) : polyMul a (C.gen 0) = a := by
  rw [polyMul_comm, one_polyMul]

private lemma polyMul_add (a b c : C.finSupp) :
    polyMul a (b + c) = polyMul a b + polyMul a c := by
  rw [polyMul_comm, add_polyMul, polyMul_comm b, polyMul_comm c]

private lemma zero_polyMul (a : C.finSupp) : polyMul 0 a = 0 := by
  have h := add_polyMul 0 0 a
  rw [_root_.add_zero] at h
  exact left_eq_add.1 h

private lemma polyMul_zero (a : C.finSupp) : polyMul a 0 = 0 := by
  rw [polyMul_comm, zero_polyMul]

end RingCode

/-- The polynomials over the coded ring `C` in countably many variables `x₀, x₁, …`. A polynomial is
a function of finite support that takes the index of every monomial to its coefficient. -/
def Poly (C : RingCode 𝔐) : Type u := C.finSupp

namespace Poly

/-- The polynomials form an abelian group. -/
noncomputable instance : AddCommGroup (Poly C) := inferInstanceAs (AddCommGroup C.finSupp)

/-- The polynomials form a commutative ring. -/
noncomputable instance instCommRing : CommRing (Poly C) where
  __ := (inferInstance : AddCommGroup (Poly C))
  mul := RingCode.polyMul
  one := C.gen 0
  mul_assoc := by exact RingCode.polyMul_assoc
  mul_comm := by exact RingCode.polyMul_comm
  one_mul := by exact RingCode.one_polyMul
  mul_one := by exact RingCode.polyMul_one
  right_distrib := by exact RingCode.add_polyMul
  left_distrib := by exact RingCode.polyMul_add
  zero_mul := by exact RingCode.zero_polyMul
  mul_zero := by exact RingCode.polyMul_zero

/-- The presentation of the polynomials: the finite sequences of coefficients are their names. -/
noncomputable def pres (C : RingCode 𝔐) : Presentation 𝔐 (Poly C) := C.finSuppPres

/-- The coefficient of the monomial with index `i`. -/
def coeff (a : Poly C) (i : 𝔐.N) : C.Elem := a.1 i

/-- The monomial with index `n`, as a polynomial. -/
noncomputable def mono (C : RingCode 𝔐) (n : 𝔐.N) : Poly C := C.gen n

/-- Polynomials with the same coefficients are equal. -/
@[ext (iff := false)] lemma ext {a b : Poly C} (h : ∀ i, a.coeff i = b.coeff i) : a = b :=
  Subtype.ext (funext h)

/-- A number from which on the coefficients of `a` are `0`. -/
noncomputable def bound (a : Poly C) : 𝔐.N := RingCode.bound (R := C) a

/-- The index of a nonzero coefficient is less than the bound. -/
lemma lt_bound {a : Poly C} {i : 𝔐.N} (h : a.coeff i ≠ 0) : i < a.bound := RingCode.lt_bound h

/-! ### Definability -/

section Definability

variable {f g : (Fin k → 𝔐.N) → Poly C}

/-- Sums of polynomials are definable. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_poly_add
    (hf : Model.DefinableFn fun v ↦ (pres C).code (f v))
    (hg : Model.DefinableFn fun v ↦ (pres C).code (g v)) :
    Model.DefinableFn fun v ↦ (pres C).code (f v + g v) := .code_finSupp_add hf hg

/-- Negatives of polynomials are definable. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_poly_neg
    (hf : Model.DefinableFn fun v ↦ (pres C).code (f v)) :
    Model.DefinableFn fun v ↦ (pres C).code (-f v) := .code_finSupp_neg hf

/-- Products of polynomials are definable. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_poly_mul
    (hf : Model.DefinableFn fun v ↦ (pres C).code (f v))
    (hg : Model.DefinableFn fun v ↦ (pres C).code (g v)) :
    Model.DefinableFn fun v ↦ (pres C).code (f v * g v) := .code_polyMul hf hg

/-- Monomials are definable. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_mono {n : (Fin k → 𝔐.N) → 𝔐.N}
    (hn : Model.DefinableFn n) : Model.DefinableFn fun v ↦ (pres C).code (mono C (n v)) :=
  .code_gen hn

/-- Coefficients are definable. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_coeff
    {n : (Fin k → 𝔐.N) → 𝔐.N} (hf : Model.DefinableFn fun v ↦ (pres C).code (f v))
    (hn : Model.DefinableFn n) : Model.DefinableFn fun v ↦ ((f v).coeff (n v)).code :=
  .code_finSupp_apply hf hn

/-- The bound of a polynomial is definable. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.poly_bound
    (hf : Model.DefinableFn fun v ↦ (pres C).code (f v)) :
    Model.DefinableFn fun v ↦ (f v).bound := .finSupp_bound hf

/-- The operations of the ring of polynomials are definable. -/
lemma hasRingOps : (pres C).HasRingOps :=
  ⟨by rm_definability, by rm_definability, by rm_definability⟩

end Definability

/-! ### Coefficients -/

/-- The coefficients of `0`. -/
@[simp] lemma coeff_zero (i : 𝔐.N) : (0 : Poly C).coeff i = 0 := rfl

/-- The coefficients of a sum. -/
@[simp] lemma coeff_add (a b : Poly C) (i : 𝔐.N) : (a + b).coeff i = a.coeff i + b.coeff i := rfl

/-- The coefficients of a negative. -/
@[simp] lemma coeff_neg (a : Poly C) (i : 𝔐.N) : (-a).coeff i = -a.coeff i := rfl

/-- The coefficients of a difference. -/
@[simp] lemma coeff_sub (a b : Poly C) (i : 𝔐.N) : (a - b).coeff i = a.coeff i - b.coeff i := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, ← sub_eq_add_neg]

/-- The coefficient of a monomial at its index is `1`. -/
@[simp] lemma coeff_mono_self (n : 𝔐.N) : (mono C n).coeff n = 1 := RingCode.gen_self n

/-- The coefficient of a monomial at other indices is `0`. -/
lemma coeff_mono_of_ne {n i : 𝔐.N} (h : i ≠ n) : (mono C n).coeff i = 0 := RingCode.gen_of_ne h

/-- The monomial with index `0` is `1`. -/
@[simp] lemma mono_zero : mono C 0 = 1 := rfl

/-- If `I` and `J` are the only monomials of `a` and `b` whose product is `I J`, then the
coefficient of `a b` at `I J` is the product of the coefficients of `a` at `I` and of `b` at
`J`. -/
lemma coeff_mul_mulIdx {a b : Poly C} (I J : 𝔐.N) (h : ∀ i j, a.coeff i ≠ 0 → b.coeff j ≠ 0 →
    mulIdx i j = mulIdx I J → i = I ∧ j = J) :
    (a * b).coeff (mulIdx I J) = a.coeff I * b.coeff J := by
  classical
  change RingCode.pairing a _ = _
  rw [RingCode.pairing_eq_single I fun i hi hiI ↦ RingCode.pairing_eq_zero fun j hj ↦
      ite_eq_right fun hij ↦ hiI (h i j hi hj hij).1]
  by_cases hI : a.1 I = 0
  · rw [hI, zero_mul]
    exact (zero_mul _).symm.trans (congrArg (· * b.coeff J) hI.symm)
  rw [RingCode.pairing_eq_single J fun j hj hjJ ↦
    ite_eq_right fun hij ↦ hjJ (h I j hI hj hij).2, ite_eq_left rfl, mul_one]
  rfl

/-- If the monomial `n` is not the product of a monomial of `a` and one of `b`, then the coefficient
of `a b` at `n` is `0`. -/
lemma coeff_mul_eq_zero {a b : Poly C} {n : 𝔐.N}
    (h : ∀ i j, a.coeff i ≠ 0 → b.coeff j ≠ 0 → mulIdx i j ≠ n) :
    (a * b).coeff n = 0 :=
  RingCode.pairing_eq_zero fun i hi ↦ RingCode.pairing_eq_zero fun j hj ↦ ite_eq_right (h i j hi hj)

/-- The coefficient of `a b` at `n` is a sum of products `a i · b j`. So it has every `Σ⁰₁` property
`P` that holds for `0` and for these products and is preserved by sums. -/
lemma coeff_mul_induction {P : C.Elem → Prop} {a b : Poly C} {n : 𝔐.N}
    (hP : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ P (C.ofCode x)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (mul : ∀ i j, a.coeff i ≠ 0 → b.coeff j ≠ 0 → mulIdx i j = n → P (a.coeff i * b.coeff j)) :
    P ((a * b).coeff n) := by
  classical
  have hP' {f : 𝔐.N → C.Elem} (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code) :
      𝔐.DefinablePred (𝚺⁰ 1) fun i ↦ P (f i) :=
    (hP.compFn one_pos (t := fun _ v ↦ (f (v 0)).code) fun _ ↦ hf).of_iff fun v ↦ by simp
  refine AbGroupCode.sum_induction (P := P) (f := fun i ↦ a.coeff i * C.sum (fun j ↦
    b.coeff j * if mulIdx i j = n then 1 else 0) b.bound) (by rm_definability) zero
    a.bound (fun i _ x hx ↦ add _ _ hx ?_) (hP' (by rm_definability))
  rw [RingCode.mul_sum]
  refine AbGroupCode.sum_induction (P := P) (by rm_definability) zero _ (fun j _ x hx ↦
    add _ _ hx ?_) (hP' (by rm_definability))
  by_cases hi : a.coeff i = 0
  · rwa [hi, zero_mul]
  by_cases hj : b.coeff j = 0
  · rwa [hj, zero_mul, mul_zero]
  by_cases hij : mulIdx i j = n
  · rw [ite_eq_left hij, mul_one]
    exact mul i j hi hj hij
  · rwa [ite_eq_right hij, mul_zero, mul_zero]

/-- Multiplication by the monomial `n` shifts the coefficients: the coefficient of `a` at `i`
becomes the coefficient at `n i`. -/
lemma coeff_mono_mul (n i : 𝔐.N) (a : Poly C) :
    (mono C n * a).coeff (mulIdx n i) = a.coeff i := by
  rw [coeff_mul_mulIdx, coeff_mono_self, one_mul]
  intro i' j hi' _ h
  obtain rfl : i' = n := by
    by_contra h'
    exact hi' (coeff_mono_of_ne h')
  exact ⟨rfl, mulIdx_left_cancel h⟩

/-- Every monomial that occurs in the product of the monomial `n` and a polynomial `a` is a product
`n i`, where `i` is a monomial that occurs in `a`. -/
lemma exists_of_coeff_mono_mul {n m : 𝔐.N} {a : Poly C} (h : (mono C n * a).coeff m ≠ 0) :
    ∃ i, m = mulIdx n i ∧ a.coeff i ≠ 0 := by
  by_contra! h'
  refine h (coeff_mul_eq_zero fun i j hi hj hij ↦ ?_)
  obtain rfl : i = n := by
    by_contra h''
    exact hi (coeff_mono_of_ne h'')
  exact hj (h' j hij.symm)

/-- The product of two monomials. -/
lemma mono_mul_mono (n m : 𝔐.N) : mono C n * mono C m = mono C (mulIdx n m) := by
  ext i
  by_cases h : (mono C n * mono C m).coeff i = 0
  · rw [h]
    by_cases hi : i = mulIdx n m
    · rw [hi, coeff_mono_mul, coeff_mono_self] at h
      exact absurd h one_ne_zero
    · rw [coeff_mono_of_ne hi]
  · obtain ⟨j, rfl, hj⟩ := exists_of_coeff_mono_mul h
    obtain rfl : j = m := by
      by_contra h''
      exact hj (coeff_mono_of_ne h'')
    rw [coeff_mono_mul, coeff_mono_self, coeff_mono_self]

/-- The term `c n`: the polynomial whose coefficient at the monomial with index `n` is `c`, and
whose other coefficients are `0`. -/
noncomputable def term (c : C.Elem) (n : 𝔐.N) : Poly C := c • C.gen n

/-- The coefficient of `term c n` at `n` is `c`. -/
@[simp] lemma coeff_term_self (c : C.Elem) (n : 𝔐.N) : (term c n).coeff n = c :=
  (congrArg (c * ·) (RingCode.gen_self n)).trans (mul_one c)

/-- The other coefficients of `term c n` are `0`. -/
lemma coeff_term_of_ne (c : C.Elem) {n i : 𝔐.N} (h : i ≠ n) : (term c n).coeff i = 0 :=
  (congrArg (c * ·) (RingCode.gen_of_ne h)).trans (mul_zero c)

/-- A monomial is a term with the coefficient `1`. -/
lemma term_one (n : 𝔐.N) : term (1 : C.Elem) n = mono C n :=
  one_smul C.Elem (C.gen n)

/-- The negative of a monomial is a term with the coefficient `-1`. -/
lemma term_neg_one (n : 𝔐.N) : term (-1 : C.Elem) n = -mono C n :=
  neg_one_smul C.Elem (C.gen n)

/-- The product of two terms. -/
lemma term_mul_term (c d : C.Elem) (n m : 𝔐.N) :
    term c n * term d m = term (c * d) (mulIdx n m) := by
  have h (c : C.Elem) (n i : 𝔐.N) : (term c n).coeff i ≠ 0 → i = n :=
    not_imp_comm.1 (coeff_term_of_ne c)
  refine ext fun i ↦ ?_
  by_cases hi : i = mulIdx n m
  · rw [hi, coeff_mul_mulIdx n m fun i j hi hj _ ↦ ⟨h _ _ _ hi, h _ _ _ hj⟩,
      coeff_term_self, coeff_term_self, coeff_term_self]
  · rw [coeff_term_of_ne (c * d) hi]
    refine coeff_mul_eq_zero (a := term c n) (b := term d m) fun i' j hi' hj h' ↦ hi ?_
    rw [← h', h _ _ _ hi', h _ _ _ hj]

/-- A nonzero polynomial has a nonzero coefficient. -/
lemma exists_coeff_ne_zero {a : Poly C} (h : a ≠ 0) : ∃ i, a.coeff i ≠ 0 := by
  by_contra! h'
  exact h (ext h')

/-- If `a` has a monomial with the `Σ⁰₁` property `D`, then it has a greatest one. -/
lemma exists_greatest {D : 𝔐.N → Prop} (a : Poly C) (h : ∃ i, D i ∧ a.coeff i ≠ 0)
    (hD : 𝔐.DefinablePred (𝚺⁰ 1) D := by rm_definability) :
    ∃ I, D I ∧ a.coeff I ≠ 0 ∧ ∀ i, D i → a.coeff i ≠ 0 → i ≤ I := by
  obtain ⟨I, hI, hmax⟩ := RCA₀.exists_greatest (φ := fun i ↦ D i ∧ a.coeff i ≠ 0) h
    fun _ h ↦ lt_bound h.2
  exact ⟨I, hI.1, hI.2, fun i hi hai ↦ hmax i ⟨hi, hai⟩⟩

/-- Let `C` have no zero divisors, and let `D` be a `Σ⁰₁` property of monomials such that a product
has it iff both factors have it. If `a` and `b` have monomials with the property `D`, then so does
`a b`.

Let `I` and `J` be the greatest monomials of `a` and `b` with this property. If `i j = I J` for
monomials `i` of `a` and `j` of `b`, then `i` and `j` have the property, so `i ≤ I` and `j ≤ J`, and
hence `i = I` and `j = J`. So the coefficient of `a b` at `I J` is the product of two nonzero
coefficients. -/
lemma exists_coeff_mul_ne_zero [NoZeroDivisors C.Elem] {D : 𝔐.N → Prop} {a b : Poly C}
    (hDmul : ∀ i j, D (mulIdx i j) ↔ D i ∧ D j) (ha : ∃ i, D i ∧ a.coeff i ≠ 0)
    (hb : ∃ i, D i ∧ b.coeff i ≠ 0) (hD : 𝔐.DefinablePred (𝚺⁰ 1) D := by rm_definability) :
    ∃ i, D i ∧ (a * b).coeff i ≠ 0 := by
  obtain ⟨I, hDI, hI, hImax⟩ := exists_greatest a ha
  obtain ⟨J, hDJ, hJ, hJmax⟩ := exists_greatest b hb
  refine ⟨mulIdx I J, (hDmul I J).2 ⟨hDI, hDJ⟩, ?_⟩
  rw [coeff_mul_mulIdx I J fun i j hi hj h ↦ ?_]
  · exact mul_ne_zero hI hJ
  · obtain ⟨hDi, hDj⟩ := (hDmul i j).1 (h ▸ (hDmul I J).2 ⟨hDI, hDJ⟩)
    exact eq_of_mulIdx_eq (hImax i hDi hi) (hJmax j hDj hj) h

/-- The polynomials `0` and `1` are different. -/
instance : Nontrivial (Poly C) := ⟨0, 1, fun h ↦ by
  have := congrArg (coeff · 0) h
  exact zero_ne_one (this.trans (coeff_mono_self 0))⟩

/-- If `C` has no zero divisors, the product of two nonzero polynomials is not `0`. This is
`exists_coeff_mul_ne_zero` for a property `D` that all monomials have. -/
instance [NoZeroDivisors C.Elem] : NoZeroDivisors (Poly C) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_contra! h'
    obtain ⟨i, -, hi⟩ := exists_coeff_mul_ne_zero (D := fun _ ↦ 0 = (0 : 𝔐.N)) (by simp)
      ((exists_coeff_ne_zero h'.1).imp fun _ h ↦ ⟨rfl, h⟩)
      ((exists_coeff_ne_zero h'.2).imp fun _ h ↦ ⟨rfl, h⟩)
    exact hi (by rw [h]; rfl)

end Poly

end ReverseMath
