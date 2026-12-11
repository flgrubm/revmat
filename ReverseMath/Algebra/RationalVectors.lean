module

public import ReverseMath.Algebra.GroupConstructions
public import ReverseMath.Algebra.FiniteSupport
public import ReverseMath.Algebra.Rational
import Mathlib.Tactic.LinearCombination

/-!
# Rational vectors and integer vectors

A *rational vector* is a linear combination `∑ vᵢ xᵢ` of basis vectors `x₀, x₁, …` with rational
coefficients `vᵢ`, of which only finitely many are not `0`. It is an *integer vector* if its
coefficients are integers. The rational vectors form an abelian group, and the integer vectors are a
subgroup, the free abelian group with the generators `x₀, x₁, …`.

These two groups are used to construct the divisible closure of a countable abelian group `A`
([`Algebra.DivisibleClosure`](##ReverseMath.Algebra.DivisibleClosure)). Three facts matter:

* The group of the rational vectors is divisible: every vector can be divided by every `n ≥ 1`.
* Every rational vector has a multiple that is an integer vector, by a common denominator of its
  coefficients. For example, `6 (1/2 x₀ + 2/3 x₃) = 3 x₀ + 4 x₃`.
* `A` is a quotient of the group of the integer vectors: send `xᵢ` to the element `aᵢ` of `A` with
  code `i`, or to `0` if there is none, and so `∑ vᵢ xᵢ` to `∑ vᵢ aᵢ`.

All this takes place in a model of [`RCA₀`](##ReverseMath.RCA₀). Its integers and rational numbers
may be nonstandard, and so may the number of coefficients of a vector that are not `0`.

## Main definitions

* `ratInt 𝔐`: the integers, as a subgroup of the rational numbers of the model.
* `ratSpace 𝔐`: the vector space of the rational vectors.
* `coord v i`: the coefficient of `xᵢ` in `v`, also called the coordinate of `v` at `i`.
* `basisVec i`: the basis vector `xᵢ`.
* `intVec 𝔐`: the subgroup of the integer vectors.
* `intComb G v`: the value `∑ vᵢ aᵢ` of an integer vector `v` in the group `G`, where `aᵢ` is the
  element of `G` with code `i`, or `0` if there is none.

## Main results

* `codeSet_intVec_mem`: the integer vectors form a set of the model.
* `exists_nmul_eq`: every rational vector can be divided by every `n ≥ 1`.
* `exists_nmul_mem_intVec`: every rational vector has a multiple `m v`, with `m ≥ 1`, that is an
  integer vector.
* `intComb_add`, `intComb_basisVec`: `intComb` preserves sums and takes `xᵢ` to `aᵢ`.

## See also

* [`Algebra.FiniteSupport`](##ReverseMath.Algebra.FiniteSupport): the free module over any ring.

## References

* [Simpson2009], §III.6
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus AbGroupCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {G : AbGroupCode 𝔐} {k : ℕ}

/-! ### The integers among the rational numbers -/

variable (𝔐) in
/-- The integers of the model as a subgroup of the rational numbers: the differences `m - n` of two
numbers of the model. -/
def ratInt : AddSubgroup (ratField 𝔐).Elem where
  carrier := {q | ∃ m n, q = ratOf m - ratOf n}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m + m', n + n', by rw [ratOf_add, ratOf_add]; abel⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨n, m, by abel⟩

/-- A rational number is an integer iff it is a difference of two numbers of the model. -/
lemma mem_ratInt {q : (ratField 𝔐).Elem} : q ∈ ratInt 𝔐 ↔ ∃ m n, q = ratOf m - ratOf n := Iff.rfl

/-- The numbers of the model are integers. -/
lemma ratOf_mem_ratInt (n : 𝔐.N) : ratOf n ∈ ratInt 𝔐 := ⟨n, 0, by simp⟩

/-- A rational number is an integer iff it is `n` or `-n` for some number `n` of the model. -/
private lemma mem_ratInt_iff {q : (ratField 𝔐).Elem} :
    q ∈ ratInt 𝔐 ↔ ∃ n, q = ratOf n ∨ -q = ratOf n := by
  refine ⟨fun ⟨m, n, h⟩ ↦ ?_, ?_⟩
  · rcases le_total n m with h' | h' <;> obtain ⟨d, rfl⟩ := le_iff_exists_add.1 h'
    · exact ⟨d, .inl (by rw [h, ratOf_add]; abel)⟩
    · exact ⟨d, .inr (by rw [h, ratOf_add]; abel)⟩
  · rintro ⟨n, rfl | h⟩
    · exact ratOf_mem_ratInt n
    · exact neg_mem_iff.1 (h ▸ ratOf_mem_ratInt n)

/-- The integers are a set of the model. If `q = n` or `q = -n`, then `n` is at most the code of `q`
or of `-q`, so the search for `n` is bounded. -/
lemma codeSet_ratInt_mem : AbGroupCode.codeSet (ratInt 𝔐) ∈ 𝔐.sets := by
  have h (q : (ratField 𝔐).Elem) : q ∈ ratInt 𝔐 ↔
      ∃ n < q.code + (-q).code + 1, q = ratOf n ∨ -q = ratOf n := by
    rw [mem_ratInt_iff]
    refine ⟨fun ⟨n, h⟩ ↦ ⟨n, lt_succ_iff_le.2 ?_, h⟩, fun ⟨n, _, h⟩ ↦ ⟨n, h⟩⟩
    rcases h with h | h
    · exact (h ▸ le_code_ratOf n).trans (le_add_right le_rfl)
    · exact (h ▸ le_code_ratOf n).trans (le_add_left le_rfl)
  refine AbGroupCode.codeSet_mem ?_ ?_
  · simp only [h]; rm_definability
  · simp only [h]; rm_definability

/-- Every rational number has a multiple `m q`, with `m ≥ 1`, that is an integer. -/
lemma exists_ratOf_mul_mem_ratInt (q : (ratField 𝔐).Elem) :
    ∃ m, 0 < m ∧ ratOf m * q ∈ ratInt 𝔐 := by
  obtain ⟨q, rfl⟩ := (ratFieldEquiv 𝔐).symm.surjective q
  induction q using QCode.ind with | _ x hx => ?_
  obtain ⟨m, hm⟩ := (qValid_iff.1 hx).le
  rw [_root_.zero_add] at hm
  have hm0 : 0 < m := by
    have := qValid_iff.1 hx
    rwa [← hm, ← map_zero ZCode.ofV, ZCode.ofV_lt_ofV] at this
  refine ⟨m, hm0, π₁ (π₁ x), π₂ (π₁ x), (ratFieldEquiv 𝔐).injective ?_⟩
  have hB : (QCode.ofV m : QCode 𝔐.N) ≠ 0 := by
    rw [← map_zero QCode.ofV]
    exact (QCode.ofV_lt_ofV.2 hm0).ne'
  rw [QCode.mk_eq_div hx, ← hm, ← QCode.ofV_apply]
  simp only [map_mul, map_sub, ratFieldEquiv_ratOf, RingEquiv.apply_symm_apply]
  rw [mul_div_cancel₀ _ hB, qNum, ZCode.mk_eq_sub, map_sub]
  rfl

/-- `1 / 2` is not an integer. -/
lemma inv_two_notMem_ratInt : (ratOf (2 : 𝔐.N))⁻¹ ∉ ratInt 𝔐 := by
  rintro ⟨m, n, h⟩
  have h2 : ratOf (2 : 𝔐.N) ≠ 0 := by
    rw [← ratOf_zero, Ne, ratOf_inj]
    exact two_ne_zero
  have h : 1 + 2 * n = 2 * m := by
    rw [← ratOf_inj, ratOf_add, ratOf_mul, ratOf_mul, ratOf_one]
    have := mul_inv_cancel₀ h2
    linear_combination -this + ratOf 2 * h
  rcases lt_or_ge n m with hnm | hnm
  · have h' : 2 * (n + 1) ≤ 2 * m := mul_le_mul_of_nonneg_left (succ_le_iff_lt.2 hnm) zero_le
    refine absurd (h'.trans_eq h.symm) (not_le.2 ?_)
    rw [mul_add, mul_one, _root_.add_comm 1]
    exact (add_lt_add_iff_left (2 * n)).2 one_lt_two
  · have h' : 2 * m ≤ 2 * n := mul_le_mul_of_nonneg_left hnm zero_le
    exact absurd (h.trans_le h') (not_le.2 (by simp))

/-! ### Rational vectors -/

variable (𝔐) in
/-- The vector space over the rational numbers with the basis `x₀, x₁, …`: the functions of finite
support from numbers to rational numbers. -/
noncomputable def ratSpace : VectorSpaceCode (ratField 𝔐) :=
  (ratField 𝔐).finSuppPres.toVectorSpace (by rm_definability) (by rm_definability)
    (by rm_definability)

variable (𝔐) in
/-- The vectors of `ratSpace` are the functions of finite support. -/
noncomputable def ratSpaceEquiv : (ratSpace 𝔐).Elem ≃ₗ[(ratField 𝔐).Elem] (ratField 𝔐).finSupp :=
  Presentation.vectorSpaceEquiv _ _ _

/-- The coordinate of the vector `v` at `i`, its coefficient for the basis vector `xᵢ`. -/
noncomputable def coord (v : (ratSpace 𝔐).Elem) (i : 𝔐.N) : (ratField 𝔐).Elem :=
  (ratSpaceEquiv 𝔐 v).1 i

/-- The vectors are determined by their coordinates. -/
lemma coord_ext {v w : (ratSpace 𝔐).Elem} (h : ∀ i, coord v i = coord w i) : v = w :=
  (ratSpaceEquiv 𝔐).injective (Subtype.ext (funext h))

/-- The coordinates of `0` are `0`. -/
@[simp] lemma coord_zero (i : 𝔐.N) : coord (0 : (ratSpace 𝔐).Elem) i = 0 := by
  simp [coord]

/-- The coordinates of a sum. -/
@[simp] lemma coord_add (v w : (ratSpace 𝔐).Elem) (i : 𝔐.N) :
    coord (v + w) i = coord v i + coord w i := by
  simp [coord]

/-- The coordinates of `-v`. -/
@[simp] lemma coord_neg (v : (ratSpace 𝔐).Elem) (i : 𝔐.N) : coord (-v) i = -coord v i := by
  simp [coord]

/-- The coordinates of a scalar multiple. -/
@[simp] lemma coord_smul (q : (ratField 𝔐).Elem) (v : (ratSpace 𝔐).Elem) (i : 𝔐.N) :
    coord (q • v) i = q * coord v i := by
  simp [coord]

/-- A number from which on the coordinates of `v` are `0`. -/
noncomputable def coordBound (v : (ratSpace 𝔐).Elem) : 𝔐.N := RingCode.bound (ratSpaceEquiv 𝔐 v)

/-- The coordinates of `v` are `0` from `coordBound v` on. -/
lemma coord_of_bound_le {v : (ratSpace 𝔐).Elem} {i : 𝔐.N} (h : coordBound v ≤ i) :
    coord v i = 0 := RingCode.apply_of_bound_le h

/-- The basis vector `xₙ`. -/
noncomputable def basisVec (n : 𝔐.N) : (ratSpace 𝔐).Elem :=
  (ratSpaceEquiv 𝔐).symm ((ratField 𝔐).gen n)

/-- The coordinate of `xₙ` at `n` is `1`. -/
@[simp] lemma coord_basisVec_self (n : 𝔐.N) : coord (basisVec n) n = 1 := by
  simp [coord, basisVec]

/-- The coordinates of `xₙ` at every `i ≠ n` are `0`. -/
lemma coord_basisVec_of_ne {n i : 𝔐.N} (h : i ≠ n) : coord (basisVec n) i = 0 := by
  simp [coord, basisVec, RingCode.gen_of_ne h]

private lemma code_ratSpaceEquiv (v : (ratSpace 𝔐).Elem) :
    (ratField 𝔐).finSuppPres.code (ratSpaceEquiv 𝔐 v) = v.code := v.code_mem

/-- The coordinates of a definable family of vectors are definable. -/
@[rm_definability] lemma Model.DefinableFn.code_coord {f : (Fin k → 𝔐.N) → (ratSpace 𝔐).Elem}
    {g : (Fin k → 𝔐.N) → 𝔐.N} (hf : DefinableFn fun v ↦ (f v).code) (hg : DefinableFn g) :
    DefinableFn fun v ↦ (coord (f v) (g v)).code :=
  .code_finSupp_apply (by simpa only [code_ratSpaceEquiv] using hf) hg

/-- `coordBound` is definable. -/
@[rm_definability] lemma Model.DefinableFn.coordBound {f : (Fin k → 𝔐.N) → (ratSpace 𝔐).Elem}
    (hf : DefinableFn fun v ↦ (f v).code) : DefinableFn fun v ↦ coordBound (f v) :=
  .finSupp_bound (by simpa only [code_ratSpaceEquiv] using hf)

/-- The code of the basis vector `xₙ` is definable from `n`. -/
@[rm_definability] lemma Model.DefinableFn.code_basisVec {f : (Fin k → 𝔐.N) → 𝔐.N}
    (hf : DefinableFn f) : DefinableFn fun v ↦ (basisVec (f v)).code :=
  DefinableFn.code_gen hf

-- Outside this file, these are used only through the lemmas about `coord`.
attribute [irreducible] ratSpace ratSpaceEquiv coord coordBound basisVec

/-- In a vector space over the rational numbers, the sum of `n` terms `v` is the scalar multiple by
`n`. -/
lemma nmul_eq_smul {V : VectorSpaceCode (ratField 𝔐)} (n : 𝔐.N) (v : V.Elem) :
    V.nmul n v = ratOf n • v := by
  refine RCA₀.induction (P := fun n ↦ V.nmul n v = ratOf n • v) (by simp) (fun n ih ↦ ?_) n
  rw [AbGroupCode.succ_nmul, ih, ratOf_add, add_smul, ratOf_one, one_smul]

/-- `ratOf n` is not `0` if `n ≥ 1`. -/
private lemma ratOf_ne_zero {n : 𝔐.N} (hn : 0 < n) : ratOf n ≠ 0 := by
  rw [← ratOf_zero, Ne, ratOf_inj]
  exact hn.ne'

/-- In a vector space over the rational numbers, every vector can be divided by every `n ≥ 1`. -/
lemma exists_nmul_eq {V : VectorSpaceCode (ratField 𝔐)} {n : 𝔐.N} (hn : 0 < n) (v : V.Elem) :
    ∃ w, V.nmul n w = v :=
  ⟨(ratOf n)⁻¹ • v, by rw [nmul_eq_smul, smul_smul, mul_inv_cancel₀ (ratOf_ne_zero hn), one_smul]⟩

/-- A multiple `n v` with `n ≥ 1` is `0` only for `v = 0`. -/
lemma eq_zero_of_nmul_eq_zero {V : VectorSpaceCode (ratField 𝔐)} {n : 𝔐.N} (hn : 0 < n)
    {v : V.Elem} (h : V.nmul n v = 0) : v = 0 := by
  rw [nmul_eq_smul] at h
  rw [← one_smul (ratField 𝔐).Elem v, ← inv_mul_cancel₀ (ratOf_ne_zero hn), ← smul_smul, h,
    smul_zero]

/-! ### Integer vectors -/

variable (𝔐) in
/-- The subgroup of the integer vectors: those whose coordinates are integers. In the sense of the
model, it is the free abelian group with the generators `x₀, x₁, …`. -/
def intVec : AddSubgroup (ratSpace 𝔐).Elem where
  carrier := {v | ∀ i, coord v i ∈ ratInt 𝔐}
  zero_mem' i := by simp [(ratInt 𝔐).zero_mem]
  add_mem' hv hw i := by rw [coord_add]; exact (ratInt 𝔐).add_mem (hv i) (hw i)
  neg_mem' hv i := by rw [coord_neg]; exact (ratInt 𝔐).neg_mem (hv i)

/-- A vector is an integer vector iff its coordinates are integers. -/
lemma mem_intVec {v : (ratSpace 𝔐).Elem} : v ∈ intVec 𝔐 ↔ ∀ i, coord v i ∈ ratInt 𝔐 := Iff.rfl

/-- The basis vectors are integer vectors. -/
lemma basisVec_mem_intVec (n : 𝔐.N) : basisVec n ∈ intVec 𝔐 := fun i ↦ by
  rcases eq_or_ne i n with rfl | h
  · rw [coord_basisVec_self, ← ratOf_one]
    exact ratOf_mem_ratInt 1
  · rw [coord_basisVec_of_ne h]
    exact (ratInt 𝔐).zero_mem

/-- The integer vectors are a set of the model: only the coordinates below the bound have to be
checked. -/
lemma codeSet_intVec_mem : AbGroupCode.codeSet (intVec 𝔐) ∈ 𝔐.sets := by
  have := codeSet_ratInt_mem (𝔐 := 𝔐)
  have h (v : (ratSpace 𝔐).Elem) : v ∈ intVec 𝔐 ↔ ∀ i < coordBound v, coord v i ∈ ratInt 𝔐 := by
    refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
    rcases lt_or_ge i (coordBound v) with hi | hi
    · exact h i hi
    · rw [coord_of_bound_le hi]
      exact (ratInt 𝔐).zero_mem
  refine AbGroupCode.codeSet_mem ?_ ?_ <;> simp only [h] <;> rm_definability

/-- Every rational vector has a multiple `m v`, with `m ≥ 1`, that is an integer vector. Here `m` is
a common denominator of the coordinates of `v`, which exists by `Σ⁰₁` induction on their number. -/
lemma exists_nmul_mem_intVec (v : (ratSpace 𝔐).Elem) :
    ∃ m, 0 < m ∧ (ratSpace 𝔐).nmul m v ∈ intVec 𝔐 := by
  have := codeSet_ratInt_mem (𝔐 := 𝔐)
  have hmul {q : (ratField 𝔐).Elem} (hq : q ∈ ratInt 𝔐) (n : 𝔐.N) : ratOf n * q ∈ ratInt 𝔐 := by
    obtain ⟨a, b, rfl⟩ := hq
    exact ⟨n * a, n * b, by rw [ratOf_mul, ratOf_mul, _root_.mul_sub]⟩
  obtain ⟨m, hm, h⟩ : ∃ m, 0 < m ∧ ∀ i < coordBound v, ratOf m * coord v i ∈ ratInt 𝔐 := by
    refine RCA₀.induction (P := fun j ↦ ∃ m, 0 < m ∧ ∀ i < j, ratOf m * coord v i ∈ ratInt 𝔐)
      ⟨1, one_pos, fun i hi ↦ absurd hi (not_neg i)⟩ ?_ (coordBound v)
    rintro j ⟨m, hm, h⟩
    obtain ⟨m', hm', h'⟩ := exists_ratOf_mul_mem_ratInt (coord v j)
    refine ⟨m * m', mul_pos hm hm', fun i hi ↦ ?_⟩
    rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
    · rw [ratOf_mul, _root_.mul_comm (ratOf m), mul_assoc]
      exact hmul (h i hi) m'
    · rw [ratOf_mul, mul_assoc]
      exact hmul h' m
  refine ⟨m, hm, fun i ↦ ?_⟩
  rw [nmul_eq_smul, coord_smul]
  rcases lt_or_ge i (coordBound v) with hi | hi
  · exact h i hi
  · rw [coord_of_bound_le hi, mul_zero]
    exact (ratInt 𝔐).zero_mem

/-! ### Integer combinations of the elements of a group -/

open Classical in
/-- The multiple `q a` of an element `a` of an abelian group, for a rational number `q` that is an
integer, and `0` for the other `q`. -/
noncomputable def intSmul (q : (ratField 𝔐).Elem) (a : G.Elem) : G.Elem :=
  if h : ∃ p : 𝔐.N, q = ratOf (π₁ p) - ratOf (π₂ p) then
    G.nmul (π₁ h.choose) a - G.nmul (π₂ h.choose) a else 0

/-- `(m - n) a = m a - n a`. -/
lemma intSmul_sub (m n : 𝔐.N) (a : G.Elem) :
    intSmul (ratOf m - ratOf n) a = G.nmul m a - G.nmul n a := by
  have h : ∃ p : 𝔐.N, ratOf m - ratOf n = ratOf (π₁ p) - ratOf (π₂ p) := ⟨⟪m, n⟫, by simp⟩
  rw [intSmul, dite_eq_left h, sub_eq_sub_iff_add_eq_add, ← AbGroupCode.add_nmul,
    ← AbGroupCode.add_nmul]
  congr 1
  rw [← ratOf_inj, ratOf_add, ratOf_add]
  linear_combination -h.choose_spec

/-- `0 a = 0`. -/
@[simp] lemma zero_intSmul (a : G.Elem) : intSmul 0 a = 0 := by
  simpa using intSmul_sub 0 0 a

/-- `1 a = a`. -/
@[simp] lemma one_intSmul (a : G.Elem) : intSmul 1 a = a := by
  simpa using intSmul_sub 1 0 a

/-- `(q + r) a = q a + r a` for integers `q` and `r`. -/
lemma add_intSmul {q r : (ratField 𝔐).Elem} (hq : q ∈ ratInt 𝔐) (hr : r ∈ ratInt 𝔐) (a : G.Elem) :
    intSmul (q + r) a = intSmul q a + intSmul r a := by
  obtain ⟨m, n, rfl⟩ := hq
  obtain ⟨m', n', rfl⟩ := hr
  have : ratOf m - ratOf n + (ratOf m' - ratOf n') = ratOf (m + m') - ratOf (n + n') := by
    rw [ratOf_add, ratOf_add]
    abel
  rw [this, intSmul_sub, intSmul_sub, intSmul_sub, AbGroupCode.add_nmul, AbGroupCode.add_nmul]
  abel

/-- The code of `q a` is definable from those of `q` and `a`: search for numbers `m` and `n` with
`q = m - n`. -/
@[rm_definability] lemma Model.DefinableFn.code_intSmul {f : (Fin k → 𝔐.N) → (ratField 𝔐).Elem}
    {g : (Fin k → 𝔐.N) → G.Elem} (hf : DefinableFn fun v ↦ (f v).code)
    (hg : DefinableFn fun v ↦ (g v).code) : DefinableFn fun v ↦ (intSmul (f v) (g v)).code := by
  have hint := codeSet_ratInt_mem (𝔐 := 𝔐)
  have h : DefinableFn (k := 2) fun v ↦
      (intSmul ((ratField 𝔐).ofCode (v 0)) (G.ofCode (v 1))).code := by
    have h : 𝔐.Definable (𝚺⁰ 1) fun w : Fin 3 → 𝔐.N ↦
        (∃ m n, (ratField 𝔐).ofCode (w 1) = ratOf m - ratOf n ∧
          w 0 = (G.nmul m (G.ofCode (w 2)) - G.nmul n (G.ofCode (w 2))).code) ∨
        (ratField 𝔐).ofCode (w 1) ∉ ratInt 𝔐 ∧ w 0 = G.zero := by rm_definability
    refine h.of_iff fun w ↦ ?_
    by_cases hq : (ratField 𝔐).ofCode (w 1) ∈ ratInt 𝔐
    · obtain ⟨m, n, hmn⟩ := id hq
      refine ⟨?_, fun h ↦ .inl ⟨m, n, hmn, ?_⟩⟩
      · rintro (⟨m', n', hmn', h⟩ | h)
        · change w 0 = (intSmul ((ratField 𝔐).ofCode (w 1)) (G.ofCode (w 2))).code
          rw [h, hmn', intSmul_sub]
        · exact absurd hq h.1
      · change w 0 = (intSmul ((ratField 𝔐).ofCode (w 1)) (G.ofCode (w 2))).code at h
        rw [h, hmn, intSmul_sub]
    · have h0 : intSmul ((ratField 𝔐).ofCode (w 1)) (G.ofCode (w 2)) = 0 :=
        dite_eq_right fun ⟨p, hp⟩ ↦ hq ⟨_, _, hp⟩
      change _ ↔ w 0 = (intSmul ((ratField 𝔐).ofCode (w 1)) (G.ofCode (w 2))).code
      rw [h0]
      exact ⟨fun h ↦ h.elim (fun ⟨m, n, h, _⟩ ↦ absurd ⟨m, n, h⟩ hq) And.right,
        fun h ↦ .inr ⟨hq, h⟩⟩
  simpa using h.comp₂ (g := fun x y ↦ (intSmul ((ratField 𝔐).ofCode x) (G.ofCode y)).code) hf hg

attribute [irreducible] intSmul

/-- The value `∑ vᵢ aᵢ` of an integer vector `v` in the group `G`, where `aᵢ` is the element of `G`
with code `i`, or `0` if there is none. -/
noncomputable def intComb (G : AbGroupCode 𝔐) (v : (ratSpace 𝔐).Elem) : G.Elem :=
  G.sum (fun i ↦ intSmul (coord v i) (G.ofCode i)) (coordBound v)

/-- The code of `∑ vᵢ aᵢ` is definable from that of `v`. -/
@[rm_definability] lemma Model.DefinableFn.code_intComb {f : (Fin k → 𝔐.N) → (ratSpace 𝔐).Elem}
    (hf : DefinableFn fun v ↦ (f v).code) : DefinableFn fun v ↦ (intComb G (f v)).code := by
  have h : DefinableFn (k := 1) fun v ↦ (intComb G ((ratSpace 𝔐).ofCode (v 0))).code := by
    unfold intComb
    rm_definability
  simpa using h.comp₁ (g := fun x ↦ (intComb G ((ratSpace 𝔐).ofCode x)).code) hf

/-- The sum may be extended beyond the bound of `v`. -/
private lemma sum_eq_intComb {v : (ratSpace 𝔐).Elem} {n : 𝔐.N} (h : coordBound v ≤ n) :
    G.sum (fun i ↦ intSmul (coord v i) (G.ofCode i)) n = intComb G v :=
  AbGroupCode.sum_of_le h fun i hi _ ↦ by rw [coord_of_bound_le hi, zero_intSmul]

/-- `intComb` preserves sums of integer vectors. -/
lemma intComb_add {v w : (ratSpace 𝔐).Elem} (hv : v ∈ intVec 𝔐) (hw : w ∈ intVec 𝔐) :
    intComb G (v + w) = intComb G v + intComb G w := by
  have h₁ : coordBound v ≤ coordBound v + coordBound w + coordBound (v + w) :=
    (le_add_right le_rfl).trans (le_add_right le_rfl)
  have h₂ : coordBound w ≤ coordBound v + coordBound w + coordBound (v + w) :=
    (le_add_left le_rfl).trans (le_add_right le_rfl)
  rw [← sum_eq_intComb h₁, ← sum_eq_intComb h₂, ← sum_eq_intComb (le_add_left le_rfl),
    ← AbGroupCode.sum_add]
  exact AbGroupCode.sum_congr fun i _ ↦ by rw [coord_add, add_intSmul (hv i) (hw i)]

/-- The value of the basis vector `xₙ` is the element with code `n`, or `0` if there is none. -/
lemma intComb_basisVec (n : 𝔐.N) : intComb G (basisVec n) = G.ofCode n := by
  have hn : n < coordBound (basisVec n) + (n + 1) := (lt_add_one n).trans_le (by simp)
  rw [← sum_eq_intComb (le_add_right le_rfl), AbGroupCode.sum_eq_single n hn fun i _ hi ↦ by
    rw [coord_basisVec_of_ne hi, zero_intSmul], coord_basisVec_self, one_intSmul]

end ReverseMath
