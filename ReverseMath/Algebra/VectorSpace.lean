module

public import ReverseMath.Algebra.Ring
public import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Countable vector spaces

A countable vector space over a countable field `K`, in a model of
[`RCA₀`](##ReverseMath.RCA₀), is a countable abelian group with a multiplication by the elements of
`K` ([Simpson2009], Definition III.4.1). This file defines these codes, linear combinations and
bases.

## Main definitions

* `VectorSpaceCode K`: a countable vector space over `K`.
* `VectorSpaceCode.IsCoeff E n c`: `c` is a family of coefficients that are `0` except at elements
  of `E` below `n`.
* `VectorSpaceCode.lin V c n`: the linear combination `∑ c v · v` over the vectors `v` with code
  below `n`.
* `VectorSpaceCode.IsBasis V E`: every vector is a linear combination of elements of `E` for exactly
  one family of coefficients.

## Main results

* `VectorSpaceCode.isBasis_of_span_of_indep`: a set that spans the space and is linearly independent
  is a basis.
* `VectorSpaceCode.IsBasis.eq_zero`: a basis is linearly independent.

## Implementation notes

* [Simpson2009] writes a linear combination as `∑ aₑ · e` over a finite set `E₀`, with all `aₑ ≠ 0`.
  Here a linear combination is given by the function `c` that takes every number `e` to its
  coefficient: `E₀` is the set of the `e` with `c e ≠ 0`. This is possible because vectors are
  numbers, and it ensures that no vector occurs twice in a combination.

## References

* [Simpson2009], §III.4
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

/-- A countable vector space over the countable field `K` ([Simpson2009], Definition III.4.1): a
countable abelian group with a scalar multiplication that satisfies the axioms of vector spaces. -/
structure VectorSpaceCode {𝔐 : Model.{u}} [RCA₀ 𝔐] (K : FieldCode 𝔐) extends AbGroupCode 𝔐 where
  /-- Scalar multiplication. -/
  smul : 𝔐.N → 𝔐.N → 𝔐.N
  /-- Scalar multiplication is a function of the model. -/
  smul_mem_funs : (fun p ↦ smul (π₁ p) (π₂ p)) ∈ 𝔐.funs
  /-- The carrier is closed under multiplication by scalars. -/
  smul_mem : ∀ a ∈ K.carrier, ∀ v ∈ carrier, smul a v ∈ carrier
  /-- `1 v = v`. -/
  one_smul : ∀ v ∈ carrier, smul K.one v = v
  /-- `(a b) v = a (b v)`. -/
  mul_smul : ∀ a ∈ K.carrier, ∀ b ∈ K.carrier, ∀ v ∈ carrier,
    smul (K.mul a b) v = smul a (smul b v)
  /-- `a (v + w) = a v + a w`. -/
  smul_add : ∀ a ∈ K.carrier, ∀ v ∈ carrier, ∀ w ∈ carrier,
    smul a (add v w) = add (smul a v) (smul a w)
  /-- `(a + b) v = a v + b v`. -/
  add_smul : ∀ a ∈ K.carrier, ∀ b ∈ K.carrier, ∀ v ∈ carrier,
    smul (K.add a b) v = add (smul a v) (smul b v)

namespace VectorSpaceCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {K : FieldCode 𝔐}

/-- The vectors of the space `V`, as a type (`AbGroupCode.Elem`). -/
abbrev Elem (V : VectorSpaceCode K) : Type u := V.toAbGroupCode.Elem

variable {V : VectorSpaceCode K}

noncomputable instance : SMul K.Elem V.Elem :=
  ⟨fun a v ↦ V.elem (V.smul a.code v.code) (V.smul_mem _ a.code_mem _ v.code_mem)⟩

/-- The code of `a v`. -/
lemma code_smul (a : K.Elem) (v : V.Elem) : (a • v).code = V.smul a.code v.code := rfl

private lemma elem_smul_add (a : K.Elem) (v w : V.Elem) : a • (v + w) = a • v + a • w :=
  AbGroupCode.Elem.ext (V.smul_add _ a.code_mem _ v.code_mem _ w.code_mem)

private lemma elem_add_smul (a b : K.Elem) (v : V.Elem) : (a + b) • v = a • v + b • v :=
  AbGroupCode.Elem.ext (V.add_smul _ a.code_mem _ b.code_mem _ v.code_mem)

/-- The vectors of a coded vector space form a vector space. -/
noncomputable instance instModule : Module K.Elem V.Elem where
  one_smul v := AbGroupCode.Elem.ext (V.one_smul _ v.code_mem)
  mul_smul a b v := AbGroupCode.Elem.ext (V.mul_smul _ a.code_mem _ b.code_mem _ v.code_mem)
  smul_add := by exact elem_smul_add
  add_smul := by exact elem_add_smul
  smul_zero a := by
    have h := elem_smul_add a (0 : V.Elem) 0
    rw [_root_.add_zero] at h
    simpa using h
  zero_smul v := by
    have h := elem_add_smul 0 0 v
    rw [_root_.add_zero] at h
    simpa using h

end VectorSpaceCode

/-- The code of `a v` is definable from those of `a` and `v`. -/
@[rm_definability] lemma Model.DefinableFn.code_smul {𝔐 : Model.{u}} [RCA₀ 𝔐] {K : FieldCode 𝔐}
    {V : VectorSpaceCode K} {k : ℕ} {f : (Fin k → 𝔐.N) → K.Elem} {g : (Fin k → 𝔐.N) → V.Elem}
    (hf : DefinableFn fun v ↦ (f v).code) (hg : DefinableFn fun v ↦ (g v).code) :
    DefinableFn fun v ↦ (f v • g v).code :=
  (DefinableFn.of_pair_mem_funs V.smul_mem_funs).comp₂ (g := V.smul) hf hg

/-! ### Linear combinations and bases -/

namespace VectorSpaceCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {K : FieldCode 𝔐}

/-- `c` is a family of coefficients on the set `E`, below `n`: a function of the model with values
in `K` that is `0` except at elements of `E` below `n`. The `e` with `c e ≠ 0` form a finite subset
of `E`, and `c` stands for their linear combination `∑ c e · e`. -/
structure IsCoeff (E : Set 𝔐.N) (n : 𝔐.N) (c : 𝔐.N → K.Elem) : Prop where
  /-- The coefficients are given by a function of the model. -/
  definable : Model.DefinableFn (k := 1) fun v ↦ (c (v 0)).code
  /-- Only elements of `E` have nonzero coefficients. -/
  mem_of_ne_zero : ∀ i, c i ≠ 0 → i ∈ E
  /-- Only numbers below `n` have nonzero coefficients. -/
  lt_of_ne_zero : ∀ i, c i ≠ 0 → i < n

/-- The linear combination `∑ c i · i` over the vectors with code `i < n`. Numbers `i` that are not
codes of vectors contribute `0`. -/
noncomputable def lin (V : VectorSpaceCode K) (c : 𝔐.N → K.Elem) (n : 𝔐.N) : V.Elem :=
  V.sum (fun i ↦ c i • V.ofCode i) n

/-- `E` is a *basis* of `V`: a set of vectors such that every vector is a finite linear combination
`∑ c e · e` of elements of `E` for exactly one family `c` of coefficients
([Simpson2009], Definition III.4.1). -/
def IsBasis (V : VectorSpaceCode K) (E : Set 𝔐.N) : Prop :=
  E ⊆ V.carrier ∧ ∀ v : V.Elem, ∃! c : 𝔐.N → K.Elem, ∃ n, IsCoeff E n c ∧ V.lin c n = v

/-! ### Calculating with linear combinations -/

variable {V : VectorSpaceCode K} {E : Set 𝔐.N} {c d : 𝔐.N → K.Elem} {n m : 𝔐.N}

/-- The zero family. -/
lemma IsCoeff.zero : IsCoeff E n (fun _ ↦ (0 : K.Elem)) :=
  ⟨by rm_definability, fun _ h ↦ absurd rfl h, fun _ h ↦ absurd rfl h⟩

/-- The family with the single nonzero coefficient `1` at the element `e` of `E`. -/
lemma IsCoeff.single [DecidableEq 𝔐.N] {e : 𝔐.N} (he : e ∈ E) (hn : e < n) :
    IsCoeff E n (fun i ↦ if i = e then (1 : K.Elem) else 0) := by
  refine ⟨?_, fun i h ↦ ?_, fun i h ↦ ?_⟩
  · have h (i : 𝔐.N) : (if i = e then (1 : K.Elem) else 0).code =
        if i = e then K.one else K.zero := by split_ifs <;> rfl
    simp only [h]
    rm_definability
  all_goals
    obtain rfl : i = e := by by_contra h'; exact h (ite_eq_right h')
    assumption

/-- A family below `n` is a family below every larger number. -/
lemma IsCoeff.mono {E' : Set 𝔐.N} (hc : IsCoeff E n c) (hE : E ⊆ E') (hnm : n ≤ m) :
    IsCoeff E' m c :=
  ⟨hc.definable, fun i h ↦ hE (hc.mem_of_ne_zero i h),
    fun i h ↦ (hc.lt_of_ne_zero i h).trans_le hnm⟩

/-- Families of coefficients can be added. -/
lemma IsCoeff.add (hc : IsCoeff E n c) (hd : IsCoeff E n d) : IsCoeff E n (fun i ↦ c i + d i) := by
  have h₁ := hc.definable
  have h₂ := hd.definable
  have h (i : 𝔐.N) (hi : c i + d i ≠ 0) : c i ≠ 0 ∨ d i ≠ 0 := by
    by_contra! h
    exact hi (by rw [h.1, h.2, _root_.add_zero])
  exact ⟨by rm_definability, fun i hi ↦ (h i hi).elim (hc.mem_of_ne_zero i) (hd.mem_of_ne_zero i),
    fun i hi ↦ (h i hi).elim (hc.lt_of_ne_zero i) (hd.lt_of_ne_zero i)⟩

/-- Families of coefficients can be multiplied by a scalar. -/
lemma IsCoeff.mul (a : K.Elem) (hc : IsCoeff E n c) : IsCoeff E n (fun i ↦ a * c i) := by
  have h₁ := hc.definable
  have h (i : 𝔐.N) (hi : a * c i ≠ 0) : c i ≠ 0 := right_ne_zero_of_mul hi
  exact ⟨by rm_definability, fun i hi ↦ hc.mem_of_ne_zero i (h i hi),
    fun i hi ↦ hc.lt_of_ne_zero i (h i hi)⟩

/-- The zero family gives the vector `0`. -/
lemma lin_zero : V.lin (fun _ ↦ 0) n = 0 :=
  AbGroupCode.sum_eq_zero fun i _ ↦ zero_smul _ _

/-- Adding families adds the linear combinations. -/
lemma lin_add (hc : Model.DefinableFn (k := 1) fun v ↦ (c (v 0)).code)
    (hd : Model.DefinableFn (k := 1) fun v ↦ (d (v 0)).code) :
    V.lin (fun i ↦ c i + d i) n = V.lin c n + V.lin d n := by
  unfold lin
  rw [← AbGroupCode.sum_add]
  exact AbGroupCode.sum_congr fun i _ ↦ _root_.add_smul _ _ _

/-- Multiplying a family by a scalar multiplies the linear combination. -/
lemma lin_mul (a : K.Elem) (hc : Model.DefinableFn (k := 1) fun v ↦ (c (v 0)).code) :
    V.lin (fun i ↦ a * c i) n = a • V.lin c n := by
  unfold lin
  refine (AbGroupCode.sum_congr fun i _ ↦ SemigroupAction.mul_smul _ _ _).trans ?_
  exact (AbGroupCode.map_sum (DistribSMul.toAddMonoidHom V.Elem a) n).symm

/-- The linear combination does not depend on the bound. -/
lemma IsCoeff.lin_eq (hc : IsCoeff E n c) (hnm : n ≤ m) : V.lin c m = V.lin c n := by
  have := hc.definable
  refine AbGroupCode.sum_of_le hnm fun i hi _ ↦ ?_
  rw [not_not.1 (mt (hc.lt_of_ne_zero i) (not_lt.2 hi)), zero_smul]

/-- The family with the single coefficient `1` at `e` gives the vector `e`. -/
lemma lin_single [DecidableEq 𝔐.N] {e : 𝔐.N} (hn : e < n) :
    V.lin (fun i ↦ if i = e then 1 else 0) n = V.ofCode e := by
  have := (IsCoeff.single (K := K) (E := Set.univ) trivial hn).definable
  refine (AbGroupCode.sum_eq_single e hn fun i _ hi ↦ ?_).trans ?_
  · simp [hi]
  · simp

/-- The family of coefficients listed by the finite sequence `s`: the coefficient of `i` is the
`i`-th entry of `s`, and `0` from the end of `s` on. A formula can thus speak about all families of
coefficients by quantifying over numbers `s`, without quantifying over functions. -/
noncomputable def coeffs (K : FieldCode 𝔐) (s i : 𝔐.N) : K.Elem :=
  K.ofCode (if i < lh s then znth s i else K.zero)

/-- The families listed by finite sequences are definable. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_coeffs {k : ℕ}
    {f g : (Fin k → 𝔐.N) → 𝔐.N} (hf : Model.DefinableFn f) (hg : Model.DefinableFn g) :
    Model.DefinableFn fun v ↦ (coeffs K (f v) (g v)).code := by
  unfold coeffs
  rm_definability

/-- Every family below `n` is listed by a sequence of length `n`. -/
lemma IsCoeff.exists_coeffs (hc : IsCoeff E n c) : ∃ s, lh s = n ∧ coeffs K s = c := by
  have := hc.definable
  obtain ⟨s, -, hl, hs⟩ := RCA₀.exists_seq (f := fun i ↦ (c i).code) n
  refine ⟨s, hl, funext fun i ↦ ?_⟩
  unfold coeffs
  split_ifs with h
  · rw [hs i (hl ▸ h), AbGroupCode.ofCode_code]
  · rw [not_not.1 (mt (hc.lt_of_ne_zero i) (hl ▸ h))]
    exact AbGroupCode.ofCode_code 0

/-- The family listed by a sequence of length `n` is a family below `n`. -/
lemma isCoeff_coeffs (s : 𝔐.N) (hE : ∀ i, coeffs K s i ≠ 0 → i ∈ E) :
    IsCoeff E (lh s) (coeffs K s) := by
  refine ⟨by rm_definability, hE, fun i h ↦ ?_⟩
  by_contra hi
  refine h ?_
  rw [coeffs, ite_eq_right hi]
  exact AbGroupCode.ofCode_code 0

/-- `E` is a basis if it spans `V` and is linearly independent: only the zero family of coefficients
on `E` gives the vector `0`. -/
lemma isBasis_of_span_of_indep (hE : E ⊆ V.carrier)
    (span : ∀ v : V.Elem, ∃ c n, IsCoeff E n c ∧ V.lin c n = v)
    (indep : ∀ c n, IsCoeff E n c → V.lin c n = 0 → ∀ i, c i = 0) : V.IsBasis E := by
  refine ⟨hE, fun v ↦ ?_⟩
  obtain ⟨c, n, hc, hcv⟩ := span v
  refine ⟨c, ⟨n, hc, hcv⟩, fun d ⟨m, hd, hdv⟩ ↦ funext fun i ↦ ?_⟩
  have hc' := hc.mono subset_rfl (le_max_left n m)
  have hd' := (hd.mono subset_rfl (le_max_right n m)).mul (-1)
  have h := indep _ _ (hd'.add hc') ?_ i
  · linear_combination -h
  · rw [lin_add hd'.definable hc'.definable, lin_mul _ hd.definable,
      hc.lin_eq (le_max_left n m), hd.lin_eq (le_max_right n m), hcv, hdv]
    simp

/-- A basis is linearly independent. -/
lemma IsBasis.eq_zero (hE : V.IsBasis E) (hc : IsCoeff E n c) (h : V.lin c n = 0) (i : 𝔐.N) :
    c i = 0 := by
  obtain ⟨d, -, hd⟩ := hE.2 0
  have h₁ := hd c ⟨n, hc, h⟩
  have h₂ := hd (fun _ ↦ 0) ⟨n, .zero, lin_zero⟩
  exact congrFun (h₁.trans h₂.symm) i

end VectorSpaceCode

end ReverseMath
