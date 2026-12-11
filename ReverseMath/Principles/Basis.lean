module

public import ReverseMath.Algebra.VectorSpace
public import ReverseMath.Principles.ACA
import Mathlib.Tactic.Module

/-!
# Bases of vector spaces, from arithmetical comprehension

Over [`RCA₀`](##ReverseMath.RCA₀), arithmetical comprehension ([`ACA`](##ReverseMath.ACA)) proves
that every countable vector space over a countable field has a basis ([Simpson2009], Lemma III.4.2).
The vectors that are not linear combinations of vectors with smaller codes form one. Arithmetical
comprehension gives this set, because its definition is arithmetical: it quantifies over finite
sequences of coefficients, which are coded by numbers.

## Main definitions

* `VectorSpaceBasis`: every countable vector space over a countable field has a basis.

## Main results

* `ACA₀.vectorSpaceBasis`: `ACA₀` proves `VectorSpaceBasis`.

## Implementation notes

* [Simpson2009] lists the same basis by recursion: the next element is the least vector that does
  not depend on the earlier ones.

## References

* [Simpson2009], §III.4
* [FriedmanSimpsonSmith1983]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

/-- Every countable vector space over a countable field has a basis that is a set of the model
([Simpson2009], Theorem III.4.3 (2)). -/
def VectorSpaceBasis (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ (K : FieldCode 𝔐) (V : VectorSpaceCode K), ∃ E ∈ 𝔐.sets, V.IsBasis E

variable {𝔐 : Model.{u}}

namespace VectorSpaceCode

section RCA

variable [RCA₀ 𝔐] {K : FieldCode 𝔐} {V : VectorSpaceCode K}

/-- The vectors that are not linear combinations of vectors with smaller codes. They form a
basis. -/
private def greedyBasis (V : VectorSpaceCode K) : Set 𝔐.N :=
  {v | v ∈ V.carrier ∧ ¬∃ s, lh s = v ∧ (V.lin (coeffs K s) v).code = v}

/-- `v` is the code of a linear combination of elements of `E`. -/
private def InSpan (V : VectorSpaceCode K) (E : Set 𝔐.N) (v : 𝔐.N) : Prop :=
  ∃ s, (∀ i, coeffs K s i ≠ 0 → i ∈ E) ∧ (V.lin (coeffs K s) (lh s)).code = v

private lemma inSpan_iff {E : Set 𝔐.N} (v : V.Elem) :
    InSpan V E v.code ↔ ∃ c n, IsCoeff E n c ∧ V.lin c n = v := by
  refine ⟨fun ⟨s, hs, h⟩ ↦ ⟨_, _, isCoeff_coeffs s hs, AbGroupCode.Elem.ext h⟩, ?_⟩
  rintro ⟨c, n, hc, rfl⟩
  obtain ⟨s, rfl, rfl⟩ := hc.exists_coeffs
  exact ⟨s, hc.mem_of_ne_zero, rfl⟩

private lemma InSpan.zero {E : Set 𝔐.N} : InSpan V E (0 : V.Elem).code :=
  (inSpan_iff 0).2 ⟨_, 0, .zero, lin_zero⟩

/-- The span of `E` is closed under `v + a w`. -/
private lemma InSpan.add_smul {E : Set 𝔐.N} {v w : V.Elem} (hv : InSpan V E v.code)
    (hw : InSpan V E w.code) (a : K.Elem) : InSpan V E (v + a • w).code := by
  obtain ⟨c, n, hc, rfl⟩ := (inSpan_iff v).1 hv
  obtain ⟨d, m, hd, rfl⟩ := (inSpan_iff w).1 hw
  have hc' := hc.mono subset_rfl (le_max_left n m)
  have hd' := (hd.mono subset_rfl (le_max_right n m)).mul a
  refine (inSpan_iff _).2 ⟨_, _, hc'.add hd', ?_⟩
  rw [lin_add hc'.definable hd'.definable, lin_mul _ hd.definable,
    hc.lin_eq (le_max_left n m), hd.lin_eq (le_max_right n m)]

/-- `greedyBasis V` is linearly independent. In a nontrivial combination with value `0`, the vector
with the greatest code would be a combination of the others, which have smaller codes. -/
private lemma eq_zero_of_lin_greedyBasis {c : 𝔐.N → K.Elem} {n : 𝔐.N}
    (hc : IsCoeff (greedyBasis V) n c) (h0 : V.lin c n = 0) (i : 𝔐.N) : c i = 0 := by
  classical
  have hcdef := hc.definable
  obtain ⟨m, hm, hmin⟩ := RCA₀.least_number (P := fun m ↦ ∀ i < n, m ≤ i → c i = 0) (a := n)
    fun i hi hni ↦ absurd hni (not_le.2 hi)
  have hm' (i : 𝔐.N) (hmi : m ≤ i) : c i = 0 := by
    by_contra h
    exact h (hm i (hc.lt_of_ne_zero i h) hmi)
  rcases zero_or_succ m with rfl | ⟨k, rfl⟩
  · exact hm' i zero_le
  -- now `k` is the vector with the greatest code that has a nonzero coefficient
  exfalso
  have hk : c k ≠ 0 := by
    intro h
    refine hmin k (lt_add_one k) fun i _ hki ↦ ?_
    rcases hki.lt_or_eq with hki | rfl
    exacts [hm' i (succ_le_iff_lt.2 hki), h]
  have hkE := hc.mem_of_ne_zero k hk
  have h1 : V.lin c k + c k • V.ofCode k = 0 := by
    have hck : IsCoeff (greedyBasis V) (k + 1) c :=
      ⟨hcdef, hc.mem_of_ne_zero, fun i hi ↦ not_le.1 fun hki ↦ hi (hm' i hki)⟩
    rw [← h0, hck.lin_eq (V := V) (succ_le_iff_lt.2 (hc.lt_of_ne_zero k hk)), lin, lin,
      AbGroupCode.sum_succ]
  -- the family `-(c k)⁻¹ c` below `k` expresses `k` by smaller vectors
  let d (i : 𝔐.N) : K.Elem := if i < k then -(c k)⁻¹ * c i else 0
  have hd : IsCoeff Set.univ k d := by
    refine ⟨?_, fun _ _ ↦ trivial, fun i hi ↦ ?_⟩
    · have h (i : 𝔐.N) : (d i).code = if i < k then (-(c k)⁻¹ * c i).code else K.zero := by
        unfold d
        split_ifs <;> rfl
      simp only [h]
      rm_definability
    · by_contra h
      exact hi (ite_eq_right h)
  obtain ⟨s, hl, hs⟩ := hd.exists_coeffs
  refine hkE.2 ⟨s, hl, ?_⟩
  have h2 : V.lin d k = -(c k)⁻¹ • V.lin c k := by
    rw [← lin_mul _ hcdef]
    have := hd.definable
    exact AbGroupCode.sum_congr fun i hi ↦ by simp only [d, ite_eq_left hi]
  rw [hs, h2, eq_neg_of_add_eq_zero_left h1, smul_neg, neg_smul, neg_neg, inv_smul_smul₀ hk,
    AbGroupCode.code_ofCode_of_mem hkE.1]

end RCA

variable [ACA₀ 𝔐] {K : FieldCode 𝔐} {V : VectorSpaceCode K}

private lemma definable_code_lin :
    Model.DefinableFn (k := 2) fun v ↦ (V.lin (coeffs K (v 0)) (v 1)).code := by
  unfold lin
  rm_definability

private lemma greedyBasis_mem : greedyBasis V ∈ 𝔐.sets := by
  have hcar := V.carrier_mem
  have hlin := definable_code_lin (V := V)
  exact ACA₀.setOf_mem

/-- `greedyBasis V` spans `V`, by induction on the codes of the vectors. A vector outside
`greedyBasis V` is a combination of smaller vectors, and these are in the span. -/
private lemma inSpan_greedyBasis (v : V.Elem) : InSpan V (greedyBasis V) v.code := by
  classical
  have hcar := V.carrier_mem
  have hlin := definable_code_lin (V := V)
  have hE := greedyBasis_mem (V := V)
  have hS : 𝔐.DefinablePred .arith (InSpan V (greedyBasis V)) := by
    unfold InSpan
    rm_definability
  refine RCA₀.strong_induction (P := fun x ↦ x ∈ V.carrier → InSpan V (greedyBasis V) x)
    (fun x ih hx ↦ ?_) v.code (ACA₀.deltaDefinable (by rm_definability)).1 v.code_mem
  by_cases hxE : x ∈ greedyBasis V
  · exact (inSpan_iff (V.elem x hx)).2 ⟨_, x + 1, .single hxE (lt_add_one x), by
      rw [lin_single (lt_add_one x), AbGroupCode.ofCode_of_mem hx]⟩
  obtain ⟨s, hl, hs⟩ : ∃ s, lh s = x ∧ (V.lin (coeffs K s) x).code = x := by
    by_contra h
    exact hxE ⟨hx, h⟩
  rw [← hs]
  refine ACA₀.induction
    (P := fun n ↦ n ≤ x → InSpan V (greedyBasis V) (V.lin (coeffs K s) n).code) (fun _ ↦ ?_)
    (fun n ihn hn ↦ ?_) x (by rm_definability) le_rfl
  · rw [lin, AbGroupCode.sum_zero]
    exact .zero
  · have hn : n < x := succ_le_iff_lt.1 hn
    rw [lin, AbGroupCode.sum_succ]
    refine (ihn hn.le).add_smul ?_ _
    by_cases hnV : n ∈ V.carrier
    · rw [AbGroupCode.code_ofCode_of_mem hnV]
      exact ih n hn hnV
    · rw [AbGroupCode.ofCode_of_notMem hnV]
      exact .zero

end VectorSpaceCode

/-- **[Simpson2009], Lemma III.4.2** (Friedman, Simpson and Smith): `ACA₀` proves that every
countable vector space has a basis. The basis consists of the vectors that are not linear
combinations of vectors with smaller codes. -/
theorem ACA₀.vectorSpaceBasis [ACA₀ 𝔐] : VectorSpaceBasis 𝔐 := fun _ V ↦
  ⟨V.greedyBasis, V.greedyBasis_mem, V.isBasis_of_span_of_indep (fun _ h ↦ h.1)
    (fun v ↦ (V.inSpan_iff v).1 (V.inSpan_greedyBasis v)) fun _ _ ↦ V.eq_zero_of_lin_greedyBasis⟩

end ReverseMath
