module

public import ReverseMath.Algebra.VectorSpace
public import ReverseMath.Principles.ACA
public import ReverseMath.Algebra.Rational
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import ReverseMath.Algebra.FiniteSupport

/-!
# Bases of vector spaces and arithmetical comprehension

Over [`RCA₀`](##ReverseMath.RCA₀), the theorem that every countable vector space over a countable
field has a basis is equivalent to arithmetical comprehension ([`ACA`](##ReverseMath.ACA)). It is
already equivalent for vector spaces over the rational numbers ([Simpson2009], Theorem III.4.3).

* **`ACA` proves the theorem.** The vectors that are not linear combinations of vectors with smaller
  codes form a basis. Arithmetical comprehension gives this set, because its definition is
  arithmetical: it quantifies over finite sequences of coefficients, which are coded by numbers.
* **The theorem proves `ACA`** (the *reversal*). It is enough that the range of every injective
  function `f` exists, because this is equivalent to `ACA`
  ([`RCA₀.aca_iff_rangeInj`](##ReverseMath.RCA₀.aca_iff_rangeInj)). `RCA₀` constructs a vector space
  from `f` such that every basis of it computes the range of `f`; the docstring of
  `RCA₀.rangeInj_of_ratVectorSpaceBasis` explains how.

## Main definitions

* `VectorSpaceBasis`: every countable vector space over a countable field has a basis.
* `RatVectorSpaceBasis`: every countable vector space over the rational numbers has a basis.

## Main results

* `ACA₀.vectorSpaceBasis`: `ACA₀` proves `VectorSpaceBasis`.
* `RCA₀.rangeInj_of_ratVectorSpaceBasis`: over `RCA₀`, `RatVectorSpaceBasis` proves that the range
  of every injective function exists.
* `RCA₀.vectorSpaceBasis_iff_aca`, `RCA₀.ratVectorSpaceBasis_iff_aca`: over `RCA₀`, each of the two
  principles is equivalent to `ACA`.
* `aca₀_iff_vectorSpaceBasis`: `ACA₀` is `RCA₀` plus `VectorSpaceBasis`.

## Implementation notes

* [Simpson2009] lists the same basis by recursion: the next element is the least vector that does
  not depend on the earlier ones.
* For the reversal, [Simpson2009] uses the same vector space, a quotient of the free space with
  basis `x₀, x₁, …`, but computes the range of `f` differently: a basis of the quotient, together
  with the vectors `x_{2k} + m x_{2k+1}` for `k = f m`, gives a basis of the free space, and the
  coordinates of `x_{2k}` and `x_{2k+1}` in it show whether `k` is a value of `f`. The proof here
  works in the quotient only.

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

/-- Every countable vector space over the field of rational numbers has a basis that is a set of the
model ([Simpson2009], Theorem III.4.3 (3)). -/
def RatVectorSpaceBasis (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ V : VectorSpaceCode (ratField 𝔐), ∃ E ∈ 𝔐.sets, V.IsBasis E

variable {𝔐 : Model.{u}}

namespace VectorSpaceCode

section RCA

variable [RCA₀ 𝔐] {K : FieldCode 𝔐} {V : VectorSpaceCode K}

/-- The vectors that are not linear combinations of vectors with smaller codes. They form a
basis. -/
private def greedyBasis (V : VectorSpaceCode K) : Set 𝔐.N :=
  {v | v ∈ V.carrier ∧ ¬∃ s, lh s = v ∧ (V.lin (K.entry s) v).code = v}

/-- `v` is the code of a linear combination of elements of `E`. -/
private def InSpan (V : VectorSpaceCode K) (E : Set 𝔐.N) (v : 𝔐.N) : Prop :=
  ∃ s, (∀ i, K.entry s i ≠ 0 → i ∈ E) ∧ (V.lin (K.entry s) (lh s)).code = v

private lemma inSpan_iff {E : Set 𝔐.N} (v : V.Elem) :
    InSpan V E v.code ↔ ∃ c n, IsCoeff E n c ∧ V.lin c n = v := by
  refine ⟨fun ⟨s, hs, h⟩ ↦ ⟨_, _, isCoeff_entry s hs, AbGroupCode.Elem.ext h⟩, ?_⟩
  rintro ⟨c, n, hc, rfl⟩
  obtain ⟨s, rfl, rfl⟩ := hc.exists_entry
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
  obtain ⟨s, hl, hs⟩ := hd.exists_entry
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
    Model.DefinableFn (k := 2) fun v ↦ (V.lin (K.entry (v 0)) (v 1)).code := by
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
  obtain ⟨s, hl, hs⟩ : ∃ s, lh s = x ∧ (V.lin (K.entry s) x).code = x := by
    by_contra h
    exact hxE ⟨hx, h⟩
  rw [← hs]
  refine ACA₀.induction
    (P := fun n ↦ n ≤ x → InSpan V (greedyBasis V) (V.lin (K.entry s) n).code) (fun _ ↦ ?_)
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

/-! ### The reversal -/

section Reversal

variable [RCA₀ 𝔐]

/-- The condition on `p` and `q` under which `p x_{2k} + q x_{2k+1} = 0` is to hold in the vector
space of the reversal. If `k = f m`, the condition is `q = m p`, that is, the vector is the multiple
`p (x_{2k} + m x_{2k+1})`. If `k` is not a value of `f`, it is `p = q = 0`. -/
private def IsRel (f : 𝔐.N → 𝔐.N) (k : 𝔐.N) (p q : (ratField 𝔐).Elem) : Prop :=
  p = 0 ∧ q = 0 ∨ ∃ m, f m = k ∧ q = ratOf m * p

/-- `IsRel` is decidable. If `p ≠ 0`, the only possible `m` is `q / p`, and a number `m` is at most
the code of the rational number `m`. So it is enough to search up to the code of `q / p`. -/
private lemma isRel_iff {f : 𝔐.N → 𝔐.N} {k : 𝔐.N} {p q : (ratField 𝔐).Elem} : IsRel f k p q ↔
    p = 0 ∧ q = 0 ∨ ∃ m < (q * p⁻¹).code + 1, f m = k ∧ q = ratOf m * p := by
  refine or_congr_right' fun h ↦ ⟨fun ⟨m, hm, hq⟩ ↦ ⟨m, ?_, hm, hq⟩, fun ⟨m, _, h⟩ ↦ ⟨m, h⟩⟩
  have hp : p ≠ 0 := fun hp ↦ h ⟨hp, by rw [hq, hp, mul_zero]⟩
  rw [hq, mul_inv_cancel_right₀ hp]
  exact lt_succ_iff_le.2 (le_code_ratOf m)

/-- The subspace spanned by the vectors `x_{2k} + m x_{2k+1}` with `k = f m`, in the free vector
space with basis `x₀, x₁, …`. It is defined by a condition on the coefficients: for every `k`, those
of `x_{2k}` and `x_{2k+1}` satisfy `IsRel`. The sum of two such vectors satisfies it too, because
`f` is injective and so `k = f m` for at most one `m`. -/
private def relSubspace (f : 𝔐.N → 𝔐.N) (hf : Function.Injective f) :
    Submodule (ratField 𝔐).Elem (ratField 𝔐).finSupp where
  carrier := {a | ∀ k, IsRel f k (a.1 (2 * k)) (a.1 (2 * k + 1))}
  zero_mem' k := .inl ⟨rfl, rfl⟩
  add_mem' {a b} ha hb k := by
    simp only [Submodule.coe_add, Pi.add_apply]
    rcases ha k with ⟨h₁, h₂⟩ | ⟨m, hm, h⟩
    · rw [h₁, h₂, _root_.zero_add, _root_.zero_add]
      exact hb k
    rcases hb k with ⟨h₁, h₂⟩ | ⟨m', hm', h'⟩
    · rw [h₁, h₂, _root_.add_zero, _root_.add_zero]
      exact ha k
    · obtain rfl := hf (hm.trans hm'.symm)
      exact .inr ⟨m, hm, by rw [h, h', _root_.mul_add]⟩
  smul_mem' c a ha k := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine (ha k).imp (fun ⟨h₁, h₂⟩ ↦ by simp [h₁, h₂]) fun ⟨m, hm, h⟩ ↦ ⟨m, hm, ?_⟩
    rw [h]
    ring

/-- It is decidable whether a finite sequence names a vector of the subspace, that is, names `0` in
the quotient: `IsRel` has to be checked only for the `k` below the length of the sequence. -/
private lemma relSubspace_mem_sets {f : 𝔐.N → 𝔐.N} (hf : Function.Injective f) (hf' : f ∈ 𝔐.funs) :
    {s | (relSubspace f hf).mkQ ((ratField 𝔐).finSuppPres.val s) = 0} ∈ 𝔐.sets := by
  have h (s : 𝔐.N) : (relSubspace f hf).mkQ ((ratField 𝔐).finSuppPres.val s) = 0 ↔
      ∀ k < lh s, IsRel f k ((ratField 𝔐).entry s (2 * k)) ((ratField 𝔐).entry s (2 * k + 1)) := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
    rcases lt_or_ge k (lh s) with hk | hk
    · exact h k hk
    · have h₁ : lh s ≤ 2 * k := hk.trans (le_mul_of_one_le_left (by simp) one_le_two)
      exact .inl ⟨RingCode.entry_of_le h₁, RingCode.entry_of_le (h₁.trans (by simp))⟩
  simp only [h, isRel_iff]
  exact RCA₀.setOf_mem

/-- The presentation of the vector space with generators `x₀, x₁, …` and relations
`x_{2k} + m x_{2k+1} = 0` for `k = f m`. The space is the quotient of the free vector space by
`relSubspace`. -/
private noncomputable def relPres (f : 𝔐.N → 𝔐.N) (hf : Function.Injective f) (hf' : f ∈ 𝔐.funs) :
    Presentation 𝔐 ((ratField 𝔐).finSupp ⧸ relSubspace f hf) :=
  (ratField 𝔐).finSuppPres.quotient (relSubspace f hf).mkQ.toAddMonoidHom
    (Submodule.mkQ_surjective _) (by simp only [sub_eq_add_neg]; rm_definability)
    (relSubspace_mem_sets hf hf')

/-- If a family of vectors of the free vector space has definable codes, so has the family of their
classes in the quotient. -/
private lemma definable_relPres {f : 𝔐.N → 𝔐.N} (hf : Function.Injective f) (hf' : f ∈ 𝔐.funs)
    {n : ℕ} {a : (Fin n → 𝔐.N) → (ratField 𝔐).finSupp}
    (ha : Model.DefinableFn fun v ↦ (ratField 𝔐).finSuppPres.code (a v)) :
    Model.DefinableFn fun v ↦ (relPres f hf hf').code ((relSubspace f hf).mkQ (a v)) :=
  Presentation.definableFn_code_map (hπ := Submodule.mkQ_surjective _) _ ha

/-- `p x_{2k} + q x_{2k+1}` is in the subspace iff it is `0` or a multiple of `x_{2k} + m x_{2k+1}`
with `k = f m`. -/
private lemma gen_mem_relSubspace {f : 𝔐.N → 𝔐.N} (hf : Function.Injective f) {k : 𝔐.N}
    {p q : (ratField 𝔐).Elem} :
    p • (ratField 𝔐).gen (2 * k) + q • (ratField 𝔐).gen (2 * k + 1) ∈ relSubspace f hf ↔
      IsRel f k p q := by
  have hne (i j : 𝔐.N) : 2 * i ≠ 2 * j + 1 := (RCA₀.two_mul_add_one_ne_two_mul j i).symm
  have hval (i : 𝔐.N) : (p • (ratField 𝔐).gen (2 * k) + q • (ratField 𝔐).gen (2 * k + 1)).1 i =
      p * ((ratField 𝔐).gen (2 * k)).1 i + q * ((ratField 𝔐).gen (2 * k + 1)).1 i := rfl
  have h₁ : (p • (ratField 𝔐).gen (2 * k) + q • (ratField 𝔐).gen (2 * k + 1)).1 (2 * k) = p := by
    rw [hval, RingCode.gen_self, RingCode.gen_of_ne (hne k k)]
    simp
  have h₂ : (p • (ratField 𝔐).gen (2 * k) + q • (ratField 𝔐).gen (2 * k + 1)).1 (2 * k + 1) =
      q := by
    rw [hval, RingCode.gen_self, RingCode.gen_of_ne (hne k k).symm]
    simp
  refine ⟨fun h ↦ by simpa only [h₁, h₂] using h k, fun h i ↦ ?_⟩
  rcases eq_or_ne i k with rfl | hi
  · rwa [h₁, h₂]
  · have hi' : 2 * i ≠ 2 * k := fun h ↦ hi (mul_left_cancel₀ two_ne_zero h)
    refine .inl ⟨?_, ?_⟩
    · rw [hval, RingCode.gen_of_ne hi', RingCode.gen_of_ne (hne i k)]
      simp
    · rw [hval, RingCode.gen_of_ne (hne k i).symm,
        RingCode.gen_of_ne fun h ↦ hi' (add_right_cancel h)]
      simp

/-- The vector space of the reversal, as a coded vector space of the model: it has vectors
`x₀, x₁, …` such that `x_{2k} + m x_{2k+1} = 0` if `k = f m`, while `x_{2k}` and `x_{2k+1}` are
linearly independent if `k` is not a value of `f`. -/
private lemma exists_vectorSpace {f : 𝔐.N → 𝔐.N} (hf : Function.Injective f) (hf' : f ∈ 𝔐.funs) :
    ∃ (V : VectorSpaceCode (ratField 𝔐)) (x : 𝔐.N → V.Elem),
      (Model.DefinableFn (k := 1) fun v ↦ (x (v 0)).code) ∧
      ∀ k p q, p • x (2 * k) + q • x (2 * k + 1) = 0 ↔ IsRel f k p q := by
  let P := relPres f hf hf'
  let π := (relSubspace f hf).mkQ
  have hadd : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) + P.val (v 1)) :=
    definable_relPres hf hf' (a := fun v ↦
      (ratField 𝔐).finSuppPres.val (v 0) + (ratField 𝔐).finSuppPres.val (v 1))
      (by rm_definability)
  have hneg : Model.DefinableFn (k := 1) fun v ↦ P.code (-P.val (v 0)) :=
    definable_relPres hf hf' (a := fun v ↦ -(ratField 𝔐).finSuppPres.val (v 0))
      (by rm_definability)
  have hsmul : Model.DefinableFn (k := 2) fun v ↦
      P.code ((ratField 𝔐).ofCode (v 0) • P.val (v 1)) :=
    definable_relPres hf hf' (a := fun v ↦
      (ratField 𝔐).ofCode (v 0) • (ratField 𝔐).finSuppPres.val (v 1))
      (.code_finSupp_smul (by rm_definability) (by rm_definability))
  let e : (P.toVectorSpace hadd hneg hsmul).Elem ≃ₗ[(ratField 𝔐).Elem] _ :=
    Presentation.vectorSpaceEquiv hadd hneg hsmul
  refine ⟨_, fun n ↦ e.symm (π ((ratField 𝔐).gen n)), definable_relPres hf hf' (a := fun v ↦
    (ratField 𝔐).gen (v 0)) (.code_gen (.var 0)), fun k p q ↦ ?_⟩
  have : p • e.symm (π ((ratField 𝔐).gen (2 * k))) +
      q • e.symm (π ((ratField 𝔐).gen (2 * k + 1))) =
      e.symm (π (p • (ratField 𝔐).gen (2 * k) + q • (ratField 𝔐).gen (2 * k + 1))) := by
    simp only [map_add, map_smul]
  rw [this, map_eq_zero_iff e.symm e.symm.injective, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, gen_mem_relSubspace]

open VectorSpaceCode

/-- The vectors `v` and `w` have coordinates `c` and `d` over `E` with `c i * d j ≠ c j * d i` for
some `i` and `j`. In other words, the matrix with the rows `c` and `d` has a nonzero `2 × 2` minor.
The coordinates are given by finite sequences `s` and `t`, so this is a `Σ⁰₁` condition. -/
private def HasMinor (V : VectorSpaceCode (ratField 𝔐)) (E : Set 𝔐.N) (v w : V.Elem) : Prop :=
  ∃ s t, (∀ i < lh s, (ratField 𝔐).entry s i ≠ 0 → i ∈ E) ∧
    (∀ i < lh t, (ratField 𝔐).entry t i ≠ 0 → i ∈ E) ∧
    V.lin ((ratField 𝔐).entry s) (lh s) = v ∧ V.lin ((ratField 𝔐).entry t) (lh t) = w ∧
    ∃ i j, (ratField 𝔐).entry s i * (ratField 𝔐).entry t j ≠
      (ratField 𝔐).entry s j * (ratField 𝔐).entry t i

/-- Over a basis `E`, two vectors `v` and `w` have a nonzero `2 × 2` minor iff they are linearly
independent. Let `c` and `d` be their coordinates.

* If `p v + q w = 0`, then `p (c i) + q (d i) = 0` for all `i`, because `E` is linearly independent.
  If `c i * d j ≠ c j * d i`, the equations for `i` and `j` have only the solution `p = q = 0`.
* If `v` and `w` are linearly independent, then `w ≠ 0`, so `d j ≠ 0` for some `j`. If all minors
  were `0`, then `(d j) v - (c j) w = 0`, a nontrivial relation. -/
private lemma hasMinor_iff {V : VectorSpaceCode (ratField 𝔐)} {E : Set 𝔐.N} (hE : V.IsBasis E)
    (v w : V.Elem) : HasMinor V E v w ↔
      ∀ p q : (ratField 𝔐).Elem, p • v + q • w = 0 → p = 0 ∧ q = 0 := by
  have hcoeff (s : 𝔐.N) (hs : ∀ i < lh s, (ratField 𝔐).entry s i ≠ 0 → i ∈ E) :
      IsCoeff E (lh s) ((ratField 𝔐).entry s) :=
    isCoeff_entry s fun i hi ↦ hs i ((isCoeff_entry (E := Set.univ) s
      fun _ _ ↦ trivial).lt_of_ne_zero i hi) hi
  constructor
  · rintro ⟨s, t, hs, ht, rfl, rfl, i, j, hij⟩ p q h
    obtain ⟨hc, hlin⟩ := (hcoeff s hs).lin_combination (V := V) p q (hcoeff t ht)
    have h₀ (i : 𝔐.N) := hE.eq_zero hc (hlin.trans h) i
    have h' := sub_ne_zero.2 hij
    refine ⟨(mul_eq_zero.1 ?_).resolve_right h', (mul_eq_zero.1 ?_).resolve_right h'⟩
    · linear_combination (ratField 𝔐).entry t j * h₀ i - (ratField 𝔐).entry t i * h₀ j
    · linear_combination (ratField 𝔐).entry s i * h₀ j - (ratField 𝔐).entry s j * h₀ i
  · intro hind
    obtain ⟨c, ⟨n, hc, rfl⟩, -⟩ := hE.2 v
    obtain ⟨d, ⟨m, hd, rfl⟩, -⟩ := hE.2 w
    obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
      by_contra! h
      obtain rfl : d = fun _ ↦ 0 := funext h
      exact one_ne_zero (hind 0 1 (by rw [lin_zero, smul_zero, zero_smul, _root_.add_zero])).2
    by_contra hQ
    have hminor (i : 𝔐.N) : c i * d j = c j * d i := by
      by_contra hi
      obtain ⟨s, rfl, rfl⟩ := hc.exists_entry
      obtain ⟨t, rfl, rfl⟩ := hd.exists_entry
      exact hQ ⟨s, t, fun i _ ↦ hc.mem_of_ne_zero i, fun i _ ↦ hd.mem_of_ne_zero i, rfl, rfl,
        i, j, hi⟩
    obtain ⟨-, hlin⟩ := hc.lin_combination (V := V) (d j) (-c j) hd
    have h₀ : (fun i ↦ d j * c i + -c j * d i) = fun _ ↦ 0 :=
      funext fun i ↦ by linear_combination hminor i
    rw [h₀, lin_zero] at hlin
    exact hj (hind _ _ hlin.symm).1

/-- **[Simpson2009], Theorem III.4.3** (Friedman, Simpson and Smith): if every countable vector
space over the rational numbers has a basis, the range of every injective function `f` exists.

Take the vector space over the rational numbers with generators `x₀, x₁, …` and the relation
`x_{2k} + m x_{2k+1} = 0` whenever `k = f m`. The two generators `x_{2k}` and `x_{2k+1}` are
linearly dependent iff `k` is in the range of `f`. `RCA₀` can construct this space, because `m`
occurs in the relation as a coefficient: whether `p x_{2k} + q x_{2k+1} = 0` with `p ≠ 0` depends
only on whether `q / p` is a number `m` of the model with `f m = k`.

"`k` is in the range of `f`" is a `Σ⁰₁` condition by definition. A basis makes its negation `Σ⁰₁` as
well: `x_{2k}` and `x_{2k+1}` are linearly independent iff some `2 × 2` minor of their coordinates
is not `0`. So the range is `Δ⁰₁` in `f` and the basis, and `RCA₀` proves that it exists. -/
theorem RCA₀.rangeInj_of_ratVectorSpaceBasis (h : RatVectorSpaceBasis 𝔐) : RangeInj 𝔐 := by
  intro f hf' hf
  obtain ⟨V, x, hx, hrel⟩ := exists_vectorSpace hf hf'
  obtain ⟨E, hE, hbasis⟩ := h V
  have hiff (k : 𝔐.N) : ¬HasMinor V E (x (2 * k)) (x (2 * k + 1)) ↔ ∃ m, f m = k := by
    rw [hasMinor_iff hbasis]
    simp only [hrel]
    refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ h ↦
      one_ne_zero (h 1 (ratOf m) (.inr ⟨m, hm, (mul_one _).symm⟩)).1⟩
    by_contra hk
    exact h fun p q h ↦ h.resolve_right fun ⟨m, hm, _⟩ ↦ hk ⟨m, hm⟩
  have hdef : 𝔐.DefinablePred (𝚺⁰ 1) fun k ↦ HasMinor V E (x (2 * k)) (x (2 * k + 1)) := by
    unfold HasMinor lin
    rm_definability
  exact RCA₀.setOf_mem (P := fun k ↦ ∃ m, f m = k) (by rm_definability)
    ((Model.Definable.not_pi hdef).of_iff fun v ↦ hiff (v 0))

/-- Over `RCA₀`, the existence of bases for countable vector spaces over the rational numbers is
equivalent to arithmetical comprehension ([Simpson2009], Theorem III.4.3, (1) ↔ (3)). -/
theorem RCA₀.ratVectorSpaceBasis_iff_aca : RatVectorSpaceBasis 𝔐 ↔ ACA 𝔐 := by
  refine ⟨fun h ↦ aca_iff_rangeInj.2 (rangeInj_of_ratVectorSpaceBasis h), fun h V ↦ ?_⟩
  have : ACA₀ 𝔐 := (aca₀_iff 𝔐).2 ⟨‹RCA₀ 𝔐›, h⟩
  exact ACA₀.vectorSpaceBasis _ V

/-- Over `RCA₀`, the existence of bases for countable vector spaces is equivalent to arithmetical
comprehension ([Simpson2009], Theorem III.4.3, (1) ↔ (2)). -/
theorem RCA₀.vectorSpaceBasis_iff_aca : VectorSpaceBasis 𝔐 ↔ ACA 𝔐 := by
  refine ⟨fun h ↦ ratVectorSpaceBasis_iff_aca.1 (h _), fun h ↦ ?_⟩
  have : ACA₀ 𝔐 := (aca₀_iff 𝔐).2 ⟨‹RCA₀ 𝔐›, h⟩
  exact ACA₀.vectorSpaceBasis

end Reversal

/-- `ACA₀` is `RCA₀` plus the existence of bases for countable vector spaces ([Simpson2009], Theorem
III.4.3). -/
theorem aca₀_iff_vectorSpaceBasis (𝔐 : Model.{u}) :
    ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, VectorSpaceBasis 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.vectorSpaceBasis_iff_aca.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.vectorSpaceBasis_iff_aca.1 h⟩⟩

end ReverseMath
