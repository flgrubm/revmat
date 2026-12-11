module

public import ReverseMath.Algebra.Group
public import ReverseMath.Principles.ACA
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.LinearCombination
import ReverseMath.Algebra.FiniteSupport
import ReverseMath.Algebra.Rational

/-!
# Torsion subgroups and arithmetical comprehension

A torsion element of an abelian group is an `a` with `n a = 0` for some `n ≥ 1`. Over
[`RCA₀`](##ReverseMath.RCA₀), the theorem that every countable abelian group has a subgroup that
consists of its torsion elements is equivalent to arithmetical comprehension
([`ACA`](##ReverseMath.ACA); [Simpson2009], Theorem III.6.2).

* **`ACA` proves the theorem.** Arithmetical comprehension is used only to show that the torsion
  elements form a set of the model. The condition `∃ n ≥ 1, n a = 0` that defines them is `Σ⁰₁`,
  hence arithmetical.
* **The theorem proves `ACA`** (the *reversal*). It is enough that the range of every injective
  function `f` exists, because this is equivalent to `ACA`
  ([`RCA₀.aca_iff_rangeInj`](##ReverseMath.RCA₀.aca_iff_rangeInj)). `RCA₀` constructs an abelian
  group from `f` such that its torsion subgroup computes the range of `f`; the docstring of
  `RCA₀.rangeInj_of_torsionSubgroup` explains how.

## Main definitions

* `AbGroupCode.IsTorsion a`: `a` is a torsion element.
* `TorsionSubgroup`: every countable abelian group has a subgroup that consists of its torsion
  elements.

## Main results

* `ACA₀.torsionSubgroup`: `ACA₀` proves `TorsionSubgroup`.
* `RCA₀.rangeInj_of_torsionSubgroup`: over `RCA₀`, `TorsionSubgroup` proves that the range of every
  injective function exists.
* `RCA₀.torsionSubgroup_iff_aca`: over `RCA₀`, `TorsionSubgroup` is equivalent to `ACA`.
* `aca₀_iff_torsionSubgroup`: `ACA₀` is `RCA₀` plus `TorsionSubgroup`.

## Implementation notes

* In the group of the reversal, [Simpson2009] gives the generators the orders `2m + 1` instead of
  `m + 1`. Then every element has a unique representative with coefficients between `-m` and `m`.
  Here the representatives are the least names
  ([`Algebra.Presentation`](##ReverseMath.Algebra.Presentation)), so the orders need not be odd.

## References

* [Simpson2009], §III.6
* [FriedmanSimpsonSmith1983]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

/-- `a` is a torsion element: `n a = 0` for some `n ≥ 1`, where `n` is any number of the model
([Simpson2009], Definition III.6.1). -/
def AbGroupCode.IsTorsion {𝔐 : Model.{u}} [RCA₀ 𝔐] {G : AbGroupCode 𝔐} (a : G.Elem) : Prop :=
  ∃ n, 0 < n ∧ G.nmul n a = 0

/-- Every countable abelian group has a subgroup that consists of its torsion elements and is a set
of the model ([Simpson2009], Theorem III.6.2). -/
def TorsionSubgroup (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ G : AbGroupCode 𝔐, ∃ H : AddSubgroup G.Elem, (∀ a, a ∈ H ↔ AbGroupCode.IsTorsion a) ∧
    {x | ∃ a ∈ H, a.code = x} ∈ 𝔐.sets

variable {𝔐 : Model.{u}}

/-- `ACA₀` proves that the torsion elements of a countable abelian group form a subgroup that is a
set of the model ([Simpson2009], Theorem III.6.2, first half). -/
theorem ACA₀.torsionSubgroup [ACA₀ 𝔐] : TorsionSubgroup 𝔐 := by
  intro G
  have hcar := G.carrier_mem
  let H : AddSubgroup G.Elem :=
    { carrier := {a | AbGroupCode.IsTorsion a}
      zero_mem' := ⟨1, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
        refine ⟨n * m, mul_pos hn hm, ?_⟩
        rw [AbGroupCode.nmul_add, AbGroupCode.mul_nmul, ha, _root_.mul_comm,
          AbGroupCode.mul_nmul, hb]
        simp
      neg_mem' := fun {a} ⟨n, hn, ha⟩ ↦ ⟨n, hn, by rw [AbGroupCode.nmul_neg, ha, neg_zero]⟩ }
  refine ⟨H, fun _ ↦ Iff.rfl, ?_⟩
  have : {x | ∃ a ∈ H, a.code = x} =
      {x | x ∈ G.carrier ∧ ∃ n, 0 < n ∧ G.nmul n (G.ofCode x) = 0} := by
    ext x
    refine ⟨?_, fun ⟨hx, h⟩ ↦ ⟨G.elem x hx, ?_, rfl⟩⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.code_mem, by rw [AbGroupCode.ofCode_code]; exact ha⟩
    · rwa [AbGroupCode.ofCode_of_mem hx] at h
  rw [this]
  exact ACA₀.setOf_mem

/-! ### The reversal -/

section Reversal

variable [RCA₀ 𝔐]

/-- The integers `z` for which `z x_k = 0` is to hold in the group of the reversal: the multiples of
`m + 1` if `k = f m`, and only `0` if `k` is not a value of `f`. -/
private def IsRel (f : 𝔐.N → 𝔐.N) (k : 𝔐.N) (z : ZCode 𝔐.N) : Prop :=
  z = 0 ∨ ∃ m, f m = k ∧ ZCode.ofV (m + 1) ∣ z

/-- `IsRel` is decidable for an integer `a - b` that is given by its code `x = ⟪a, b⟫`. If `a - b`
is not `0` and equals `(m + 1) j` or `-(m + 1) j`, then `m + 1` and `j` are at most `|a - b|`, hence
at most `a + b`. So the search for `m` and `j` is bounded. -/
private lemma isRel_mk_iff {f : 𝔐.N → 𝔐.N} {k x : 𝔐.N} : IsRel f k (ZCode.mk x) ↔
    zEq x (zNat 0) ∨ ∃ m < π₁ x + π₂ x, f m = k ∧ ∃ j < π₁ x + π₂ x + 1,
      π₁ x = π₂ x + (m + 1) * j ∨ π₂ x = π₁ x + (m + 1) * j := by
  rw [IsRel, ← ZCode.mk_zNat_zero, ZCode.mk_eq_mk]
  by_cases h0 : zEq x (zNat 0)
  · simp [h0]
  simp only [h0, false_or]
  have hx : ZCode.mk x = .ofV (π₁ x) - .ofV (π₂ x) := ZCode.mk_eq_sub x
  -- `x` is not `0`, so the quotient is not `0`, and `m + 1` is bounded
  have hbound {m j p q : 𝔐.N} (hne : j ≠ 0) (h : p = q + (m + 1) * j) :
      m < p + q ∧ j < p + q + 1 := by
    have hj : 1 ≤ j := pos_iff_one_le.1 (pos_iff_ne_zero.2 hne)
    have h₁ : m + 1 ≤ (m + 1) * j := le_mul_of_one_le_right (by simp) hj
    have h₂ : j ≤ (m + 1) * j := le_mul_of_one_le_left (by simp) (by simp)
    have h₃ : (m + 1) * j ≤ p + q :=
      h ▸ (le_add_left le_rfl).trans (le_add_right le_rfl)
    exact ⟨succ_le_iff_lt.1 (h₁.trans h₃), lt_succ_iff_le.2 (h₂.trans h₃)⟩
  refine ⟨fun ⟨m, hm, z, hz⟩ ↦ ?_, fun ⟨m, _, hm, j, _, h⟩ ↦ ⟨m, hm, ?_⟩⟩
  · rcases le_total 0 z with ⟨j, hj⟩ | ⟨j, hj⟩
    · have h : π₁ x = π₂ x + (m + 1) * j := by
        rw [← ZCode.ofV_inj]
        simp only [map_add, map_mul, map_one] at hz ⊢
        linear_combination hz - hx - (ZCode.ofV m + 1) * hj
      have hne : j ≠ 0 := by
        rintro rfl
        refine h0 (ZCode.zEq_iff.2 ?_)
        rw [hx, h]
        simp
      exact ⟨m, (hbound hne h).1, hm, j, (hbound hne h).2, .inl h⟩
    · have h : π₂ x = π₁ x + (m + 1) * j := by
        rw [← ZCode.ofV_inj]
        simp only [map_add, map_mul, map_one] at hz ⊢
        linear_combination hx - hz - (ZCode.ofV m + 1) * hj
      have hne : j ≠ 0 := by
        rintro rfl
        refine h0 (ZCode.zEq_iff.2 ?_)
        rw [hx, h]
        simp
      rw [_root_.add_comm (π₁ x)]
      exact ⟨m, (hbound hne h).1, hm, j, (hbound hne h).2, .inr h⟩
  · rw [hx]
    rcases h with h | h
    · exact ⟨.ofV j, by rw [h]; simp⟩
    · exact ⟨-.ofV j, by rw [h]; simp⟩

/-- `IsRel` is preserved by sums. This uses that `f` is injective: `k = f m` for at most one `m`, so
both summands are multiples of the same `m + 1`. -/
private lemma IsRel.add {f : 𝔐.N → 𝔐.N} (hf : Function.Injective f) {k : 𝔐.N} {z w : ZCode 𝔐.N}
    (hz : IsRel f k z) (hw : IsRel f k w) : IsRel f k (z + w) := by
  rcases hz with rfl | ⟨m, hm, hz⟩
  · rwa [_root_.zero_add]
  rcases hw with rfl | ⟨m', hm', hw⟩
  · rw [_root_.add_zero]
    exact .inr ⟨m, hm, hz⟩
  · obtain rfl := hf (hm.trans hm'.symm)
    exact .inr ⟨m, hm, dvd_add hz hw⟩

/-- The subgroup generated by the elements `(m + 1) x_k` with `k = f m`, in the free abelian group
with generators `x₀, x₁, …`. It is defined by a condition on the coefficients: for every `k`, that
of `x_k` satisfies `IsRel`. -/
private def relSubgroup (f : 𝔐.N → 𝔐.N) (hf : Function.Injective f) :
    AddSubgroup (intRing 𝔐).finSupp where
  carrier := {a | ∀ k, IsRel f k (intRingEquiv 𝔐 (a.1 k))}
  zero_mem' k := .inl (map_zero _)
  add_mem' ha hb k := by
    rw [Submodule.coe_add, Pi.add_apply, map_add]
    exact (ha k).add hf (hb k)
  neg_mem' ha k := by
    rw [Submodule.coe_neg, Pi.neg_apply, map_neg]
    exact (ha k).imp neg_eq_zero.2 fun ⟨m, hm, h⟩ ↦ ⟨m, hm, (dvd_neg).2 h⟩

/-- It is decidable whether a finite sequence names an element of the subgroup, that is, names `0`
in the quotient: `IsRel` has to be checked only for the `k` below the length of the sequence. -/
private lemma relSubgroup_mem_sets {f : 𝔐.N → 𝔐.N} (hf : Function.Injective f) (hf' : f ∈ 𝔐.funs) :
    {s | QuotientAddGroup.mk' (relSubgroup f hf) ((intRing 𝔐).finSuppPres.val s) = 0} ∈ 𝔐.sets := by
  have h (s : 𝔐.N) : QuotientAddGroup.mk' (relSubgroup f hf) ((intRing 𝔐).finSuppPres.val s) = 0 ↔
      ∀ k < lh s, IsRel f k (ZCode.mk ((intRing 𝔐).entry s k).code) := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
    rcases lt_or_ge k (lh s) with hk | hk
    · exact h k hk
    · rw [RingCode.finSuppPres_val_apply, RingCode.entry_of_le hk]
      exact .inl (map_zero _)
  simp only [h, isRel_mk_iff]
  exact RCA₀.setOf_mem

/-- The presentation of the abelian group with generators `x₀, x₁, …` and relations
`(m + 1) x_k = 0` for `k = f m`. The group is the quotient of the free abelian group by
`relSubgroup`. -/
private noncomputable def torsionPres (f : 𝔐.N → 𝔐.N) (hf : Function.Injective f)
    (hf' : f ∈ 𝔐.funs) : Presentation 𝔐 ((intRing 𝔐).finSupp ⧸ relSubgroup f hf) :=
  (intRing 𝔐).finSuppPres.quotient (QuotientAddGroup.mk' _) (QuotientAddGroup.mk'_surjective _)
    (by simp only [sub_eq_add_neg]; rm_definability) (relSubgroup_mem_sets hf hf')

/-- If a family of elements of the free abelian group has definable codes, so has the family of
their classes in the quotient. -/
private lemma definable_torsionPres {f : 𝔐.N → 𝔐.N} (hf : Function.Injective f) (hf' : f ∈ 𝔐.funs)
    {n : ℕ} {a : (Fin n → 𝔐.N) → (intRing 𝔐).finSupp}
    (ha : Model.DefinableFn fun v ↦ (intRing 𝔐).finSuppPres.code (a v)) :
    Model.DefinableFn fun v ↦
      (torsionPres f hf hf').code (QuotientAddGroup.mk' (relSubgroup f hf) (a v)) :=
  Presentation.definableFn_code_map (hπ := QuotientAddGroup.mk'_surjective _) _ ha

/-- `n x_k` is in the subgroup, that is, `n x_k = 0` in the quotient, iff `n = 0`, or `k = f m` and
`n` is a multiple of `m + 1`. -/
private lemma smul_gen_mem_relSubgroup {f : 𝔐.N → 𝔐.N} (hf : Function.Injective f) {n k : 𝔐.N} :
    intOf n • (intRing 𝔐).gen k ∈ relSubgroup f hf ↔ IsRel f k (.ofV n) := by
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · have := h k
    rwa [Submodule.coe_smul, Pi.smul_apply, RingCode.gen_self, smul_eq_mul, mul_one,
      intRingEquiv_intOf] at this
  · rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, intRingEquiv_intOf]
    rcases eq_or_ne i k with rfl | hi
    · rwa [RingCode.gen_self, map_one, mul_one]
    · exact .inl (by rw [RingCode.gen_of_ne hi, map_zero, mul_zero])

/-- **[Simpson2009], Theorem III.6.2** (Friedman, Simpson and Smith): if every countable abelian
group has a torsion subgroup, the range of every injective function `f` exists.

Take the abelian group with generators `x₀, x₁, …` and the relation `(m + 1) x_k = 0` whenever
`k = f m`. If `k = f m`, then `x_k` is a torsion element by this relation. If `k` is not a value of
`f`, no relation concerns `x_k`, and no multiple `n x_k` with `n ≥ 1` is `0`. So the range of `f` is
the set of the `k` for which `x_k` is in the torsion subgroup.

`RCA₀` can construct this group, because the order `m + 1` bounds `m`: whether `z x_k = 0` for an
integer `z ≠ 0` depends only on the `m` with `m + 1 ≤ |z|`. -/
theorem RCA₀.rangeInj_of_torsionSubgroup (h : TorsionSubgroup 𝔐) : RangeInj 𝔐 := by
  intro f hf' hf
  let P := torsionPres f hf hf'
  let π := QuotientAddGroup.mk' (relSubgroup f hf)
  have hadd : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) + P.val (v 1)) :=
    definable_torsionPres hf hf' (a := fun v ↦
      (intRing 𝔐).finSuppPres.val (v 0) + (intRing 𝔐).finSuppPres.val (v 1)) (by rm_definability)
  have hneg : Model.DefinableFn (k := 1) fun v ↦ P.code (-P.val (v 0)) :=
    definable_torsionPres hf hf' (a := fun v ↦ -(intRing 𝔐).finSuppPres.val (v 0))
      (by rm_definability)
  let G := P.toGroup hadd hneg
  let e : G.Elem ≃+ _ := Presentation.groupEquiv hadd hneg
  -- the multiple `n a` in `G`, a sum of `n` terms, is the class of the scalar multiple by `n`
  have hnmul (a : (intRing 𝔐).finSupp) (n : 𝔐.N) :
      G.nmul n (e.symm (π a)) = e.symm (π (intOf n • a)) := by
    have hdef : Model.DefinableFn (k := 1) fun v ↦ (e.symm (π (intOf (v 0) • a))).code :=
      definable_torsionPres hf hf' (a := fun v ↦ intOf (v 0) • a)
        (.code_finSupp_smul (by rm_definability) (.const _))
    refine RCA₀.induction (P := fun n ↦ G.nmul n (e.symm (π a)) = e.symm (π (intOf n • a))) ?_
      (fun n ih ↦ ?_) n
    · have : intOf (0 : 𝔐.N) = 0 := (intRingEquiv 𝔐).injective (by simp)
      simp [this]
    · have : intOf (n + 1) = intOf n + 1 := (intRingEquiv 𝔐).injective (by simp)
      rw [AbGroupCode.succ_nmul, ih, this, add_smul, one_smul, map_add, map_add]
  obtain ⟨H, hH, hHS⟩ := h G
  have hx (k : 𝔐.N) : e.symm (π ((intRing 𝔐).gen k)) ∈ H ↔ k ∈ Set.range f := by
    rw [hH]
    have h₁ (n : 𝔐.N) : G.nmul n (e.symm (π ((intRing 𝔐).gen k))) = 0 ↔ IsRel f k (.ofV n) := by
      rw [hnmul, map_eq_zero_iff e.symm e.symm.injective, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, smul_gen_mem_relSubgroup]
    refine ⟨fun ⟨n, hn, h⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨m + 1, by simp, ?_⟩⟩
    · rcases (h₁ n).1 h with h | ⟨m, hm, -⟩
      · rw [← map_zero ZCode.ofV, ZCode.ofV_inj] at h
        exact absurd h hn.ne'
      · exact ⟨m, hm⟩
    · exact (h₁ _).2 (.inr ⟨m, hm, dvd_rfl⟩)
  have hdef : Model.DefinableFn (k := 1) fun v ↦ (e.symm (π ((intRing 𝔐).gen (v 0)))).code :=
    definable_torsionPres hf hf' (by rm_definability)
  have : Set.range f = {k | (e.symm (π ((intRing 𝔐).gen k))).code ∈ {x | ∃ a ∈ H, a.code = x}} :=
    Set.ext fun k ↦ (hx k).symm.trans
      ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨a, ha, h⟩ ↦ AbGroupCode.Elem.ext h ▸ ha⟩
  rw [this]
  exact RCA₀.setOf_mem (.mem_fn hHS one_pos hdef) (.mem_fn hHS one_pos hdef)

/-- Over `RCA₀`, the existence of torsion subgroups is equivalent to arithmetical comprehension
([Simpson2009], Theorem III.6.2). -/
theorem RCA₀.torsionSubgroup_iff_aca : TorsionSubgroup 𝔐 ↔ ACA 𝔐 := by
  refine ⟨fun h ↦ aca_iff_rangeInj.2 (rangeInj_of_torsionSubgroup h), fun h ↦ ?_⟩
  have : ACA₀ 𝔐 := (aca₀_iff 𝔐).2 ⟨‹RCA₀ 𝔐›, h⟩
  exact ACA₀.torsionSubgroup

end Reversal

/-- `ACA₀` is `RCA₀` plus the existence of torsion subgroups ([Simpson2009], Theorem III.6.2). -/
theorem aca₀_iff_torsionSubgroup (𝔐 : Model.{u}) : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, TorsionSubgroup 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.torsionSubgroup_iff_aca.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.torsionSubgroup_iff_aca.1 h⟩⟩

end ReverseMath
