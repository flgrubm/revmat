module

public import ReverseMath.Principles.ACA
public import ReverseMath.RCA0.Finite

/-!
# Countable orderings

Countable linear orderings, well-foundedness and well-orderings as sets of the model, with the
least element principle and transfinite induction in [`RCA₀`](##ReverseMath.RCA₀) and
[`ACA₀`](##ReverseMath.ACA₀) ([Simpson2009], §V.1). They are the index orderings of
[`ATR₀`](##ReverseMath.ATR₀).

## Main definitions

A countable ordering is a set `X` of pairs, `⟪i, j⟫ ∈ X` meaning `i ≤_X j`. Its field is
`{i | i ≤_X i}`, and `i <_X j` means `i ≤_X j ∧ i ≠ j`.

* `Model.field`, `Model.OrdLT`: the field of `X` and the strict ordering `i <_X j`.
* `Model.LO`: Simpson's `LO(X)`, a reflexive linear ordering of its field.
* `Model.WF`: Simpson's `WF(X)`, no descending sequence `f 0 >_X f 1 >_X ⋯` among the functions
  of the model.
* `Model.WO`: Simpson's `WO(X)`, a countable well-ordering: linear and well-founded.
* `Model.ordOf A R`: the ordering with field `A` and strict ordering `R`. It is linear if `R` is
  irreflexive and transitive and compares any two different elements of `A` (`Model.lo_ordOf`).
* `Model.IsIsoSeg`: an isomorphism of an initial segment of `X` onto an initial segment of `Y`,
  given by its graph; `Model.IsInitIso`: one whose domain is all of `X`, an isomorphism of `X`
  onto an initial segment of `Y`. The converse `revOrd F` of an isomorphism is one the other way
  (`Model.IsIsoSeg.revOrd`).

## Main results

* `RCA₀.exists_minimal`, `RCA₀.exists_least`: least elements of sets along a well-ordering.
* `RCA₀.exists_minimal_of_sigma01`: if a `Σ⁰₁` predicate holds for some number, then it holds for an
  `X`-minimal one, for a well-founded `X`.
* `RCA₀.wf_iff_exists_minimal`, `RCA₀.wo_iff_exists_least`: for a linear ordering `X`, `WF(X)` iff
  every nonempty subset of the field in the model has an `X`-minimal element, and `WO(X)` iff each
  has an `X`-least element.
* `ACA₀.wf_iff_exists_minimal`: for any `X`, `WF(X)` iff every nonempty set of the model has an
  `X`-minimal element.
* `RCA₀.exists_le_of_descending`: a descending sequence in a linear ordering takes arbitrarily large
  numbers as values.
* `RCA₀.transfinite_induction`, `ACA₀.transfinite_induction`: transfinite induction along a
  well-founded `X`, for `Δ⁰₁` and for arithmetical predicates (the latter is [Simpson2009], Lemma
  V.2.1).

## Implementation notes

Well-foundedness speaks of sequences; the least element principle speaks of sets. In `RCA₀`,
`WF(X)` gives an `X`-minimal element of every nonempty set of the model: otherwise primitive
recursion, picking at each step the least number below the last one, builds a descending sequence
(`RCA₀.exists_minimal`). Conversely, if every nonempty set has a minimal element, then `WF(X)`: the
range of a descending sequence would have none. In `ACA₀` the range is a set
(`ACA₀.wf_iff_exists_minimal`). In `RCA₀` the range is only `Σ⁰₁`, and `X` is assumed linear
(`RCA₀.wf_of_exists_minimal`): a range with a bound is a set by bounded `Σ⁰₁` comprehension, and
an unbounded range contains the `Δ⁰₁` set of record values, which is `X`-descending by
transitivity.

The least element principle gives transfinite induction along a well-founded `X` for predicates
whose sets exist: `Δ⁰₁` predicates in `RCA₀` (`RCA₀.transfinite_induction`), arithmetical ones in
`ACA₀` (`ACA₀.transfinite_induction`).

## See also

* [`Principles.ATR`](##ReverseMath.Principles.ATR): arithmetical transfinite recursion along
  well-orderings.
* [`Principles.ACA`](##ReverseMath.Principles.ACA): the arithmetical comprehension toolkit.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## Orderings, linearity and well-foundedness -/

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X : Set 𝔐.N} {i j k : 𝔐.N}

/-- The field of the countable ordering `X`: the `i` with `i ≤_X i`, that is `⟪i, i⟫ ∈ X`. -/
def field (X : Set 𝔐.N) : Set 𝔐.N := {i | ⟪i, i⟫ ∈ X}

/-- The strict ordering `i <_X j` of the countable ordering `X`: `⟪i, j⟫ ∈ X` and `i ≠ j`. -/
def OrdLT (X : Set 𝔐.N) (i j : 𝔐.N) : Prop := ⟪i, j⟫ ∈ X ∧ i ≠ j

/-- `i` is in the field of `X` iff `⟪i, i⟫ ∈ X`. -/
@[simp] lemma mem_field : i ∈ field X ↔ ⟪i, i⟫ ∈ X := Iff.rfl

/-- If `i <_X j` then `i ≤_X j`. -/
lemma OrdLT.mem (h : OrdLT X i j) : ⟪i, j⟫ ∈ X := h.1

/-- If `i <_X j` then `i ≠ j`. -/
lemma OrdLT.ne (h : OrdLT X i j) : i ≠ j := h.2

/-- `PO X`: `X` is a reflexive partial ordering of its field. -/
structure PO (X : Set 𝔐.N) : Prop where
  /-- If `i ≤_X j` then `i` is in the field of `X`. -/
  left_mem_field {i j : 𝔐.N} : ⟪i, j⟫ ∈ X → i ∈ field X
  /-- If `i ≤_X j` then `j` is in the field of `X`. -/
  right_mem_field {i j : 𝔐.N} : ⟪i, j⟫ ∈ X → j ∈ field X
  /-- Antisymmetry: `i ≤_X j` and `j ≤_X i` imply `i = j`. -/
  antisymm {i j : 𝔐.N} : ⟪i, j⟫ ∈ X → ⟪j, i⟫ ∈ X → i = j
  /-- Transitivity of `≤_X`. -/
  trans {i j k : 𝔐.N} : ⟪i, j⟫ ∈ X → ⟪j, k⟫ ∈ X → ⟪i, k⟫ ∈ X

/-- Simpson's `LO(X)`: `X` is a reflexive linear ordering of its field, that is, a partial
ordering in which any two elements of the field are comparable. -/
structure LO (X : Set 𝔐.N) : Prop extends PO X where
  /-- Totality: any two elements of the field are comparable. -/
  total {i j : 𝔐.N} : i ∈ field X → j ∈ field X → ⟪i, j⟫ ∈ X ∨ ⟪j, i⟫ ∈ X

/-- "`X` is a linear ordering" is arithmetical in `X`: its conditions quantify only over numbers. -/
lemma lo_definableFamily : 𝔐.UDefinable .arith (k := 0) fun X _ ↦ LO X := by
  have h : 𝔐.UDefinable .arith (k := 0) fun X _ ↦
      (∀ i j : 𝔐.N, ⟪i, j⟫ ∈ X → ⟪i, i⟫ ∈ X ∧ ⟪j, j⟫ ∈ X ∧ (⟪j, i⟫ ∈ X → i = j) ∧
        ∀ k, ⟪j, k⟫ ∈ X → ⟪i, k⟫ ∈ X) ∧
      ∀ i j : 𝔐.N, ⟪i, i⟫ ∈ X → ⟪j, j⟫ ∈ X → ⟪i, j⟫ ∈ X ∨ ⟪j, i⟫ ∈ X := by
    rm_definability
  refine h.of_iff fun V _ ↦ ⟨fun h ↦ ?_, fun h ↦ ⟨fun i j hij ↦ ⟨h.left_mem_field hij,
    h.right_mem_field hij, h.antisymm hij, fun k ↦ h.trans hij⟩, fun i j ↦ h.total⟩⟩
  exact { left_mem_field := fun hij ↦ (h.1 _ _ hij).1
          right_mem_field := fun hij ↦ (h.1 _ _ hij).2.1
          antisymm := fun hij ↦ (h.1 _ _ hij).2.2.1
          trans := fun hij ↦ (h.1 _ _ hij).2.2.2 _
          total := h.2 _ _ }

/-- Simpson's `WF(X)`: there is no descending sequence `f 0 >_X f 1 >_X ⋯` among the functions of
the model. -/
def WF (X : Set 𝔐.N) : Prop := ¬∃ f ∈ 𝔐.funs, ∀ n, OrdLT X (f (n + 1)) (f n)

/-- Simpson's `WO(X)`: `X` is a countable well-ordering. -/
structure WO (X : Set 𝔐.N) : Prop where
  /-- `X` is a linear ordering. -/
  lo : LO X
  /-- `X` is well-founded. -/
  wf : WF X

namespace LO

variable (hX : LO X)
include hX

/-- If `i <_X j` then `i` is in the field of `X`. -/
lemma ordLT_left_mem_field (h : OrdLT X i j) : i ∈ field X := hX.left_mem_field h.1

/-- If `i <_X j` then `j` is in the field of `X`. -/
lemma ordLT_right_mem_field (h : OrdLT X i j) : j ∈ field X := hX.right_mem_field h.1

/-- The relation `<_X` is transitive for a linear ordering `X`. -/
lemma ordLT_trans (hij : OrdLT X i j) (hjk : OrdLT X j k) : OrdLT X i k := by
  refine ⟨hX.trans hij.1 hjk.1, fun hik ↦ hij.2 (hX.antisymm hij.1 ?_)⟩
  rw [hik]
  exact hjk.1

/-- If `i <_X j` and `j ≤_X k` then `i <_X k`. -/
lemma ordLT_of_ordLT_of_mem (hij : OrdLT X i j) (hjk : ⟪j, k⟫ ∈ X) : OrdLT X i k := by
  refine ⟨hX.trans hij.1 hjk, fun hik ↦ hij.2 (hX.antisymm hij.1 ?_)⟩
  rw [hik]
  exact hjk

/-- If `i ≤_X j` and `j <_X k` then `i <_X k`. -/
lemma ordLT_of_mem_of_ordLT (hij : ⟪i, j⟫ ∈ X) (hjk : OrdLT X j k) : OrdLT X i k := by
  refine ⟨hX.trans hij hjk.1, fun hik ↦ hjk.2 (hX.antisymm hjk.1 ?_)⟩
  rwa [← hik]

/-- `i ≤_X j` is the negation of `j <_X i`, on the field. -/
lemma not_ordLT_iff (hi : i ∈ field X) (hj : j ∈ field X) : ¬OrdLT X j i ↔ ⟪i, j⟫ ∈ X := by
  refine ⟨fun h ↦ ?_, fun hij hji ↦ hji.2 (hX.antisymm hji.1 hij)⟩
  rcases hX.total hi hj with hij | hji
  · exact hij
  · by_cases hji' : j = i
    · rw [hji'] at hji ⊢
      exact hji
    · exact absurd ⟨hji, hji'⟩ h

end LO

end Model

/-! ## Orderings from strict relations -/

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {A : 𝔐.N → Prop} {R : 𝔐.N → 𝔐.N → Prop} {i j : 𝔐.N}

/-- The ordering with field `A` whose strict ordering is `R`, as a set of pairs: `⟪i, j⟫` with
`A i`, `A j`, and `i = j` or `R i j`. -/
def ordOf (A : 𝔐.N → Prop) (R : 𝔐.N → 𝔐.N → Prop) : Set 𝔐.N :=
  {p | A (π₁ p) ∧ A (π₂ p) ∧ (π₁ p = π₂ p ∨ R (π₁ p) (π₂ p))}

/-- Membership in `ordOf A R`. -/
lemma pair_mem_ordOf : ⟪i, j⟫ ∈ ordOf A R ↔ A i ∧ A j ∧ (i = j ∨ R i j) := by simp [ordOf]

/-- The field of `ordOf A R` is `A`. -/
lemma mem_field_ordOf : i ∈ field (ordOf A R) ↔ A i := by simp [pair_mem_ordOf]

/-- The strict ordering of `ordOf A R` is `R`, restricted to `A`, if `R` is irreflexive. -/
lemma ordLT_ordOf (hirr : ∀ i, ¬R i i) : OrdLT (ordOf A R) i j ↔ A i ∧ A j ∧ R i j := by
  rw [OrdLT, pair_mem_ordOf]
  refine ⟨fun ⟨⟨h, h', h''⟩, hne⟩ ↦ ⟨h, h', h''.resolve_left hne⟩,
    fun ⟨h, h', h''⟩ ↦ ⟨⟨h, h', .inr h''⟩, ?_⟩⟩
  rintro rfl
  exact hirr i h''

/-- `ordOf A R` is a linear ordering if `R` is irreflexive and transitive, and any two different
elements of `A` are comparable. -/
theorem lo_ordOf (hirr : ∀ i, ¬R i i) (htrans : ∀ i j k, R i j → R j k → R i k)
    (htotal : ∀ i j, A i → A j → i = j ∨ R i j ∨ R j i) : LO (ordOf A R) where
  left_mem_field h := mem_field_ordOf.2 (pair_mem_ordOf.1 h).1
  right_mem_field h := mem_field_ordOf.2 (pair_mem_ordOf.1 h).2.1
  antisymm {i j} h h' := by
    obtain ⟨-, -, h | h⟩ := pair_mem_ordOf.1 h
    · exact h
    obtain ⟨-, -, h' | h'⟩ := pair_mem_ordOf.1 h'
    · exact h'.symm
    · exact absurd (htrans _ _ _ h h') (hirr i)
  trans h h' := by
    obtain ⟨hi, -, h₁⟩ := pair_mem_ordOf.1 h
    obtain ⟨-, hk, h₂⟩ := pair_mem_ordOf.1 h'
    refine pair_mem_ordOf.2 ⟨hi, hk, ?_⟩
    rcases h₁ with rfl | h₁
    · exact h₂
    rcases h₂ with rfl | h₂
    · exact .inr h₁
    · exact .inr (htrans _ _ _ h₁ h₂)
  total {i j} hi hj := by
    rw [mem_field_ordOf] at hi hj
    simp only [pair_mem_ordOf, hi, hj, true_and]
    rcases htotal i j hi hj with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)

end Model

/-! ## Reversed orderings -/

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X : Set 𝔐.N} {i j : 𝔐.N}

/-- The reversed ordering: `⟪i, j⟫ ∈ revOrd X` iff `⟪j, i⟫ ∈ X`. -/
def revOrd (X : Set 𝔐.N) : Set 𝔐.N := {p | ⟪π₂ p, π₁ p⟫ ∈ X}

/-- Membership in the reversed ordering. -/
lemma pair_mem_revOrd : ⟪i, j⟫ ∈ revOrd X ↔ ⟪j, i⟫ ∈ X := by simp [revOrd]

/-- Reversing an ordering twice gives the original ordering. -/
@[simp] lemma revOrd_revOrd : revOrd (revOrd X) = X := by
  ext p
  simp [revOrd]

/-- Reversing an ordering keeps its field. -/
lemma field_revOrd : field (revOrd X) = field X := by
  ext i
  simp [field, pair_mem_revOrd]

/-- `i <` in the reversed ordering is `>` in the original one. -/
lemma ordLT_revOrd : OrdLT (revOrd X) i j ↔ OrdLT X j i := by
  simp [OrdLT, pair_mem_revOrd, eq_comm]

/-- The reverse of a linear ordering is a linear ordering. -/
lemma LO.revOrd (hX : LO X) : LO (revOrd X) where
  left_mem_field h := by rw [field_revOrd]; exact hX.right_mem_field (pair_mem_revOrd.1 h)
  right_mem_field h := by rw [field_revOrd]; exact hX.left_mem_field (pair_mem_revOrd.1 h)
  antisymm h h' := (hX.antisymm (pair_mem_revOrd.1 h) (pair_mem_revOrd.1 h')).symm
  trans h h' := pair_mem_revOrd.2 (hX.trans (pair_mem_revOrd.1 h') (pair_mem_revOrd.1 h))
  total hi hj := by
    rw [field_revOrd] at hi hj
    simpa only [pair_mem_revOrd, or_comm] using hX.total hi hj

end Model

/-- In `RCA₀`, the reverse of an ordering in the model is in the model. -/
lemma RCA₀.revOrd_mem {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) :
    Model.revOrd X ∈ 𝔐.sets := by
  unfold Model.revOrd
  exact RCA₀.setOf_mem

/-! ## The ordering `(ℕ, ≤)` -/

section LeSet

open Model

/-- The set of pairs `⟪i, j⟫` with `i ≤ j`: the ordering `(ℕ, ≤)` as a countable ordering, where `ℕ`
stands for the numbers of the model. -/
def leSet {M : Type u} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Set M := {q | π₁ q ≤ π₂ q}

/-- `⟪i, j⟫ ∈ leSet` iff `i ≤ j`. -/
@[simp] lemma pair_mem_leSet {M : Type u} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {i j : M} :
    ⟪i, j⟫ ∈ (leSet : Set M) ↔ i ≤ j := by
  simp [leSet]

variable {𝔐 : Model.{u}}

/-- The strict ordering of `leSet` is `<`. -/
lemma ordLT_leSet [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {i j : 𝔐.N} : OrdLT leSet i j ↔ i < j := by
  simp [OrdLT, lt_iff_le_and_ne]

/-- The field of `leSet` consists of all numbers. -/
lemma mem_field_leSet [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (i : 𝔐.N) : i ∈ field (𝔐 := 𝔐) leSet :=
  pair_mem_leSet.2 (le_refl i)

namespace RCA₀

variable [RCA₀ 𝔐]

/-- `(ℕ, ≤)` is a set of every model of `RCA₀`. -/
lemma leSet_mem : leSet ∈ 𝔐.sets := by
  unfold leSet
  exact setOf_mem

/-- In a model of `RCA₀`, `(ℕ, ≤)` is a well-ordering.

Proof: `≤` is a linear ordering. A descending sequence `f` of the model satisfies `f n + n ≤ f 0`
for all `n`, by induction in the model. This is false for `n = f 0 + 1`. -/
theorem wo_leSet : WO (leSet : Set 𝔐.N) where
  lo :=
    { left_mem_field := fun _ ↦ by simp
      right_mem_field := fun _ ↦ by simp
      antisymm := fun h h' ↦ le_antisymm (by simpa using h) (by simpa using h')
      trans := fun {i j k} h h' ↦ by
        simpa using (by simpa using h : i ≤ j).trans (by simpa using h')
      total := fun {i j} _ _ ↦ by simpa using le_total i j }
  wf := by
    rintro ⟨f, hf, h⟩
    simp only [ordLT_leSet] at h
    have h : ∀ n, f n + n ≤ f 0 := RCA₀.induction (by simp) fun n ih ↦ by
      calc f (n + 1) + (n + 1) = (f (n + 1) + 1) + n := by rw [add_comm n, add_assoc]
        _ ≤ f n + n := by gcongr; exact succ_le_iff_lt.2 (h n)
        _ ≤ f 0 := ih
    exact absurd ((le_add_left (le_refl (f 0 + 1))).trans (h (f 0 + 1))) (by simp)

end RCA₀

end LeSet

/-! ## Least elements and transfinite induction in `RCA₀` -/

namespace RCA₀

open Model

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X Y : Set 𝔐.N}

/-- **Minimal elements**: in `RCA₀`, every nonempty set of the model has an `X`-minimal element if
`X` is well-founded. Otherwise each element of the set has a smaller one in the set, and primitive
recursion, taking the least such number at each step, builds a descending sequence. This is the
argument of [Simpson2009], Lemma V.2.1. -/
theorem exists_minimal (hX : X ∈ 𝔐.sets) (hwf : WF X) (hY : Y ∈ 𝔐.sets) (hne : Y.Nonempty) :
    ∃ i ∈ Y, ∀ j ∈ Y, ¬OrdLT X j i := by
  by_contra! h
  obtain ⟨a, ha⟩ := hne
  -- `μ x` is the least `y ∈ Y` with `y <_X x` if `x ∈ Y`, and `0` otherwise
  let P (x y : 𝔐.N) : Prop := y ∈ Y ∧ OrdLT X y x ∨ x ∉ Y
  have hex (x : 𝔐.N) : ∃ y, P x y ∧ ∀ z < y, ¬P x z := by
    by_cases hx : x ∈ Y
    · obtain ⟨y, hy, hyx⟩ := h x hx
      exact least_number (P := P x) (.inl ⟨hy, hyx⟩)
    · exact least_number (P := P x) (a := 0) (.inr hx)
  choose μ hμ hμmin using hex
  have hμfn : Model.DefinableFn (k := 1) fun v ↦ μ (v 0) := definableFn_of_least hμ hμmin
  obtain ⟨f, hf, hf0, hfS⟩ := primrec a (g := fun _ x ↦ μ x)
  have hfY (n : 𝔐.N) : f n ∈ Y := by
    refine induction (P := fun n ↦ f n ∈ Y) (hf0 ▸ ha) (fun n hn ↦ ?_) n
    rw [hfS]
    exact ((hμ (f n)).resolve_right (not_not.2 hn)).1
  refine hwf ⟨f, hf, fun n ↦ ?_⟩
  rw [hfS]
  exact ((hμ (f n)).resolve_right (not_not.2 (hfY n))).2

/-- Least elements of nonempty subsets of the field of a well-ordering, in `RCA₀`. -/
theorem exists_least (hX : X ∈ 𝔐.sets) (hwo : WO X) (hY : Y ∈ 𝔐.sets) (hYX : Y ⊆ field X)
    (hne : Y.Nonempty) : ∃ i ∈ Y, ∀ j ∈ Y, ⟪i, j⟫ ∈ X := by
  obtain ⟨i, hi, hmin⟩ := exists_minimal hX hwo.wf hY hne
  exact ⟨i, hi, fun j hj ↦ (hwo.lo.not_ordLT_iff (hYX hi) (hYX hj)).1 (hmin j hj)⟩

/-- **Minimal elements for `Σ⁰₁` predicates** in `RCA₀`: if `X` is well-founded and a `Σ⁰₁`
predicate `P` holds for some number, then it holds for an `X`-minimal one.

The numbers `x` with `P x` need not form a set of the model, so `exists_minimal` does not apply to
them. But `P x ↔ ∃ w, θ x w` for a `Σ⁰₀` relation `θ`, and the pairs `⟪x, w⟫` with `θ x w` form a
set. Ordered by their first components in `X`, they have a minimal element, and its first component
is the required number. -/
theorem exists_minimal_of_sigma01 (hX : X ∈ 𝔐.sets) (hwf : WF X) {P : 𝔐.N → Prop}
    (hne : ∃ x, P x) (hP : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability) :
    ∃ x, P x ∧ ∀ y, P y → ¬OrdLT X y x := by
  obtain ⟨Y, hY, hPY⟩ := exists_set_proj hP
  let X' : Set 𝔐.N := {p | ⟪π₁ (π₁ p), π₁ (π₂ p)⟫ ∈ X ∧ π₁ (π₁ p) ≠ π₁ (π₂ p)}
  have hX' : X' ∈ 𝔐.sets := setOf_mem
  have hlt {p q : 𝔐.N} : ⟪p, q⟫ ∈ X' ↔ OrdLT X (π₁ p) (π₁ q) := by simp [X', OrdLT]
  have hwf' : WF X' := fun ⟨f, hf, hdesc⟩ ↦ by
    have := Model.DefinableFn.of_mem_funs hf
    exact hwf ⟨fun n ↦ π₁ (f n), fun_mem, fun n ↦ hlt.1 (hdesc n).mem⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨w, hw⟩ := (hPY x).1 hx
  obtain ⟨p, hp, hmin⟩ := exists_minimal hX' hwf' hY ⟨_, hw⟩
  refine ⟨π₁ p, (hPY _).2 ⟨π₂ p, by rwa [pair_unpair]⟩, fun y hy hyp ↦ ?_⟩
  obtain ⟨v, hv⟩ := (hPY y).1 hy
  exact hmin _ hv ⟨hlt.2 (by simpa using hyp), fun h ↦ hyp.ne (by simp [← h])⟩

/-- **Record values** in `RCA₀`: for a function `f` of the model with unbounded values, the
record values of `f` (the `f n` above all earlier values) form a `Δ⁰₁` set `R`. There are records
above every `b`, the first one reached after the values `≤ b`. The set `R` is `Δ⁰₁` because
`i ∈ R` iff every `n` at which `f` first reaches `i` has `f n = i`, which is `Π⁰₁`, and the first
index at which `f` reaches `i` exists by the least number principle. -/
theorem exists_records {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (hb : ∀ b, ∃ n, b ≤ f n) :
    ∃ R ∈ 𝔐.sets, (∀ i, i ∈ R ↔ ∃ n, f n = i ∧ ∀ m < n, f m < i) ∧
      ∀ b, ∃ k, f k ∈ R ∧ b < f k ∧ ∀ m < k, f m ≤ b := by
  -- the first index at which `f` reaches at least `i`
  have hfirst (i : 𝔐.N) : ∃ n, i ≤ f n ∧ ∀ m < n, f m < i := by
    obtain ⟨n, hn⟩ := hb i
    obtain ⟨n, hn, hmin⟩ := least_number (P := fun n ↦ i ≤ f n) hn
    exact ⟨n, hn, fun m hm ↦ not_le.1 (hmin m hm)⟩
  let R (i : 𝔐.N) : Prop := ∃ n, f n = i ∧ ∀ m < n, f m < i
  have hRiff (i : 𝔐.N) : R i ↔ ∀ n, i ≤ f n → (∀ m < n, f m < i) → f n = i := by
    constructor
    · rintro ⟨n₀, rfl, hn₀⟩ n hn hmin
      rcases lt_trichotomy n n₀ with h | rfl | h
      · exact absurd hn (not_le.2 (hn₀ n h))
      · rfl
      · exact absurd (hmin n₀ h) (_root_.lt_irrefl _)
    · intro H
      obtain ⟨n, hn, hmin⟩ := hfirst i
      exact ⟨n, H n hn hmin, hmin⟩
  have hRπ : 𝔐.DefinablePred (𝚷⁰ 1) R :=
    (show 𝔐.DefinablePred (𝚷⁰ 1) fun i ↦ ∀ n, i ≤ f n → (∀ m < n, f m < i) → f n = i by
      rm_definability).of_iff fun v ↦ (hRiff (v 0)).symm
  refine ⟨{i | R i}, setOf_mem (P := R) (by rm_definability) hRπ, fun i ↦ Iff.rfl, fun b ↦ ?_⟩
  obtain ⟨n, hn, hmin⟩ := hfirst (b + 1)
  exact ⟨n, ⟨n, rfl, fun m hm ↦ lt_of_lt_of_le (hmin m hm) hn⟩,
    lt_of_lt_of_le (lt_add_one b) hn, fun m hm ↦ lt_succ_iff_le.1 (hmin m hm)⟩

/-- In `RCA₀`, a descending sequence `f` of a linear ordering `X` in the model is strictly
decreasing: `f k <_X f n` for `n < k`, by induction on `k`. -/
theorem ordLT_of_lt_of_descending (hX : X ∈ 𝔐.sets) (hlo : LO X) {f : 𝔐.N → 𝔐.N}
    (hf : f ∈ 𝔐.funs) (hdesc : ∀ n, OrdLT X (f (n + 1)) (f n)) {n k : 𝔐.N} (hnk : n < k) :
    OrdLT X (f k) (f n) := by
  have := Model.DefinableFn.of_mem_funs hf
  refine (induction (P := fun k ↦ n < k → OrdLT X (f k) (f n)) (fun h ↦ absurd h (by simp))
    (fun k ih h ↦ ?_) k) hnk
  rcases lt_or_eq_of_le (le_iff_lt_succ.2 h) with h | rfl
  · exact hlo.ordLT_trans (hdesc k) (ih h)
  · exact hdesc n

/-- In `RCA₀`, a descending sequence `f` in a linear ordering `X` takes arbitrarily large numbers as
values: for every `b` some `f n` is at least `b`, in the usual ordering of the numbers.

Proof: suppose that all values are below `b`. Induction on `c` gives an `n` such that `f n ≤_X f m`
for all `m` with `f m < c`. For `c = b` this contradicts `f (n + 1) <_X f n`. -/
theorem exists_le_of_descending (hX : X ∈ 𝔐.sets) (hlo : LO X) {f : 𝔐.N → 𝔐.N}
    (hf : f ∈ 𝔐.funs) (hdesc : ∀ n, OrdLT X (f (n + 1)) (f n)) (b : 𝔐.N) : ∃ n, b ≤ f n := by
  by_contra! hb
  have := Model.DefinableFn.of_mem_funs hf
  have hfield (n : 𝔐.N) : f n ∈ field X := hlo.ordLT_right_mem_field (hdesc n)
  obtain ⟨R, hR, hRiff⟩ : ∃ R ∈ 𝔐.sets, ∀ i, i ∈ R ↔ i < b ∧ ∃ m, f m = i :=
    ⟨_, bounded_sigma01_comprehension b, fun _ ↦ Iff.rfl⟩
  have h (c : 𝔐.N) : ∃ n, ∀ i < c, i ∈ R → ⟪f n, i⟫ ∈ X := by
    refine induction (P := fun c ↦ ∃ n, ∀ i < c, i ∈ R → ⟪f n, i⟫ ∈ X)
      ⟨0, fun i hi ↦ absurd hi (by simp)⟩ (fun c ⟨n, hn⟩ ↦ ?_) c
    by_cases hc : ∃ m, f m = c
    · obtain ⟨m, rfl⟩ := hc
      have hle {k : 𝔐.N} (h : k ≤ max n m) : ⟪f (max n m), f k⟫ ∈ X := by
        rcases h.lt_or_eq with h | h
        · exact (ordLT_of_lt_of_descending hX hlo hf hdesc h).mem
        · rw [← h]
          exact hfield k
      refine ⟨max n m, fun i hi hiR ↦ ?_⟩
      rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
      · exact hlo.trans (hle (le_max_left n m)) (hn i hi hiR)
      · exact hle (le_max_right n m)
    · refine ⟨n, fun i hi hiR ↦ ?_⟩
      rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
      · exact hn i hi hiR
      · exact absurd ((hRiff _).1 hiR).2 hc
  obtain ⟨n, hn⟩ := h b
  exact (hdesc n).ne (hlo.antisymm (hdesc n).mem (hn _ (hb _) ((hRiff _).2 ⟨hb _, n + 1, rfl⟩)))

/-- **Least elements give well-foundedness** in `RCA₀`, for a linear ordering `X`: if every nonempty
subset of the field in the model has an `X`-minimal element, then `X` has no descending sequence
`f`. If `f` takes boundedly many values, its range is a set by bounded `Σ⁰₁` comprehension
([`RCA₀.bounded_sigma01_comprehension`](##ReverseMath.RCA₀.bounded_sigma01_comprehension)).
Otherwise the record values of `f`, the `f n` larger than all earlier values, form a `Δ⁰₁` set; each
record is followed by a later one, which is `X`-below it by transitivity. Neither set has a minimal
element. -/
theorem wf_of_exists_minimal (hX : X ∈ 𝔐.sets) (hlo : LO X)
    (h : ∀ Y ∈ 𝔐.sets, Y ⊆ field X → Y.Nonempty → ∃ i ∈ Y, ∀ j ∈ Y, ¬OrdLT X j i) : WF X := by
  rintro ⟨f, hf, hdesc⟩
  have hfield (n : 𝔐.N) : f n ∈ field X := hlo.ordLT_right_mem_field (hdesc n)
  by_cases hb : ∃ b, ∀ n, f n < b
  · -- The range of `f` is bounded, hence a set, and it has no minimal element.
    obtain ⟨b, hb⟩ := hb
    obtain ⟨_, ⟨-, n, rfl⟩, hmin⟩ := h {i | i < b ∧ ∃ n, f n = i}
      (bounded_sigma01_comprehension b) (fun _ ⟨_, n, hn⟩ ↦ hn ▸ hfield n) ⟨f 0, hb 0, 0, rfl⟩
    exact hmin (f (n + 1)) ⟨hb _, n + 1, rfl⟩ (hdesc n)
  · -- The range of `f` is unbounded. Its record values form a set without a minimal element.
    push Not at hb
    have hlt (n k : 𝔐.N) (hnk : n < k) : OrdLT X (f k) (f n) :=
      ordLT_of_lt_of_descending hX hlo hf hdesc hnk
    obtain ⟨R, hRs, hR, hnext⟩ := exists_records hf hb
    obtain ⟨_, hr, hmin⟩ := h R hRs
      (fun i hi ↦ by obtain ⟨n, rfl, -⟩ := (hR i).1 hi; exact hfield n)
      ⟨f 0, (hR _).2 ⟨0, rfl, fun m hm ↦ absurd hm (by simp)⟩⟩
    obtain ⟨n, rfl, hn⟩ := (hR _).1 hr
    -- the next record after `f n` is `X`-below `f n`
    obtain ⟨k, hkR, hk, -⟩ := hnext (f n)
    have hnk : n < k := by
      rcases lt_trichotomy k n with h | rfl | h
      · exact absurd (hn k h) (not_lt.2 hk.le)
      · exact absurd hk (_root_.lt_irrefl _)
      · exact h
    exact hmin (f k) hkR (hlt n k hnk)

/-- **Well-foundedness and least elements** in `RCA₀`: a linear ordering `X` is well-founded iff
every nonempty subset of its field in the model has an `X`-minimal element. For arbitrary `X`,
[`ACA₀.wf_iff_exists_minimal`](##ReverseMath.ACA₀.wf_iff_exists_minimal) proves the equivalence in
`ACA₀`. -/
theorem wf_iff_exists_minimal (hX : X ∈ 𝔐.sets) (hlo : LO X) :
    WF X ↔ ∀ Y ∈ 𝔐.sets, Y ⊆ field X → Y.Nonempty → ∃ i ∈ Y, ∀ j ∈ Y, ¬OrdLT X j i :=
  ⟨fun hwf _ hY _ hne ↦ exists_minimal hX hwf hY hne, wf_of_exists_minimal hX hlo⟩

/-- **Well-orderings by least elements** in `RCA₀`: a linear ordering `X` is a well-ordering iff
every nonempty subset of its field in the model has an `X`-least element. -/
theorem wo_iff_exists_least (hX : X ∈ 𝔐.sets) (hlo : LO X) :
    WO X ↔ ∀ Y ∈ 𝔐.sets, Y ⊆ field X → Y.Nonempty → ∃ i ∈ Y, ∀ j ∈ Y, ⟪i, j⟫ ∈ X := by
  refine ⟨fun hwo _ hY hYX hne ↦ exists_least hX hwo hY hYX hne, fun h ↦ ⟨hlo, ?_⟩⟩
  refine wf_of_exists_minimal hX hlo fun Y hY hYX hne ↦ ?_
  obtain ⟨i, hi, hleast⟩ := h Y hY hYX hne
  exact ⟨i, hi, fun j hj hji ↦ hji.ne (hlo.antisymm hji.mem (hleast j hj))⟩

/-- **Transfinite induction** along a well-founded `X` in `RCA₀`, for `Δ⁰₁` predicates. -/
theorem transfinite_induction (hX : X ∈ 𝔐.sets) (hwf : WF X) {P : 𝔐.N → Prop}
    (ind : ∀ j, (∀ i, OrdLT X i j → P i) → P j) (j : 𝔐.N)
    (hσ : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability)
    (hπ : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : P j := by
  by_contra hj
  have hY : {x | ¬P x} ∈ 𝔐.sets := setOf_mem (Model.Definable.not_sigma hπ)
    (Model.Definable.not_pi hσ)
  obtain ⟨i, hi, hmin⟩ := exists_minimal hX hwf hY ⟨j, hj⟩
  exact hi (ind i fun i' hi' ↦ not_not.1 fun h ↦ hmin i' h hi')

end RCA₀

/-! ## Well-foundedness and transfinite induction in `ACA₀` -/

namespace ACA₀

open Model

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {X : Set 𝔐.N}

/-- In `ACA₀`, if every nonempty set of the model has an `X`-minimal element, then `X` is
well-founded: the range of a descending sequence, a set by arithmetical comprehension, has
none. -/
theorem wf_of_exists_minimal
    (h : ∀ Y ∈ 𝔐.sets, Y.Nonempty → ∃ i ∈ Y, ∀ j ∈ Y, ¬OrdLT X j i) : WF X := by
  rintro ⟨f, hf, hdesc⟩
  obtain ⟨i, ⟨n, rfl⟩, hmin⟩ :=
    h {i | ∃ n, f n = i} (setOf_mem (P := fun i ↦ ∃ n, f n = i)) ⟨f 0, 0, rfl⟩
  exact hmin (f (n + 1)) ⟨n + 1, rfl⟩ (hdesc n)

/-- **Well-foundedness and least elements**: in `ACA₀`, `X` is well-founded iff every nonempty set
of the model has an `X`-minimal element. The forward direction holds in `RCA₀`
(`RCA₀.exists_minimal`), and so does the equivalence for linear orderings
(`RCA₀.wf_iff_exists_minimal`). -/
theorem wf_iff_exists_minimal (hX : X ∈ 𝔐.sets) :
    WF X ↔ ∀ Y ∈ 𝔐.sets, Y.Nonempty → ∃ i ∈ Y, ∀ j ∈ Y, ¬OrdLT X j i :=
  ⟨fun hwf _ hY hne ↦ RCA₀.exists_minimal hX hwf hY hne, wf_of_exists_minimal⟩

/-- **Arithmetical transfinite induction** along a well-founded `X`, in `ACA₀` ([Simpson2009], Lemma
V.2.1): the set of counterexamples exists by arithmetical comprehension, and an `X`-minimal one is
not a counterexample. -/
theorem transfinite_induction (hX : X ∈ 𝔐.sets) (hwf : WF X) {P : 𝔐.N → Prop}
    (ind : ∀ j, (∀ i, OrdLT X i j → P i) → P j) (j : 𝔐.N)
    (hP : 𝔐.DefinablePred .arith P := by rm_definability) : P j :=
  RCA₀.transfinite_induction hX hwf ind j (deltaDefinable hP).1 (deltaDefinable hP).2

/-- Arithmetical transfinite induction over the field of a linear ordering. -/
theorem transfinite_induction_field (hX : X ∈ 𝔐.sets) (hwo : WO X) {P : 𝔐.N → Prop}
    (ind : ∀ j ∈ field X, (∀ i, OrdLT X i j → P i) → P j) {j : 𝔐.N} (hj : j ∈ field X)
    (hP : 𝔐.DefinablePred .arith P := by rm_definability) : P j :=
  transfinite_induction hX hwo.wf (P := fun j ↦ j ∈ field X → P j)
    (fun j ih hj ↦ ind j hj fun i hi ↦ ih i hi (hwo.lo.ordLT_left_mem_field hi)) j
    (by rm_definability) hj

end ACA₀

/-! ## Isomorphisms of initial segments -/

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X Y F : Set 𝔐.N} {i i' k k' : 𝔐.N}

/-- `F` is an isomorphism of an initial segment of `X` onto an initial segment of `Y`. The set `F`
of pairs is the graph of the isomorphism, `⟪i, k⟫ ∈ F` meaning that `i` is mapped to `k`.
Its domain is downward closed in `X`, its range is downward closed in `Y`, and `i ≤_X i'` iff
`k ≤_Y k'` for `⟪i, k⟫, ⟪i', k'⟫ ∈ F`. The conditions are symmetric in `X` and `Y`:
[`IsIsoSeg.revOrd`](##ReverseMath.Model.IsIsoSeg.revOrd) inverts `F`. -/
structure IsIsoSeg (X Y F : Set 𝔐.N) : Prop where
  /-- The domain of `F` lies in the field of `X`. -/
  left_mem_field {i k : 𝔐.N} : ⟪i, k⟫ ∈ F → i ∈ field X
  /-- The range of `F` lies in the field of `Y`. -/
  right_mem_field {i k : 𝔐.N} : ⟪i, k⟫ ∈ F → k ∈ field Y
  /-- `F` preserves and reflects the order. -/
  order {i k i' k' : 𝔐.N} : ⟪i, k⟫ ∈ F → ⟪i', k'⟫ ∈ F → (⟪i, i'⟫ ∈ X ↔ ⟪k, k'⟫ ∈ Y)
  /-- The domain of `F` is downward closed in `X`. -/
  left_initial {i k i' : 𝔐.N} : ⟪i, k⟫ ∈ F → OrdLT X i' i → ∃ k', ⟪i', k'⟫ ∈ F
  /-- The range of `F` is downward closed in `Y`. -/
  right_initial {i k k' : 𝔐.N} : ⟪i, k⟫ ∈ F → OrdLT Y k' k → ∃ i', ⟪i', k'⟫ ∈ F

/-- `F` is an isomorphism of `X` onto an initial segment of `Y`: an isomorphism of initial
segments ([`IsIsoSeg`](##ReverseMath.Model.IsIsoSeg)) whose domain is the whole field of `X`. -/
def IsInitIso (X Y F : Set 𝔐.N) : Prop :=
  IsIsoSeg X Y F ∧ ∀ i ∈ field X, ∃ k, ⟪i, k⟫ ∈ F

/-- The converse of an isomorphism of initial segments is an isomorphism of initial segments
the other way: the relation `revOrd F` holds of `⟪k, i⟫` iff `F` holds of `⟪i, k⟫`. -/
lemma IsIsoSeg.revOrd (h : IsIsoSeg X Y F) : IsIsoSeg Y X (Model.revOrd F) where
  left_mem_field hp := h.right_mem_field (pair_mem_revOrd.1 hp)
  right_mem_field hp := h.left_mem_field (pair_mem_revOrd.1 hp)
  order hp hq := (h.order (pair_mem_revOrd.1 hp) (pair_mem_revOrd.1 hq)).symm
  left_initial hp hlt := by
    obtain ⟨i', hi'⟩ := h.right_initial (pair_mem_revOrd.1 hp) hlt
    exact ⟨i', pair_mem_revOrd.2 hi'⟩
  right_initial hp hlt := by
    obtain ⟨k', hk'⟩ := h.left_initial (pair_mem_revOrd.1 hp) hlt
    exact ⟨k', pair_mem_revOrd.2 hk'⟩

/-- An isomorphism of initial segments is a function: `i` has at most one image if `Y` is a
partial ordering. -/
lemma IsIsoSeg.eq_of_pair (h : IsIsoSeg X Y F) (hY : PO Y) (hik : ⟪i, k⟫ ∈ F)
    (hik' : ⟪i, k'⟫ ∈ F) : k = k' := by
  have hi : ⟪i, i⟫ ∈ X := h.left_mem_field hik
  exact hY.antisymm ((h.order hik hik').1 hi) ((h.order hik' hik).1 hi)

/-- An isomorphism of initial segments is injective if `X` is a partial ordering. -/
lemma IsIsoSeg.eq_of_pair_right (h : IsIsoSeg X Y F) (hX : PO X) (hik : ⟪i, k⟫ ∈ F)
    (hi'k : ⟪i', k⟫ ∈ F) : i = i' := by
  have hk : ⟪k, k⟫ ∈ Y := h.right_mem_field hik
  exact hX.antisymm ((h.order hik hi'k).2 hk) ((h.order hi'k hik).2 hk)

/-- An isomorphism of initial segments preserves the strict order if `X` is a partial ordering: if
`F` maps `i` to `k` and `i'` to `k'`, then `i <_X i'` implies `k <_Y k'`. -/
lemma IsIsoSeg.ordLT (h : IsIsoSeg X Y F) (hX : PO X) (hik : ⟪i, k⟫ ∈ F) (hik' : ⟪i', k'⟫ ∈ F)
    (hlt : OrdLT X i i') : OrdLT Y k k' :=
  ⟨(h.order hik hik').1 hlt.1, fun heq ↦ hlt.ne (h.eq_of_pair_right hX hik (heq ▸ hik'))⟩

/-- If the range of an isomorphism of initial segments is the whole field of `Y`, its converse
is an isomorphism of `Y` onto an initial segment of `X`. -/
lemma IsIsoSeg.isInitIso_revOrd (h : IsIsoSeg X Y F) (honto : ∀ k ∈ field Y, ∃ i, ⟪i, k⟫ ∈ F) :
    IsInitIso Y X (Model.revOrd F) :=
  ⟨h.revOrd, fun k hk ↦ by
    obtain ⟨i, hi⟩ := honto k hk
    exact ⟨i, pair_mem_revOrd.2 hi⟩⟩

end Model

end ReverseMath
