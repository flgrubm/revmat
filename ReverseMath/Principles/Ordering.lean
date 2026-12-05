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

## Main results

* `RCA₀.exists_minimal`, `RCA₀.exists_least`: least elements of sets along a well-ordering
  ([Simpson2009], §V.1).
* `RCA₀.wf_iff_exists_minimal`, `RCA₀.wo_iff_exists_least`: for a linear ordering `X`, `WF(X)`
  iff every nonempty subset of the field in the model has an `X`-minimal element, and `WO(X)` iff
  each has an `X`-least element ([Simpson2009], §V.1).
* `ACA₀.wf_iff_exists_minimal`: for any `X`, `WF(X)` iff every nonempty set of the model has an
  `X`-minimal element.
* `RCA₀.transfinite_induction`, `ACA₀.transfinite_induction`: transfinite induction along a
  well-founded `X`, for `Δ⁰₁` and for arithmetical predicates.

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

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X Y : Set 𝔐.N} {i j k : 𝔐.N}

/-- The field of the countable ordering `X`: the `i` with `i ≤_X i`, that is `⟪i, i⟫ ∈ X`. -/
def field (X : Set 𝔐.N) : Set 𝔐.N := {i | ⟪i, i⟫ ∈ X}

/-- The strict ordering `i <_X j` of the countable ordering `X`: `⟪i, j⟫ ∈ X` and `i ≠ j`. -/
def OrdLT (X : Set 𝔐.N) (i j : 𝔐.N) : Prop := ⟪i, j⟫ ∈ X ∧ i ≠ j

/-- `i` is in the field of `X` iff `⟪i, i⟫ ∈ X`. -/
@[simp] lemma mem_field : i ∈ field X ↔ ⟪i, i⟫ ∈ X := Iff.rfl

/-- Unfolds `i <_X j` to `⟪i, j⟫ ∈ X ∧ i ≠ j`. -/
lemma ordLT_iff : OrdLT X i j ↔ ⟪i, j⟫ ∈ X ∧ i ≠ j := Iff.rfl

/-- If `i <_X j` then `i ≤_X j`. -/
lemma OrdLT.mem (h : OrdLT X i j) : ⟪i, j⟫ ∈ X := h.1

/-- If `i <_X j` then `i ≠ j`. -/
lemma OrdLT.ne (h : OrdLT X i j) : i ≠ j := h.2

/-- The relation `<_X` is irreflexive. -/
lemma not_ordLT_self : ¬OrdLT X i i := fun h ↦ h.2 rfl

/-- A suborder of `X` has fewer descending pairs. -/
lemma OrdLT.mono (h : OrdLT X i j) (hXY : X ⊆ Y) : OrdLT Y i j := ⟨hXY h.1, h.2⟩

/-- Simpson's `LO(X)`: `X` is a reflexive linear ordering of its field. -/
structure LO (X : Set 𝔐.N) : Prop where
  /-- If `i ≤_X j` then `i` is in the field of `X`. -/
  left_mem_field {i j : 𝔐.N} : ⟪i, j⟫ ∈ X → i ∈ field X
  /-- If `i ≤_X j` then `j` is in the field of `X`. -/
  right_mem_field {i j : 𝔐.N} : ⟪i, j⟫ ∈ X → j ∈ field X
  /-- Antisymmetry: `i ≤_X j` and `j ≤_X i` imply `i = j`. -/
  antisymm {i j : 𝔐.N} : ⟪i, j⟫ ∈ X → ⟪j, i⟫ ∈ X → i = j
  /-- Transitivity of `≤_X`. -/
  trans {i j k : 𝔐.N} : ⟪i, j⟫ ∈ X → ⟪j, k⟫ ∈ X → ⟪i, k⟫ ∈ X
  /-- Totality: any two elements of the field are comparable. -/
  total {i j : 𝔐.N} : i ∈ field X → j ∈ field X → ⟪i, j⟫ ∈ X ∨ ⟪j, i⟫ ∈ X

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

/-- If `i ≤_X j` and `j <_X k` then `i <_X k`. -/
lemma ordLT_of_mem_of_ordLT (hij : ⟪i, j⟫ ∈ X) (hjk : OrdLT X j k) : OrdLT X i k := by
  refine ⟨hX.trans hij hjk.1, fun hik ↦ hjk.2 (hX.antisymm hjk.1 ?_)⟩
  rw [← hik]
  exact hij

/-- If `i <_X j` and `j ≤_X k` then `i <_X k`. -/
lemma ordLT_of_ordLT_of_mem (hij : OrdLT X i j) (hjk : ⟪j, k⟫ ∈ X) : OrdLT X i k := by
  refine ⟨hX.trans hij.1 hjk, fun hik ↦ hij.2 (hX.antisymm hij.1 ?_)⟩
  rw [hik]
  exact hjk

/-- The relation `<_X` is asymmetric: `i <_X j` excludes `j <_X i`. -/
lemma ordLT_asymm (hij : OrdLT X i j) : ¬OrdLT X j i := fun hji ↦
  not_ordLT_self (hX.ordLT_trans hij hji)

/-- `i ≤_X j` is the negation of `j <_X i`, on the field. -/
lemma not_ordLT_iff (hi : i ∈ field X) (hj : j ∈ field X) : ¬OrdLT X j i ↔ ⟪i, j⟫ ∈ X := by
  refine ⟨fun h ↦ ?_, fun hij hji ↦ hji.2 (hX.antisymm hji.1 hij)⟩
  rcases hX.total hi hj with hij | hji
  · exact hij
  · by_cases hji' : j = i
    · rw [hji'] at hji ⊢
      exact hji
    · exact absurd ⟨hji, hji'⟩ h

/-- Trichotomy on the field. -/
lemma ordLT_trichotomy (hi : i ∈ field X) (hj : j ∈ field X) :
    OrdLT X i j ∨ i = j ∨ OrdLT X j i := by
  by_cases hij : i = j
  · exact .inr (.inl hij)
  rcases hX.total hi hj with h | h
  · exact .inl ⟨h, hij⟩
  · exact .inr (.inr ⟨h, Ne.symm hij⟩)

end LO

/-- A suborder of a well-founded ordering is well-founded. -/
lemma WF.mono (hX : WF X) (hYX : Y ⊆ X) : WF Y :=
  fun ⟨f, hf, hdesc⟩ ↦ hX ⟨f, hf, fun n ↦ (hdesc n).mono hYX⟩

end Model

/-! ## Least elements and transfinite induction in `RCA₀` -/

namespace RCA₀

open Model

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X Y : Set 𝔐.N}

/-- **Least elements** ([Simpson2009], §V.1): in `RCA₀`, every nonempty set of the model has an
`X`-minimal element if `X` is well-founded. Otherwise each element of the set has a smaller one
in the set, and primitive recursion, taking the least such number at each step, builds a
descending sequence. -/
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

/-- **Least elements give well-foundedness** in `RCA₀`, for a linear ordering `X`
([Simpson2009], §V.1): if every nonempty subset of the field in the model has an `X`-minimal
element, then `X` has no descending sequence `f`. If `f` takes boundedly many values, its range
is a set by bounded `Σ⁰₁` comprehension
([`RCA₀.bounded_sigma01_comprehension`](##ReverseMath.RCA₀.bounded_sigma01_comprehension)).
Otherwise the record values of `f`, the `f n` larger than all earlier values, form a `Δ⁰₁` set;
each record is followed by a later one, which is `X`-below it by transitivity. Neither set has
a minimal element. -/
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
    have hlt (n k : 𝔐.N) (hnk : n < k) : OrdLT X (f k) (f n) := by
      refine (induction (P := fun k ↦ n < k → OrdLT X (f k) (f n)) (fun h ↦ absurd h (by simp))
        (fun k ih h ↦ ?_) k) hnk
      rcases lt_or_eq_of_le (le_iff_lt_succ.2 h) with h | rfl
      · exact hlo.ordLT_trans (hdesc k) (ih h)
      · exact hdesc n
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
    obtain ⟨_, ⟨n, rfl, hn⟩, hmin⟩ := h {i | R i} (setOf_mem (P := R) (by rm_definability) hRπ)
      (fun _ ⟨n, hn, _⟩ ↦ hn ▸ hfield n) ⟨f 0, 0, rfl, fun m hm ↦ absurd hm (by simp)⟩
    -- the next record value after `f n` is `X`-below `f n`
    obtain ⟨k, hk, hkmin⟩ := hfirst (f n + 1)
    have hnk : n < k := by
      rcases lt_trichotomy k n with h | rfl | h
      · exact absurd (hn k h) (not_lt.2 (le_trans (le_add_right le_rfl) hk))
      · exact absurd hk (not_le.2 (lt_add_one _))
      · exact h
    exact hmin (f k) ⟨k, rfl, fun m hm ↦ lt_of_lt_of_le (hkmin m hm) hk⟩ (hlt n k hnk)

/-- **Well-foundedness and least elements** in `RCA₀` ([Simpson2009], §V.1): a linear ordering
`X` is well-founded iff every nonempty subset of its field in the model has an `X`-minimal
element. For arbitrary `X`, [`ACA₀.wf_iff_exists_minimal`](##ReverseMath.ACA₀.wf_iff_exists_minimal)
proves the equivalence in `ACA₀`. -/
theorem wf_iff_exists_minimal (hX : X ∈ 𝔐.sets) (hlo : LO X) :
    WF X ↔ ∀ Y ∈ 𝔐.sets, Y ⊆ field X → Y.Nonempty → ∃ i ∈ Y, ∀ j ∈ Y, ¬OrdLT X j i :=
  ⟨fun hwf _ hY _ hne ↦ exists_minimal hX hwf hY hne, wf_of_exists_minimal hX hlo⟩

/-- **Well-orderings by least elements** in `RCA₀` ([Simpson2009], §V.1): a linear ordering `X`
is a well-ordering iff every nonempty subset of its field in the model has an `X`-least
element. -/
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

/-- **Well-foundedness and least elements** ([Simpson2009], §V.1): in `ACA₀`, `X` is well-founded
iff every nonempty set of the model has an `X`-minimal element. The forward direction holds in
`RCA₀` (`RCA₀.exists_minimal`), and so does the equivalence for linear orderings
(`RCA₀.wf_iff_exists_minimal`). -/
theorem wf_iff_exists_minimal (hX : X ∈ 𝔐.sets) :
    WF X ↔ ∀ Y ∈ 𝔐.sets, Y.Nonempty → ∃ i ∈ Y, ∀ j ∈ Y, ¬OrdLT X j i :=
  ⟨fun hwf _ hY hne ↦ RCA₀.exists_minimal hX hwf hY hne, wf_of_exists_minimal⟩

/-- **Arithmetical transfinite induction** along a well-founded `X`, in `ACA₀`
([Simpson2009], §V.1): the set of counterexamples exists by arithmetical comprehension, and an
`X`-minimal one is not a counterexample. -/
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

end ReverseMath
