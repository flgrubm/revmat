module

public import ReverseMath.Principles.Ordering
public import ReverseMath.Model.Uniform
public import ReverseMath.OmegaModel.Basic

/-!
# Arithmetical transfinite recursion

Arithmetical transfinite recursion iterates an arithmetical operator along a countable
well-ordering ([Simpson2009], §V.2). This file defines the scheme `ATR` and the system `ATR₀`
(`ACA₀` plus `ATR`), and proves that hierarchies are unique and that
[`Π¹₁-CA₀`](##ReverseMath.Pi11CA₀) proves `ATR₀`.

## Main definitions

* `Model.column`, `Model.colsBelow`: the column `Yⱼ` and the part `Yʲ` of `Y` below `j`.
* `Model.IsHierarchy`: Simpson's `H_θ(X, Y)`; `Model.IsHierarchyBelow`: the same below `j`.
* `ATR`: the scheme of arithmetical transfinite recursion.
* `ATR₀`: the system `ATR₀`, as a class on models.

## Main results

* `ACA₀.isHierarchy_unique`: hierarchies are unique ([Simpson2009], §V.2).
* `ATR₀.exists_isHierarchy`: the hierarchy exists along every well-ordering.
* `Pi11CA₀.atr`, `Pi11CA₀.toATR₀`: `Π¹₁-CA₀` proves `ATR₀`.
* `Model.exists_isHierarchy_of_wellFounded`: along a (really) well-founded ordering, hierarchies
  exist as sets of numbers; [`Model.full`](##ReverseMath.Model.full) is a model of `ATR₀`.

## Implementation notes

For a formula `θ(n, Z)` with a free set variable `Z`, and an ordering `X`, a hierarchy `Y`
(Simpson's `H_θ(X, Y)`) has as its column `j`, for `j` in the field of `X`, the set
`{n | θ(n, Yʲ)}`, where `Yʲ` is the part of `Y` below `j`: the columns `i <_X j`. `ATR` says that
the hierarchy exists for every arithmetical `θ` with parameters and every well-ordering `X`.

Here `θ` is a family `Θ : Set 𝔐.N → 𝔐.N → Prop` that is uniformly arithmetical
([`Model.UDefinablePred`](##ReverseMath.Model.UDefinablePred) with `.arith`, in
[`Model.Uniform`](##ReverseMath.Model.Uniform)): users write it as a Lean `fun Z n ↦ …`, and
`rm_definability` proves the side condition.

```
example [ATR₀ 𝔐] {X A : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hwo : WO X) (hA : A ∈ 𝔐.sets) :
    ∃ Y ∈ 𝔐.sets, IsHierarchy (fun Z n ↦ n ∈ A ∨ ∃ m, ⟪m, n⟫ ∈ Z) X Y :=
  ATR₀.exists_isHierarchy hX hwo
```

Hierarchies are unique in `ACA₀`, by arithmetical transfinite induction on the index of the
columns (`ACA₀.isHierarchy_unique`); this needs neither that `θ` be arithmetical nor that `X` be
linear. In the full ω-model the hierarchy is built by well-founded recursion, so the full model
satisfies `ATR₀`.

`Π¹₁-CA₀` proves `ATR₀`. The hierarchies below the indices `j` exist, by transfinite induction
for the `Σ¹₁` property "the hierarchy below `j` exists", whose counterexamples form a set by `Π¹₁`
comprehension; then the hierarchy is defined by a `Σ¹₁` formula, "`p = ⟪j, n⟫` with `n ∈ Θ W` for
the hierarchy `W` below `j`", and its part below each `j` is the hierarchy below `j` by
uniqueness. `rm_definability` proves the `Π¹₁` side conditions, with the set quantifier over the
hierarchies `W` at their head.

## See also

* [`Principles.Ordering`](##ReverseMath.Principles.Ordering): well-orderings, used to state `ATR`.
* [`Theories.Basic`](##ReverseMath.Theories.Basic): the theories `ACA₀` and `Π¹₁-CA₀`.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X Y Y' : Set 𝔐.N} {i j n p : 𝔐.N}

/-- The column `Yⱼ = {n | ⟪j, n⟫ ∈ Y}` of `Y`. -/
def column (Y : Set 𝔐.N) (j : 𝔐.N) : Set 𝔐.N := {n | ⟪j, n⟫ ∈ Y}

/-- Simpson's `Yʲ`: the part of `Y` below `j` along `X`, made of the columns `Yᵢ` with
`i <_X j`. -/
def colsBelow (X Y : Set 𝔐.N) (j : 𝔐.N) : Set 𝔐.N := {p | OrdLT X (π₁ p) j ∧ p ∈ Y}

/-- Simpson's `H_θ(X, Y)`: `Y` is the hierarchy obtained by iterating `Θ` along `X`. Its column
`j` is `{n | Θ Yʲ n}` for `j` in the field of `X`, and empty otherwise. -/
def IsHierarchy (Θ : Set 𝔐.N → 𝔐.N → Prop) (X Y : Set 𝔐.N) : Prop :=
  ∀ j n, ⟪j, n⟫ ∈ Y ↔ j ∈ field X ∧ Θ (colsBelow X Y j) n

/-- `Y` is the hierarchy obtained by iterating `Θ` along `X` below `j`: Simpson's
`H_θ(X↾j, Y)`, whose columns are indexed by the `i <_X j`. -/
def IsHierarchyBelow (Θ : Set 𝔐.N → 𝔐.N → Prop) (X : Set 𝔐.N) (j : 𝔐.N) (Y : Set 𝔐.N) : Prop :=
  ∀ i n, ⟪i, n⟫ ∈ Y ↔ OrdLT X i j ∧ Θ (colsBelow X Y i) n

/-- Membership in the column: `n ∈ Yⱼ` iff `⟪j, n⟫ ∈ Y`. -/
@[simp] lemma mem_column : n ∈ column Y j ↔ ⟪j, n⟫ ∈ Y := Iff.rfl

/-- Membership in the part below `j`: `p ∈ Yʲ` iff the first coordinate of `p` is `<_X j` and `p ∈
Y`. -/
lemma mem_colsBelow : p ∈ colsBelow X Y j ↔ OrdLT X (π₁ p) j ∧ p ∈ Y := Iff.rfl

/-- A pair `⟪i, n⟫` lies in `Yʲ` iff `i <_X j` and `⟪i, n⟫ ∈ Y`. -/
@[simp] lemma pair_mem_colsBelow : ⟪i, n⟫ ∈ colsBelow X Y j ↔ OrdLT X i j ∧ ⟪i, n⟫ ∈ Y := by
  simp [mem_colsBelow]

/-- The part below `j` depends only on the columns below `j`. -/
lemma colsBelow_congr (h : ∀ i, OrdLT X i j → ∀ n, ⟪i, n⟫ ∈ Y ↔ ⟪i, n⟫ ∈ Y') :
    colsBelow X Y j = colsBelow X Y' j := by
  ext p
  rw [← pair_unpair p, pair_mem_colsBelow, pair_mem_colsBelow]
  exact and_congr_right fun hp ↦ h _ hp _

namespace IsHierarchy

variable {Θ : Set 𝔐.N → 𝔐.N → Prop}

/-- The columns of a hierarchy, in the field. -/
lemma column_eq (h : IsHierarchy Θ X Y) (hj : j ∈ field X) :
    column Y j = {n | Θ (colsBelow X Y j) n} := by
  ext n
  exact (h j n).trans (and_iff_right hj)

/-- The columns of a hierarchy, outside the field. -/
lemma column_eq_empty (h : IsHierarchy Θ X Y) (hj : j ∉ field X) : column Y j = ∅ := by
  ext n
  simp only [mem_column, h j n, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun h ↦ absurd h hj

end IsHierarchy

/-- Along a linear ordering, the part below `i` of the part below `j`, for `i ≤_X j`, is the part
below `i`. -/
lemma colsBelow_colsBelow (hlo : LO X) (hij : ⟪i, j⟫ ∈ X) :
    colsBelow X (colsBelow X Y j) i = colsBelow X Y i := by
  ext p
  simp only [mem_colsBelow]
  exact and_congr_right fun hp ↦ and_iff_right (hlo.ordLT_of_ordLT_of_mem hp hij)

/-- The part below `i ≤_X j` of a hierarchy below `j` is the hierarchy below `i`. -/
lemma IsHierarchyBelow.colsBelow {Θ : Set 𝔐.N → 𝔐.N → Prop} (hlo : LO X)
    (h : IsHierarchyBelow Θ X j Y) (hij : ⟪i, j⟫ ∈ X) :
    IsHierarchyBelow Θ X i (colsBelow X Y i) := by
  intro i' n
  rw [pair_mem_colsBelow, h]
  exact and_congr_right fun hlt ↦ by
    rw [colsBelow_colsBelow hlo hlt.mem, and_iff_right (hlo.ordLT_of_ordLT_of_mem hlt hij)]

/-- Along a well-founded relation `<_X` of the metatheory, the hierarchy exists as a set of
numbers: its columns are built by well-founded recursion. -/
theorem exists_isHierarchy_of_wellFounded (Θ : Set 𝔐.N → 𝔐.N → Prop)
    (hwf : WellFounded (OrdLT X)) : ∃ Y, IsHierarchy Θ X Y := by
  let col : 𝔐.N → Set 𝔐.N := hwf.fix fun j col ↦
    {n | j ∈ field X ∧ Θ {p | ∃ h : OrdLT X (π₁ p) j, π₂ p ∈ col (π₁ p) h} n}
  refine ⟨{p | π₂ p ∈ col (π₁ p)}, fun j n ↦ ?_⟩
  have hbelow : colsBelow X {p | π₂ p ∈ col (π₁ p)} j =
      {p | ∃ _ : OrdLT X (π₁ p) j, π₂ p ∈ col (π₁ p)} := by
    ext p
    simp [mem_colsBelow]
  rw [hbelow]
  change π₂ ⟪j, n⟫ ∈ col (π₁ ⟪j, n⟫) ↔ _
  rw [pi₁_pair, pi₂_pair]
  exact (congrArg (n ∈ ·) (hwf.fix_eq _ j)).to_iff

end Model

open Model

variable (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- **Arithmetical transfinite recursion** ([Simpson2009], §V.2): for every arithmetical formula
`θ(n, Z)` with parameters and every well-ordering `X` of the model, the hierarchy `H_θ(X, Y)`
exists. -/
def ATR : Prop :=
  ∀ Θ : Set 𝔐.N → 𝔐.N → Prop, 𝔐.UDefinablePred .arith Θ →
    ∀ X ∈ 𝔐.sets, WO X → ∃ Y ∈ 𝔐.sets, IsHierarchy Θ X Y

/-- `𝔐` is a model of `ATR₀`: `ACA₀` and arithmetical transfinite recursion. -/
class ATR₀ (𝔐 : Model.{u}) : Prop extends ACA₀ 𝔐 where
  /-- The scheme of arithmetical transfinite recursion holds in `𝔐`. -/
  atr : ATR 𝔐

/-- A model of `ACA₀` is a model of `ATR₀` iff arithmetical transfinite recursion holds in it. -/
lemma atr₀_iff_of_aca₀ (𝔐 : Model.{u}) [ACA₀ 𝔐] : ATR₀ 𝔐 ↔ ATR 𝔐 :=
  ⟨fun h ↦ h.atr, fun h ↦ { atr := h }⟩

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- The part of a set of the model below `j` is a set of the model. -/
lemma colsBelow_mem {X Y : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) (j : 𝔐.N) :
    colsBelow X Y j ∈ 𝔐.sets :=
  setOf_mem (P := fun p ↦ OrdLT X (π₁ p) j ∧ p ∈ Y)

end RCA₀

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {X Y Y' : Set 𝔐.N} {Θ : Set 𝔐.N → 𝔐.N → Prop}

/-- Two sets of the model whose columns, on the same indices `R`, are given by `Θ` from their
parts below along a well-founded `X` are equal. By arithmetical transfinite induction, their
columns agree: if they agree below `j`, the parts below `j` are equal, and so are the columns
`j`. -/
theorem eq_of_mem_iff_colsBelow {R : 𝔐.N → Prop} (hX : X ∈ 𝔐.sets) (hwf : WF X)
    (hY : Y ∈ 𝔐.sets) (hY' : Y' ∈ 𝔐.sets) (h : ∀ j n, ⟪j, n⟫ ∈ Y ↔ R j ∧ Θ (colsBelow X Y j) n)
    (h' : ∀ j n, ⟪j, n⟫ ∈ Y' ↔ R j ∧ Θ (colsBelow X Y' j) n) : Y = Y' := by
  have key (j : 𝔐.N) : ∀ n, ⟪j, n⟫ ∈ Y ↔ ⟪j, n⟫ ∈ Y' := by
    refine transfinite_induction hX hwf (P := fun j ↦ ∀ n, ⟪j, n⟫ ∈ Y ↔ ⟪j, n⟫ ∈ Y')
      (fun j ih n ↦ ?_) j
    rw [h, h', colsBelow_congr ih]
  ext p
  rw [← pair_unpair p]
  exact key _ _

/-- **Uniqueness of hierarchies** ([Simpson2009], §V.2): in `ACA₀`, two hierarchies along a
well-founded `X` that are sets of the model are equal, whatever `Θ`. -/
theorem isHierarchy_unique (hX : X ∈ 𝔐.sets) (hwf : WF X) (hY : Y ∈ 𝔐.sets)
    (hY' : Y' ∈ 𝔐.sets) (h : IsHierarchy Θ X Y) (h' : IsHierarchy Θ X Y') : Y = Y' :=
  eq_of_mem_iff_colsBelow hX hwf hY hY' h h'

/-- Uniqueness of hierarchies below `j`. -/
theorem isHierarchyBelow_unique {j : 𝔐.N} (hX : X ∈ 𝔐.sets) (hwf : WF X) (hY : Y ∈ 𝔐.sets)
    (hY' : Y' ∈ 𝔐.sets) (h : IsHierarchyBelow Θ X j Y) (h' : IsHierarchyBelow Θ X j Y') :
    Y = Y' :=
  eq_of_mem_iff_colsBelow hX hwf hY hY' h h'

end ACA₀

namespace ATR₀

variable {𝔐 : Model.{u}} [ATR₀ 𝔐] {X : Set 𝔐.N}

/-- **Arithmetical transfinite recursion**, with the uniform definability of `Θ` proved by
`rm_definability`. -/
theorem exists_isHierarchy {Θ : Set 𝔐.N → 𝔐.N → Prop} (hX : X ∈ 𝔐.sets) (hwo : WO X)
    (hΘ : 𝔐.UDefinablePred .arith Θ := by rm_definability) :
    ∃ Y ∈ 𝔐.sets, IsHierarchy Θ X Y :=
  ATR₀.atr Θ hΘ X hX hwo

/-- In `ATR₀` the hierarchy along a well-ordering exists and is unique. -/
theorem existsUnique_isHierarchy {Θ : Set 𝔐.N → 𝔐.N → Prop} (hX : X ∈ 𝔐.sets) (hwo : WO X)
    (hΘ : 𝔐.UDefinablePred .arith Θ := by rm_definability) :
    ∃! Y, Y ∈ 𝔐.sets ∧ IsHierarchy Θ X Y := by
  obtain ⟨Y, hY, h⟩ := exists_isHierarchy hX hwo hΘ
  exact ⟨Y, ⟨hY, h⟩, fun Y' ⟨hY', h'⟩ ↦
    ACA₀.isHierarchy_unique hX hwo.wf hY' hY h' h⟩

end ATR₀

namespace Pi11CA₀

variable {𝔐 : Model.{u}} [Pi11CA₀ 𝔐] {X : Set 𝔐.N} {Θ : Set 𝔐.N → 𝔐.N → Prop}

/-- In `Π¹₁-CA₀`, if hierarchies below every index `i` with `R i` exist, then so does the
hierarchy on these indices, for `R` arithmetical and downward closed: it is defined by a `Σ¹₁`
formula, "`p = ⟪i, n⟫` with `R i` and `n ∈ Θ W` for some hierarchy `W` below `i`", and
uniqueness makes its part below each `i` the hierarchy below `i`. -/
private lemma exists_hierarchyOn (hlo : LO X) (hX : X ∈ 𝔐.sets) (hwf : WF X)
    (hΘ : 𝔐.UDefinablePred .arith Θ) {R : 𝔐.N → Prop} (hR : 𝔐.DefinablePred .arith R)
    (hdown : ∀ i i', R i → OrdLT X i' i → R i')
    (hE : ∀ i, R i → ∃ W ∈ 𝔐.sets, IsHierarchyBelow Θ X i W) :
    ∃ Z ∈ 𝔐.sets, ∀ i n, ⟪i, n⟫ ∈ Z ↔ R i ∧ Θ (colsBelow X Z i) n := by
  let S : Set 𝔐.N :=
    {p | ∀ W ∈ 𝔐.sets, ¬(R (π₁ p) ∧ IsHierarchyBelow Θ X (π₁ p) W ∧ Θ W (π₂ p))}
  have hS : S ∈ 𝔐.sets := Pi11CA₀.pi11_comprehension _ (by rm_definability)
  have hmem (i n : 𝔐.N) :
      ⟪i, n⟫ ∈ Sᶜ ↔ ∃ W ∈ 𝔐.sets, R i ∧ IsHierarchyBelow Θ X i W ∧ Θ W n := by
    simp [S]
  -- the part of `Sᶜ` below `i` is the hierarchy below `i`
  have hbelow {i : 𝔐.N} (hi : R i) {W : Set 𝔐.N} (hW : W ∈ 𝔐.sets)
      (h : IsHierarchyBelow Θ X i W) : colsBelow X Sᶜ i = W := by
    ext p
    rw [← pair_unpair p, pair_mem_colsBelow, hmem, h]
    refine and_congr_right fun hlt ↦ ⟨fun ⟨W', hW', _, h', hΘW'⟩ ↦ ?_, fun hΘW ↦ ?_⟩
    · rwa [ACA₀.isHierarchyBelow_unique hX hwf hW' (RCA₀.colsBelow_mem hX hW _) h'
        (h.colsBelow hlo hlt.mem)] at hΘW'
    · exact ⟨_, RCA₀.colsBelow_mem hX hW _, hdown i _ hi hlt, h.colsBelow hlo hlt.mem, hΘW⟩
  refine ⟨Sᶜ, RCA₀.compl_mem hS, fun i n ↦ (hmem i n).trans ⟨?_, ?_⟩⟩
  · rintro ⟨W, hW, hi, h, hΘW⟩
    rw [← hbelow hi hW h] at hΘW
    exact ⟨hi, hΘW⟩
  · rintro ⟨hi, hΘi⟩
    obtain ⟨W, hW, h⟩ := hE i hi
    rw [hbelow hi hW h] at hΘi
    exact ⟨W, hW, hi, h, hΘi⟩

/-- **`Π¹₁-CA₀` proves `ATR`.** Hierarchies below every index exist, by transfinite induction for
the `Σ¹₁` property "the hierarchy below `j` exists", whose counterexamples form a set by `Π¹₁`
comprehension; the hierarchy is then defined by a `Σ¹₁` formula. -/
theorem atr : ATR 𝔐 := by
  intro Θ hΘ X hX hwo
  have hE (j : 𝔐.N) : ∃ W ∈ 𝔐.sets, IsHierarchyBelow Θ X j W := by
    let B : Set 𝔐.N := {j | ∀ W ∈ 𝔐.sets, ¬IsHierarchyBelow Θ X j W}
    have hB : B ∈ 𝔐.sets := Pi11CA₀.pi11_comprehension _ (by rm_definability)
    by_contra! hj
    obtain ⟨j, hj, hmin⟩ := RCA₀.exists_minimal hX hwo.wf hB ⟨j, hj⟩
    obtain ⟨Z, hZ, h⟩ := exists_hierarchyOn hwo.lo hX hwo.wf hΘ (R := (OrdLT X · j))
      (by rm_definability) (fun _ _ hi hi' ↦ hwo.lo.ordLT_trans hi' hi) fun i hi ↦ by
        by_contra! h
        exact hmin i h hi
    exact hj Z hZ h
  exact exists_hierarchyOn hwo.lo hX hwo.wf hΘ (R := (· ∈ field X)) (by rm_definability)
    (fun _ _ _ hi' ↦ hwo.lo.ordLT_left_mem_field hi') fun i _ ↦ hE i

/-- Every model of `Π¹₁-CA₀` is a model of `ATR₀`. -/
instance (priority := 100) toATR₀ : ATR₀ 𝔐 where
  atr := atr

end Pi11CA₀

namespace Model

/-- In the full ω-model, `WF(X)` is well-foundedness: every sequence is a function of the
model. -/
lemma wellFounded_of_wf_full {X : Set full.N} (hX : WF X) : WellFounded (OrdLT X) :=
  wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ ↦ hX ⟨f, Set.mem_univ _, hf⟩⟩

/-- The full ω-model satisfies `ATR₀`: hierarchies are built by well-founded recursion. -/
instance : ATR₀ full where
  atr Θ _ _ _ hX :=
    let ⟨Y, hY⟩ := exists_isHierarchy_of_wellFounded Θ (wellFounded_of_wf_full hX.wf)
    ⟨Y, Set.mem_univ _, hY⟩

end Model

end ReverseMath
