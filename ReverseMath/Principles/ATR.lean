module

public import ReverseMath.Principles.Ordering
public import ReverseMath.Model.Uniform
public import ReverseMath.OmegaModel.Basic

/-!
# Arithmetical transfinite recursion

Simpson, §V.2: arithmetical transfinite recursion iterates an arithmetical operator along a
countable well-ordering. For a formula `θ(n, Z)` with a free set variable `Z`, and an ordering
`X`, a hierarchy `Y` (Simpson's `H_θ(X, Y)`) has as its column `j`, for `j` in the field of `X`,
the set `{n | θ(n, Yʲ)}`, where `Yʲ` is the part of `Y` below `j`: the columns `i <_X j`. The
scheme `ATR` says that the hierarchy exists for every arithmetical `θ` with parameters and every
well-ordering `X`; `ATR₀` is `ACA₀` with this scheme.

Here `θ` is a family `Θ : Set 𝔐.N → 𝔐.N → Prop` that is uniformly arithmetical
(`Model.UDefinablePred .arith Θ`, `ReverseMath/Model/Uniform.lean`): users write it as a Lean
`fun Z n ↦ …`, and `rm_definability` proves the side condition.

```
example [ATR₀ 𝔐] {X A : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hwo : WO X) (hA : A ∈ 𝔐.sets) :
    ∃ Y ∈ 𝔐.sets, IsHierarchy (fun Z n ↦ n ∈ A ∨ ∃ m, ⟪m, n⟫ ∈ Z) X Y :=
  ATR₀.exists_isHierarchy hX hwo
```

Hierarchies are unique in `ACA₀`, by arithmetical transfinite induction on the index of the
columns (`ACA₀.isHierarchy_unique`); this needs neither that `θ` be arithmetical nor that `X` be
linear. In the full ω-model the hierarchy is built by well-founded recursion, so the full model
satisfies `ATR₀`.

## Main definitions and results

* `Model.column`, `Model.colsBelow`: the column `Yⱼ` and the part `Yʲ` of `Y` below `j`.
* `Model.IsHierarchy`: Simpson's `H_θ(X, Y)`.
* `ATR`, `ATR₀`: arithmetical transfinite recursion and the system `ATR₀`.
* `ACA₀.isHierarchy_unique`: hierarchies are unique (Simpson, §V.2).
* `Model.exists_isHierarchy_of_wellFounded`: along a (really) well-founded ordering, hierarchies
  exist as sets of numbers; `Model.full` is a model of `ATR₀`.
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

@[simp] lemma mem_column : n ∈ column Y j ↔ ⟪j, n⟫ ∈ Y := Iff.rfl

lemma mem_colsBelow : p ∈ colsBelow X Y j ↔ OrdLT X (π₁ p) j ∧ p ∈ Y := Iff.rfl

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

/-- **Arithmetical transfinite recursion** (Simpson, §V.2): for every arithmetical formula
`θ(n, Z)` with parameters and every well-ordering `X` of the model, the hierarchy `H_θ(X, Y)`
exists. -/
def ATR : Prop :=
  ∀ Θ : Set 𝔐.N → 𝔐.N → Prop, 𝔐.UDefinablePred .arith Θ →
    ∀ X ∈ 𝔐.sets, WO X → ∃ Y ∈ 𝔐.sets, IsHierarchy Θ X Y

/-- `𝔐` is a model of `ATR₀`: `ACA₀` and arithmetical transfinite recursion. -/
class ATR₀ (𝔐 : Model.{u}) : Prop extends ACA₀ 𝔐 where
  atr : ATR 𝔐

/-- A model of `ACA₀` is a model of `ATR₀` iff arithmetical transfinite recursion holds in it. -/
lemma atr₀_iff_of_aca₀ (𝔐 : Model.{u}) [ACA₀ 𝔐] : ATR₀ 𝔐 ↔ ATR 𝔐 :=
  ⟨fun h ↦ h.atr, fun h ↦ { atr := h }⟩

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {X Y Y' : Set 𝔐.N}

/-- **Uniqueness of hierarchies** (Simpson, §V.2): in `ACA₀`, two hierarchies along a
well-founded `X` that are sets of the model are equal, whatever `Θ`. By arithmetical transfinite
induction, their columns agree: if they agree below `j`, the parts below `j` are equal, and so
are the columns `j`. -/
theorem isHierarchy_unique {Θ : Set 𝔐.N → 𝔐.N → Prop} (hX : X ∈ 𝔐.sets) (hwf : WF X)
    (hY : Y ∈ 𝔐.sets) (hY' : Y' ∈ 𝔐.sets) (h : IsHierarchy Θ X Y) (h' : IsHierarchy Θ X Y') :
    Y = Y' := by
  have key (j : 𝔐.N) : ∀ n, ⟪j, n⟫ ∈ Y ↔ ⟪j, n⟫ ∈ Y' := by
    refine transfinite_induction hX hwf (P := fun j ↦ ∀ n, ⟪j, n⟫ ∈ Y ↔ ⟪j, n⟫ ∈ Y')
      (fun j ih n ↦ ?_) j
    rw [h, h', colsBelow_congr ih]
  ext p
  rw [← pair_unpair p]
  exact key _ _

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
