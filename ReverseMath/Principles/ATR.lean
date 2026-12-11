module

public import ReverseMath.Principles.Ordering
public import ReverseMath.Model.Uniform
public import ReverseMath.Model.Column

/-!
# Arithmetical transfinite recursion

Arithmetical transfinite recursion iterates an arithmetical operator along a countable well-ordering
([Simpson2009], §V.2; the system is due to [Friedman1975] and [Steel1976]). This file defines the
scheme `ATR` and the system `ATR₀` (`ACA₀` plus `ATR`), and proves that hierarchies are unique and
that [`Π¹₁-CA₀`](##ReverseMath.Pi11CA₀) proves `ATR₀`.

## Main definitions

* `Model.IsHierarchy`: Simpson's `H_θ(X, Y)`; `Model.IsHierarchyBelow`: the same below `j`.
* `ATR`: the scheme of arithmetical transfinite recursion.
* `ATR₀`: the system `ATR₀`, as a class on models.

## Main results

* `ACA₀.isHierarchy_unique`: hierarchies are unique ([Simpson2009], Lemma V.2.3).
* `RCA₀.atr₀_iff`: over `RCA₀`, the scheme `ATR` implies `ACA`, so it alone axiomatizes `ATR₀`.
* `ATR₀.exists_isHierarchy`: the hierarchy exists along every well-ordering.
* `ATR₀.exists_transfiniteRec`: the same for an operator that may also use the index `j` of the
  column it defines.
* `Pi11CA₀.atr`, `Pi11CA₀.toATR₀`: `Π¹₁-CA₀` proves `ATR₀`.
* `Model.exists_isHierarchy_of_wellFounded`: along a (really) well-founded ordering, hierarchies
  exist as sets of numbers. Hence the full ω-model is a model of `ATR₀`
  ([`OmegaModel.Full`](##ReverseMath.OmegaModel.Full)).

## Implementation notes

For a formula `θ(n, Z)` with a free set variable `Z`, and an ordering `X`, a hierarchy `Y`
(Simpson's `H_θ(X, Y)`) has as its column `j`, for `j` in the field of `X`, the set
`{n | θ(n, Yʲ)}`, where `Yʲ` is the part of `Y` below `j`: the columns `i <_X j`. `ATR` says that
the hierarchy exists for every arithmetical `θ` with parameters and every well-ordering `X`.

Here `θ` is a family `Θ : Set 𝔐.N → 𝔐.N → Prop` that is uniformly arithmetical
([`Model.UDefinablePred`](##ReverseMath.Model.UDefinablePred) with `.arith`, the case of
one set of [`Model.DefinableFamily`](##ReverseMath.Model.DefinableFamily)): users write it as a
Lean `fun Z n ↦ …`, and `rm_definability` proves the side condition.

```
example [ATR₀ 𝔐] {X A : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hwo : WO X) (hA : A ∈ 𝔐.sets) :
    ∃ Y ∈ 𝔐.sets, IsHierarchy (fun Z n ↦ n ∈ A ∨ ∃ m, ⟪m, n⟫ ∈ Z) X Y :=
  ATR₀.exists_isHierarchy hX hwo
```

Hierarchies are unique in `ACA₀`, by arithmetical transfinite induction on the index of the
columns (`ACA₀.isHierarchy_unique`); this needs neither that `θ` be arithmetical nor that `X` be
linear. In the full ω-model the hierarchy is built by well-founded recursion, so the full model
satisfies `ATR₀` ([`OmegaModel.Full`](##ReverseMath.OmegaModel.Full)).

`Π¹₁-CA₀` proves `ATR₀`, which [Simpson2009], §I.11, states without proof. The hierarchies below the
indices `j` exist, by transfinite induction for the `Σ¹₁` property "the hierarchy below `j` exists",
whose counterexamples form a set by `Π¹₁` comprehension; then the hierarchy is defined by a `Σ¹₁`
formula, "`p = ⟪j, n⟫` with `n ∈ Θ W` for the hierarchy `W` below `j`", and its part below each `j`
is the hierarchy below `j` by uniqueness. `rm_definability` proves the `Π¹₁` side conditions, with
the set quantifier over the hierarchies `W` at their head.

## See also

* [`Principles.Ordering`](##ReverseMath.Principles.Ordering): well-orderings, used to state `ATR`.
* [`Model.Column`](##ReverseMath.Model.Column): the columns `Yⱼ` and the parts `Yʲ`, with
  `colsBelow (OrdLT X) Y j` for the part below `j` along `X`.
* [`Principles.EffectiveRecursion`](##ReverseMath.Principles.EffectiveRecursion): recursions with
  effective (`Δ⁰₁`) steps, for which `ACA₀` is enough.
* [`Theories.Basic`](##ReverseMath.Theories.Basic): the theories `ACA₀` and `Π¹₁-CA₀`.

## References

* [Friedman1975]
* [Simpson2009]
* [Steel1976]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X Y Y' : Set 𝔐.N} {i j n p : 𝔐.N}

/-- Simpson's `H_θ(X, Y)`: `Y` is the hierarchy obtained by iterating `Θ` along `X`. Its column
`j` is `{n | Θ Yʲ n}` for `j` in the field of `X`, and empty otherwise. -/
def IsHierarchy (Θ : Set 𝔐.N → 𝔐.N → Prop) (X Y : Set 𝔐.N) : Prop :=
  ∀ j n, ⟪j, n⟫ ∈ Y ↔ j ∈ field X ∧ Θ (colsBelow (OrdLT X) Y j) n

/-- `Y` is the hierarchy obtained by iterating `Θ` along `X` below `j`: Simpson's
`H_θ(X↾j, Y)`, whose columns are indexed by the `i <_X j`. -/
def IsHierarchyBelow (Θ : Set 𝔐.N → 𝔐.N → Prop) (X : Set 𝔐.N) (j : 𝔐.N) (Y : Set 𝔐.N) : Prop :=
  ∀ i n, ⟪i, n⟫ ∈ Y ↔ OrdLT X i j ∧ Θ (colsBelow (OrdLT X) Y i) n

/-- Along a linear ordering, the part below `i` of the part below `j`, for `i ≤_X j`, is the part
below `i`. -/
lemma colsBelow_colsBelow (hlo : LO X) (hij : ⟪i, j⟫ ∈ X) :
    colsBelow (OrdLT X) (colsBelow (OrdLT X) Y j) i = colsBelow (OrdLT X) Y i := by
  ext p
  simp only [mem_colsBelow]
  exact and_congr_right fun hp ↦ and_iff_right (hlo.ordLT_of_ordLT_of_mem hp hij)

/-- The part below `i ≤_X j` of a hierarchy below `j` is the hierarchy below `i`. -/
lemma IsHierarchyBelow.colsBelow {Θ : Set 𝔐.N → 𝔐.N → Prop} (hlo : LO X)
    (h : IsHierarchyBelow Θ X j Y) (hij : ⟪i, j⟫ ∈ X) :
    IsHierarchyBelow Θ X i (colsBelow (OrdLT X) Y i) := by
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
  have hbelow : colsBelow (OrdLT X) {p | π₂ p ∈ col (π₁ p)} j =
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

/-- **Arithmetical transfinite recursion** ([Simpson2009], Definition V.2.4): for every arithmetical
formula `θ(n, Z)` with parameters and every well-ordering `X` of the model, the hierarchy
`H_θ(X, Y)` exists. -/
def ATR : Prop :=
  ∀ Θ : Set 𝔐.N → 𝔐.N → Prop, 𝔐.UDefinablePred .arith Θ →
    ∀ X ∈ 𝔐.sets, WO X → ∃ Y ∈ 𝔐.sets, IsHierarchy Θ X Y

/-- `𝔐` is a model of `ATR₀` ([Simpson2009], Definition V.2.4): `ACA₀` and arithmetical transfinite
recursion. -/
class ATR₀ (𝔐 : Model.{u}) : Prop extends ACA₀ 𝔐 where
  /-- The scheme of arithmetical transfinite recursion holds in `𝔐`. -/
  atr : ATR 𝔐

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- The part of a set of the model below `j` is a set of the model. -/
lemma colsBelow_mem {X Y : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) (j : 𝔐.N) :
    colsBelow (OrdLT X) Y j ∈ 𝔐.sets :=
  setOf_mem (P := fun p ↦ OrdLT X (π₁ p) j ∧ p ∈ Y)

/-- `ATR` implies arithmetical comprehension over `RCA₀`. For an arithmetical `P`, take the constant
operator `Z ↦ {n | P n}` and the ordering with the single element `0`: the column `0` of the
hierarchy is `{n | P n}`. -/
theorem aca_of_atr (h : ATR 𝔐) : ACA 𝔐 := by
  intro P hP
  have hX : WO {p : 𝔐.N | p = ⟪0, 0⟫} := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, fun ⟨f, _, hf⟩ ↦ (hf 0).ne ?_⟩
    · simp +contextual
    · simp +contextual
    · simp +contextual
    · simp +contextual
    · simp +contextual
    · have h1 := (hf 0).mem
      simp only [Set.mem_ofPred_eq, pair_ext_iff] at h1
      rw [h1.1, h1.2]
  obtain ⟨Y, hY, hh⟩ := h (fun _ ↦ P) (by rm_definability) _ setOf_mem hX
  have : {n | P n} = {n | ⟪0, n⟫ ∈ Y} := by
    ext n
    simp [hh 0 n]
  rw [this]
  exact setOf_mem

/-- Over `RCA₀`, the scheme `ATR` alone axiomatizes `ATR₀`, as it implies arithmetical
comprehension. -/
theorem atr₀_iff : ATR₀ 𝔐 ↔ ATR 𝔐 :=
  ⟨fun h ↦ h.atr, fun h ↦ { arith_comprehension := aca_of_atr h, atr := h }⟩

end RCA₀

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {X Y Y' : Set 𝔐.N} {Θ : Set 𝔐.N → 𝔐.N → Prop}

/-- **A recursion along a well-founded `X` has at most one result**, in `ACA₀`. Let `Y` and `Y'` be
sets of the model that satisfy the same recursion: for the indices `j` with `R j`, the column `j` is
given by `Θ` from `j` and the part of the set below `j`, and all other columns are empty. Then
`Y = Y'`.

Proof: the columns `j` of `Y` and `Y'` agree, by arithmetical transfinite induction on `j`. If the
columns below `j` agree, the parts below `j` are equal, and so `Θ` gives the same column `j`. -/
theorem eq_of_mem_iff_colsBelow {Θ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop} {R : 𝔐.N → Prop}
    (hX : X ∈ 𝔐.sets) (hwf : WF X)
    (hY : Y ∈ 𝔐.sets) (hY' : Y' ∈ 𝔐.sets)
    (h : ∀ j n, ⟪j, n⟫ ∈ Y ↔ R j ∧ Θ (colsBelow (OrdLT X) Y j) j n)
    (h' : ∀ j n, ⟪j, n⟫ ∈ Y' ↔ R j ∧ Θ (colsBelow (OrdLT X) Y' j) j n) : Y = Y' := by
  have key (j : 𝔐.N) : ∀ n, ⟪j, n⟫ ∈ Y ↔ ⟪j, n⟫ ∈ Y' := by
    refine transfinite_induction hX hwf (P := fun j ↦ ∀ n, ⟪j, n⟫ ∈ Y ↔ ⟪j, n⟫ ∈ Y')
      (fun j ih n ↦ ?_) j
    rw [h, h', colsBelow_congr ih]
  ext p
  rw [← pair_unpair p]
  exact key _ _

/-- **Uniqueness of hierarchies** ([Simpson2009], Lemma V.2.3): in `ACA₀`, two hierarchies along a
well-founded `X` that are sets of the model are equal, whatever `Θ`. -/
theorem isHierarchy_unique (hX : X ∈ 𝔐.sets) (hwf : WF X) (hY : Y ∈ 𝔐.sets)
    (hY' : Y' ∈ 𝔐.sets) (h : IsHierarchy Θ X Y) (h' : IsHierarchy Θ X Y') : Y = Y' :=
  eq_of_mem_iff_colsBelow (Θ := fun Z _ ↦ Θ Z) hX hwf hY hY' h h'

/-- **Uniqueness of hierarchies below `j`**: in `ACA₀`, two hierarchies below `j` along a
well-founded `X` that are sets of the model are equal, whatever `Θ`. -/
theorem isHierarchyBelow_unique {j : 𝔐.N} (hX : X ∈ 𝔐.sets) (hwf : WF X) (hY : Y ∈ 𝔐.sets)
    (hY' : Y' ∈ 𝔐.sets) (h : IsHierarchyBelow Θ X j Y) (h' : IsHierarchyBelow Θ X j Y') :
    Y = Y' :=
  eq_of_mem_iff_colsBelow (Θ := fun Z _ ↦ Θ Z) hX hwf hY hY' h h'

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

/-- **Transfinite recursion whose step may use the index**: for an arithmetical `Θ(Z, j, n)` and a
well-ordering `X` there is a set `Y` whose column `j` is `{n | Θ(Yʲ, j, n)}` for every `j` in the
field of `X`, where `Yʲ` is the part of `Y` below `j`. Simpson uses such a recursion in the proof of
[Simpson2009], Lemma V.4.6.

In the scheme `ATR`, the operator receives only the part below `j`, not the index `j` itself. So the
proof takes a hierarchy whose step answers for every possible index `i` at once: its column `j`
consists of the pairs `⟪i, n⟫` with `Θ(Yʲ, i, n)`. The column `j` of `Y` is read off from the pairs
with `i = j`. -/
theorem exists_transfiniteRec {Θ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hX : X ∈ 𝔐.sets) (hwo : WO X)
    (hΘ : 𝔐.UDefinable .arith (k := 2) fun Z v ↦ Θ Z (v 0) (v 1) := by rm_definability) :
    ∃ Y ∈ 𝔐.sets, ∀ j n, ⟪j, n⟫ ∈ Y ↔ j ∈ field X ∧ Θ (colsBelow (OrdLT X) Y j) j n := by
  obtain ⟨Y, hY, h⟩ := exists_isHierarchy hX hwo
    (Θ := fun Z m ↦ Θ {p | ⟪π₁ p, p⟫ ∈ Z} (π₁ m) (π₂ m))
  refine ⟨{p | ⟪π₁ p, p⟫ ∈ Y}, RCA₀.setOf_mem, fun j n ↦ ?_⟩
  have hj : {p | ⟪π₁ p, p⟫ ∈ colsBelow (OrdLT X) Y j} =
      colsBelow (OrdLT X) {p | ⟪π₁ p, p⟫ ∈ Y} j := by
    ext p
    simp [mem_colsBelow]
  have := h j ⟪j, n⟫
  beta_reduce at this
  rw [hj, pi₁_pair, pi₂_pair] at this
  simpa using this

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
    ∃ Z ∈ 𝔐.sets, ∀ i n, ⟪i, n⟫ ∈ Z ↔ R i ∧ Θ (colsBelow (OrdLT X) Z i) n := by
  let S : Set 𝔐.N :=
    {p | ∀ W ∈ 𝔐.sets, ¬(R (π₁ p) ∧ IsHierarchyBelow Θ X (π₁ p) W ∧ Θ W (π₂ p))}
  have hS : S ∈ 𝔐.sets := Pi11CA₀.pi11_comprehension _ (by rm_definability)
  have hmem (i n : 𝔐.N) :
      ⟪i, n⟫ ∈ Sᶜ ↔ ∃ W ∈ 𝔐.sets, R i ∧ IsHierarchyBelow Θ X i W ∧ Θ W n := by
    simp [S]
  -- the part of `Sᶜ` below `i` is the hierarchy below `i`
  have hbelow {i : 𝔐.N} (hi : R i) {W : Set 𝔐.N} (hW : W ∈ 𝔐.sets)
      (h : IsHierarchyBelow Θ X i W) : colsBelow (OrdLT X) Sᶜ i = W := by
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

/-- **`Π¹₁-CA₀` proves `ATR`** (stated without proof in [Simpson2009], §I.11). Hierarchies below
every index exist, by transfinite induction for the `Σ¹₁` property "the hierarchy below `j` exists",
whose counterexamples form a set by `Π¹₁` comprehension; the hierarchy is then defined by a `Σ¹₁`
formula. -/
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

end ReverseMath
