module

public import ReverseMath.Principles.ATR
public import ReverseMath.Principles.StrongDependentChoice
public import ReverseMath.Principles.TreesWithPath

/-!
# Coded β-models: existence is equivalent to `Π¹₁` comprehension

Take a model `𝔐` of second-order arithmetic, remove some of its sets and keep all its numbers. The
smaller model can be wrong about `𝔐`. For example, let `X` be a linear ordering in the smaller
model, and suppose that `𝔐` contains descending sequences `x₀ > x₁ > …` in `X`, but that all of them
were removed. Then `X` is a well-ordering for the smaller model, but not for `𝔐`.

In a *β-submodel* of `𝔐` this cannot happen. It is a family of sets of `𝔐` with the following
property: if some set of `𝔐` satisfies an arithmetical condition with parameters in the family, then
some set in the family satisfies it. In the example, "`Y` is a descending sequence in `X`" is an
arithmetical condition on `Y` with the parameter `X`. So if `𝔐` contains a descending sequence in
`X`, then the β-submodel contains one too. Hence the two models agree on which orderings of the
β-submodel are well-orderings. In general, they agree on every `Σ¹₁` sentence with parameters in the
β-submodel, that is, on every sentence "there is a set `Y` with `θ(Y)`" with `θ` arithmetical.

A model has no families of sets as objects, but one set `Z` codes a family, its columns
`Zₙ = {x | ⟪n, x⟫ ∈ Z}`. So a model can talk about those of its β-submodels that are coded by one of
its sets. They are called the *coded β-models* of `𝔐`. Over `ACA₀`, the statement that every set
belongs to a coded β-model is equivalent to `Π¹₁` comprehension.

A *β-model*, without "coded" and without a surrounding model, is a β-submodel of `ℕ` with all its
subsets; see [`OmegaModel.BetaModel`](##ReverseMath.OmegaModel.BetaModel).

## Main definitions

* `Model.IsBetaSubmodel 𝔐 𝓢`: the family `𝓢` of sets is a β-submodel of `𝔐`.
* `Model.codedSets Z`: the family of the columns of `Z`.
* `Model.CodedBetaModels 𝔐`: every set of `𝔐` belongs to a coded β-model of `𝔐`.

## Main results

* `ACA₀.codedBetaModels_iff_pi11CA₀`: over `ACA₀`, every set belongs to a coded β-model iff `Π¹₁`
  comprehension holds ([Simpson2009], Theorem VII.2.10).
* `Model.IsBetaSubmodel.wo`: a well-ordering of a β-submodel is a well-ordering of the whole model.
* `Model.IsBetaSubmodel.aca₀`, `Model.IsBetaSubmodel.atr₀`: a β-submodel of a model of `ACA₀`
  satisfies `ACA₀`, and the same holds for `ATR₀`.
* `Model.IsBetaSubmodel.trans`: a β-submodel of a β-submodel of `𝔐` is a β-submodel of `𝔐`.
* `Model.notMem_codedSets`: if the sets coded by `Z` form a model of `RCA₀`, then `Z` is not one of
  them. So no model of `RCA₀` contains a code of itself.
* `Model.aca₀_withSets_of_closed`: a family of sets that is closed under joins, Turing jumps and
  columns satisfies `ACA₀`.

## Implementation notes

**From `Π¹₁` comprehension to coded β-models.** The columns of `Z` are chosen one after the other,
with strong dependent choice
([`Pi11CA₀.exists_strongDC_arith`](##ReverseMath.Pi11CA₀.exists_strongDC_arith)). The first set is
the given one. At the later steps, the next set is the Turing jump of an earlier set, the join of
two earlier sets, a column of an earlier set, or a path through a tree given by earlier sets, if the
tree has a path in the model. Every such demand occurs at some step. The first three kinds of
demands give `ACA₀`. The last kind makes the family a β-submodel, because every `Σ¹₁` sentence says
that such a tree has a path.

**From coded β-models to `Π¹₁` comprehension.** `Π¹₁` comprehension follows if, for every sequence
`T₀, T₁, …` of trees, the set of all `n` for which `Tₙ` has a path exists. Let `Z` code a β-model
that contains the sequence. If `Tₙ` has a path, then some column of `Z` is one, because "`Y` is a
path through `Tₙ`" is an arithmetical condition on `Y`. So
"there is a set that is a path through `Tₙ`" becomes "there is a number `e` such that column `e` of
`Z` is a path through `Tₙ`". This condition on `n` is arithmetical, and `ACA₀` proves that the set
exists.

**Simpson's definition.** [Simpson2009], Definition VII.2.3, defines coded β-models (there:
countable coded β-models) inside second-order arithmetic, by the truth of a universal `Σ¹₁` formula.
`IsBetaSubmodel` quantifies over all arithmetical conditions from outside, as in Definition VII.1.11
for β-submodels. Simpson's Theorem VII.2.7 proves in `ACA₀` that coded β-models satisfy `ATR₀`;
`IsBetaSubmodel.atr₀` assumes that the surrounding model satisfies `ATR₀`, which is the case needed
for the separation of `ATR₀` from `Π¹₁-CA₀`.

## See also

* [`OmegaModel.BetaModel`](##ReverseMath.OmegaModel.BetaModel): a coded β-model that satisfies
  `ATR₀` but not `Π¹₁-CA₀`.
* [`Principles.TreesWithPath`](##ReverseMath.Principles.TreesWithPath): `Π¹₁` comprehension as a
  statement about sequences of trees.

## References

* [Simpson2009], §VII.1 and §VII.2
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}}

/-! ## Families of sets that satisfy `ACA₀` -/

/-- A nonempty family of sets of a model of `RCA₀` satisfies `ACA₀` if it contains the join of any
two of its sets, and the Turing jump and the columns of each of its sets.

Proof: a `Σ⁰₁` predicate with parameters in the family is `Σ⁰₁` in one set `X` of the family, a join
of the parameters. So it defines a column of the Turing jump of `X`. Hence the family satisfies
`Σ⁰₁` comprehension, which implies arithmetical comprehension. -/
theorem aca₀_withSets_of_closed [RCA₀ 𝔐] {𝓢 : Set (Set 𝔐.N)} (h𝓢 : 𝓢 ⊆ 𝔐.sets) (hne : 𝓢.Nonempty)
    (hjoin : ∀ X ∈ 𝓢, ∀ Y ∈ 𝓢, RCA₀.join X Y ∈ 𝓢) (hjump : ∀ X ∈ 𝓢, jump X ∈ 𝓢)
    (hcol : ∀ X ∈ 𝓢, ∀ e, column X e ∈ 𝓢) : ACA₀ (𝔐.withSets 𝓢) := by
  have hσ (P : 𝔐.N → Prop) (hP : (𝔐.withSets 𝓢).DefinablePred (𝚺⁰ 1) P) : {n | P n} ∈ 𝓢 := by
    obtain ⟨A, hA, Ψ, hΨ, h⟩ := exists_one_parameter_of_join_mem hne hjoin
      (Θ := fun _ (v : Fin 1 → 𝔐.N) ↦ P (v 0)) (Γ := 𝚺) (s := 1) (by
        have : (𝔐.withSets 𝓢).DefinablePred (𝚺⁰ 1) P := hP
        rm_definability)
    obtain ⟨e, he⟩ := RCA₀.exists_index (𝔐 := 𝔐) (Θ := fun Z n ↦ Ψ Z ![n]) (hΨ.of_iff fun V v ↦
      iff_of_eq (congrArg _ (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)))
    have hJ := hjoin A hA A hA
    have : {n | P n} = column (jump (RCA₀.join A A)) e := by
      ext n
      simpa using (h A ![n]).trans (he _ (h𝓢 hJ) n)
    exact this ▸ hcol _ (hjump _ hJ) e
  have : RCA₀ (𝔐.withSets 𝓢) :=
    { basic := (inferInstance : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻)
      sigma01_induction := fun P hP h0 hs x ↦ by
        obtain ⟨S, hS, hSP⟩ : ∃ S ∈ 𝔐.sets, ∀ x, x ∈ S ↔ P x := ⟨_, h𝓢 (hσ P hP), fun _ ↦ Iff.rfl⟩
        exact (hSP x).1 (RCA₀.induction (P := (· ∈ S)) ((hSP 0).2 h0)
          (fun x hx ↦ (hSP _).2 (hs x ((hSP x).1 hx))) x)
      delta01_comprehension := fun P hP _ ↦ hσ P hP }
  exact (aca₀_iff _).2 ⟨this, RCA₀.aca_iff_sigma01CA.2 hσ⟩

/-! ## β-submodels -/

/-- The family `𝓢` of sets of the model is a *β-submodel* ([Simpson2009], Definition VII.1.11):
if some set of the model satisfies an arithmetical condition with parameters in `𝓢`, then some set
in `𝓢` satisfies it. In other words, the same `Σ¹₁` sentences with parameters in `𝓢` are true in the
model with the sets `𝓢` and in the whole model. -/
structure IsBetaSubmodel (𝔐 : Model.{u}) (𝓢 : Set (Set 𝔐.N)) : Prop where
  /-- The sets in `𝓢` are sets of the model. -/
  subset : 𝓢 ⊆ 𝔐.sets
  /-- Every arithmetical condition with parameters in `𝓢` that has a solution in the model has a
  solution in `𝓢`. -/
  exists_mem (Θ : Set 𝔐.N → Prop) :
    (𝔐.withSets 𝓢).DefinableFamily .arith (m := 1) (k := 0) (fun V _ ↦ Θ (V 0)) →
      (∃ Y ∈ 𝔐.sets, Θ Y) → ∃ Y ∈ 𝓢, Θ Y

/-- The sets coded by `Z`: its columns ([Simpson2009], Definition VII.2.1). -/
def codedSets [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (Z : Set 𝔐.N) : Set (Set 𝔐.N) := Set.range (column Z)

/-- No model of `RCA₀` consists of the sets coded by one of its own sets `Z`.

Proof: if `Z` is in the model, then so is the set `D` of all `n` that are not in column `n` of `Z`.
But `D` is not a column of `Z`: it differs from column `n` at the number `n`. -/
lemma notMem_codedSets [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {Z : Set 𝔐.N} [RCA₀ (𝔐.withSets (codedSets Z))] :
    Z ∉ codedSets Z := by
  intro hZ
  have hZ' : Z ∈ (𝔐.withSets (codedSets Z)).sets := hZ
  have : {n | ⟪n, n⟫ ∉ Z} ∈ codedSets Z := RCA₀.setOf_mem (𝔐 := 𝔐.withSets (codedSets Z))
  obtain ⟨e, he⟩ := this
  have := Set.ext_iff.1 he e
  simp at this

/-- Every set belongs to a *coded β-model*: for every set `X` of the model there is a set `Z` of the
model whose columns form a β-submodel that contains `X`. This is the statement of [Simpson2009],
Theorem VII.2.10. -/
def CodedBetaModels (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ X ∈ 𝔐.sets, ∃ Z ∈ 𝔐.sets, X ∈ codedSets Z ∧ IsBetaSubmodel 𝔐 (codedSets Z)

/-- `Y` is the graph of a function. -/
private def IsGraph [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (Y : Set 𝔐.N) : Prop :=
  ∀ m, ∃ v, ⟪m, v⟫ ∈ Y ∧ ∀ w, ⟪m, w⟫ ∈ Y → w = v

private lemma isGraph_graph [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (f : 𝔐.N → 𝔐.N) : IsGraph (graph f) :=
  fun m ↦ ⟨f m, pair_mem_graph.2 rfl, fun _ h ↦ pair_mem_graph.1 h⟩

private lemma IsGraph.exists_fun [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {Y : Set 𝔐.N} (h : IsGraph Y)
    (hY : Y ∈ 𝔐.sets) : ∃ f ∈ 𝔐.funs, graph f = Y :=
  exists_mem_funs_of_isFunction hY (fun m ↦ (h m).imp fun _ h ↦ h.1)
    (fun m v w hv hw ↦ by
      obtain ⟨_, -, huniq⟩ := h m
      rw [huniq v hv, huniq w hw])
    fun q _ ↦ ⟨π₁ q, π₂ q, (pair_unpair q).symm⟩

namespace IsBetaSubmodel

variable {𝓢 : Set (Set 𝔐.N)}

/-- A β-submodel `𝓢` of a β-submodel `𝓣` of the model is a β-submodel of the model: a condition with
parameters in `𝓢` that has a solution in the model has one in `𝓣`, and hence one in `𝓢`. -/
theorem trans {𝓣 : Set (Set 𝔐.N)} (h𝓣 : IsBetaSubmodel 𝔐 𝓣)
    (h𝓢 : IsBetaSubmodel (𝔐.withSets 𝓣) 𝓢) : IsBetaSubmodel 𝔐 𝓢 := by
  refine ⟨h𝓢.subset.trans h𝓣.subset, fun Θ hΘ hex ↦ h𝓢.exists_mem Θ hΘ (h𝓣.exists_mem Θ ?_ hex)⟩
  obtain ⟨φ, hφ, hP⟩ := hΘ
  obtain ⟨s, hs⟩ := IsArith.exists_isArithHier hφ
  exact (DefinableFamily.mono_sets (Γ := 𝚺) h𝓢.subset ⟨φ, hs, hP⟩).arith_of_arithHier

/-- A β-submodel is not empty: the model has a set, so the trivial condition has a solution. -/
protected lemma nonempty [RCA₀ 𝔐] (h : IsBetaSubmodel 𝔐 𝓢) : 𝓢.Nonempty := by
  obtain ⟨Y, hY, -⟩ := h.exists_mem (fun _ ↦ True) (by rm_definability)
    ⟨∅, RCA₀.empty_mem, trivial⟩
  exact ⟨Y, hY⟩

/-- A β-submodel contains every set of the model that is defined by an arithmetical formula with
parameters in the submodel: "`Y` is the set of all `x` with `P x`" is an arithmetical condition on
`Y`. -/
lemma setOf_mem_of_arith (h : IsBetaSubmodel 𝔐 𝓢) {P : 𝔐.N → Prop}
    (hP : (𝔐.withSets 𝓢).DefinablePred .arith P) (hm : {x | P x} ∈ 𝔐.sets) : {x | P x} ∈ 𝓢 := by
  obtain ⟨Y, hY, e⟩ := h.exists_mem (fun Y ↦ ∀ x, x ∈ Y ↔ P x) (by rm_definability)
    ⟨_, hm, fun _ ↦ Iff.rfl⟩
  have : {x | P x} = Y := Set.ext fun x ↦ (e x).symm
  exact this ▸ hY

/-- A β-submodel of a model of `ACA₀` satisfies `ACA₀` ([Simpson2009], Lemma VII.2.4, for coded
β-models). -/
theorem aca₀ [ACA₀ 𝔐] (h : IsBetaSubmodel 𝔐 𝓢) : ACA₀ (𝔐.withSets 𝓢) := by
  refine aca₀_withSets_of_closed h.subset h.nonempty (fun X hX Y hY ↦ ?_) (fun X hX ↦ ?_)
    fun X hX e ↦ ?_
  · have hX' : X ∈ (𝔐.withSets 𝓢).sets := hX
    have hY' : Y ∈ (𝔐.withSets 𝓢).sets := hY
    exact h.setOf_mem_of_arith (by rm_definability) (RCA₀.join_mem (h.subset hX) (h.subset hY))
  · have hX' : X ∈ (𝔐.withSets 𝓢).sets := hX
    have hJ : (𝔐.withSets 𝓢).UDefinablePred .arith fun Z p ↦ p ∈ jump (𝔐 := 𝔐) Z :=
      jump_udefinable (𝔐 := 𝔐.withSets 𝓢)
    exact h.setOf_mem_of_arith (P := (· ∈ jump X)) (by rm_definability)
      (RCA₀.aca_iff_jump_mem.1 ACA₀.arith_comprehension _ (h.subset hX))
  · have hX' : X ∈ (𝔐.withSets 𝓢).sets := hX
    exact h.setOf_mem_of_arith (P := (⟪e, ·⟫ ∈ X)) (by rm_definability)
      (RCA₀.column_mem (h.subset hX) e)

/-- A well-ordering `X` of a β-submodel is a well-ordering in the whole model: "`Y` is a descending
sequence in `X`" is an arithmetical condition on `Y`, so a descending sequence in the model would
give one in the submodel. -/
theorem wo [RCA₀ 𝔐] (h : IsBetaSubmodel 𝔐 𝓢) {X : Set 𝔐.N} (hX : X ∈ 𝓢)
    (hwo : WO (𝔐 := 𝔐.withSets 𝓢) X) : WO (𝔐 := 𝔐) X := by
  refine ⟨⟨⟨hwo.lo.left_mem_field, hwo.lo.right_mem_field, hwo.lo.antisymm, hwo.lo.trans⟩,
    hwo.lo.total⟩, fun ⟨f, hf, hdesc⟩ ↦ hwo.wf ?_⟩
  obtain ⟨Y, hY, hg, hY'⟩ := h.exists_mem
    (fun Y ↦ IsGraph Y ∧ ∀ n v w, ⟪n, v⟫ ∈ Y → ⟪n + 1, w⟫ ∈ Y → OrdLT X w v)
    (by
      have hX' : X ∈ (𝔐.withSets 𝓢).sets := hX
      simp only [IsGraph, OrdLT]
      rm_definability)
    ⟨graph f, hf, isGraph_graph f, fun n v w hv hw ↦ by
      rw [pair_mem_graph.1 hv, pair_mem_graph.1 hw]; exact hdesc n⟩
  obtain ⟨g, hgs, rfl⟩ := IsGraph.exists_fun (𝔐 := 𝔐.withSets 𝓢) hg hY
  exact ⟨g, hgs, fun n ↦ hY' n _ _ (pair_mem_graph.2 rfl) (pair_mem_graph.2 rfl)⟩

/-- **A β-submodel of a model of `ATR₀` satisfies `ATR₀`**.

Proof: let `X` be a well-ordering of the submodel. It is a well-ordering of the whole model, so
there is a hierarchy along `X` in the model. "`Y` is a hierarchy along `X`" is an arithmetical
condition on `Y` with parameters in the submodel, so the submodel contains such a `Y`. -/
theorem atr₀ [ATR₀ 𝔐] (h : IsBetaSubmodel 𝔐 𝓢) : ATR₀ (𝔐.withSets 𝓢) := by
  have h𝓢 := h.aca₀
  refine { h𝓢 with atr := fun Θ hΘ X hX hwo ↦ ?_ }
  have hΘ' : 𝔐.UDefinablePred .arith Θ := by
    obtain ⟨φ, hφ, hΘ⟩ := hΘ
    obtain ⟨s, hs⟩ := IsArith.exists_isArithHier hφ
    exact (DefinableFamily.mono_sets (𝔐 := 𝔐) (𝓑 := 𝔐.sets) (Γ := 𝚺) h.subset
      ⟨φ, hs, hΘ⟩).arith_of_arithHier
  obtain ⟨Y, hY, hH⟩ := ATR₀.atr (𝔐 := 𝔐) Θ hΘ' X (h.subset hX) (h.wo hX hwo)
  refine h.exists_mem (fun Y ↦ IsHierarchy Θ X Y) ?_ ⟨Y, hY, hH⟩
  have hX' : X ∈ (𝔐.withSets 𝓢).sets := hX
  simp only [IsHierarchy]
  rm_definability

end IsBetaSubmodel

/-! ## `Π¹₁-CA₀` and coded β-models -/

section Pi11CA

section PathGraph

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `Y` is the graph of a path through `T`. -/
private def IsPathGraph (T Y : Set 𝔐.N) : Prop :=
  IsGraph Y ∧ ∀ m, ∃ t ∈ T, lh t = m ∧ ∀ i < m, ⟪i, znth t i⟫ ∈ Y

private lemma isPathGraph_graph_iff {T : Set 𝔐.N} {f : 𝔐.N → 𝔐.N} :
    IsPathGraph T (graph f) ↔ IsFunPath T f := by
  simp only [IsPathGraph, isGraph_graph, true_and, pair_mem_graph, IsFunPath]

/-- `T` has a path in the model iff some set of the model is the graph of a path through `T`. -/
private lemma exists_isFunPath_iff {T : Set 𝔐.N} :
    (∃ f ∈ 𝔐.funs, IsFunPath T f) ↔ ∃ Y ∈ 𝔐.sets, IsPathGraph T Y := by
  refine ⟨fun ⟨f, hf, h⟩ ↦ ⟨graph f, hf, isPathGraph_graph_iff.2 h⟩, fun ⟨Y, hY, h⟩ ↦ ?_⟩
  obtain ⟨f, hf, rfl⟩ := h.1.exists_fun hY
  exact ⟨f, hf, isPathGraph_graph_iff.1 h⟩

end PathGraph

variable [Pi11CA₀ 𝔐]

/-- The demand at stage `n` in the construction of a β-submodel that contains `X₀`, where the
columns of `Z` before the `n`-th are the sets constructed so far. Depending on `n`, the new set `Y`
is `X₀`, or the jump of an earlier set, a join of two earlier sets, or a column of an earlier set,
or a path through the tree `T_A(X)ₑ` for earlier sets `A` and `X`
([`Model.sectionTree`](##ReverseMath.Model.sectionTree)). -/
private def Demand (X₀ : Set 𝔐.N) (n : 𝔐.N) (Z Y : Set 𝔐.N) : Prop :=
  (π₁ n = 0 ∧ ∀ x, x ∈ Y ↔ x ∈ X₀) ∨
  (π₁ n = 1 ∧ ∀ x, x ∈ Y ↔ x ∈ jump (column Z (π₂ n))) ∨
  (π₁ n = 2 ∧ ∀ x, x ∈ Y ↔ (∃ y, ⟪π₁ (π₂ n), y⟫ ∈ Z ∧ x = y + y) ∨
    ∃ y, ⟪π₂ (π₂ n), y⟫ ∈ Z ∧ x = y + y + 1) ∨
  (π₁ n = 3 ∧ ∀ x, x ∈ Y ↔ ⟪π₁ (π₂ n), ⟪π₂ (π₂ n), x⟫⟫ ∈ Z) ∨
  (π₁ n = 4 ∧ IsPathGraph
    (sectionTree (column Z (π₁ (π₂ n))) (column Z (π₁ (π₂ (π₂ n)))) (π₂ (π₂ (π₂ n)))) Y)

private lemma demand_definable {X₀ : Set 𝔐.N} (hX₀ : X₀ ∈ 𝔐.sets) :
    𝔐.DefinableFamily .arith (m := 2) (k := 1) fun V v ↦ Demand X₀ (v 0) (V 0) (V 1) := by
  have := jump_udefinable (𝔐 := 𝔐)
  simp only [Demand, IsPathGraph, IsGraph, sectionTree, IsInitialSegment, IsBinarySeq, AgreesWith,
    Set.mem_ofPred_eq, mem_column]
  rm_definability

private lemma column_colsLT {Z : Set 𝔐.N} {a n : 𝔐.N} (h : a < n) :
    column (colsLT Z n) a = column Z a := by
  ext x; simp [h]

private lemma lt_pair_right_of_pos {a : 𝔐.N} (ha : 0 < a) (b : 𝔐.N) : b < ⟪a, b⟫ :=
  (le_pair_right 0 b).trans_lt (pair_lt_pair_left ha b)

/-- If `Z` meets every demand that can be met, the sets coded by `Z` satisfy `ACA₀`. -/
private lemma aca₀_codedSets {X₀ Z : Set 𝔐.N} (hZ : Z ∈ 𝔐.sets)
    (h : ∀ n, ∀ Y ∈ 𝔐.sets, Demand X₀ n (colsLT Z n) Y →
      Demand X₀ n (colsLT Z n) (column Z n)) : ACA₀ (𝔐.withSets (codedSets Z)) := by
  refine aca₀_withSets_of_closed ?_ (Set.range_nonempty _) ?_ ?_ ?_
  · rintro _ ⟨n, rfl⟩
    exact RCA₀.column_mem hZ n
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have hlt : ⟪a, b⟫ < ⟪2, ⟪a, b⟫⟫ := lt_pair_right_of_pos (by simp) _
    have ha := (le_pair_left a b).trans_lt hlt
    have hb := (le_pair_right a b).trans_lt hlt
    refine ⟨⟪2, ⟪a, b⟫⟫, ?_⟩
    have := h ⟪2, ⟪a, b⟫⟫ _ (RCA₀.join_mem (RCA₀.column_mem hZ a) (RCA₀.column_mem hZ b))
      (.inr (.inr (.inl ⟨by simp, fun x ↦ by simp [RCA₀.join, ha, hb]⟩)))
    exact Set.ext (by simpa [Demand, RCA₀.join, ha, hb] using this)
  · rintro _ ⟨e, rfl⟩
    have he : e < ⟪1, e⟫ := lt_pair_right_of_pos (by simp) _
    refine ⟨⟪1, e⟫, ?_⟩
    have := h ⟪1, e⟫ _ (RCA₀.aca_iff_jump_mem.1 ACA₀.arith_comprehension _
      (RCA₀.column_mem hZ e))
      (.inr (.inl ⟨by simp, fun x ↦ by simp [column_colsLT he]⟩))
    exact Set.ext (by simpa [Demand, column_colsLT he] using this)
  · rintro _ ⟨a, rfl⟩ e
    have ha : a < ⟪3, ⟪a, e⟫⟫ := (le_pair_left a e).trans_lt (lt_pair_right_of_pos (by simp) _)
    refine ⟨⟪3, ⟪a, e⟫⟫, ?_⟩
    have := h ⟪3, ⟪a, e⟫⟫ _ (RCA₀.column_mem (RCA₀.column_mem hZ a) e)
      (.inr (.inr (.inr (.inl ⟨by simp, fun x ↦ by simp [ha]⟩))))
    exact Set.ext (by simpa [Demand, ha] using this)

/-- **`Π¹₁-CA₀` proves that every set is in a coded β-model** ([Simpson2009], Theorem VII.2.10).

Proof: strong `Σ¹₁` dependent choice gives a set `Z` whose columns meet every demand that can be
met. The demands for jumps, joins and columns make the sets coded by `Z` a model of `ACA₀`. Let
`∃ Y, Θ Y` be true in the whole model, where `Θ` is arithmetical with parameters coded by `Z`. By
the normal form theorem, this says that a tree `T_A(A)₀` has a path in the model, for a set `A`
coded by `Z`. So the demand for a path through this tree can be met, and a path is coded by `Z`. By
the normal form theorem again, now for the model with the sets coded by `Z`, this path gives a set
`Y` coded by `Z` with `Θ Y`. -/
theorem _root_.ReverseMath.Pi11CA₀.codedBetaModels : CodedBetaModels 𝔐 := by
  intro X₀ hX₀
  obtain ⟨Z, hZ, h⟩ := Pi11CA₀.exists_strongDC_arith (demand_definable hX₀)
  have hsub : codedSets Z ⊆ 𝔐.sets := by
    rintro _ ⟨n, rfl⟩
    exact RCA₀.column_mem hZ n
  have hACA := aca₀_codedSets hZ h
  refine ⟨Z, hZ, ⟨⟪0, 0⟫, ?_⟩, hsub, fun Θ hΘ hex ↦ ?_⟩
  · have := h ⟪0, 0⟫ _ hX₀ (.inl ⟨by simp, fun _ ↦ Iff.rfl⟩)
    exact Set.ext (by simpa [Demand] using this)
  -- a solution in the model gives a path through a tree whose code `A` is a column of `Z`
  obtain ⟨_, ⟨a, rfl⟩, hA⟩ := ACA₀.exists_sectionTree_of_arith (𝓢 := codedSets Z)
    (Θ := fun V _ ↦ Θ (V 0)) (DefinableFamily.comp_family (𝔐 := 𝔐.withSets (codedSets Z)) hΘ
      (p := 1) (m := 2) (F := fun _ V _ ↦ V 0) (t := fun i _ ↦ i.elim0)
      (fun _ ↦ .memVar_fn 0 trivial (.var 0)) fun i ↦ i.elim0)
  have hAm : column Z a ∈ 𝔐.sets := RCA₀.column_mem hZ a
  obtain ⟨f, hf, hfp⟩ := (hA 𝔐.sets hsub subset_rfl (inferInstance : ACA₀ 𝔐) _ hAm 0).1 hex
  -- so the demand for such a path is met
  have ha : a < ⟪4, ⟪a, ⟪a, 0⟫⟫⟫ :=
    (le_pair_left a _).trans_lt (lt_pair_right_of_pos (by simp) _)
  have hg : IsPathGraph (sectionTree (column Z a) (column Z a) 0) (column Z ⟪4, ⟪a, ⟪a, 0⟫⟫⟫) := by
    have := h ⟪4, ⟪a, ⟪a, 0⟫⟫⟫ (graph f) hf (.inr (.inr (.inr (.inr ⟨by simp, by
      simpa [column_colsLT ha] using isPathGraph_graph_iff.2 hfp⟩))))
    simpa [Demand, column_colsLT ha] using this
  -- and the path in `Z` gives a solution in `Z`
  obtain ⟨g, hgs, hgp⟩ := (exists_isFunPath_iff (𝔐 := 𝔐.withSets (codedSets Z))).2 ⟨_, ⟨_, rfl⟩, hg⟩
  exact ⟨_, (hA (codedSets Z) subset_rfl hsub hACA _ ⟨a, rfl⟩ 0).2 g hgs hgp⟩

end Pi11CA

/-- **`Π¹₁` comprehension and coded β-models** ([Simpson2009], Theorem VII.2.10): over `ACA₀`,
`Π¹₁` comprehension is equivalent to the statement that every set belongs to a coded β-model.

For the reversal, let `T₀, T₁, …` be a sequence of trees, given by one set `T`, and let `Z` code a
β-model that contains `T`. The tree `Tₙ` has a path in the model iff it has a path that is a column
of `Z`. This is an arithmetical condition on `n`, so the set of these `n` exists. By
[`RCA₀.treesWithPath_iff_pi11CA₀`](##ReverseMath.RCA₀.treesWithPath_iff_pi11CA₀) this implies
`Π¹₁` comprehension. -/
theorem _root_.ReverseMath.ACA₀.codedBetaModels_iff_pi11CA₀ [ACA₀ 𝔐] :
    CodedBetaModels 𝔐 ↔ Pi11CA₀ 𝔐 := by
  refine ⟨fun h ↦ RCA₀.treesWithPath_iff_pi11CA₀.1 fun T hT _ ↦ ?_, fun _ ↦ Pi11CA₀.codedBetaModels⟩
  obtain ⟨Z, hZ, hTZ, hβ⟩ := h T hT
  have key (n : 𝔐.N) : (∃ f ∈ 𝔐.funs, IsFunPath (column T n) f) ↔
      ∃ e, IsPathGraph (column T n) (column Z e) := by
    rw [exists_isFunPath_iff]
    refine ⟨fun hY ↦ ?_, fun ⟨e, he⟩ ↦ ⟨_, hβ.subset ⟨e, rfl⟩, he⟩⟩
    obtain ⟨_, ⟨e, rfl⟩, he⟩ := hβ.exists_mem (IsPathGraph (column T n)) (by
      have hT' : T ∈ (𝔐.withSets (codedSets Z)).sets := hTZ
      clear hT
      simp only [IsPathGraph, IsGraph, mem_column]
      rm_definability) hY
    exact ⟨e, he⟩
  simp only [key, IsPathGraph, IsGraph, mem_column]
  exact ACA₀.setOf_mem

end Model

end ReverseMath
