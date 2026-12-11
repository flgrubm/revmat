module

public import ReverseMath.OmegaModel.Hyperjump
public import ReverseMath.Principles.BetaModel

/-!
# β-models: `ATR₀` does not prove `Π¹₁-CA₀`

[`ATR₀`](##ReverseMath.ATR₀), arithmetical transfinite recursion, does not prove `Π¹₁`
comprehension. The countermodel is a *β-model*: a family `𝓢` of subsets of `ℕ` with the following
property. If some subset of `ℕ` satisfies an arithmetical condition with parameters in `𝓢`, then
some set in `𝓢` satisfies it.

For example, let `X ∈ 𝓢` be a linear ordering of numbers that is not a well-ordering. Then there is
a descending sequence `x₀ > x₁ > …` in `X`. "`Y` is a descending sequence in `X`" is an arithmetical
condition on `Y` with the parameter `X`, so `𝓢` contains a descending sequence in `X` too. Hence
every ordering that is a well-ordering for the model `𝓢` is a well-ordering. Other ω-models can be
wrong about this.

[`Principles.BetaModel`](##ReverseMath.Principles.BetaModel) defines the same property for any model
`𝔐` in place of `ℕ` with all its subsets. A family with this property is called a *β-submodel* of
`𝔐`. So a β-model is a β-submodel of [`Model.full`](##ReverseMath.Model.full), the ω-model of all
subsets of `ℕ`.

## Main results

* `not_atr₀_entails_pi11CA₀`: `ATR₀` does not prove `Π¹₁-CA₀`.
* `Model.exists_isBetaSubmodel_atr₀_not_pi11CA₀`: some β-model satisfies `ATR₀` but not `Π¹₁-CA₀`
  ([Simpson2009], Corollary VII.2.11).
* `Model.hyperSets_isBetaSubmodel`, `Model.hyperSets_subset_of_isBetaSubmodel`: the sets computable
  from some iterated hyperjump of `∅` form the smallest β-model of `Π¹₁-CA₀` ([Simpson2009],
  Corollary VII.1.10). The hyperjump of a set `W` decides which trees computable in `W` have a path.

## Implementation notes

**The separation.** Let `𝓗` be the smallest β-model of `Π¹₁-CA₀`
([`Model.hyperSets`](##ReverseMath.Model.hyperSets)). The countermodel is a β-model `𝓢` that is so
small that one set `Z` of `𝓗` codes it.

1. *`Z` and `𝓢` exist.* By `Π¹₁` comprehension, `𝓗` contains a set `Z` whose columns form a
   β-submodel `𝓢` of `𝓗` ([`Pi11CA₀.codedBetaModels`](##ReverseMath.Pi11CA₀.codedBetaModels)).
2. *`𝓢` is a β-model.* An arithmetical condition with parameters in `𝓢` that some subset of `ℕ`
   satisfies is satisfied by some set in `𝓗`, because `𝓗` is a β-model. So it is satisfied by some
   set in `𝓢`.
3. *`𝓢` satisfies `ATR₀`.* A well-ordering `X` of `𝓢` is also one for `𝓗`, as in the example above.
   Since `𝓗` satisfies `ATR₀`, it contains a set that iterates a given arithmetical operator along
   `X`. "`Y` iterates the operator along `X`" is an arithmetical condition on `Y`, so `𝓢` contains
   such a set too.
4. *`𝓢` does not satisfy `Π¹₁-CA₀`.* Otherwise `𝓢` would contain all of `𝓗`, because `𝓗` is the
   smallest β-model of `Π¹₁-CA₀`. So `𝓢` would contain its own code `Z`, and then also the set `D`
   of all `n` that are not in column `n` of `Z`. But `D` differs from every column of `Z`, and the
   columns are all the sets of `𝓢`.

**Why `𝓗` is the smallest.** The sets in `𝓗` are those computable from some iterated hyperjump of
`∅`. A β-model of `Π¹₁-CA₀` is closed under the hyperjump: the hyperjump of `W` is defined by a
`Σ¹₁` formula, and this formula defines the same set over the β-model as over all subsets of `ℕ`.
Hence every β-model of `Π¹₁-CA₀` contains every iterated hyperjump of `∅` and all sets computable
from one.

## See also

* [`Principles.BetaModel`](##ReverseMath.Principles.BetaModel): β-submodels and coded β-models.
* [`OmegaModel.Hyperjump`](##ReverseMath.OmegaModel.Hyperjump): the model `𝓗`, which also shows that
  `Π¹₁-CA₀` does not prove `Z₂`.

## References

* [Simpson2009], §VII.1 and §VII.2
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝓢 : Set (Set ℕ)}

/-- **`hyperSets` is a β-model** ([Simpson2009], Corollary VII.1.10): a `Σ¹₁` sentence with
parameters in `hyperSets` that is true in `ℕ` with all its subsets is true in `hyperSets`.

Proof: by the normal form theorem, the sentence says that a tree `T` of `hyperSets` has a path. The
set `pathNodes T` of the finite initial segments of paths through `T` is in `hyperSets`, and a path
through `T` can be computed from it. -/
theorem hyperSets_isBetaSubmodel : IsBetaSubmodel full hyperSets := by
  refine ⟨Set.subset_univ _, fun Θ hΘ hex ↦ ?_⟩
  obtain ⟨A, hA, h⟩ := ACA₀.exists_sectionTree_of_arith (𝔐 := full) (𝓢 := hyperSets)
    (Θ := fun V _ ↦ Θ (V 0)) (DefinableFamily.comp_family (𝔐 := full.withSets hyperSets) hΘ
      (p := 1) (m := 2) (F := fun _ V _ ↦ V 0) (t := fun i _ ↦ i.elim0)
      (fun _ ↦ .memVar_fn 0 trivial (.var 0)) fun i ↦ i.elim0)
  obtain ⟨f, -, hf⟩ := (h Set.univ (Set.subset_univ _) subset_rfl (inferInstance : ACA₀ full) A
    (Set.mem_univ _) 0).1 hex
  have hm : pathNodes (sectionTree (𝔐 := full) A A 0) ∈ hyperSets := by
    have hQ := pathNodes_sectionTree_mem hA hA
    have := RCA₀.column_mem (𝔐 := omega hyperSets) hQ 0
    convert this using 1
    ext s
    change _ ↔ (⟪(0 : ℕ), s⟫ : ℕ) ∈ {q : ℕ | π₂ q ∈ pathNodes (sectionTree (𝔐 := full) A A (π₁ q))}
    simp
  obtain ⟨g, hg, hgp⟩ := (empty_mem_pathNodes_iff (isTree_sectionTree (𝔐 := full) A A 0) hm).1
    ⟨f, hf, seq_empty, by simp⟩
  exact ⟨_, (h hyperSets subset_rfl (Set.subset_univ _) hyperSets_aca₀ A hA 0).2 g hg hgp⟩

/-- A β-model `𝓢` of `Π¹₁-CA₀` is closed under the hyperjump.

Proof: call a set of nodes of a tree *pruned* if every node in it has a child in it. A node `s` is
an initial segment of a path iff it is in some pruned set. This is a `Σ¹₁` condition, so it is
enough to look for such a set in `𝓢`. Hence `Σ¹₁` comprehension in `𝓢` gives the hyperjump. -/
private lemma hyperjump_mem (h : IsBetaSubmodel full 𝓢) [Pi11CA₀ (omega 𝓢)] {W : Set ℕ}
    (hW : W ∈ 𝓢) : hyperjump W ∈ 𝓢 := by
  have hW' : W ∈ (omega 𝓢).sets := hW
  have h1 : (omega 𝓢).UDefinablePred .arith fun Z p ↦ p ∈ jump (𝔐 := full) Z :=
    jump_udefinable (𝔐 := omega 𝓢)
  have h2 := codedTree_definableFamily (𝓢 := 𝓢)
  -- `s` is on a path through `T` iff it is in a pruned set of nodes of `T` that belongs to `𝓢`
  have key (c s : ℕ) : s ∈ pathNodes (codedTree W c) ↔
      ∃ E ∈ 𝓢, IsPruned (codedTree W c) E ∧ s ∈ E := by
    refine ⟨fun hs ↦ h.exists_mem (fun E ↦ IsPruned (codedTree W c) E ∧ s ∈ E) ?_
      ⟨_, Set.mem_univ _, isPruned_pathNodes (isTree_codedTree W c), hs⟩,
      fun ⟨E, _, hE, hs⟩ ↦ subset_pathNodes_of_isPruned (isTree_codedTree W c) hE hs⟩
    change (omega 𝓢).DefinableFamily .arith (m := 1) (k := 0) fun V _ ↦
      IsPruned (codedTree W c) (V 0) ∧ s ∈ V 0
    unfold IsPruned
    rm_definability
  have : {p : ℕ | (π₁ p = 0 ∧ π₂ p ∈ jump (𝔐 := full) W) ∨ (π₁ p = 1 ∧
      ∃ E ∈ (omega 𝓢).sets, IsPruned (codedTree W (π₁ (π₂ p))) E ∧ π₂ (π₂ p) ∈ E)} ∈
      (omega 𝓢).sets := by
    refine Pi11CA₀.sigma11_comprehension (omega 𝓢) _ ?_
    unfold IsPruned
    rm_definability
  convert this using 1
  ext p
  exact or_congr Iff.rfl (and_congr Iff.rfl (key _ _))

/-- **`hyperSets` is the smallest β-model of `Π¹₁-CA₀`** ([Simpson2009], Corollary VII.1.10): every
β-model `𝓢` of `Π¹₁-CA₀` contains it, because `𝓢` is closed under the hyperjump and under Turing
reducibility. -/
theorem hyperSets_subset_of_isBetaSubmodel (h : IsBetaSubmodel full 𝓢) [Pi11CA₀ (omega 𝓢)] :
    hyperSets ⊆ 𝓢 := by
  have hn (n : ℕ) : hyperjumpIter n ∈ 𝓢 := by
    induction n with
    | zero => exact RCA₀.empty_mem (𝔐 := omega 𝓢)
    | succ n ih => exact hyperjump_mem h ih
  intro X hX
  obtain ⟨n, hX⟩ := mem_hyperSets.1 hX
  exact RCA₀.mem_of_turingLE (𝔐 := omega 𝓢) (hn n) hX

/-- Some β-model satisfies `ATR₀` but not `Π¹₁-CA₀` ([Simpson2009], Corollary VII.2.11).

Proof: let `Z` be a set of `hyperSets` that codes a β-submodel `𝓢` of `hyperSets`. Then `𝓢`
satisfies `ATR₀`, because `hyperSets` does. Moreover, `𝓢` is a β-model, because `hyperSets` is one.
If `𝓢` satisfied `Π¹₁-CA₀`, it would contain every set of `hyperSets`, in particular its own code
`Z`, and this is impossible (`notMem_codedSets`). -/
theorem exists_isBetaSubmodel_atr₀_not_pi11CA₀ : ∃ 𝓢 : Set (Set ℕ),
    IsBetaSubmodel full 𝓢 ∧ ATR₀ (omega 𝓢) ∧ ¬Pi11CA₀ (omega 𝓢) := by
  obtain ⟨Z, hZ, -, hβ⟩ := Pi11CA₀.codedBetaModels (𝔐 := omega hyperSets) _
    (RCA₀.empty_mem (𝔐 := omega hyperSets))
  have hβ' : IsBetaSubmodel full (codedSets (𝔐 := omega hyperSets) Z) :=
    hyperSets_isBetaSubmodel.trans hβ
  refine ⟨codedSets (𝔐 := omega hyperSets) Z, hβ', hβ.atr₀, fun hPi ↦ ?_⟩
  exact notMem_codedSets (𝔐 := omega hyperSets) (hyperSets_subset_of_isBetaSubmodel hβ' hZ)

end Model

/-- **`ATR₀` does not prove `Π¹₁-CA₀`** ([Simpson2009], Corollary VII.2.11). The countermodel is the
β-model of `Model.exists_isBetaSubmodel_atr₀_not_pi11CA₀`. -/
theorem not_atr₀_entails_pi11CA₀ : ¬(ATR₀ ⊨ₛ Pi11CA₀) := by
  obtain ⟨𝓢, -, hATR, hPi⟩ := Model.exists_isBetaSubmodel_atr₀_not_pi11CA₀
  exact not_entails_of_model (Model.omega 𝓢) hATR hPi

end ReverseMath
