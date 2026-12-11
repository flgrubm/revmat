module

public import ReverseMath.Principles.AnalyticNormalForm
public import ReverseMath.Principles.Analytic
public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.TreePaths

/-!
# The trees of a sequence that have a path, and `Π¹₁` comprehension

A *path* through a tree of finite sequences of numbers is an infinite sequence all of whose finite
initial segments are in the tree. Over [`RCA₀`](##ReverseMath.RCA₀), `Π¹₁` comprehension is
equivalent to the following statement ([Simpson2009], Lemma VI.1.1): for every sequence `T₀, T₁, …`
of such trees, the set of all `n` for which `Tₙ` has a path exists.

A `Σ¹₁` formula says that there is a set with an arithmetical property, that is, a property defined
without quantifiers over sets. `Π¹₁` formulas are the negations of `Σ¹₁` formulas, so comprehension
for one class gives comprehension for the other, by taking complements. "`Tₙ` has a path" is a
`Σ¹₁` property of `n`, and the equivalence says that comprehension for this one kind of property
gives comprehension for all `Σ¹₁` formulas.

## Main definitions

* `TreesWithPath`: for every sequence of trees `T₀, T₁, …`, the set of all `n` for which `Tₙ` has a
  path exists.

## Main results

* `RCA₀.treesWithPath_iff_pi11CA₀`: over `RCA₀`, `TreesWithPath` holds iff the model is a model of
  [`Π¹₁-CA₀`](##ReverseMath.Pi11CA₀).

## Implementation notes

* **From `Π¹₁` comprehension to `TreesWithPath`.** That "`Tₙ` has a path" is a `Σ¹₁` property
  of `n` is proved in
  [`Principles.TreePaths`](##ReverseMath.RCA₀.exists_isFunPath_iff_exists_isPruned).
* **From `TreesWithPath` to `Π¹₁` comprehension.** The first step is arithmetical comprehension: the
  range of an injective function is read off from a sequence of trees
  (`RCA₀.rangeInj_of_treesWithPath`). In [`ACA₀`](##ReverseMath.ACA₀), the `Σ¹₁` normal form
  ([`ACA₀.exists_sectionTree`](##ReverseMath.ACA₀.exists_sectionTree)) turns a `Σ¹₁` formula `φ(n)`
  into a sequence of trees `T₀, T₁, …` such that `φ(n)` holds iff `Tₙ` has a path. So
  `TreesWithPath` gives the set `{n | φ(n)}`.

## See also

* [`Principles.PerfectKernel`](##ReverseMath.Principles.PerfectKernel): perfect kernels of trees,
  another equivalent of `Π¹₁` comprehension, proved from this one.
* [`OmegaModel.Hyperjump`](##ReverseMath.OmegaModel.Hyperjump): the hyperjump, which decides which
  of the trees computable in a set have a path.

## References

* [Simpson2009], §VI.1
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open Model

variable {𝔐 : Model.{u}}

/-- For every sequence of trees `T₀, T₁, …`, the set of all `n` for which `Tₙ` has a path exists
([Simpson2009], Lemma VI.1.1 (2)). The sequence is given by one set `T`, whose `n`-th column
`{t | ⟪n, t⟫ ∈ T}` is the tree `Tₙ`. -/
def TreesWithPath (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ T ∈ 𝔐.sets, (∀ n, IsTree (column T n)) →
    {n | ∃ f ∈ 𝔐.funs, IsFunPath (column T n) f} ∈ 𝔐.sets

/-- `Π¹₁-CA₀` proves `TreesWithPath`: that `Tₙ` has a path is a `Σ¹₁` property of `n`. -/
theorem Pi11CA₀.treesWithPath [Pi11CA₀ 𝔐] : TreesWithPath 𝔐 := fun T hT hTt ↦ by
  simp only [RCA₀.exists_isFunPath_iff_exists_isPruned (hTt _)]
  refine Pi11CA₀.sigma11_comprehension 𝔐 _ ?_
  simp only [IsPruned, mem_column]
  rm_definability

namespace RCA₀

variable [RCA₀ 𝔐]

/-- `TreesWithPath` implies that the range of every injective function `g` exists, which gives
arithmetical comprehension.

Let `Tₙ` consist of all finite sequences `t` such that `g m ≠ n` for every `m` below the length of
`t`. If `n` is not a value of `g`, then `Tₙ` contains all finite sequences, so it has a path. If
`g m = n`, then all sequences in `Tₙ` have length at most `m`, so it has none. The range of `g` is
therefore the complement of the set of all `n` for which `Tₙ` has a path. -/
theorem rangeInj_of_treesWithPath (h : TreesWithPath 𝔐) : RangeInj 𝔐 := by
  intro g hg _
  have hT : {p : 𝔐.N | Seq (π₂ p) ∧ ∀ m < lh (π₂ p), g m ≠ π₁ p} ∈ 𝔐.sets := setOf_mem
  have hc (n t : 𝔐.N) : t ∈ column {p : 𝔐.N | Seq (π₂ p) ∧ ∀ m < lh (π₂ p), g m ≠ π₁ p} n ↔
      Seq t ∧ ∀ m < lh t, g m ≠ n := by simp
  have hX := compl_mem (h _ hT fun n ↦ ⟨fun t ht ↦ ((hc n t).1 ht).1, fun t ht s hs hst ↦
    (hc n s).2 ⟨hs, fun m hm ↦ ((hc n t).1 ht).2 m
      (hm.trans_le ((hs.subset_iff ((hc n t).1 ht).1).1 hst).1)⟩⟩)
  convert hX using 1
  ext n
  rw [Set.mem_range, Set.mem_compl_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm⟩ ⟨f, -, hp⟩
    obtain ⟨t, ht, hl, -⟩ := hp (m + 1)
    exact ((hc n t).1 ht).2 m (hl ▸ lt_add_one m) hm
  · refine fun hn ↦ by_contra fun hr ↦ hn ⟨fun _ ↦ 0, fun_mem, fun l ↦ ?_⟩
    obtain ⟨t, ht, hl, hz⟩ := exists_seq (f := fun _ ↦ (0 : 𝔐.N)) l
    exact ⟨t, (hc n t).2 ⟨ht, fun m _ hm ↦ hr ⟨m, hm⟩⟩, hl, hz⟩

/-- **`Π¹₁` comprehension and trees with a path** ([Simpson2009], Lemma VI.1.1): over `RCA₀`,
`Π¹₁` comprehension is equivalent to the statement that for every sequence of trees `T₀, T₁, …`, the
set of all `n` for which `Tₙ` has a path exists.

For the reversal, `TreesWithPath` gives arithmetical comprehension, and then the `Σ¹₁` normal form
gives, for a `Σ¹₁` formula `φ(n)`, trees `Tₙ` such that `φ(n)` holds iff `Tₙ` has a path. -/
theorem treesWithPath_iff_pi11CA₀ : TreesWithPath 𝔐 ↔ Pi11CA₀ 𝔐 := by
  refine ⟨fun h ↦ ?_, fun _ ↦ Pi11CA₀.treesWithPath⟩
  have : ACA₀ 𝔐 := (aca₀_iff 𝔐).2 ⟨‹_›, aca_iff_rangeInj.2 (rangeInj_of_treesWithPath h)⟩
  refine Pi11CA₀.of_sigma11_comprehension 𝔐 fun P hP ↦ ?_
  obtain ⟨A, hA, hPA⟩ := ACA₀.exists_sectionTree (𝔐 := 𝔐) (Φ := fun _ n ↦ P n)
  have hT : {p | π₂ p ∈ sectionTree A ∅ (π₁ p)} ∈ 𝔐.sets := by
    simp only [sectionTree, IsInitialSegment, IsBinarySeq, AgreesWith, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false]
    exact ACA₀.setOf_mem
  have hc (n : 𝔐.N) : column {p | π₂ p ∈ sectionTree A ∅ (π₁ p)} n = sectionTree A ∅ n := by
    ext x; simp
  convert h _ hT fun n ↦ hc n ▸ isTree_sectionTree A ∅ n using 1
  ext n
  simp only [hc, Set.mem_ofPred_eq]
  exact hPA ∅ empty_mem n

end RCA₀

end ReverseMath
