module

public import ReverseMath.OmegaModel.DeltaClosure
public import ReverseMath.OmegaModel.Full
public import ReverseMath.Principles.Analytic
public import ReverseMath.Principles.AnalyticNormalForm
public import ReverseMath.Principles.Choice

/-!
# The ω-model of iterated hyperjumps: `Π¹₁-CA₀` does not prove `Z₂`

[`Π¹₁-CA₀`](##ReverseMath.Pi11CA₀) does not prove `Δ¹₂` comprehension
([`Delta1CA`](##ReverseMath.Delta1CA)): that a set of numbers exists if it is defined both by a
`Σ¹₂` formula `∃ X ∀ Y, θ` and by a `Π¹₂` formula `∀ X ∃ Y, θ'`, with `θ` and `θ'` arithmetical.
Hence `Π¹₁-CA₀` proves none of the stronger principles: `Σ¹₂` comprehension, `Σ¹₂` choice
([`Σ¹₂-AC₀`](##ReverseMath.Sigma1AC₀)) and full second-order arithmetic [`Z₂`](##ReverseMath.Z₂).

The countermodel is an ω-model: its numbers are the standard ones, and its set variables range over
a family of subsets of `ℕ`. Here the family consists of the sets that are computable from some
iterated hyperjump of `∅`.

**Why the hyperjump.** `Π¹₁` comprehension is equivalent to `Σ¹₁` comprehension, by taking
complements. A `Σ¹₁` formula `φ(n)` says that a tree `Tₙ` of finite sequences has an infinite path.
So `Σ¹₁` comprehension asks for the set of all `n` for which `Tₙ` has a path. The hyperjump of a set
`W` is a single set that decides, for every tree computable in `W`, whether the tree has a path. It
is to `Σ¹₁` definitions what the Turing jump is to `Σ⁰₁` definitions.

**Why its iterates.** Let `HJ(0, ∅) = ∅`, and let `HJ(n + 1, ∅)` be the hyperjump of `HJ(n, ∅)`. The
model contains every `HJ(n, ∅)`, and this gives `Π¹₁-CA₀`. It does not contain the sequence of all
`HJ(n, ∅)` as one set, although both a `Σ¹₂` formula and a `Π¹₂` formula define this sequence over
the model. So `Δ¹₂` comprehension fails.

## Main definitions

* `Model.pathNodes T`: the finite initial segments of the paths through the tree `T` on `ℕ`.
* `Model.hyperjump W`: the hyperjump of `W`, coded with trees.
* `Model.hyperjumpIter n`: the `n`-th iterated hyperjump `HJ(n, ∅)` of the empty set.
* `Model.hyperSets`: the sets of the model, those Turing reducible to some `HJ(n, ∅)`.

## Main results

* `Model.empty_mem_pathNodes_iff`: if `pathNodes T` is in an ω-model of `RCA₀` and `T` has a path,
  then `T` has a path in the model (a form of the Kleene basis theorem).
* `Model.hyperSets_pi11CA₀`: `hyperSets` is a model of `Π¹₁-CA₀`.
* `Model.hyperjumpIter_definable`, `Model.hyperjumpIter_definable_pi`: over `hyperSets`, the
  sequence of the `HJ(n, ∅)` is both `Σ¹₂` and `Π¹₂`.
* `Model.notMem_hyperSets_of_column`: this sequence is not in `hyperSets`.
* `Model.not_delta1CA_two_hyperSets`: `hyperSets` does not satisfy `Δ¹₂` comprehension. Hence it
  satisfies none of `Σ¹₂` comprehension, `Σ¹₂-AC₀` and `Z₂`
  (`Model.not_sigma12_comprehension_hyperSets`, `Model.not_sigma1AC₀_two_hyperSets`,
  `Model.not_z₂_hyperSets`).
* `not_pi11CA₀_entails_delta1CA_two`, `not_pi11CA₀_entails_sigma12_comprehension`,
  `not_pi11CA₀_entails_sigma1AC₀_two`, `not_pi11CA₀_entails_z₂`: the separations.

## Implementation notes

**The model satisfies `Π¹₁-CA₀`.** By the normal form theorem
([`ACA₀.exists_sectionTree`](##ReverseMath.ACA₀.exists_sectionTree)), a `Σ¹₁` formula `φ(n)` holds
in the model iff the tree `Tₙ` has a path *in the model*. The hyperjump answers a different
question, whether `Tₙ` has a path at all. In general an ω-model can miss every path through a tree
that has one. For this model the two questions have the same answer:

* The hyperjump of `W` records more than which trees have a path. For every tree `T` computable in
  `W`, it records the set `pathNodes T` of the finite initial segments of paths through `T`.
* Every sequence in `pathNodes T` has a child in `pathNodes T`, that is, an extension by one entry.
  So if `T` has a path, then a path can be computed from `pathNodes T`: start with the empty
  sequence and go to a child in `pathNodes T` again and again.
* All trees `Tₙ` are computable in one set `W = HJ(k, ∅)`. So if `Tₙ` has a path, it has one that is
  computable in `HJ(k + 1, ∅)`, and this path is in the model.

Hence `φ(n)` holds in the model iff `Tₙ` has a path, and `HJ(k + 1, ∅)` computes the set of these
`n`.

**The sequence of all `HJ(n, ∅)` is `Σ¹₂` and `Π¹₂` over the model.** Call a set of nodes of `T`
*pruned* if every node in it has a child in it. This is an arithmetical condition, and `pathNodes T`
is the largest pruned set of nodes of `T`. If `pathNodes T` is in the model, it is enough to compare
with the pruned sets of the model, and this takes one universal set quantifier. So for
`W = HJ(i, ∅)`, "`Z` is the hyperjump of `W`" is a `Π¹₁` condition over the model.

* *`Σ¹₂`:* `x ∈ HJ(n, ∅)` holds iff there is a set `Y` of the model whose columns `0, …, n` are
  `HJ(0, ∅), …, HJ(n, ∅)` and whose column `n` contains `x`. This is an existential set quantifier
  in front of a `Π¹₁` condition.
* *`Π¹₂`:* for every `n` the model contains such a set `Y`, and all such `Y` have the same column
  `n`. So `x ∉ HJ(n, ∅)` holds iff there is such a `Y` whose column `n` does not contain `x`. Hence
  the complement of the sequence is `Σ¹₂` too.

**The sequence is not in the model.** Otherwise it is computable in one `HJ(n, ∅)`, and so is its
column `HJ(n + 1, ∅)`. This is impossible, because `HJ(n + 1, ∅)` computes the Turing jump of
`HJ(n, ∅)`.

**Comparison with Simpson.** [Simpson2009], Definition VII.1.5, defines the hyperjump with a
universal `Π⁰₁` formula instead of trees. That this model is the smallest β-model of `Π¹₁-CA₀`
(Corollary VII.1.10) is not shown here; a β-model is an ω-model in which the same `Σ¹₁` sentences
with parameters are true as in `ℕ` with all its subsets.

## See also

* [`Principles.TuringJump`](##ReverseMath.Principles.TuringJump): the Turing jump and `≤_T`.
* [`Principles.AnalyticNormalForm`](##ReverseMath.Principles.AnalyticNormalForm): `Σ¹₁` formulas as
  statements about paths through trees.
* [`OmegaModel.Arith`](##ReverseMath.OmegaModel.Arith): the analogous model for `ACA₀`, the sets
  computable from some iterated Turing jump of `∅`.

## References

* [Simpson2009], §VII.1
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

/-! ## The nodes on paths -/

/-- The finite initial segments of the paths through the tree `T` on `ℕ`. Here a path is any
function `ℕ → ℕ` all of whose initial segments are in `T`; it need not belong to a given model.

For example, let `T` consist of the sequence `⟨1⟩` and all finite sequences of zeros. The only path
is the constant function `0`, so `pathNodes T` consists of the sequences of zeros. -/
def pathNodes (T : Set ℕ) : Set ℕ :=
  {s | ∃ f : ℕ → ℕ, IsFunPath T f ∧ Seq s ∧ ∀ i < lh s, znth s i = f i}

section PathNodes

variable {T E : Set ℕ}

/-- `pathNodes T` is a pruned set of nodes of `T`: an initial segment of a path has a child on the
same path. -/
lemma isPruned_pathNodes (hT : IsTree T) : IsPruned T (pathNodes T) := by
  constructor
  · rintro s ⟨f, hf, hs, hz⟩
    obtain ⟨t, ht, hl, hz'⟩ := hf (lh s)
    rwa [hs.ext_znth (hT.seq ht) hl.symm fun i hi ↦ (hz i hi).trans (hz' i hi).symm]
  · rintro s ⟨f, hf, hs, hz⟩
    exact ⟨f (lh s), f, hf, hs.seqCons _, znth_seqCons_eq_of_forall hs hz⟩

/-- `pathNodes T` contains every pruned set of nodes of `T`, because every node of a pruned set lies
on a path. So `pathNodes T` is the largest pruned set of nodes of `T`. -/
lemma subset_pathNodes_of_isPruned (hT : IsTree T) (hE : IsPruned T E) :
    E ⊆ pathNodes T := fun s hs ↦
  let ⟨f, _, hf, hz⟩ := hE.exists_isFunPath (𝔐 := full) hT (Set.mem_univ _) hs
  ⟨f, hf, hT.seq (hE.1 s hs), hz⟩

/-- **Kleene basis theorem**: if an ω-model of `RCA₀` contains `pathNodes T`, then `T` has a path in
the model as soon as it has a path. The left-hand side says that `T` has a path, since the empty
sequence `∅` is an initial segment of every path. -/
theorem empty_mem_pathNodes_iff {𝓢 : Set (Set ℕ)} [RCA₀ (omega 𝓢)] (hT : IsTree T)
    (h : pathNodes T ∈ 𝓢) :
    ∅ ∈ pathNodes T ↔ ∃ f ∈ (omega 𝓢).funs, IsFunPath T f := by
  constructor
  · intro h0
    obtain ⟨f, hf, hp, -⟩ := (isPruned_pathNodes hT).exists_isFunPath (𝔐 := omega 𝓢) hT h h0
    exact ⟨f, hf, hp⟩
  · rintro ⟨f, -, hf⟩
    exact ⟨f, hf, seq_empty, by simp⟩

end PathNodes

/-! ## The hyperjump -/

/-- The `c`-th tree of a list that contains every tree computable in `W`, among others. It is the
tree `T_A(X)ₙ` of the normal form theorem
([`sectionTree`](##ReverseMath.Model.sectionTree)), where `c = ⟪⟪a, x⟫, n⟫` and the code `A` and
the set `X` are the columns `a` and `x` of the Turing jump `W′`. The columns of `W′` are the sets
that are `Σ⁰₁` in `W`, so every set computable in `W` is one of them. -/
noncomputable def codedTree (W : Set ℕ) (c : ℕ) : Set ℕ :=
  sectionTree (𝔐 := full) (column (𝔐 := full) (jump (𝔐 := full) W) (π₁ (π₁ c)))
    (column (𝔐 := full) (jump (𝔐 := full) W) (π₂ (π₁ c))) (π₂ c)

/-- `codedTree W c` is a tree. -/
lemma isTree_codedTree (W : Set ℕ) (c : ℕ) : IsTree (codedTree W c) :=
  isTree_sectionTree (𝔐 := full) _ _ _

/-- The **hyperjump** of `W`, coded with trees ([Simpson2009], Definition VII.1.5, uses a universal
`Π⁰₁` formula). It has two columns:

* Column `0` is the Turing jump `W′`.
* Column `1` is the set of all `⟪c, s⟫` such that `s` is an initial segment of a path through the
  `c`-th tree `codedTree W c`. Every tree computable in `W` is among these trees. For the empty
  sequence `s = ∅`, this says that the `c`-th tree has a path. -/
def hyperjump (W : Set ℕ) : Set ℕ :=
  {p | (π₁ p = 0 ∧ π₂ p ∈ jump (𝔐 := full) W) ∨
    (π₁ p = 1 ∧ π₂ (π₂ p) ∈ pathNodes (codedTree W (π₁ (π₂ p))))}

/-- The iterated hyperjumps of the empty set: `HJ(0, ∅) = ∅`, and `HJ(n + 1, ∅)` is the hyperjump of
`HJ(n, ∅)`. -/
def hyperjumpIter : ℕ → Set ℕ
  | 0 => ∅
  | n + 1 => hyperjump (hyperjumpIter n)

/-- The sets of the model: the subsets of `ℕ` that are computable from some iterated hyperjump of
`∅` ([Simpson2009], Corollary VII.1.10). -/
def hyperSets : Set (Set ℕ) := ⋃ n, deltaClosure {hyperjumpIter n}

/-- `X` is in `hyperSets` iff it is Turing reducible to some iterated hyperjump of `∅`. -/
lemma mem_hyperSets {X : Set ℕ} :
    X ∈ hyperSets ↔ ∃ n, TuringLE (𝔐 := full) X (hyperjumpIter n) := by
  simp only [hyperSets, Set.mem_iUnion]; rfl

/-- The iterated hyperjumps of `∅` are in `hyperSets`. -/
lemma hyperjumpIter_mem (n : ℕ) : hyperjumpIter n ∈ hyperSets :=
  mem_hyperSets.2 ⟨n, TuringLE.refl _⟩

/-- The Turing jump of `W` is computable in the hyperjump of `W`. -/
lemma jump_turingLE_hyperjump (W : Set ℕ) :
    TuringLE (𝔐 := full) (jump (𝔐 := full) W) (hyperjump W) := by
  have h : jump (𝔐 := full) W = column (𝔐 := full) (hyperjump W) (0 : ℕ) := by
    ext x
    change _ ↔ (⟪(0 : ℕ), x⟫ : ℕ) ∈ hyperjump W
    simp [hyperjump]
  rw [h]; exact column_turingLE (𝔐 := full) _ _

/-- `W` is computable in its hyperjump. -/
lemma turingLE_hyperjump (W : Set ℕ) : TuringLE (𝔐 := full) W (hyperjump W) :=
  RCA₀.turingLE_trans (Set.mem_univ _) (RCA₀.turingLE_jump (Set.mem_univ _))
    (jump_turingLE_hyperjump W)

/-- The sets computable in `HJ(n, ∅)` increase with `n`. -/
private lemma monotone_hyperjumpIter : Monotone fun n ↦ deltaClosure {hyperjumpIter n} :=
  monotone_nat_of_le_succ fun n ↦ deltaClosure_subset <|
    Set.singleton_subset_iff.2 (turingLE_hyperjump (hyperjumpIter n))

/-- `hyperSets` satisfies `RCA₀`, being a `Δ⁰₁` closure. -/
instance hyperSets_rca₀ : RCA₀ (omega hyperSets) := by
  have : hyperSets = deltaClosure (⋃ n, deltaClosure {hyperjumpIter n}) := by
    rw [deltaClosure_iUnion monotone_hyperjumpIter]; simp [hyperSets]
  rw [this]; exact deltaClosure_rca₀ _

/-- `hyperSets` is closed under the Turing jump. -/
private lemma jump_mem_hyperSets {X : Set ℕ} (hX : X ∈ hyperSets) :
    jump (𝔐 := full) X ∈ hyperSets := by
  obtain ⟨n, hn⟩ := mem_hyperSets.1 hX
  exact mem_hyperSets.2 ⟨n + 1, RCA₀.turingLE_trans (Set.mem_univ _)
    (RCA₀.jump_turingLE_jump (Set.mem_univ _) hn) (jump_turingLE_hyperjump _)⟩

/-- `hyperSets` satisfies `ACA₀`, being closed under the Turing jump. -/
instance hyperSets_aca₀ : ACA₀ (omega hyperSets) :=
  (aca₀_iff _).2 ⟨inferInstance, RCA₀.aca_iff_jump_mem.2 fun _ hX ↦ jump_mem_hyperSets hX⟩

/-- Every `X ≤_T W` is a column of `W′`. -/
private lemma exists_column_jump {X W : Set ℕ} (h : TuringLE (𝔐 := full) X W) :
    ∃ e : ℕ, X = column (𝔐 := full) (jump (𝔐 := full) W) e := by
  obtain ⟨e, he⟩ := RCA₀.exists_index_of_definable (𝔐 := full) (Set.mem_univ _) h.1
  exact ⟨e, by
    ext n; change _ ↔ (⟪e, n⟫ : full.N) ∈ jump (𝔐 := full) W; rw [pair_mem_jump]; exact he n⟩

/-- For codes `A` and sets `X` of `hyperSets`, the nodes on paths of the trees `T_A(X)ₙ` form a set
of `hyperSets`: if `A` and `X` are computable in `HJ(k, ∅)`, it is computable in `HJ(k + 1, ∅)`. -/
private lemma pathNodes_sectionTree_mem {A X : Set ℕ} (hA : A ∈ hyperSets) (hX : X ∈ hyperSets) :
    {q : ℕ | π₂ q ∈ pathNodes (sectionTree (𝔐 := full) A X (π₁ q))} ∈ hyperSets := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hA
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hX
  obtain ⟨a, rfl⟩ := exists_column_jump (monotone_hyperjumpIter (le_max_left i j) hi)
  obtain ⟨x, rfl⟩ := exists_column_jump (monotone_hyperjumpIter (le_max_right i j) hj)
  have hs : hyperjumpIter (max i j + 1) ∈ (omega hyperSets).sets := hyperjumpIter_mem _
  have : {q : ℕ | ⟪(1 : ℕ), ⟪⟪⟪a, x⟫, π₁ q⟫, π₂ q⟫⟫ ∈ hyperjumpIter (max i j + 1)} ∈
      (omega hyperSets).sets := RCA₀.setOf_mem (𝔐 := omega hyperSets)
  convert this using 1
  ext q
  simp [hyperjumpIter, hyperjump, codedTree]

/-- **`hyperSets` is a model of `Π¹₁-CA₀`** ([Simpson2009], Theorem VII.1.8 and Corollary VII.1.10).

Proof: it suffices to show `Σ¹₁` comprehension. By the normal form theorem, a `Σ¹₁` predicate says
of `n` that the tree `T_A(∅)ₙ` has a path in the model, for a fixed set `A` of the model. This holds
iff the tree has a path at all (`empty_mem_pathNodes_iff`), that is, iff the empty sequence is an
initial segment of a path. If `A` is computable in `HJ(k, ∅)`, then `HJ(k + 1, ∅)` computes the set
of these `n`, so this set is in the model. -/
instance hyperSets_pi11CA₀ : Pi11CA₀ (omega hyperSets) := by
  refine Pi11CA₀.of_sigma11_comprehension _ fun P hP ↦ ?_
  obtain ⟨A, hA, h⟩ := ACA₀.exists_sectionTree (𝔐 := omega hyperSets) (Φ := fun _ n ↦ P n)
  have h0 : (∅ : Set ℕ) ∈ (omega hyperSets).sets := RCA₀.empty_mem
  have hm := pathNodes_sectionTree_mem hA h0
  generalize hQ : {q : ℕ | π₂ q ∈ pathNodes (sectionTree (𝔐 := full) A ∅ (π₁ q))} = Q at hm
  have hQ' : Q ∈ (omega hyperSets).sets := hm
  have hsec (n : ℕ) : {s : ℕ | ⟪n, s⟫ ∈ Q} ∈ (omega hyperSets).sets :=
    RCA₀.setOf_mem (𝔐 := omega hyperSets)
  have : {n : ℕ | ⟪n, ∅⟫ ∈ Q} ∈ (omega hyperSets).sets := RCA₀.setOf_mem (𝔐 := omega hyperSets)
  subst hQ
  convert this using 1
  ext n
  have := (h ∅ h0 n).trans (empty_mem_pathNodes_iff (𝓢 := hyperSets)
    (isTree_sectionTree (𝔐 := full) A ∅ n) (by simpa using hsec n)).symm
  simpa using this

/-! ## The sequence of hyperjumps -/

/-- The arithmetical part of "`Z` is the hyperjump of `W`": column `0` of `Z` is `W′`, the columns
of column `1` are pruned sets of nodes of the trees `codedTree W c`, and there are no other
elements. -/
private def HyperjumpPruned (W Z : Set ℕ) : Prop :=
  (∀ p ∈ Z, (π₁ p = 0 ∧ π₂ p ∈ jump (𝔐 := full) W) ∨ π₁ p = 1) ∧
    (∀ x ∈ jump (𝔐 := full) W, ⟪0, x⟫ ∈ Z) ∧
    ∀ c, IsPruned (codedTree W c) {s | ⟪1, ⟪c, s⟫⟫ ∈ Z}

/-- If `F` is a pruned set of nodes of the tree `codedTree W c`, then column `c` of
column `1` of `Z` contains `F`. "`Z` is the hyperjump of `W`" requires this of every `F`. -/
private def HyperjumpContains (W Z F : Set ℕ) : Prop :=
  ∀ c, IsPruned (codedTree W c) F → ∀ s ∈ F, ⟪1, ⟪c, s⟫⟫ ∈ Z

/-- Over `hyperSets`, "`Z` is the hyperjump of `W`" is a `Π¹₁` condition, provided that the
hyperjump of `W` is in `hyperSets`.

Proof: `pathNodes T` is the largest pruned set of nodes of `T`, and the sets `pathNodes T` for the
trees `codedTree W c` are in `hyperSets`. So they are among the sets `F` on the right, and a set
`Z` as on the right contains them. It contains nothing else, because its own columns are pruned and
`pathNodes T` contains every pruned set. -/
private lemma eq_hyperjump_iff {W Z : Set ℕ} (hW : hyperjump W ∈ hyperSets) : Z = hyperjump W ↔
    HyperjumpPruned W Z ∧ ∀ F ∈ hyperSets, HyperjumpContains W Z F := by
  have hT := isTree_codedTree W
  constructor
  · rintro rfl
    refine ⟨⟨fun p hp ↦ hp.imp id And.left, fun x hx ↦ by simpa [hyperjump] using hx, fun c ↦ ?_⟩,
      fun F _ c hF s hs ↦ by simpa [hyperjump] using subset_pathNodes_of_isPruned (hT c) hF hs⟩
    simpa [hyperjump] using isPruned_pathNodes (hT c)
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    ext p
    obtain ⟨i, q, rfl⟩ : ∃ i q : ℕ, p = ⟪i, q⟫ := ⟨π₁ p, π₂ p, by simp⟩
    obtain ⟨c, s, rfl⟩ : ∃ c s : ℕ, q = ⟪c, s⟫ := ⟨π₁ q, π₂ q, by simp⟩
    constructor
    · intro hp
      rcases h1 _ hp with h | h
      · exact .inl h
      · obtain rfl : i = 1 := by simpa using h
        simpa [hyperjump] using subset_pathNodes_of_isPruned (hT c) (h3 c) hp
    · rintro (⟨h, hj⟩ | ⟨h, hj⟩)
      · obtain rfl : i = 0 := by simpa using h
        exact h2 _ (by simpa using hj)
      · obtain rfl : i = 1 := by simpa using h
        have hmem : {s : ℕ | ⟪(1 : ℕ), ⟪c, s⟫⟫ ∈ hyperjump W} ∈ (omega hyperSets).sets :=
          have hW' : hyperjump W ∈ (omega hyperSets).sets := hW
          by
            generalize hyperjump W = Q at hW'
            exact RCA₀.setOf_mem (𝔐 := omega hyperSets)
        refine h4 _ hmem c ?_ s (by simpa [hyperjump] using hj)
        simpa [hyperjump] using isPruned_pathNodes (hT c)

/-- The arithmetical part of "the columns `0, …, n` of `Y` are `HJ(0, ∅), …, HJ(n, ∅)`". -/
private def IsHyperSeq (Y : Set ℕ) (n : ℕ) : Prop :=
  (∀ x, ⟪0, x⟫ ∉ Y) ∧ ∀ i < n, HyperjumpPruned {x | ⟪i, x⟫ ∈ Y} {x | ⟪i + 1, x⟫ ∈ Y}

/-- The part of "the columns `0, …, n` of `Y` are `HJ(0, ∅), …, HJ(n, ∅)`" that is required of
every set `F` of the model. -/
private def HyperSeqContains (Y F : Set ℕ) (n : ℕ) : Prop :=
  ∀ i < n, HyperjumpContains {x | ⟪i, x⟫ ∈ Y} {x | ⟪i + 1, x⟫ ∈ Y} F

/-- Together, the two conditions say that the columns `0, …, n` of `Y` are `HJ(0, ∅), …, HJ(n, ∅)`.
-/
private lemma isHyperSeq_iff {Y : Set ℕ} {n : ℕ} :
    (IsHyperSeq Y n ∧ ∀ F ∈ hyperSets, HyperSeqContains Y F n) ↔
      ∀ i ≤ n, {x | ⟪i, x⟫ ∈ Y} = hyperjumpIter i := by
  constructor
  · rintro ⟨⟨h0, h⟩, h'⟩ i
    induction i with
    | zero => exact fun _ ↦ Set.eq_empty_iff_forall_notMem.2 h0
    | succ i ih =>
      intro hi
      have hi' := ih (by omega)
      have e := (eq_hyperjump_iff (hyperjumpIter_mem (i + 1))).2
        ⟨hi' ▸ h i hi, fun F hF ↦ hi' ▸ h' F hF i hi⟩
      exact e
  · intro h
    have key (i) (hi : i < n) := (eq_hyperjump_iff (hyperjumpIter_mem (i + 1))).1 (h (i + 1) hi)
    refine ⟨⟨fun x hx ↦ ?_, fun i hi ↦ ?_⟩, fun F hF i hi ↦ ?_⟩
    · have : x ∈ hyperjumpIter 0 := h 0 (Nat.zero_le _) ▸ hx
      exact this
    · rw [h i hi.le]; exact (key i hi).1
    · rw [h i hi.le]; exact (key i hi).2 F hF

/-- For each `n`, the model contains a set whose columns `0, …, n` are `HJ(0, ∅), …, HJ(n, ∅)`. -/
private lemma exists_hyperSeq (n : ℕ) :
    ∃ Y ∈ hyperSets, ∀ i ≤ n, {x | ⟪i, x⟫ ∈ Y} = hyperjumpIter i := by
  induction n with
  | zero => exact ⟨∅, RCA₀.empty_mem (𝔐 := omega hyperSets), by simp [hyperjumpIter]⟩
  | succ n ih =>
    obtain ⟨Y, hY, h⟩ := ih
    have hY' : Y ∈ (omega hyperSets).sets := hY
    have hZ : hyperjumpIter (n + 1) ∈ (omega hyperSets).sets := hyperjumpIter_mem _
    have hmem : {p : ℕ | (π₁ p < n + 1 ∧ p ∈ Y) ∨ (π₁ p = n + 1 ∧ π₂ p ∈ hyperjumpIter (n + 1))} ∈
        (omega hyperSets).sets := by
      generalize hyperjumpIter (n + 1) = Z at hZ
      exact RCA₀.setOf_mem (𝔐 := omega hyperSets)
    refine ⟨_, hmem, fun i hi ↦ ?_⟩
    rcases Nat.le_succ_iff.1 hi with hi | rfl
    · rw [← h i hi]
      ext x
      have : i ≠ n + 1 := by omega
      simp [this]; omega
    · ext x
      simp

/-- Two statements in one, for `q = ⟪n, x⟫`. Let `Y` range over the sets of the model with the
columns `HJ(0, ∅), …, HJ(n, ∅)`.

* If `C` is the identity: `x ∈ HJ(n, ∅)` holds iff `q ∈ Y` for some such `Y`.
* If `C` is the negation: `x ∉ HJ(n, ∅)` holds iff `q ∉ Y` for some such `Y`.

In both cases the right-hand side is `Σ¹₂` over the model.

Proof: the model contains such a `Y`, and `x ∈ HJ(n, ∅)` and `q ∈ Y` are equivalent for each of
them. -/
private lemma mem_hyperjumpIter_iff (C : Prop → Prop) (q : ℕ) :
    C (π₂ q ∈ hyperjumpIter (π₁ q)) ↔ ∃ Y ∈ hyperSets,
      ∀ F ∈ hyperSets, IsHyperSeq Y (π₁ q) ∧ HyperSeqContains Y F (π₁ q) ∧ C (q ∈ Y) := by
  have hne : (∅ : Set ℕ) ∈ hyperSets := hyperjumpIter_mem 0
  have key {Y : Set ℕ} (h : ∀ i ≤ π₁ q, {x | ⟪i, x⟫ ∈ Y} = hyperjumpIter i) :
      (π₂ q ∈ hyperjumpIter (π₁ q)) = (q ∈ Y) := by
    rw [← h _ le_rfl]
    simp
  constructor
  · intro hq
    obtain ⟨Y, hY, h⟩ := exists_hyperSeq (π₁ q)
    obtain ⟨h1, h2⟩ := isHyperSeq_iff.2 h
    exact ⟨Y, hY, fun F hF ↦ ⟨h1, h2 F hF, key h ▸ hq⟩⟩
  · rintro ⟨Y, -, h⟩
    rw [key (isHyperSeq_iff.1 ⟨(h ∅ hne).1, fun F hF ↦ (h F hF).2.1⟩)]
    exact (h ∅ hne).2.2

section Definability

variable {𝓢 : Set (Set ℕ)}

/-- Membership in the tree `codedTree W c` is arithmetical in `W`, uniformly in `c`. -/
private lemma codedTree_definableFamily : (omega 𝓢).DefinableFamily .arith (m := 1) (k := 2)
    fun V v ↦ v 1 ∈ codedTree (V 0) (v 0) := by
  have h1 := jump_udefinable (𝔐 := omega 𝓢)
  have h2 := sectionTree_definableFamily (𝔐 := omega 𝓢)
  have : (omega 𝓢).DefinableFamily .arith (m := 1) (k := 2) fun V v ↦
      v 1 ∈ sectionTree (𝔐 := omega 𝓢) (column (𝔐 := omega 𝓢) (jump (𝔐 := omega 𝓢) (V 0))
        (π₁ (π₁ (v 0)))) (column (𝔐 := omega 𝓢) (jump (𝔐 := omega 𝓢) (V 0)) (π₂ (π₁ (v 0))))
        (π₂ (v 0)) := by
    rm_definability
  exact this

/-- `HyperjumpPruned W Z` is arithmetical in `W` and `Z`. -/
private lemma hyperjumpPruned_definableFamily : (omega 𝓢).DefinableFamily .arith (m := 2) (k := 0)
    fun V _ ↦ HyperjumpPruned (V 0) (V 1) := by
  have h1 : (omega 𝓢).UDefinablePred .arith fun Z p ↦ p ∈ jump (𝔐 := full) Z :=
    jump_udefinable (𝔐 := omega 𝓢)
  have h2 := codedTree_definableFamily (𝓢 := 𝓢)
  unfold HyperjumpPruned IsPruned
  rm_definability

/-- `HyperjumpContains W Z F` is arithmetical in `W`, `Z` and `F`. -/
private lemma hyperjumpContains_definableFamily : (omega 𝓢).DefinableFamily .arith (m := 3) (k := 0)
    fun V _ ↦ HyperjumpContains (V 0) (V 1) (V 2) := by
  have h2 := codedTree_definableFamily (𝓢 := 𝓢)
  unfold HyperjumpContains IsPruned
  rm_definability

end Definability

/-- Over `hyperSets`, the sequence of the iterated hyperjumps `HJ(n, ∅)`, coded as the set of all
`⟪n, x⟫` with `x ∈ HJ(n, ∅)`, is `Σ¹₂`. -/
lemma hyperjumpIter_definable :
    (omega hyperSets).DefinablePred (𝚺¹ 2) fun q ↦ π₂ q ∈ hyperjumpIter (π₁ q) := by
  have h1 := hyperjumpPruned_definableFamily (𝓢 := hyperSets)
  have h2 := hyperjumpContains_definableFamily (𝓢 := hyperSets)
  have : (omega hyperSets).DefinablePred (𝚺¹ 2) fun q ↦ ∃ Y ∈ (omega hyperSets).sets,
      ∀ F ∈ (omega hyperSets).sets,
        IsHyperSeq Y (π₁ q) ∧ HyperSeqContains Y F (π₁ q) ∧ q ∈ Y := by
    unfold IsHyperSeq HyperSeqContains
    rm_definability
  exact this.of_iff fun v ↦ (mem_hyperjumpIter_iff id (v 0)).symm

/-- Over `hyperSets`, the sequence of the iterated hyperjumps `HJ(n, ∅)`, coded as in
`hyperjumpIter_definable`, is also `Π¹₂`, because its complement is `Σ¹₂`. -/
lemma hyperjumpIter_definable_pi :
    (omega hyperSets).DefinablePred (𝚷¹ 2) fun q ↦ π₂ q ∈ hyperjumpIter (π₁ q) := by
  have h1 := hyperjumpPruned_definableFamily (𝓢 := hyperSets)
  have h2 := hyperjumpContains_definableFamily (𝓢 := hyperSets)
  have : (omega hyperSets).DefinablePred (𝚷¹ 2) fun q ↦ ¬∃ Y ∈ (omega hyperSets).sets,
      ∀ F ∈ (omega hyperSets).sets,
        IsHyperSeq Y (π₁ q) ∧ HyperSeqContains Y F (π₁ q) ∧ q ∉ Y := by
    unfold IsHyperSeq HyperSeqContains
    rm_definability
  exact this.of_iff fun v ↦ by
    simpa using not_congr (mem_hyperjumpIter_iff Not (v 0)).symm

/-- A set `J` whose columns are the iterated hyperjumps is not in `hyperSets`.

Proof: otherwise `J` is computable in `HJ(n, ∅)` for some `n`. The Turing jump of `HJ(n, ∅)` is
computable in the column `HJ(n + 1, ∅)` of `J`, hence in `HJ(n, ∅)`, a contradiction. -/
theorem notMem_hyperSets_of_column {J : Set ℕ}
    (hJ : ∀ n, column (𝔐 := full) J (n : ℕ) = hyperjumpIter n) : J ∉ hyperSets := by
  intro h
  obtain ⟨n, hn⟩ := mem_hyperSets.1 h
  have hu (X : Set ℕ) : X ∈ full.sets := Set.mem_univ X
  have h1 : TuringLE (𝔐 := full) (hyperjumpIter (n + 1)) J :=
    hJ (n + 1) ▸ column_turingLE (𝔐 := full) J (n + 1 : ℕ)
  have h2 : TuringLE (𝔐 := full) (jump (𝔐 := full) (hyperjumpIter n)) (hyperjumpIter (n + 1)) :=
    jump_turingLE_hyperjump _
  exact RCA₀.not_jump_turingLE (hu _)
    (RCA₀.turingLE_trans (hu _) (RCA₀.turingLE_trans (hu _) h2 h1) hn)

/-- **`hyperSets` does not satisfy `Δ¹₂` comprehension**: the sequence of the iterated hyperjumps
is both `Σ¹₂` and `Π¹₂` over it, but not in it. -/
theorem not_delta1CA_two_hyperSets : ¬Delta1CA (omega hyperSets) 2 := fun h ↦
  notMem_hyperSets_of_column (fun n ↦ by ext x; exact iff_of_eq (by simp [column]))
    (h _ hyperjumpIter_definable hyperjumpIter_definable_pi)

/-- `hyperSets` does not satisfy `Σ¹₂` comprehension, because `Σ¹₂` comprehension includes `Δ¹₂`
comprehension. -/
theorem not_sigma12_comprehension_hyperSets :
    ¬(omega hyperSets).ComprehensionScheme (𝚺¹ 2) := fun h ↦
  not_delta1CA_two_hyperSets fun P hP _ ↦ h P hP

/-- `hyperSets` is not a model of `Σ¹₂-AC₀`, because `Σ¹₂-AC₀` proves `Δ¹₂` comprehension. -/
theorem not_sigma1AC₀_two_hyperSets : ¬Sigma1AC₀ 2 (omega hyperSets) := fun _ ↦
  not_delta1CA_two_hyperSets Sigma1AC₀.delta1CA

/-- `hyperSets` is not a model of `Z₂`, because `Z₂` includes `Σ¹₂` comprehension. -/
theorem not_z₂_hyperSets : ¬Z₂ (omega hyperSets) := fun _ ↦
  not_sigma12_comprehension_hyperSets fun _ hP ↦ Z₂.full_comprehension _ (Definable.to_all_class hP)

end Model

/-- **`Π¹₁-CA₀` does not prove `Σ¹₂` comprehension**: some model of `Π¹₁-CA₀`
([`Model.hyperSets`](##ReverseMath.Model.hyperSets)) does not satisfy it. -/
theorem not_pi11CA₀_entails_sigma12_comprehension :
    ¬(Pi11CA₀ ⊨ₛ fun 𝔐 ↦ 𝔐.ComprehensionScheme (𝚺¹ 2)) :=
  not_entails_of_model (Model.omega Model.hyperSets) inferInstance
    Model.not_sigma12_comprehension_hyperSets

/-- **`Π¹₁-CA₀` does not prove `Δ¹₂` comprehension**: some model of `Π¹₁-CA₀`
([`Model.hyperSets`](##ReverseMath.Model.hyperSets)) does not satisfy it. -/
theorem not_pi11CA₀_entails_delta1CA_two : ¬(Pi11CA₀ ⊨ₛ fun 𝔐 ↦ Delta1CA 𝔐 2) :=
  not_entails_of_model (Model.omega Model.hyperSets) inferInstance Model.not_delta1CA_two_hyperSets

/-- **`Π¹₁-CA₀` does not prove `Σ¹₂` choice**: some model of `Π¹₁-CA₀`
([`Model.hyperSets`](##ReverseMath.Model.hyperSets)) is not a model of `Σ¹₂-AC₀`. Conversely,
`Σ¹₂-AC₀` does prove `Π¹₁-CA₀`
([`Sigma1AC₀.toPi11CA₀`](##ReverseMath.Sigma1AC₀.toPi11CA₀)), so it is strictly stronger. -/
theorem not_pi11CA₀_entails_sigma1AC₀_two : ¬(Pi11CA₀ ⊨ₛ Sigma1AC₀ 2) :=
  not_entails_of_model (Model.omega Model.hyperSets) inferInstance Model.not_sigma1AC₀_two_hyperSets

/-- **`Π¹₁-CA₀` does not prove `Z₂`**: some model of `Π¹₁-CA₀`
([`Model.hyperSets`](##ReverseMath.Model.hyperSets)) is not a model of `Z₂`. -/
theorem not_pi11CA₀_entails_z₂ : ¬(Pi11CA₀ ⊨ₛ Z₂) :=
  not_entails_of_model (Model.omega Model.hyperSets) inferInstance Model.not_z₂_hyperSets

end ReverseMath
