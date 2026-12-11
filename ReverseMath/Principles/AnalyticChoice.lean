module

public import ReverseMath.Principles.Pseudohierarchy
public import ReverseMath.Principles.Choice

/-!
# `Σ¹₁` choice in `ATR₀`

Suppose that for every number `n` there is a set `Z` with `θ(n, Z)`, where `θ` is a `Σ¹₁` formula.
`Σ¹₁` choice ([`Sigma1AC 𝔐 1`](##ReverseMath.Sigma1AC)) says that one set `Y` then collects such
sets for all `n`: its columns `Yₙ = {m | ⟪n, m⟫ ∈ Y}` satisfy `θ(n, Yₙ)`. This file proves the
scheme in [`ATR₀`](##ReverseMath.ATR₀), the system of arithmetical transfinite recursion
([Simpson2009], Theorem V.8.3, who credits it essentially to Friedman).

The converse fails: the hyperarithmetical sets satisfy `Σ¹₁` choice, but are not a model of `ATR₀`
([Simpson2009], Remark V.8.4). This is not formalized here.

## Main results

* `ATR₀.exists_forall_isFunPath`: if each tree of a sequence has a path, there is a sequence of
  paths, one through each tree.
* `ATR₀.sigma1_ac`: `ATR₀` proves `Σ¹₁` choice ([Simpson2009], Theorem V.8.3).
* `ATR₀.toSigma1AC₀`: every model of `ATR₀` is a model of
  [`Σ¹₁-AC₀`](##ReverseMath.Sigma1AC₀), the system `ACA₀` with `Σ¹₁` choice.

## Implementation notes

### From sets to paths

By the `Σ¹₁` normal form
([`Principles.AnalyticNormalForm`](##ReverseMath.Principles.AnalyticNormalForm)), `θ(n, Z)` says
that a certain tree of finite sequences, which depends on `n` and `Z`, has a path `f`, that is, an
infinite sequence all of whose finite initial segments are in the tree. For each `n`, the pairs
`(Z, f)` of a set and such a path are themselves the paths through one tree `Tₙ`. So it suffices to
choose paths: given trees `T₀, T₁, …` that each have a path, find one function that gives a path
through every `Tₙ`.

### Why this is not immediate

The first idea is to start at the empty sequence and always move to the least child, that is, to
extend the sequence by the least entry that stays in the tree. This can run into a dead end. Let `T`
consist of `⟨⟩`, `⟨0⟩`, `⟨0, 0⟩` and all sequences `⟨1, …, 1⟩`. The only path is `1, 1, 1, …`, but
the least child of `⟨⟩` is `⟨0⟩`, and after `⟨0, 0⟩` there is no child.

The least child works if only nodes that lie on a path are allowed. `Π¹₁-CA₀` proves that the set of
these nodes exists, but `ATR₀` does not. The proof in `ATR₀` uses *stages* instead.

### Stages

Let `X` be a linear ordering. Stages along `X` for a tree `T` are sets `Sⱼ` of nodes of `T`, one for
each `j` in the field of `X`, such that

* if `σ ∈ Sⱼ`, then for every `i <_X j` some child of `σ` is in `Sᵢ`;
* every `Sⱼ` contains the empty sequence.

For example, let `X` be the ordering `0 < 1 < 2 < ⋯`, and let `Sⱼ` be the set of the nodes that can
be extended in `T` by `j` further entries. These are stages for every tree with a path. In the tree
above, the node `⟨0⟩` is in `S₀` and `S₁`, but not in `S₂`, while `⟨1⟩` is in every stage.

In general, the first condition can be applied again and again along a descending sequence of
indices: if `σ ∈ Sⱼ` and `j >_X i >_X i' >_X ⋯`, then `σ` has a child in `Sᵢ`, which has a child in
`Sᵢ'`, and so on. If `X` is a well-ordering, every such sequence ends. So this gives only finitely
many further nodes, and `σ` need not lie on a path, as `⟨0⟩ ∈ S₁` shows. But if `X` has an infinite
descending sequence, every node in the stage of its first index lies on a path.

### The proof

The stages are formed for all trees `Tₙ` at once, as one set.

1. **Stages exist along every well-ordering `X`.** Transfinite recursion puts a node `σ` of `Tₙ`
   into `Sⱼ` iff for every `i <_X j` some child of `σ` is in `Sᵢ`. So the first condition holds. For
   the second, let `f` be a path through `Tₙ`. By transfinite induction on `j`, every initial
   segment of `f` is in `Sⱼ`: the next longer initial segment is a child of it, and is in `Sᵢ` for
   every `i <_X j` by the induction hypothesis. In particular, the empty sequence is in `Sⱼ`.
2. **Stages exist along some linear ordering `X` that is not a well-ordering.** "There are stages
   along `X`" is a `Σ¹₁` property of `X`, because the two conditions are arithmetical. It holds for
   all well-orderings. Since no `Σ¹₁` formula defines the well-orderings, it also holds for some
   other linear ordering
   ([`Principles.Pseudohierarchy`](##ReverseMath.Principles.Pseudohierarchy)).
3. **A descending sequence gives the paths.** This `X` has an infinite descending sequence
   `g 0 >_X g 1 >_X ⋯`. For each `n`, start at the empty sequence, which is in stage `g 0`, and move
   from a node in stage `g k` to its least child in stage `g (k + 1)`. Such a child always exists,
   so this gives a path through `Tₙ`. The same `g` serves all `n`, so one recursion gives all the
   paths together, as one function.

### Comparison with Simpson's proof

Simpson derives the theorem from the determinacy of open games ([Simpson2009], Theorem V.8.2). In
his game, the first player names `n`, and the second player builds a path through `Tₙ` entry by
entry. The first player has no winning strategy, since every `Tₙ` has a path. So the second player
has one, and it contains a path through every `Tₙ`. In his proof of determinacy, this strategy comes
from a descending sequence in a pseudohierarchy, a hierarchy along a linear ordering that is not a
well-ordering. The proof here applies the same idea to the trees directly, so it needs neither games
nor strategies.

## See also

* [`Principles.Choice`](##ReverseMath.Principles.Choice): the schemes `Σ¹ₖ-AC` and `Σ¹ₖ-DC`, and
  what they prove.
* [`Principles.AnalyticSeparation`](##ReverseMath.Principles.AnalyticSeparation): `Σ¹₁` separation,
  which is equivalent to `ATR`.
* [`OmegaModel.ArithChoice`](##ReverseMath.OmegaModel.ArithChoice): `Σ¹₁` choice fails in the
  arithmetical sets, so `ACA₀` does not prove it.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open Model

namespace ATR₀

variable {𝔐 : Model.{u}} [ATR₀ 𝔐] {T S X : Set 𝔐.N} {g : 𝔐.N → 𝔐.N}

/-- `S` consists of stages along the ordering `X` for the trees `Tₙ`, the columns of `T`. One set
holds the stages for all `n`: "`σ` is in stage `j` for `Tₙ`" is coded as `⟪j, ⟪n, σ⟫⟫ ∈ S`. The
conditions are:

* if `σ` is in stage `j` for `Tₙ`, then `σ` is a node of `Tₙ`, and for every `i <_X j` some child
  `σ ⁀' a` of `σ` (the sequence `σ` followed by the entry `a`) is in stage `i` for `Tₙ`;
* for every `j` in the field of `X` and every `n`, the empty sequence is in stage `j` for `Tₙ`. -/
private def IsStages (T X S : Set 𝔐.N) : Prop :=
  (∀ j n σ, ⟪j, ⟪n, σ⟫⟫ ∈ S → ⟪n, σ⟫ ∈ T ∧ ∀ i, OrdLT X i j → ∃ a, ⟪i, ⟪n, σ ⁀' a⟫⟫ ∈ S) ∧
    ∀ j ∈ field X, ∀ n, ⟪j, ⟪n, ∅⟫⟫ ∈ S

/-- **Stages exist along every well-ordering** `X` if every `Tₙ` has a path. Transfinite recursion
puts a node of `Tₙ` into stage `j` iff it has a child in stage `i` for every `i <_X j`. By
transfinite induction on `j`, every initial segment of a path through `Tₙ` is in stage `j`. In
particular, the empty sequence is. -/
private lemma exists_isStages (hT : T ∈ 𝔐.sets) (hTt : ∀ n, IsTree (column T n))
    (hp : ∀ n, ∃ f ∈ 𝔐.funs, IsFunPath (column T n) f) (hX : X ∈ 𝔐.sets) (hwo : WO X) :
    ∃ S ∈ 𝔐.sets, IsStages T X S := by
  have := adjoin_definableFn (𝔐 := 𝔐)
  obtain ⟨S, hS, h⟩ := exists_transfiniteRec hX hwo (Θ := fun Z j p ↦ p ∈ T ∧
    ∀ i, OrdLT X i j → ∃ a, ⟪i, ⟪π₁ p, π₂ p ⁀' a⟫⟫ ∈ Z)
  -- the equation of the recursion, for a pair `⟪n, σ⟫`
  have hstep (j n σ : 𝔐.N) : ⟪j, ⟪n, σ⟫⟫ ∈ S ↔ j ∈ field X ∧ ⟪n, σ⟫ ∈ T ∧
      ∀ i, OrdLT X i j → ∃ a, ⟪i, ⟪n, σ ⁀' a⟫⟫ ∈ S := by
    rw [h]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ ?_
    simp [hi]
  refine ⟨S, hS, fun j n σ hj ↦ ((hstep j n σ).1 hj).2, fun j hj n ↦ ?_⟩
  obtain ⟨f, hf, hfp⟩ := hp n
  -- every initial segment `σ` of the path `f` is in stage `j`, by transfinite induction on `j`
  have key : ∀ σ : 𝔐.N, Seq σ → (∀ i < lh σ, znth σ i = f i) → ⟪j, ⟪n, σ⟫⟫ ∈ S := by
    refine ACA₀.transfinite_induction_field hX hwo (P := fun j ↦ ∀ σ : 𝔐.N, Seq σ →
      (∀ i < lh σ, znth σ i = f i) → ⟪j, ⟪n, σ⟫⟫ ∈ S) (fun j hj ih σ hσ hσf ↦ ?_) hj
    obtain ⟨t, ht, hl, htf⟩ := hfp (lh σ)
    have hσt : σ = t := hσ.ext_znth ((hTt n).seq ht) hl.symm fun i hi ↦
      (hσf i hi).trans (htf i hi).symm
    -- the child of `σ` in every earlier stage is the next longer initial segment of `f`
    exact (hstep j n σ).2 ⟨hj, hσt ▸ ht, fun i hi ↦ ⟨f (lh σ), ih i hi _ (hσ.seqCons _)
      (znth_seqCons_eq_of_forall hσ hσf)⟩⟩
  exact key ∅ seq_empty fun i hi ↦ absurd hi (by simp)

/-- **A descending sequence gives the paths.** Let `S` consist of stages along `X` for the trees
`Tₙ`, and let `g` be a descending sequence in `X`. For each `n`, start at the empty sequence, which
is in stage `g 0`, and move from a node in stage `g k` to its least child in stage `g (k + 1)`. This
gives a path through `Tₙ`. The recursion has `n` as a parameter, so one function `F` contains the
paths for all `n`: the path through `Tₙ` is `k ↦ F ⟪n, k⟫`. -/
private lemma exists_paths (hS : S ∈ 𝔐.sets) (h : IsStages T X S) (hlo : LO X) (hg : g ∈ 𝔐.funs)
    (hdesc : ∀ m, OrdLT X (g (m + 1)) (g m)) :
    ∃ F ∈ 𝔐.funs, ∀ n, IsFunPath (column T n) fun k ↦ F ⟪n, k⟫ := by
  have := adjoin_definableFn (𝔐 := 𝔐)
  -- `c ⟪k, ⟪n, σ⟫⟫` is the least `a` such that `σ ⁀' a` is in stage `g (k + 1)` for `Tₙ`, if there
  -- is one, and `0` otherwise
  obtain ⟨c, hc, hcS⟩ := ACA₀.exists_fun_least (R := fun p a ↦
      ⟪g (π₁ p + 1), ⟪π₁ (π₂ p), π₂ (π₂ p) ⁀' a⟫⟫ ∈ S ∨
        ¬∃ a, ⟪g (π₁ p + 1), ⟪π₁ (π₂ p), π₂ (π₂ p) ⁀' a⟫⟫ ∈ S) fun p ↦ by
    by_cases hp : ∃ a, ⟪g (π₁ p + 1), ⟪π₁ (π₂ p), π₂ (π₂ p) ⁀' a⟫⟫ ∈ S
    · exact hp.imp fun _ ↦ .inl
    · exact ⟨0, .inr hp⟩
  -- `s ⟪n, k⟫` is the node of `Tₙ` reached after `k` steps
  obtain ⟨s, hs, hs0, hsS⟩ := RCA₀.exists_rec₂ (fun _ ↦ (∅ : 𝔐.N))
    (g := fun n k σ ↦ σ ⁀' c ⟪k, ⟪n, σ⟫⟫)
  -- the node reached after `k` steps is in stage `g k`
  have hmem (n k : 𝔐.N) : ⟪g k, ⟪n, s ⟪n, k⟫⟫⟫ ∈ S := by
    refine RCA₀.induction (P := fun k ↦ ⟪g k, ⟪n, s ⟪n, k⟫⟫⟫ ∈ S) ?_ (fun k ih ↦ ?_) k
    · rw [hs0]
      exact h.2 _ (hlo.ordLT_right_mem_field (hdesc 0)) n
    · rw [hsS]
      have := (hcS ⟪k, ⟪n, s ⟪n, k⟫⟫⟫).1
      simp only [pi₁_pair, pi₂_pair] at this
      exact this.resolve_right (not_not.2 ((h.1 _ _ _ ih).2 _ (hdesc k)))
  -- it has length `k`
  have hseq (n k : 𝔐.N) : Seq (s ⟪n, k⟫) ∧ lh (s ⟪n, k⟫) = k := by
    refine RCA₀.induction (P := fun k ↦ Seq (s ⟪n, k⟫) ∧ lh (s ⟪n, k⟫) = k) ?_
      (fun k ⟨h₁, h₂⟩ ↦ ?_) k
    · rw [hs0]
      exact ⟨seq_empty, lh_empty⟩
    · rw [hsS]
      exact ⟨h₁.seqCons _, by rw [h₁.lh_seqCons, h₂]⟩
  refine ⟨fun p ↦ c ⟪π₂ p, ⟪π₁ p, s p⟫⟫, RCA₀.fun_mem, fun n k ↦
    ⟨s ⟪n, k⟫, (h.1 _ _ _ (hmem n k)).1, (hseq n k).2, ?_⟩⟩
  -- the entry `i` of the node reached after `k` steps is the one chosen in step `i`
  refine RCA₀.induction (P := fun k ↦ ∀ i < k, znth (s ⟪n, k⟫) i =
    c ⟪π₂ ⟪n, i⟫, ⟪π₁ ⟪n, i⟫, s ⟪n, i⟫⟫⟫) (fun i hi ↦ absurd hi (by simp)) (fun k ih i hi ↦ ?_) k
  rw [hsS]
  rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
  · rw [(hseq n k).1.znth_seqCons_of_lt ((hseq n k).2.symm ▸ hi), ih i hi]
  · have := (hseq n i).1.znth_seqCons_lh (x := c ⟪i, ⟪n, s ⟪n, i⟫⟫⟫)
    rw [(hseq n i).2] at this
    rw [this, pi₁_pair, pi₂_pair]

/-- **Choosing paths**: let the columns `T₀, T₁, …` of `T` be trees. If every `Tₙ` has a path, then
one function `F` of the model gives a path `k ↦ F ⟪n, k⟫` through every `Tₙ`.

There are stages for these trees along every well-ordering. The existence of stages along `X` is a
`Σ¹₁` property of `X`, so there are also stages along some linear ordering that is not a
well-ordering. A descending sequence in that ordering gives the paths. -/
theorem exists_forall_isFunPath (hT : T ∈ 𝔐.sets) (hTt : ∀ n, IsTree (column T n))
    (hp : ∀ n, ∃ f ∈ 𝔐.funs, IsFunPath (column T n) f) :
    ∃ F ∈ 𝔐.funs, ∀ n, IsFunPath (column T n) fun k ↦ F ⟪n, k⟫ := by
  have := adjoin_definableFn (𝔐 := 𝔐)
  -- stages along a linear ordering `X` that is not a well-ordering
  obtain ⟨X, hX, hlo, hwo, S, hS, h⟩ := ACA₀.exists_not_wo_of_sigma11
    (Φ := fun X ↦ ∃ S ∈ 𝔐.sets, IsStages T X S) (by simp only [IsStages]; rm_definability)
    fun X hX hwo ↦ exists_isStages hT hTt hp hX hwo
  -- a descending sequence in `X`
  obtain ⟨g, hg, hdesc⟩ := not_not.1 fun hwf ↦ hwo ⟨hlo, hwf⟩
  exact exists_paths hS h hlo hg hdesc

/-- A sequence of trees whose paths are pairs of a set and a path. Let `A` be a set that codes the
trees `T_A(X)ₙ` of the normal form ([`Model.sectionTree`](##ReverseMath.Model.sectionTree)). The
column `n` of `pairTrees A` is a tree of sequences `w = ⟨⟪x₀, y₀⟫, ⟪x₁, y₁⟫, …⟩` of pairs. The
entries `xᵢ` describe a set `X`, with `i ∈ X` iff `xᵢ ≠ 0`, and `w` is in the tree iff
`⟨y₀, y₁, …⟩` is a node of `T_A(X)ₙ`. Whether it is depends only on the numbers `i ∈ X` that are
less than the length of `w`, so `w` contains enough information about `X`.

In the definition, `t` ranges over the initial segments of `⟨y₀, y₁, …⟩`, and `s` is the initial
segment of the characteristic function of `X` of the same length. -/
private def pairTrees (A : Set 𝔐.N) : Set 𝔐.N :=
  {p | Seq (π₂ p) ∧ ∀ t s : 𝔐.N, Seq t → IsBinarySeq s → lh t ≤ lh (π₂ p) →
    lh s = lh t → (∀ i < lh t, znth t i = π₂ (znth (π₂ p) i)) →
      (∀ i < lh s, znth s i = 1 ↔ π₁ (znth (π₂ p) i) ≠ 0) → ⟪π₁ p, ⟪s, t⟫⟫ ∈ A}

/-- The columns of `pairTrees A` are trees. -/
private lemma isTree_pairTrees (A : Set 𝔐.N) (n : 𝔐.N) : IsTree (column (pairTrees A) n) := by
  refine ⟨fun w hw ↦ by simpa using hw.1, fun w hw w' hw' hs ↦ ?_⟩
  simp only [pairTrees, mem_column, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair] at hw ⊢
  obtain ⟨hl, hz⟩ := (hw'.subset_iff hw.1).1 hs
  refine ⟨hw', fun t s ht hb hlt hst htw hsw ↦ hw.2 t s ht hb (hlt.trans hl) hst
    (fun i hi ↦ ?_) fun i hi ↦ ?_⟩
  · rw [htw i hi, hz i (hi.trans_le hlt)]
  · rw [hsw i hi, hz i ((hst ▸ hi).trans_le hlt)]

/-- The paths through column `n` of `pairTrees A` are the pairs of a set `X` and a path through
`T_A(X)ₙ`: a function `f` with the values `f i = ⟪xᵢ, yᵢ⟫` is a path through the column iff
`y₀, y₁, …` is a path through `T_A(X)ₙ` for the set `X = {i | xᵢ ≠ 0}`. -/
private lemma isFunPath_pairTrees_iff {A : Set 𝔐.N} (n : 𝔐.N) {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) :
    IsFunPath (column (pairTrees A) n) f ↔
      IsFunPath (sectionTree A {i | π₁ (f i) ≠ 0} n) fun i ↦ π₂ (f i) := by
  rw [isFunPath_sectionTree_iff (RCA₀.fun_mem (by rm_definability))]
  simp only [IsFunPath, pairTrees, mem_column, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair]
  constructor
  · intro hp t s ht htf hs hst
    obtain ⟨w, hw, hl, hwf⟩ := hp (lh t)
    refine hw.2 t s ht hs.1 hl.ge hst (fun i hi ↦ ?_) fun i hi ↦ ?_
    · rw [htf i hi, hwf i hi]
    · rw [hs.2 i hi, hwf i (hst ▸ hi)]
      rfl
  · intro hA m
    obtain ⟨w, hw, hl, hwf⟩ := RCA₀.exists_seq (f := f) m
    refine ⟨w, ⟨hw, fun t s ht hb hlt hst htw hsw ↦ hA t s ht (fun i hi ↦ ?_)
      ⟨hb, fun i hi ↦ ?_⟩ hst⟩, hl, hwf⟩
    · rw [htw i hi, hwf i (hi.trans_le (hl ▸ hlt))]
    · rw [hsw i hi, hwf i ((hst ▸ hi).trans_le (hl ▸ hlt))]
      rfl

/-- **`ATR₀` proves `Σ¹₁` choice** ([Simpson2009], Theorem V.8.3): if for every `n` there is a set
`X` with `θ(n, X)`, for a `Σ¹₁` formula `θ`, then there is a set `Y` whose columns satisfy
`θ(n, Yₙ)` for every `n`.

By the normal form, `θ(n, X)` says that the tree `T_A(X)ₙ` has a path. The pairs of such a set `X`
and such a path are the paths through the column `n` of `pairTrees A`, so each of these columns has
a path. Choose a path through each column at once (`ATR₀.exists_forall_isFunPath`). The set that its
first components describe is the column `Yₙ`. -/
theorem sigma1_ac : Sigma1AC 𝔐 1 := by
  intro Θ hΘ hex
  obtain ⟨A, hA, h⟩ := ACA₀.exists_sectionTree hΘ
  have hT : pairTrees A ∈ 𝔐.sets := by
    simp only [pairTrees, IsBinarySeq]
    exact ACA₀.setOf_mem
  obtain ⟨F, hF, hFp⟩ := exists_forall_isFunPath hT (isTree_pairTrees A) fun n ↦ by
    -- a set `X` with `θ(n, X)` and a path `f` through `T_A(X)ₙ` give a path through column `n`
    obtain ⟨X, hX, hXn⟩ := hex n
    obtain ⟨f, hf, hfp⟩ := (h X hX n).1 hXn
    classical
    have hf' : (fun i ↦ ⟪if i ∈ X then 1 else 0, f i⟫) ∈ 𝔐.funs := RCA₀.fun_mem
    refine ⟨_, hf', (isFunPath_pairTrees_iff n hf').2 ?_⟩
    simpa using hfp
  -- column `n` of this set is described by the first components of the path `k ↦ F ⟪n, k⟫`
  refine ⟨{p | π₁ (F p) ≠ 0}, RCA₀.setOf_mem, fun n ↦ ?_⟩
  have hFn : (fun k ↦ F ⟪n, k⟫) ∈ 𝔐.funs := RCA₀.fun_mem
  refine (h _ (RCA₀.setOf_mem (P := fun i ↦ π₁ (F ⟪n, i⟫) ≠ 0)) n).2
    ⟨_, RCA₀.fun_mem (by rm_definability), (isFunPath_pairTrees_iff n hFn).1 (hFp n)⟩

/-- Every model of `ATR₀` is a model of `Σ¹₁-AC₀`, the system `ACA₀` with `Σ¹₁` choice. -/
instance (priority := 100) toSigma1AC₀ : Sigma1AC₀ 1 𝔐 where
  sigma1_ac := sigma1_ac

end ATR₀

end ReverseMath
