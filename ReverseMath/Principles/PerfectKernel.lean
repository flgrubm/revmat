module

public import ReverseMath.Principles.TreesWithPath

/-!
# Perfect kernels of trees and `Π¹₁` comprehension

A tree of finite sequences is *perfect* if it branches above every node: every node has two
*incompatible* extensions in the tree, that is, two extensions neither of which is an initial
segment of the other. The *perfect kernel* of a tree `T` is the union of its perfect subtrees. If
this union exists as a set, it is the largest perfect subtree of `T`. Over
[`RCA₀`](##ReverseMath.RCA₀), the statement that every tree has a perfect kernel is equivalent to
`Π¹₁` comprehension ([Simpson2009], Theorem VI.1.3).

For example, let `T` consist of all finite sequences of `0`s and `1`s that start with `1`, and of
all finite sequences `⟨0, …, 0⟩`. Above a node `⟨0, …, 0⟩` with at least one entry the tree does not
branch, so this node is in no perfect subtree. The perfect kernel of `T` consists of the empty
sequence `⟨⟩` and all sequences in `T` that start with `1`.

## Main definitions

* `IsPerfect P`: `P` is a perfect tree.
* `perfectKernel T`: the perfect kernel of `T`, as a set of numbers that need not be in the model.
* `PerfectKernel`: the perfect kernel of every tree is a set of the model.
* `BinaryPerfectKernel`: the same for binary trees, the trees of sequences of `0`s and `1`s.

## Main results

* `isPerfect_perfectKernel`: the perfect kernel is a perfect tree.
* `Pi11CA₀.perfectKernel`: [`Π¹₁-CA₀`](##ReverseMath.Pi11CA₀) proves `PerfectKernel`.
* `RCA₀.perfectKernel_iff_pi11CA₀`, `RCA₀.binaryPerfectKernel_iff_pi11CA₀`: over `RCA₀`, each of
  `PerfectKernel` and `BinaryPerfectKernel` holds iff the model is a model of `Π¹₁-CA₀`.

## Implementation notes

### From `Π¹₁` comprehension to perfect kernels

A node is in the perfect kernel of `T` iff there is a set `P` that is a perfect subtree of `T` and
contains the node. This is a `Σ¹₁` property of the node, and `Σ¹₁` comprehension follows from `Π¹₁`
comprehension by taking complements.

### From perfect kernels to `Π¹₁` comprehension

By [`RCA₀.treesWithPath_iff_pi11CA₀`](##ReverseMath.RCA₀.treesWithPath_iff_pi11CA₀) it suffices to
find, for a sequence of trees `T₀, T₁, …`, the set of all `k` for which `Tₖ` has a path.

**One binary tree for all `Tₖ`.** A sequence `s` of `0`s and `1`s codes a number `k` and a finite
sequence of numbers, as follows. The position of the first `1` is `k`, where positions count from
`0`. Each further `1`, at a position `k + 1 + m`, contributes one number: if `m` is the code
`⟪a, i⟫` of the pair of `a` and `i`, it contributes `a`. For example, if the entries `1` of `s` are
at the positions `2`, `3 + ⟪a, i⟫` and `3 + ⟪b, j⟫`, in this order, then `s` codes `k = 2` and
`⟨a, b⟩`. Let the tree `S` contain `s` iff the sequence of numbers that `s` codes is a node of `Tₖ`,
and let it also contain all sequences without an entry `1`.

**The perfect kernel of `S` gives the set.** Let `vₖ` be the sequence `⟨0, …, 0, 1⟩` with `k`
entries `0`. Then `Tₖ` has a path iff `vₖ` is in the perfect kernel of `S`:

* Let `f` be a path through `Tₖ`. The nodes of `S` that code `k` and an initial segment of `f`,
  together with the sequences `⟨0, …, 0⟩` with at most `k` entries, form a perfect tree. For if `a`
  is the next value of `f`, then `a` is contributed by a `1` at any of the infinitely many positions
  `k + 1 + ⟪a, i⟫`. So a node can be extended by `0`s up to such a position, and there by `0` or by
  `1`.
* Conversely, let `P` be a perfect subtree of `S` that contains `vₖ`. Every node of `P` has an
  extension in `P` with a further `1`: otherwise all its extensions would continue with `0`s only,
  and no two of them would be incompatible. Going from node to node in this way, starting at `vₖ`,
  gives longer and longer nodes of `Tₖ`, and so a path through `Tₖ`.

### Comparison with the literature

[Simpson2009] goes from `Tₖ` to a binary tree in two steps: first he replaces the entries `a` of the
nodes by pairs `(a, b)` with arbitrary `b`, then he codes sequences of numbers by sequences of `0`s
and `1`s. Here the position of a `1` codes such a pair, so one step suffices.

Theorem VI.1.3 has two more equivalent statements: every tree `T`, or every binary tree `T`, has a
perfect subtree `P` such that only countably many paths through `T` are not paths through `P`. They
are not formalized; Simpson's proof uses the perfect set theorem for trees.

## See also

* [`Principles.TreesWithPath`](##ReverseMath.Principles.TreesWithPath): the equivalence used in the
  reversal.

## References

* [Simpson2009], §V.4 and §VI.1
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open Model

/-! ## Perfect trees -/

/-- The tree `P` is *perfect*: every node of `P` has two incompatible extensions in `P`, that is,
two extensions neither of which is an initial segment of the other ([Simpson2009], Definition
V.4.1). The empty set is a perfect tree. -/
def IsPerfect {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (P : Set V) : Prop :=
  IsTree P ∧ ∀ s ∈ P, ∃ t₁ ∈ P, ∃ t₂ ∈ P, s ⊆ t₁ ∧ s ⊆ t₂ ∧ ¬t₁ ⊆ t₂ ∧ ¬t₂ ⊆ t₁

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The *perfect kernel* of the tree `T`: the union of all perfect subtrees of `T` in the model
([Simpson2009], Definition VI.1.2). It need not be a set of the model. -/
def perfectKernel (T : Set 𝔐.N) : Set 𝔐.N := {s | ∃ P ∈ 𝔐.sets, IsPerfect P ∧ P ⊆ T ∧ s ∈ P}

/-- The perfect kernel of `T` is a perfect tree. So if it is a set of the model, it is the largest
perfect subtree of `T`. -/
lemma isPerfect_perfectKernel (T : Set 𝔐.N) : IsPerfect (perfectKernel T) := by
  refine ⟨⟨fun s ⟨P, _, hP, _, hs⟩ ↦ hP.1.seq hs, fun s ⟨P, hPs, hP, hPT, hs⟩ t ht hts ↦
    ⟨P, hPs, hP, hPT, hP.1.mem_of_subset hs ht hts⟩⟩, fun s ⟨P, hPs, hP, hPT, hs⟩ ↦ ?_⟩
  obtain ⟨t₁, h₁, t₂, h₂, h⟩ := hP.2 s hs
  exact ⟨t₁, ⟨P, hPs, hP, hPT, h₁⟩, t₂, ⟨P, hPs, hP, hPT, h₂⟩, h⟩

/-- Every tree of finite sequences of numbers has a perfect kernel: the union of its perfect
subtrees is a set of the model ([Simpson2009], Theorem VI.1.3 (2)). -/
def PerfectKernel (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ T ∈ 𝔐.sets, IsTree T → perfectKernel T ∈ 𝔐.sets

/-- Every binary tree, that is, every tree of finite sequences of `0`s and `1`s, has a perfect
kernel ([Simpson2009], Theorem VI.1.3 (3)). -/
def BinaryPerfectKernel (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ T ∈ 𝔐.sets, IsBinaryTree T → perfectKernel T ∈ 𝔐.sets

/-- `Π¹₁-CA₀` proves that every tree has a perfect kernel: that a node is in some perfect subtree is
a `Σ¹₁` property of the node. -/
theorem Pi11CA₀.perfectKernel {𝔐 : Model.{u}} [Pi11CA₀ 𝔐] : PerfectKernel 𝔐 := fun T hT _ ↦
  Pi11CA₀.sigma11_comprehension 𝔐 _ (by
    simp only [IsPerfect, IsTree, Set.subset_def]
    rm_definability)

/-! ## From sequences of trees to one binary tree -/

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {d f : 𝔐.N → 𝔐.N} {T P : Set 𝔐.N} {k m n s t : 𝔐.N}

/-- `d ⟪⟪k, s⟫, n⟫` is the sequence that the entries `s_(k+1), …, s_(k+n)` of `s` code: each entry
`1` at the position `k + 1 + m` contributes the number `π₁ m`, and the other entries contribute
nothing. -/
private structure Decodes (d : 𝔐.N → 𝔐.N) : Prop where
  mem_funs : d ∈ 𝔐.funs
  zero (k s : 𝔐.N) : d ⟪⟪k, s⟫, 0⟫ = ∅
  succ_one {k s n : 𝔐.N} : znth s (k + 1 + n) = 1 →
    d ⟪⟪k, s⟫, n + 1⟫ = d ⟪⟪k, s⟫, n⟫ ⁀' π₁ n
  succ_ne {k s n : 𝔐.N} : znth s (k + 1 + n) ≠ 1 → d ⟪⟪k, s⟫, n + 1⟫ = d ⟪⟪k, s⟫, n⟫

private lemma exists_decodes : ∃ d : 𝔐.N → 𝔐.N, Decodes d := by
  classical
  obtain ⟨d, hd, h0, hS⟩ := exists_rec₂ (𝔐 := 𝔐) (fun _ ↦ ∅)
    (g := fun p n r ↦ if znth (π₂ p) (π₁ p + 1 + n) = 1 then r ⁀' π₁ n else r)
  refine ⟨d, hd, fun k s ↦ h0 _, fun {k s n} h ↦ ?_, fun {k s n} h ↦ ?_⟩
  · rw [hS]; simp [h]
  · rw [hS]; simp [h]

namespace Decodes

private lemma seq (hd : Decodes d) (k s n : 𝔐.N) : Seq (d ⟪⟪k, s⟫, n⟫) := by
  have := hd.mem_funs
  refine induction (P := fun n ↦ Seq (d ⟪⟪k, s⟫, n⟫)) (by rw [hd.zero]; exact seq_empty)
    (fun n ih ↦ ?_) n
  by_cases h : znth s (k + 1 + n) = 1
  · rw [hd.succ_one h]; exact ih.seqCons _
  · rwa [hd.succ_ne h]

private lemma mono (hd : Decodes d) (k s n j : 𝔐.N) : d ⟪⟪k, s⟫, n⟫ ⊆ d ⟪⟪k, s⟫, n + j⟫ := by
  have := hd.mem_funs
  refine induction (P := fun j ↦ d ⟪⟪k, s⟫, n⟫ ⊆ d ⟪⟪k, s⟫, n + j⟫) (by simp)
    (fun j ih ↦ ?_) j
  rw [← add_assoc]
  by_cases h : znth s (k + 1 + (n + j)) = 1
  · rw [hd.succ_one h]; exact subset_trans ih (Seq.subset_seqCons _ _)
  · rwa [hd.succ_ne h]

/-- Entries other than `1` contribute nothing. -/
private lemma eq_of_forall_ne (hd : Decodes d) {j : 𝔐.N}
    (h : ∀ i < j, znth s (k + 1 + (n + i)) ≠ 1) :
    d ⟪⟪k, s⟫, n + j⟫ = d ⟪⟪k, s⟫, n⟫ := by
  have := hd.mem_funs
  refine induction (P := fun i ↦ i ≤ j → d ⟪⟪k, s⟫, n + i⟫ = d ⟪⟪k, s⟫, n⟫) (by simp)
    (fun i ih hi ↦ ?_) j (by rm_definability) le_rfl
  rw [← add_assoc, hd.succ_ne (h i (succ_le_iff_lt.1 hi)), ih (le_self_add.trans hi)]

private lemma congr (hd : Decodes d) (h : ∀ i < n, znth s (k + 1 + i) = znth t (k + 1 + i)) :
    d ⟪⟪k, s⟫, n⟫ = d ⟪⟪k, t⟫, n⟫ := by
  have := hd.mem_funs
  refine induction (P := fun i ↦ i ≤ n → d ⟪⟪k, s⟫, i⟫ = d ⟪⟪k, t⟫, i⟫)
    (by simp [hd.zero]) (fun i ih hi ↦ ?_) n (by rm_definability) le_rfl
  have hi' := succ_le_iff_lt.1 hi
  by_cases h1 : znth s (k + 1 + i) = 1
  · rw [hd.succ_one h1, hd.succ_one (h i hi' ▸ h1), ih hi'.le]
  · rw [hd.succ_ne h1, hd.succ_ne (h i hi' ▸ h1), ih hi'.le]

end Decodes

/-- The binary tree that codes the sequence of trees `T₀, T₁, …`, the columns of `T`: it contains
the sequences `s` of `0`s and `1`s such that, if the first entry `1` is at the position `k`, then
the rest of `s` codes a node of `Tₖ`. -/
private def codeTree (d : 𝔐.N → 𝔐.N) (T : Set 𝔐.N) : Set 𝔐.N :=
  {s | IsBinarySeq s ∧ ∀ k < lh s, ∀ n < lh s, lh s = k + 1 + n → znth s k = 1 →
    (∀ i < k, znth s i = 0) → d ⟪⟪k, s⟫, n⟫ ∈ column T k}

private lemma codeTree_mem (hd : Decodes d) (hT : T ∈ 𝔐.sets) : codeTree d T ∈ 𝔐.sets := by
  have := hd.mem_funs
  simp only [codeTree, IsBinarySeq, mem_column]
  exact setOf_mem

private lemma lt_of_length (h : lh s = k + 1 + n) : k < lh s ∧ n < lh s := by
  rw [h]
  exact ⟨(lt_add_one k).trans_le le_self_add, by
    calc n < n + 1 := lt_add_one n
      _ ≤ n + (k + 1) := by gcongr; exact le_add_self
      _ = k + 1 + n := add_comm _ _⟩

private lemma mem_codeTree : s ∈ codeTree d T ↔ IsBinarySeq s ∧ ∀ k n, lh s = k + 1 + n →
    znth s k = 1 → (∀ i < k, znth s i = 0) → d ⟪⟪k, s⟫, n⟫ ∈ column T k :=
  and_congr_right fun _ ↦ ⟨fun h k n hl ↦ h k (lt_of_length hl).1 n (lt_of_length hl).2 hl,
    fun h k _ n _ hl ↦ h k n hl⟩

/-- Passing to an initial segment `s` of `t` shortens the decoded sequence. -/
private lemma Decodes.subset (hd : Decodes d) (hs : Seq s) (ht : Seq t) (hst : s ⊆ t)
    (hls : lh s = k + 1 + n) (hlt : lh t = k + 1 + m) :
    d ⟪⟪k, s⟫, n⟫ ⊆ d ⟪⟪k, t⟫, m⟫ := by
  obtain ⟨hl, hz⟩ := (hs.subset_iff ht).1 hst
  rw [hls, hlt] at hl
  obtain ⟨j, rfl⟩ := le_iff_exists_add.1 (le_of_add_le_add_left hl)
  rw [hd.congr (t := t) fun i hi ↦ hz _ (by rw [hls]; gcongr)]
  exact hd.mono k t n j

/-- An extension `t` of `s` with a further entry `1` at its end codes a longer sequence. -/
private lemma Decodes.lh_add_one_le (hd : Decodes d) (hs : Seq s) (ht : Seq t) (hst : s ⊆ t)
    (hls : lh s = k + 1 + n) {n' : 𝔐.N} (hlt : lh t = k + 1 + n') (hm : lh t = m + 1)
    (hsm : lh s ≤ m) (h1 : znth t m = 1) :
    lh (d ⟪⟪k, s⟫, n⟫) + 1 ≤ lh (d ⟪⟪k, t⟫, n'⟫) := by
  obtain ⟨i, rfl⟩ := le_iff_exists_add.1 hsm
  rw [hls] at hm h1
  obtain rfl : n' = n + i + 1 := by
    rw [hlt, add_assoc (k + 1) n i, add_assoc (k + 1)] at hm; exact add_left_cancel hm
  rw [hd.succ_one (by rwa [← add_assoc]), (hd.seq _ _ _).lh_seqCons,
    hd.congr (t := t) fun j hj ↦ ((hs.subset_iff ht).1 hst).2 _ (by rw [hls]; gcongr)]
  gcongr
  exact (((hd.seq _ _ _).subset_iff (hd.seq _ _ _)).1 (hd.mono k t n i)).1

private lemma isBinarySeq_of_subset (ht : IsBinarySeq t) (hs : Seq s) (hst : s ⊆ t) :
    IsBinarySeq s :=
  ⟨hs, fun i hi ↦ ((hs.subset_iff ht.1).1 hst).2 i hi ▸
    ht.2 i (hi.trans_le ((hs.subset_iff ht.1).1 hst).1)⟩

private lemma isBinaryTree_codeTree (hd : Decodes d) (hT : ∀ n, IsTree (column T n)) :
    IsBinaryTree (codeTree d T) := by
  refine ⟨⟨fun s hs ↦ hs.1.1, fun t ht s hs hst ↦ ?_⟩, fun s hs ↦ hs.1⟩
  rw [mem_codeTree] at ht ⊢
  obtain ⟨hl, hz⟩ := (hs.subset_iff ht.1.1).1 hst
  refine ⟨isBinarySeq_of_subset ht.1 hs hst, fun k n hls h1 h0 ↦ ?_⟩
  have hk := (lt_of_length hls).1
  obtain ⟨m, hm⟩ := le_iff_exists_add.1 (succ_le_iff_lt.2 (hk.trans_le hl))
  exact (hT k).mem_of_subset (ht.2 k m hm (hz k hk ▸ h1) fun i hi ↦
    hz i (hi.trans hk) ▸ h0 i hi) (hd.seq _ _ _) (hd.subset hs ht.1.1 hst hls hm)

/-- `v k` is the sequence `⟨0, …, 0, 1⟩` with `k` entries `0`. -/
private def IsMarker (v : 𝔐.N → 𝔐.N) : Prop :=
  ∀ k, IsBinarySeq (v k) ∧ lh (v k) = k + 1 ∧ (∀ i < k, znth (v k) i = 0) ∧ znth (v k) k = 1

private lemma exists_isMarker : ∃ v ∈ 𝔐.funs, IsMarker v := by
  classical
  obtain ⟨v, hv, h⟩ := exists_seq_fun (𝔐 := 𝔐) (l := fun k ↦ k + 1)
    (g := fun k i ↦ if i = k then 1 else 0)
  refine ⟨v, hv, fun k ↦ ⟨⟨(h k).1, fun i hi ↦ ?_⟩, (h k).2.1, fun i hi ↦ ?_, ?_⟩⟩
  · rw [(h k).2.2 i ((h k).2.1 ▸ hi)]; split_ifs <;> simp
  · rw [(h k).2.2 i (hi.trans (lt_add_one k)), ite_eq_right hi.ne]
  · rw [(h k).2.2 k (lt_add_one k), ite_eq_left rfl]

/-! ### From a perfect subtree to a path -/

/-- Every node of a perfect binary tree has a proper extension in the tree whose last entry is
`1`. -/
private lemma exists_extension_one (hP : IsPerfect P) (hb : ∀ s ∈ P, IsBinarySeq s) (hs : s ∈ P) :
    ∃ t ∈ P, s ⊆ t ∧ ∃ m ≥ lh s, lh t = m + 1 ∧ znth t m = 1 := by
  by_contra hne
  push Not at hne
  -- otherwise all extensions of `s` in `P` continue with zeros only, so they are compatible
  have h0 (t : 𝔐.N) (ht : t ∈ P) (hst : s ⊆ t) (i : 𝔐.N) (hi : lh s ≤ i) (hit : i < lh t) :
      znth t i = 0 := by
    have hts := hP.1.seq ht
    have hi' : i + 1 ≤ lh t := succ_le_iff_lt.2 hit
    have hr := hts.restr hi'
    have hsr : s ⊆ t ↾ under (i + 1) := ((hP.1.seq hs).subset_iff hr).2
      ⟨by rw [hts.restr_lh hi']; exact hi.trans le_self_add, fun j hj ↦ by
        rw [hts.znth_restr hi' (hj.trans_le (hi.trans le_self_add))]
        exact (((hP.1.seq hs).subset_iff hts).1 hst).2 j hj⟩
    have := hne _ (hP.1.mem_of_subset ht hr (restr_subset_self _ _)) hsr i hi (hts.restr_lh hi')
    rw [hts.znth_restr hi' (lt_add_one i)] at this
    exact ((hb t ht).2 i hit).resolve_right this
  obtain ⟨t₁, h₁, t₂, h₂, hs₁, hs₂, hn₁, hn₂⟩ := hP.2 s hs
  have hcomp {t t' : 𝔐.N} (ht : t ∈ P) (ht' : t' ∈ P) (hst : s ⊆ t) (hst' : s ⊆ t')
      (hl : lh t ≤ lh t') : t ⊆ t' := by
    refine ((hP.1.seq ht).subset_iff (hP.1.seq ht')).2 ⟨hl, fun i hi ↦ ?_⟩
    rcases lt_or_ge i (lh s) with his | his
    · rw [← (((hP.1.seq hs).subset_iff (hP.1.seq ht)).1 hst).2 i his,
        (((hP.1.seq hs).subset_iff (hP.1.seq ht')).1 hst').2 i his]
    · rw [h0 t ht hst i his hi, h0 t' ht' hst' i his (hi.trans_le hl)]
  rcases le_total (lh t₁) (lh t₂) with hl | hl
  · exact hn₁ (hcomp h₁ h₂ hs₁ hs₂ hl)
  · exact hn₂ (hcomp h₂ h₁ hs₂ hs₁ hl)

/-- A chain `t 0 ⊆ t 1 ⊆ ⋯` of nodes of a tree with `j ≤ lh (t j)` gives a path through the
tree. -/
private lemma exists_isFunPath_of_chain {t : 𝔐.N → 𝔐.N} (ht : t ∈ 𝔐.funs) (hT : IsTree T)
    (hmem : ∀ j, t j ∈ T) (hsub : ∀ j, t j ⊆ t (j + 1)) (hl : ∀ j, j ≤ lh (t j)) :
    ∃ f ∈ 𝔐.funs, IsFunPath T f := by
  have hmono (i j : 𝔐.N) : t i ⊆ t (i + j) := by
    refine induction (P := fun j ↦ t i ⊆ t (i + j)) (by simp) (fun j ih ↦ ?_) j
    rw [← add_assoc]
    exact subset_trans ih (hsub _)
  refine ⟨fun i ↦ znth (t (i + 1)) i, fun_mem, fun n ↦ ?_⟩
  have hs := hT.seq (hmem n)
  refine ⟨t n ↾ under n, hT.mem_of_subset (hmem n) (hs.restr (hl n)) (restr_subset_self _ _),
    hs.restr_lh (hl n), fun i hi ↦ ?_⟩
  rw [hs.znth_restr (hl n) hi]
  obtain ⟨j, rfl⟩ := le_iff_exists_add.1 (succ_le_iff_lt.2 hi)
  exact ((((hT.seq (hmem _)).subset_iff hs).1 (hmono (i + 1) j)).2 i
    ((lt_add_one i).trans_le (hl _))).symm

/-- If a perfect subtree `P` of the binary tree contains `v k = ⟨0, …, 0, 1⟩`, with `k` entries `0`,
then `Tₖ` has a path. Starting at `v k`, go from each node of `P` to an extension in `P` with a
further `1` at its end. The sequences that these nodes code are nodes of `Tₖ`, each a proper
extension of the one before, so they give a path. -/
private lemma exists_isFunPath_of_isPerfect (hd : Decodes d) {v : 𝔐.N → 𝔐.N} (hv : IsMarker v)
    (hT : IsTree (column T k)) (hPs : P ∈ 𝔐.sets) (hP : IsPerfect P) (hPT : P ⊆ codeTree d T)
    (hk : v k ∈ P) : ∃ f ∈ 𝔐.funs, IsFunPath (column T k) f := by
  have := hd.mem_funs
  have hsq : ∀ s ∈ P, Seq s := fun s hs ↦ hP.1.seq hs
  -- `h` maps each node of `P` to an extension in `P` with a further entry `1` at its end
  obtain ⟨h, hh, hhs⟩ := exists_fun_of_sigma01 (𝔐 := 𝔐) (R := fun s t ↦ s ∈ P →
      t ∈ P ∧ s ⊆ t ∧ ∃ m < lh t, lh s ≤ m ∧ lh t = m + 1 ∧ znth t m = 1) fun s ↦ by
    by_cases hs : s ∈ P
    · obtain ⟨t, ht, hst, m, hm, hl, h1⟩ :=
        exists_extension_one hP (fun s hs ↦ (hPT hs).1) hs
      exact ⟨t, fun _ ↦ ⟨ht, hst, m, hl ▸ lt_add_one m, hm, hl, h1⟩⟩
    · exact ⟨0, fun h ↦ absurd h hs⟩
  -- `u 0 = v k`, and `u (j + 1) = h (u j)`
  obtain ⟨u, hu, hu0, huS⟩ := primrec (v k) (g := fun _ s ↦ h s)
  have huP (j : 𝔐.N) : u j ∈ P := by
    refine induction (P := fun j ↦ u j ∈ P) (hu0 ▸ hk) (fun j ih ↦ ?_) j
    rw [huS]; exact (hhs _ ih).1
  have huk (j : 𝔐.N) : v k ⊆ u j := by
    refine induction (P := fun j ↦ v k ⊆ u j) (by rw [hu0]) (fun j ih ↦ ?_) j
    rw [huS]; exact subset_trans ih (hhs _ (huP j)).2.1
  have hul (j : 𝔐.N) : lh (u j) = k + 1 + (lh (u j) - (k + 1)) := by
    refine (add_tsub_self_of_le ?_).symm
    rw [← (hv k).2.1]
    exact (((hv k).1.1.subset_iff (hsq _ (huP j))).1 (huk j)).1
  have huz (j i : 𝔐.N) (hi : i < k + 1) : znth (u j) i = znth (v k) i :=
    ((((hv k).1.1.subset_iff (hsq _ (huP j))).1 (huk j)).2 i ((hv k).2.1.symm ▸ hi)).symm
  refine exists_isFunPath_of_chain (t := fun j ↦ d ⟪⟪k, u j⟫, lh (u j) - (k + 1)⟫) fun_mem hT
    (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
  · exact (mem_codeTree.1 (hPT (huP j))).2 k _ (hul j)
      (by rw [huz j k (lt_add_one k)]; exact (hv k).2.2.2)
      fun i hi ↦ by rw [huz j i (hi.trans (lt_add_one k))]; exact (hv k).2.2.1 i hi
  · exact hd.subset (hsq _ (huP j)) (hsq _ (huP _)) (huS j ▸ (hhs _ (huP j)).2.1) (hul j) (hul _)
  · refine induction (P := fun j ↦ j ≤ lh (d ⟪⟪k, u j⟫, lh (u j) - (k + 1)⟫)) (by simp)
      (fun j ih ↦ ?_) j
    obtain ⟨-, hsub, m, -, hm, hl, h1⟩ := hhs _ (huP j)
    rw [← huS] at hsub hl h1
    exact (add_le_add_left ih 1).trans
      (hd.lh_add_one_le (hsq _ (huP j)) (hsq _ (huP _)) hsub (hul j) (hul _) hl hm h1)

/-! ### From a path to a perfect subtree -/

/-- The sequences of `0`s and `1`s that code the number `k` and an initial segment of `f`, together
with the sequences `⟨0, …, 0⟩` with at most `k` entries. -/
private def pathTree (d : 𝔐.N → 𝔐.N) (f : 𝔐.N → 𝔐.N) (k : 𝔐.N) : Set 𝔐.N :=
  {s | IsBinarySeq s ∧ (∀ i < lh s, i < k → znth s i = 0) ∧ (k < lh s → znth s k = 1) ∧
    ∀ n < lh s, lh s = k + 1 + n → ∀ j < lh (d ⟪⟪k, s⟫, n⟫), znth (d ⟪⟪k, s⟫, n⟫) j = f j}

private lemma pathTree_mem (hd : Decodes d) (hf : f ∈ 𝔐.funs) : pathTree d f k ∈ 𝔐.sets := by
  have := hd.mem_funs
  simp only [pathTree, IsBinarySeq]
  exact setOf_mem

private lemma isTree_pathTree (hd : Decodes d) : IsTree (pathTree d f k) := by
  refine ⟨fun s hs ↦ hs.1.1, fun t ⟨htb, ht0, ht1, htf⟩ s hs hst ↦ ?_⟩
  obtain ⟨hl, hz⟩ := (hs.subset_iff htb.1).1 hst
  refine ⟨isBinarySeq_of_subset htb hs hst, fun i hi hik ↦ hz i hi ▸ ht0 i (hi.trans_le hl) hik,
    fun hk ↦ hz k hk ▸ ht1 (hk.trans_le hl), fun n _ hls j hj ↦ ?_⟩
  obtain ⟨m, hm⟩ := le_iff_exists_add.1 (succ_le_iff_lt.2 ((lt_of_length hls).1.trans_le hl))
  have hsub := ((hd.seq k s n).subset_iff (hd.seq k t m)).1 (hd.subset hs htb.1 hst hls hm)
  rw [hsub.2 j hj]
  exact htf m (lt_of_length hm).2 hm j (hj.trans_le hsub.1)

private lemma marker_mem_pathTree (hd : Decodes d) {v : 𝔐.N → 𝔐.N} (hv : IsMarker v) :
    v k ∈ pathTree d f k := by
  obtain ⟨hb, hl, h0, h1⟩ := hv k
  refine ⟨hb, fun i _ hi ↦ h0 i hi, fun _ ↦ h1, fun n _ hn j hj ↦ ?_⟩
  obtain rfl : n = 0 := by rw [hl] at hn; simpa using hn.symm
  rw [hd.zero] at hj
  exact absurd hj (by simp)

/-- If `f` is a path through `Tₖ`, then `pathTree d f k` is a subtree of the binary tree that codes
`T₀, T₁, …`. -/
private lemma pathTree_subset (hd : Decodes d) (hT : IsTree (column T k))
    (hf : IsFunPath (column T k) f) : pathTree d f k ⊆ codeTree d T := by
  rintro s ⟨hb, h0, h1, hsf⟩
  refine mem_codeTree.2 ⟨hb, fun k' n hl hk' h0' ↦ ?_⟩
  have hlt := (lt_of_length hl).1
  obtain rfl : k' = k := by
    rcases lt_trichotomy k' k with h | h | h
    · exact absurd (hk'.symm.trans (h0 k' hlt h)) (by simp)
    · exact h
    · exact absurd ((h1 (h.trans hlt)).symm.trans (h0' k h)) (by simp)
  obtain ⟨t, ht, htl, hz⟩ := hf (lh (d ⟪⟪k', s⟫, n⟫))
  rwa [(hd.seq _ _ _).ext_znth (hT.seq ht) htl.symm fun j hj ↦
    (hsf n (lt_of_length hl).2 hl j hj).trans (hz j hj).symm]

/-- `pathTree d f k` is perfect.

Let `s` be a node of length `k + 1 + n` that codes `k` and `⟨f 0, …, f (l - 1)⟩`. The number
`m = ⟪f l, n⟫` satisfies `m ≥ n`, so the position `k + 1 + m` is beyond the end of `s`. Extend `s`
by zeros up to this position, and put `0` or `1` there. With `0`, the extension codes the same as
`s`. With `1`, it codes `k` and `⟨f 0, …, f l⟩`, since `π₁ m = f l`. So both extensions are in the
tree, and they are incompatible.

A node of length at most `k` consists of zeros, so it has the extension `v k = ⟨0, …, 0, 1⟩`, of
length `k + 1`, to which the argument applies. -/
private lemma isPerfect_pathTree (hd : Decodes d) {v : 𝔐.N → 𝔐.N} (hv : IsMarker v) :
    IsPerfect (pathTree d f k) := by
  classical
  refine ⟨isTree_pathTree hd, ?_⟩
  -- it suffices to extend the nodes of length at least `k + 1`: the others extend to `v k`
  suffices key : ∀ s ∈ pathTree d f k, k < lh s → ∃ t₁ ∈ pathTree d f k, ∃ t₂ ∈ pathTree d f k,
      s ⊆ t₁ ∧ s ⊆ t₂ ∧ ¬t₁ ⊆ t₂ ∧ ¬t₂ ⊆ t₁ by
    intro s hs
    rcases lt_or_ge k (lh s) with hk | hk
    · exact key s hs hk
    · obtain ⟨hb, hl, h0, h1⟩ := hv k
      have hsv : s ⊆ v k := (hs.1.1.subset_iff hb.1).2 ⟨hl ▸ hk.trans le_self_add, fun i hi ↦
        (hs.2.1 i hi (hi.trans_le hk)).trans (h0 i (hi.trans_le hk)).symm⟩
      obtain ⟨t₁, h₁, t₂, h₂, hs₁, hs₂, h⟩ :=
        key (v k) (marker_mem_pathTree hd hv) (hl ▸ lt_add_one k)
      exact ⟨t₁, h₁, t₂, h₂, subset_trans hsv hs₁, subset_trans hsv hs₂, h⟩
  rintro s ⟨hb, h0, h1, hsf⟩ hk
  obtain ⟨n, hl⟩ := le_iff_exists_add.1 (succ_le_iff_lt.2 hk)
  set l := lh (d ⟪⟪k, s⟫, n⟫) with hldef
  set m := ⟪f l, n⟫ with hmdef
  have hnm : n ≤ m := le_pair_right _ _
  -- `t b` is `s`, followed by zeros up to the position `k + 1 + m`, where its entry is `b`
  have hex (b : 𝔐.N) (hb01 : b = 0 ∨ b = 1) : ∃ t, IsBinarySeq t ∧ lh t = k + 1 + m + 1 ∧
      (∀ i < lh s, znth t i = znth s i) ∧ (∀ i < k + 1 + m, lh s ≤ i → znth t i = 0) ∧
        znth t (k + 1 + m) = b := by
    obtain ⟨t, ht, htl, hz⟩ := exists_seq (𝔐 := 𝔐)
      (f := fun i ↦ if i < lh s then znth s i else if i = k + 1 + m then b else 0) (k + 1 + m + 1)
    have hls : lh s ≤ k + 1 + m := by rw [hl]; gcongr
    refine ⟨t, ⟨ht, fun i hi ↦ ?_⟩, htl, fun i hi ↦ ?_, fun i hi hi' ↦ ?_, ?_⟩
    · rw [hz i (htl ▸ hi)]
      split_ifs with h h'
      exacts [hb.2 i h, hb01, .inl rfl]
    · rw [hz i (hi.trans_le (hls.trans le_self_add)), ite_eq_left hi]
    · rw [hz i (hi.trans (lt_add_one _)), ite_eq_right hi'.not_gt, ite_eq_right hi.ne]
    · rw [hz _ (lt_add_one _), ite_eq_right hls.not_gt, ite_eq_left rfl]
  -- both sequences are in the tree
  have hmem {b t : 𝔐.N} (htb : IsBinarySeq t) (htl : lh t = k + 1 + m + 1)
      (hts : ∀ i < lh s, znth t i = znth s i)
      (ht0 : ∀ i < k + 1 + m, lh s ≤ i → znth t i = 0) (hb : znth t (k + 1 + m) = b) :
      t ∈ pathTree d f k := by
    have hkt (i : 𝔐.N) (hi : i < k + 1) : znth t i = znth s i :=
      hts i (hi.trans_le (succ_le_iff_lt.2 hk))
    refine ⟨htb, fun i _ hi ↦ ?_, fun _ ↦ ?_, fun n' _ hn' j hj ↦ ?_⟩
    · rw [hkt i (hi.trans (lt_add_one k))]; exact h0 i (hi.trans hk) hi
    · rw [hkt k (lt_add_one k)]; exact h1 hk
    · obtain rfl : n' = m + 1 := by
        rw [htl, add_assoc (k + 1)] at hn'; exact (add_left_cancel hn').symm
      have hdm : d ⟪⟪k, t⟫, m⟫ = d ⟪⟪k, s⟫, n⟫ := by
        obtain ⟨i, hi⟩ := le_iff_exists_add.1 hnm
        rw [hi, hd.eq_of_forall_ne fun i' hi' ↦ ?_,
          hd.congr fun i' hi' ↦ hts _ (by rw [hl]; gcongr)]
        rw [ht0 _ (by rw [hi]; gcongr) (by rw [hl]; gcongr; exact le_self_add)]
        simp
      by_cases hb1 : znth t (k + 1 + m) = 1
      · rw [hd.succ_one hb1, hdm] at hj ⊢
        rw [(hd.seq _ _ _).lh_seqCons] at hj
        rcases (lt_succ_iff_le.1 hj).lt_or_eq with hj | rfl
        · rw [(hd.seq _ _ _).znth_seqCons_of_lt hj]
          exact hsf n (lt_of_length hl).2 hl j hj
        · rw [(hd.seq _ _ _).znth_seqCons_lh, hmdef, pi₁_pair]
      · rw [hd.succ_ne hb1, hdm] at hj ⊢
        exact hsf n (lt_of_length hl).2 hl j hj
  obtain ⟨t₁, hb₁, hl₁, hs₁, h0₁, he₁⟩ := hex 0 (.inl rfl)
  obtain ⟨t₂, hb₂, hl₂, hs₂, h0₂, he₂⟩ := hex 1 (.inr rfl)
  have hle : lh s ≤ k + 1 + m + 1 := by rw [hl]; exact (add_le_add_right hnm _).trans le_self_add
  refine ⟨t₁, hmem hb₁ hl₁ hs₁ h0₁ he₁, t₂, hmem hb₂ hl₂ hs₂ h0₂ he₂,
    (hb.1.subset_iff hb₁.1).2 ⟨hl₁ ▸ hle, fun i hi ↦ (hs₁ i hi).symm⟩,
    (hb.1.subset_iff hb₂.1).2 ⟨hl₂ ▸ hle, fun i hi ↦ (hs₂ i hi).symm⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := ((hb₁.1.subset_iff hb₂.1).1 h).2 (k + 1 + m) (hl₁ ▸ lt_add_one _)
    rw [he₁, he₂] at this; exact absurd this (by simp)
  · have := ((hb₂.1.subset_iff hb₁.1).1 h).2 (k + 1 + m) (hl₂ ▸ lt_add_one _)
    rw [he₁, he₂] at this; exact absurd this (by simp)

/-! ### The equivalence -/

/-- If every binary tree has a perfect kernel, then for every sequence of trees `T₀, T₁, …`, the set
of all `k` for which `Tₖ` has a path exists. It consists of all `k` for which `⟨0, …, 0, 1⟩`, with
`k` entries `0`, is in the perfect kernel of the binary tree that codes the sequence. -/
theorem treesWithPath_of_binaryPerfectKernel (h : BinaryPerfectKernel 𝔐) : TreesWithPath 𝔐 := by
  intro T hT hTt
  obtain ⟨d, hd⟩ := exists_decodes (𝔐 := 𝔐)
  obtain ⟨v, hv, hvm⟩ := exists_isMarker (𝔐 := 𝔐)
  have hK := h _ (codeTree_mem hd hT) (isBinaryTree_codeTree hd hTt)
  have hX : {k | v k ∈ perfectKernel (codeTree d T)} ∈ 𝔐.sets := setOf_mem
  convert hX using 1
  ext k
  constructor
  · rintro ⟨f, hf, hfT⟩
    exact ⟨_, pathTree_mem hd hf, isPerfect_pathTree hd hvm, pathTree_subset hd (hTt k) hfT,
      marker_mem_pathTree hd hvm⟩
  · rintro ⟨P, hPs, hP, hPT, hk⟩
    exact exists_isFunPath_of_isPerfect hd hvm (hTt k) hPs hP hPT hk

/-- **Perfect kernels and `Π¹₁` comprehension** ([Simpson2009], Theorem VI.1.3, 1 ↔ 2): over `RCA₀`,
every tree has a perfect kernel iff `Π¹₁` comprehension holds. -/
theorem perfectKernel_iff_pi11CA₀ : PerfectKernel 𝔐 ↔ Pi11CA₀ 𝔐 :=
  ⟨fun h ↦ treesWithPath_iff_pi11CA₀.1 (treesWithPath_of_binaryPerfectKernel
    fun T hT hTb ↦ h T hT hTb.1), fun _ ↦ Pi11CA₀.perfectKernel⟩

/-- **Perfect kernels of binary trees and `Π¹₁` comprehension** ([Simpson2009], Theorem VI.1.3,
1 ↔ 3): over `RCA₀`, every tree of sequences of `0`s and `1`s has a perfect kernel iff `Π¹₁`
comprehension holds. -/
theorem binaryPerfectKernel_iff_pi11CA₀ : BinaryPerfectKernel 𝔐 ↔ Pi11CA₀ 𝔐 :=
  ⟨fun h ↦ treesWithPath_iff_pi11CA₀.1 (treesWithPath_of_binaryPerfectKernel h),
    fun _ T hT hTb ↦ Pi11CA₀.perfectKernel T hT hTb.1⟩

end RCA₀

end ReverseMath
