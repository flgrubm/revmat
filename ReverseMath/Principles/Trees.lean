module

public import ReverseMath.RCA0.Functions

/-!
# Trees and their paths

Trees of finite sequences, the extendible nodes of a tree, paths through trees (as sets and as
functions), and the constructions of paths used by König's lemma and Weak König's lemma
([`Principles.KL`](##ReverseMath.Principles.KL), [`Principles.WKL`](##ReverseMath.Principles.WKL)),
Ramsey's theorem ([`Principles.RamseyACA`](##ReverseMath.Principles.RamseyACA)) and the basis
theorems of the ω-models.

## Notation

Finite sequences are coded by Foundation's hereditarily finite sets in models of `𝗜𝚺₁`
([`HFS.Seq`](##Foundation.FirstOrder.Arithmetic.HFS.Seq)); in the first-order part `𝔐.N` of a model
of `RCA₀` they are available through the instance `RCA₀.models_ISigma1`. Here `𝔐.N` is the type of
numbers and `𝔐.sets`, `𝔐.funs` are the sets and the functions of the model `𝔐`.

* `⟪i, x⟫`: the pair coding `i` and `x`.
* `Seq s`: `s` is a set of pairs `⟪i, x⟫`, one for each `i < lh s`, that is, a finite sequence.
* `lh s`: the length of `s`; `znth s i`: the `i`-th entry of `s` (`0` out of range).
* `s ⁀' x`: `s` followed by the entry `x`; `∅` is the empty sequence.
* `s ↾ under j`: the initial segment of `s` of length `j`.
* `t ⊆ s` for sequences: `t` is an initial segment of `s` (`Seq.subset_iff` in
  [`Model.Seq`](##ReverseMath.Model.Seq)); this is the order of trees.

## Main definitions

* `IsBinarySeq s`: `s` is a sequence of `0`s and `1`s (Simpson's `2^{<ℕ}`).
* `IsTree T`, `IsBinaryTree T`: a set of sequences (of binary sequences) closed under initial
  segments.
* `IsInfinite T`: `T` is unbounded, `∀ n, ∃ s ∈ T, n < s`, Simpson's "infinite" for sets.
* `IsFinitelyBranching T`: each node of `T` has boundedly many children.
* `Extendible T s`: `s` has extensions in `T` of every length.
* `IsPath T X`: the set `X` is a path through `T`: its characteristic function has every
  initial segment in `T`. `IsFunPath T f`: likewise for a function `f`, Simpson's paths.
* `IsLeftmost T s`, `leftmostPath T`: the leftmost path through the extendible nodes.
* `IsPruned T E`: every element of `E` is a node of `T` and has a child in `E`.
* `IsLeftmostNode E s`: `s` is an initial segment of the path that always takes the least child.

## Main results

* `IsBinaryTree.isInfinite_iff`: a binary tree is infinite iff it has elements of every
  length.
* `isPath_leftmostPath`: the leftmost path is a path, once leftmost extendible nodes exist
  at every length.
* `IsBinaryTree.exists_isPath`: in `ℕ`, a binary tree with nodes of every length has a path.
* `exists_isPath_of_antitone`: in `ℕ`, a decreasing sequence of binary trees with nodes of every
  length has a common path.
* `RCA₀.exists_primrecPath`, `RCA₀.exists_isFunPath`: in `RCA₀`, paths built by primitive
  recursion.
* `RCA₀.exists_leftmost_isFunPath`: if every node has a child, the leftmost path exists in `RCA₀`,
  and its range has an arithmetical definition from the set of nodes.
* `IsPruned.exists_isFunPath`: in `RCA₀`, every node of a pruned set of nodes lies on a path.

## Implementation notes

The definitions are stated for any model `V` of `𝗜𝚺₁`; for a model `𝔐` of second-order
arithmetic they are used with `V = 𝔐.N`. Paths as sets rather than functions `ℕ → 2` are the
form that suits comprehension; over `RCA₀` the two forms of Weak König's lemma are equivalent
([`Principles.TreePaths`](##ReverseMath.Principles.TreePaths)). Only the coding of sequences
differs from Simpson's.

An infinite binary tree has elements of every length, since the binary sequences of length at
most `n` are all below `2 ^ ⟪n, 1⟫` (`IsBinarySeq.lt_exp`).

## See also

* [`Principles.WKL`](##ReverseMath.Principles.WKL): Weak König's lemma.
* [`Principles.KL`](##ReverseMath.Principles.KL): König's lemma for finitely branching trees.

## References

* [Simpson2009], §I.10 and §IV.1
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

section Definitions

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `s` codes a finite sequence of `0`s and `1`s. -/
def IsBinarySeq (s : V) : Prop := Seq s ∧ ∀ i < lh s, znth s i = 0 ∨ znth s i = 1

/-- `T` is a tree: a set of finite sequences closed under initial segments (for sequences,
`t ⊆ s` says that `t` is an initial segment of `s`). -/
def IsTree (T : Set V) : Prop :=
  (∀ s ∈ T, Seq s) ∧ ∀ s ∈ T, ∀ t : V, Seq t → t ⊆ s → t ∈ T

/-- `T` is a binary tree: a tree of binary sequences. -/
def IsBinaryTree (T : Set V) : Prop := IsTree T ∧ ∀ s ∈ T, IsBinarySeq s

/-- `T` is infinite (unbounded): it has elements above every number. -/
def IsInfinite (T : Set V) : Prop := ∀ n, ∃ s ∈ T, n < s

/-- Each node of `T` has only finitely many immediate successors: their last entries are
bounded. -/
def IsFinitelyBranching (T : Set V) : Prop :=
  ∀ s ∈ T, ∃ b, ∀ x, s ⁀' x ∈ T → x < b

/-- `s` is extendible in `T`: a sequence with extensions in `T` of every length. -/
def Extendible (T : Set V) (s : V) : Prop := Seq s ∧ ∀ m, ∃ t ∈ T, s ⊆ t ∧ m ≤ lh t

/-- `X` is a path through `T`: every finite initial segment of the characteristic function of
`X` is in `T`. -/
def IsPath (T : Set V) (X : Set V) : Prop :=
  ∀ n, ∃ s ∈ T, lh s = n ∧ ∀ i < n, znth s i = 1 ↔ i ∈ X

/-- The function `f` is a path through `T`: every finite initial segment `⟨f 0, …, f (n - 1)⟩` of
`f` is in `T`. -/
def IsFunPath (T : Set V) (f : V → V) : Prop :=
  ∀ n, ∃ s ∈ T, lh s = n ∧ ∀ i < n, znth s i = f i

/-- `E` is a pruned set of nodes of `T`: every element of `E` is in `T` and has a child in `E`, that
is, an extension by one entry. So from a node in `E` one can go from child to child forever without
leaving `E`. The set `E` need not be closed under initial segments. -/
def IsPruned (T E : Set V) : Prop := (∀ t ∈ E, t ∈ T) ∧ ∀ t ∈ E, ∃ x, t ⁀' x ∈ E

/-- `s` is a node on the leftmost function path through the set `E` of sequences, the path that
always takes the least child: for each `i < lh s`, the initial segment `t` of `s` of length `i` is
in `E`, and the next entry of `s` is the least `x` with `t ⁀' x ∈ E`. The condition is arithmetical
in `E`. -/
def IsLeftmostNode (E : Set V) (s : V) : Prop :=
  Seq s ∧ ∀ i < lh s, ∃ t ∈ E, Seq t ∧ lh t = i ∧ t ⁀' znth s i ⊆ s ∧ t ⁀' znth s i ∈ E ∧
    ∀ y < znth s i, t ⁀' y ∉ E

/-- The entries of `s` are the bits of `X`: `s` is an initial segment of the characteristic
function of `X`. -/
def AgreesWith (s : V) (X : Set V) : Prop := ∀ i < lh s, znth s i = 1 ↔ i ∈ X

end Definitions

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {T E : Set V} {s t : V}

/-! ### Trees -/

namespace IsTree

/-- The elements of a tree are sequences. -/
lemma seq (hT : IsTree T) (hs : s ∈ T) : Seq s := hT.1 s hs

/-- A tree is closed under initial segments. -/
lemma mem_of_subset (hT : IsTree T) (hs : s ∈ T) (ht : Seq t) (hts : t ⊆ s) : t ∈ T :=
  hT.2 s hs t ht hts

end IsTree

/-! ### Binary trees -/

/-- Binary sequences of length at most `n` are bounded, by `2 ^ ⟪n, 1⟫`: their elements are
pairs `⟪i, b⟫` with `i < n` and `b ≤ 1`. -/
lemma IsBinarySeq.lt_exp {s n : V} (hs : IsBinarySeq s) (hn : lh s ≤ n) :
    s < Exp.exp ⟪n, 1⟫ := by
  refine lt_exp_iff.2 fun u hu ↦ ?_
  rw [← pair_unpair u] at hu ⊢
  obtain ⟨hi, hx⟩ := hs.1.pair_mem_iff.1 hu
  calc ⟪π₁ u, π₂ u⟫ ≤ ⟪π₁ u, 1⟫ :=
        pair_le_pair_right _ (by rcases hs.2 _ hi with h | h <;> simp [hx, h])
    _ < ⟪n, 1⟫ := pair_lt_pair_left (hi.trans_le hn) 1

namespace IsBinaryTree

/-- The elements of a binary tree are binary sequences. -/
lemma isBinarySeq (hT : IsBinaryTree T) (hs : s ∈ T) : IsBinarySeq s := hT.2 s hs

/-- The elements of a binary tree are sequences. -/
lemma seq (hT : IsBinaryTree T) (hs : s ∈ T) : Seq s := (hT.2 s hs).1

/-- A binary tree is closed under initial segments. -/
lemma mem_of_subset (hT : IsBinaryTree T) (hs : s ∈ T) (ht : Seq t) (hts : t ⊆ s) : t ∈ T :=
  hT.1.mem_of_subset hs ht hts

/-- An infinite binary tree has elements of every length. -/
lemma exists_le_lh (hT : IsBinaryTree T) (hinf : IsInfinite T) (n : V) :
    ∃ s ∈ T, n ≤ lh s := by
  obtain ⟨s, hs, hlt⟩ := hinf (Exp.exp ⟪n, 1⟫)
  refine ⟨s, hs, not_lt.1 fun h ↦ ?_⟩
  exact _root_.lt_asymm hlt ((hT.isBinarySeq hs).lt_exp h.le)

/-- A binary tree is infinite iff it has elements of every length. -/
theorem isInfinite_iff (hT : IsBinaryTree T) :
    IsInfinite T ↔ ∀ n, ∃ s ∈ T, lh s = n := by
  constructor
  · intro hinf n
    obtain ⟨s, hs, hn⟩ := hT.exists_le_lh hinf n
    have hseq := hT.seq hs
    exact ⟨s ↾ under n, hT.mem_of_subset hs (hseq.restr hn) (restr_subset_self _ _),
      hseq.restr_lh hn⟩
  · intro h n
    obtain ⟨s, hs, hl⟩ := h (n + 1)
    refine ⟨s, hs, ?_⟩
    have hmem : ⟪n, znth s n⟫ ∈ s := (hT.seq hs).pair_mem_iff.2 ⟨hl ▸ lt_add_one n, rfl⟩
    exact lt_of_le_of_lt (le_pair_left _ _) (lt_of_mem hmem)

end IsBinaryTree

/-! ### Paths -/

/-- A path through `E` is a path through every tree `T` containing `E`. -/
lemma IsPath.mono {X : Set V} (h : IsPath E X) (hET : E ⊆ T) : IsPath T X :=
  fun n ↦ (h n).imp fun _ hs ↦ ⟨hET hs.1, hs.2⟩

/-- A function path through `E` is a function path through every tree `T` containing `E`. -/
lemma IsFunPath.mono {f : V → V} (h : IsFunPath E f) (hET : E ⊆ T) : IsFunPath T f :=
  fun n ↦ (h n).imp fun _ hs ↦ ⟨hET hs.1, hs.2⟩

/-- A tree with a function path contains the empty sequence. -/
lemma IsFunPath.empty_mem {f : V → V} (h : IsFunPath T f) (hT : IsTree T) : ∅ ∈ T :=
  have ⟨t, ht, _⟩ := h 0
  hT.mem_of_subset ht seq_empty (empty_subset t)

/-- If `s` is the initial segment `⟨f 0, …, f (n - 1)⟩` of `f`, then `s` followed by `f n` is the
initial segment of length `n + 1`. -/
lemma znth_seqCons_eq_of_forall {f : V → V} (hs : Seq s) (hf : ∀ i < lh s, znth s i = f i) :
    ∀ i < lh (s ⁀' f (lh s)), znth (s ⁀' f (lh s)) i = f i := fun i hi ↦ by
  rw [hs.lh_seqCons, lt_succ_iff_le] at hi
  rcases hi.eq_or_lt with rfl | hi
  · rw [hs.znth_seqCons_lh]
  · rw [hs.znth_seqCons_of_lt hi, hf i hi]

/-- If `s` is the initial segment `⟨f 0, …, f (n - 1)⟩` of a function path `f` through a tree, then
`s` followed by `f n` is in the tree. -/
lemma IsFunPath.seqCons_mem {f : V → V} (h : IsFunPath T f) (hT : IsTree T) (hs : Seq s)
    (hf : ∀ i < lh s, znth s i = f i) : s ⁀' f (lh s) ∈ T := by
  obtain ⟨t, ht, hl, htf⟩ := h (lh s + 1)
  rwa [(hs.seqCons _).ext_znth (hT.seq ht) (by rw [hs.lh_seqCons, hl]) fun i hi ↦
    (znth_seqCons_eq_of_forall hs hf i hi).trans (htf i (by rwa [hs.lh_seqCons] at hi)).symm]

/-- A path `X` through `T` has, for every length `n`, an initial segment in `T` of length `n`
that agrees with `X`. -/
lemma IsPath.exists_agreesWith {X : Set V} (h : IsPath T X) (n : V) :
    ∃ s ∈ T, lh s = n ∧ AgreesWith s X := by
  obtain ⟨s, hs, hl, hX⟩ := h n
  exact ⟨s, hs, hl, fun i hi ↦ hX i (hl ▸ hi)⟩

/-- Binary sequences agreeing with the same set have the same entries. -/
lemma AgreesWith.znth_eq {i : V} {X : Set V} (hs : IsBinarySeq s) (ht : IsBinarySeq t)
    (hsX : AgreesWith s X) (htX : AgreesWith t X) (his : i < lh s) (hit : i < lh t) :
    znth s i = znth t i := by
  have key : znth s i = 1 ↔ znth t i = 1 := (hsX i his).trans (htX i hit).symm
  rcases hs.2 i his with h | h <;> rcases ht.2 i hit with h' | h' <;> simp_all

/-- Binary sequences agreeing with the same set are initial segments of each other. -/
lemma AgreesWith.subset {X : Set V} (hs : IsBinarySeq s) (ht : IsBinarySeq t)
    (hsX : AgreesWith s X) (htX : AgreesWith t X) (hl : lh s ≤ lh t) : s ⊆ t :=
  (hs.1.subset_iff ht.1).2 ⟨hl, fun _ hi ↦ hsX.znth_eq hs ht htX hi (hi.trans_le hl)⟩

/-! ### Extendible nodes and the leftmost path -/

/-- Extendible nodes of a tree are in the tree. -/
lemma Extendible.mem (hT : IsTree T) (h : Extendible T s) : s ∈ T := by
  obtain ⟨t, ht, hst, -⟩ := h.2 0
  exact hT.mem_of_subset ht h.1 hst

/-- Initial segments of extendible nodes are extendible. -/
lemma Extendible.mono (h : Extendible T s) (ht : Seq t) (hts : t ⊆ s) : Extendible T t :=
  ⟨ht, fun m ↦ let ⟨u, hu, hsu, hm⟩ := h.2 m; ⟨u, hu, subset_trans hts hsu, hm⟩⟩

/-- The root of an infinite binary tree is extendible. -/
lemma IsBinaryTree.extendible_empty (hT : IsBinaryTree T) (hinf : IsInfinite T) :
    Extendible T ∅ :=
  ⟨seq_empty, fun m ↦ let ⟨t, ht, hm⟩ := hT.exists_le_lh hinf m; ⟨t, ht, empty_subset t, hm⟩⟩

private lemma not_extendible_iff (hs : Seq s) :
    ¬Extendible T s ↔ ∃ m, ∀ t ∈ T, s ⊆ t → lh t < m := by
  simp [Extendible, hs]

/-- An extendible node of a binary tree has an extendible child. -/
lemma Extendible.seqCons (hT : IsBinaryTree T) (h : Extendible T s) :
    Extendible T (s ⁀' 0) ∨ Extendible T (s ⁀' 1) := by
  by_contra hc
  rw [not_or, not_extendible_iff (h.1.seqCons 0), not_extendible_iff (h.1.seqCons 1)] at hc
  obtain ⟨⟨m₀, h₀⟩, ⟨m₁, h₁⟩⟩ := hc
  obtain ⟨t, ht, hst, hm⟩ := h.2 (m₀ + m₁ + lh s + 1)
  have hl : lh s < lh t := lt_of_lt_of_le (le_add_self.trans_lt (lt_add_one _)) hm
  have hsub := (hT.seq ht).seqCons_znth_subset hst hl
  rcases (hT.isBinarySeq ht).2 _ hl with hb | hb <;> rw [hb] at hsub
  · exact absurd (h₀ t ht hsub)
      (not_lt.2 (le_trans (le_self_add.trans (le_self_add.trans le_self_add)) hm))
  · exact absurd (h₁ t ht hsub)
      (not_lt.2 (le_trans (le_add_self.trans (le_self_add.trans le_self_add)) hm))

/-- `s` is leftmost in `T`: it turns right (has entry `1`) only where turning left would leave
the extendible nodes. -/
def IsLeftmost (T : Set V) (s : V) : Prop :=
  ∀ t : V, Seq t → t ⊆ s → lh t < lh s → znth s (lh t) = 1 → ¬Extendible T (t ⁀' 0)

/-- The leftmost path through the extendible nodes of `T`: `i` is in it iff the leftmost
extendible node of length `i + 1` ends with `1`. -/
def leftmostPath (T : Set V) : Set V :=
  {i | ∃ s, Extendible T s ∧ lh s = i + 1 ∧ IsLeftmost T s ∧ znth s i = 1}

/-- The root is leftmost. -/
lemma isLeftmost_empty : IsLeftmost T ∅ := by
  intro t _ _ h
  rw [lh_empty] at h
  exact absurd h (not_neg _)

/-- Initial segments of leftmost nodes are leftmost. -/
lemma IsLeftmost.mono (h : IsLeftmost T s) (hs : Seq s) (ht : Seq t) (hts : t ⊆ s) :
    IsLeftmost T t := by
  intro u hu hut hl h1
  have hts' := (ht.subset_iff hs).1 hts
  exact h u hu (subset_trans hut hts) (lt_of_lt_of_le hl hts'.1) (by rwa [← hts'.2 _ hl])

/-- Extending a leftmost node by `0`, or by `1` when its `0`-child is not extendible, gives a
leftmost node. -/
lemma IsLeftmost.seqCons (h : IsLeftmost T s) (hs : Seq s) {b : V}
    (hb : b = 1 → ¬Extendible T (s ⁀' 0)) : IsLeftmost T (s ⁀' b) := by
  intro u hu hus hl h1
  have hus' := (hu.subset_iff (hs.seqCons b)).1 hus
  rw [hs.lh_seqCons] at hl
  have hsub : lh u ≤ lh s → u ⊆ s := fun hle ↦ (hu.subset_iff hs).2
    ⟨hle, fun i hi ↦ (hus'.2 i hi).trans (hs.znth_seqCons_of_lt (hi.trans_le hle))⟩
  rcases lt_or_eq_of_le (lt_succ_iff_le.1 hl) with hl | he
  · exact h u hu (hsub hl.le) hl (by rwa [hs.znth_seqCons_of_lt hl] at h1)
  · have hu_eq : u = s := hu.eq_of_eq_of_subset hs he (hsub he.le)
    subst hu_eq
    exact hb (by rwa [hs.znth_seqCons_lh] at h1)

/-- A leftmost extendible node has a leftmost extendible child. -/
lemma exists_leftmost_succ (hT : IsBinaryTree T) (h : Extendible T s) (hl : IsLeftmost T s) :
    ∃ s', Extendible T s' ∧ lh s' = lh s + 1 ∧ IsLeftmost T s' := by
  by_cases h₀ : Extendible T (s ⁀' 0)
  · exact ⟨s ⁀' 0, h₀, h.1.lh_seqCons 0,
      hl.seqCons h.1 fun e ↦ absurd e (by simp)⟩
  · exact ⟨s ⁀' 1, (h.seqCons hT).resolve_left h₀, h.1.lh_seqCons 1,
      hl.seqCons h.1 fun _ ↦ h₀⟩

private lemma isLeftmost_eq_aux (hs : Extendible T s) (ht : IsLeftmost T t) (htseq : Seq t)
    {j : V} (hj : j < lh s) (hjt : j < lh t) (heq : s ↾ under j = t ↾ under j)
    (h₀ : znth s j = 0) (h₁ : znth t j = 1) : False := by
  have hjt' : j ≤ lh t := hjt.le
  refine ht (t ↾ under j) (htseq.restr hjt') (restr_subset_self _ _)
    (by rwa [htseq.restr_lh hjt']) (by rwa [htseq.restr_lh hjt']) ?_
  rw [← heq, ← h₀, ← hs.1.restr_succ hj]
  exact hs.mono (hs.1.restr (succ_le_iff_lt.2 hj)) (restr_subset_self _ _)

/-- There is at most one leftmost extendible node of each length: two of them first differ at a
least position `j`, where the one with entry `1` should have turned left. -/
lemma IsLeftmost.eq (hT : IsBinaryTree T) (hs : Extendible T s) (hsl : IsLeftmost T s)
    (ht : Extendible T t) (htl : IsLeftmost T t) (hl : lh s = lh t) : s = t := by
  by_contra hne
  have hex : ∃ j, j < lh s ∧ znth s j ≠ znth t j := by
    by_contra hc
    push Not at hc
    exact hne (hs.1.ext_znth ht.1 hl hc)
  obtain ⟨j, hj, hmin⟩ := hex
  obtain ⟨j, ⟨hj, hne⟩, hmin⟩ :=
    InductionOnHierarchy.least_number 𝚺 1 (P := fun j ↦ j < lh s ∧ znth s j ≠ znth t j)
      (by definability) ⟨hj, hmin⟩
  have hjt : j < lh t := hl ▸ hj
  have heq : s ↾ under j = t ↾ under j := by
    refine (hs.1.restr hj.le).ext_znth (ht.1.restr hjt.le)
      (by rw [hs.1.restr_lh hj.le, ht.1.restr_lh hjt.le]) fun i hi ↦ ?_
    rw [hs.1.restr_lh hj.le] at hi
    rw [hs.1.znth_restr hj.le hi, ht.1.znth_restr hjt.le hi]
    by_contra h
    exact hmin i hi ⟨hi.trans hj, h⟩
  rcases (hT.isBinarySeq (hs.mem hT.1)).2 j hj with b | b <;>
    rcases (hT.isBinarySeq (ht.mem hT.1)).2 j hjt with c | c
  · exact hne (b.trans c.symm)
  · exact isLeftmost_eq_aux hs htl ht.1 hj hjt heq b c
  · exact isLeftmost_eq_aux ht hsl hs.1 hjt hj heq.symm c b
  · exact hne (b.trans c.symm)

/-- The leftmost path is a path through `T`, provided that there are leftmost extendible nodes
of every length (by induction, using `IsBinaryTree.extendible_empty`, `isLeftmost_empty` and
`exists_leftmost_succ`). -/
theorem isPath_leftmostPath (hT : IsBinaryTree T)
    (H : ∀ n : V, ∃ s, Extendible T s ∧ lh s = n ∧ IsLeftmost T s) :
    IsPath T (leftmostPath T) := by
  intro n
  obtain ⟨s, hs, rfl, hsl⟩ := H n
  refine ⟨s, hs.mem hT.1, rfl, fun i hi ↦ ?_⟩
  have hi' : i + 1 ≤ lh s := succ_le_iff_lt.2 hi
  have hr := hs.1.restr hi'
  have hrE : Extendible T (s ↾ under (i + 1)) := hs.mono hr (restr_subset_self _ _)
  have hrL : IsLeftmost T (s ↾ under (i + 1)) := hsl.mono hs.1 hr (restr_subset_self _ _)
  have hrl : lh (s ↾ under (i + 1)) = i + 1 := hs.1.restr_lh hi'
  have hrz : znth (s ↾ under (i + 1)) i = znth s i := hs.1.znth_restr hi' (lt_add_one i)
  constructor
  · intro h1
    exact ⟨_, hrE, hrl, hrL, hrz.trans h1⟩
  · rintro ⟨t, htE, htl, htL, ht1⟩
    rw [← hrz, IsLeftmost.eq hT hrE hrL htE htL (hrl.trans htl.symm), ht1]

/-! ### Paths in the real world -/

/-- **König's lemma** in `ℕ`: a binary tree with nodes of every length has a path, the leftmost
one (by induction on the length). -/
theorem IsBinaryTree.exists_isPath {T : Set ℕ} (hT : IsBinaryTree T)
    (h : ∀ L : ℕ, ∃ s ∈ T, lh s = L) : ∃ P, IsPath T P := by
  refine ⟨leftmostPath T, isPath_leftmostPath hT fun n ↦ ?_⟩
  induction n with
  | zero => exact ⟨∅, hT.extendible_empty (hT.isInfinite_iff.2 h), lh_empty, isLeftmost_empty⟩
  | succ n ih =>
    obtain ⟨s, hs, hsl, hsL⟩ := ih
    obtain ⟨s', hs', hsl', hsL'⟩ := exists_leftmost_succ hT hs hsL
    exact ⟨s', hs', hsl'.trans (congrArg (· + 1) hsl), hsL'⟩

/-- Finitely many conditions, each monotone in `m` and true for some `m`, hold for a common
`m`. -/
lemma exists_forall_lt_of_monotone {Q : ℕ → ℕ → Prop} (hQ : ∀ x m m', m ≤ m' → Q x m → Q x m')
    (B : ℕ) (h : ∀ x < B, ∃ m, Q x m) : ∃ m, ∀ x < B, Q x m := by
  induction B with
  | zero => exact ⟨0, fun x hx ↦ absurd hx (Nat.not_lt_zero x)⟩
  | succ B ih =>
    obtain ⟨m₁, hm₁⟩ := ih fun x hx ↦ h x (hx.trans (Nat.lt_succ_self B))
    obtain ⟨m₂, hm₂⟩ := h B (Nat.lt_succ_self B)
    refine ⟨max m₁ m₂, fun x hx ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
    · exact hQ x _ _ (le_max_left _ _) (hm₁ x hx)
    · exact hQ x _ _ (le_max_right _ _) hm₂

/-- The intersection of a decreasing sequence of binary trees with nodes of every length has
nodes of every length: there are finitely many binary sequences of each length. -/
private theorem exists_mem_iInter_of_antitone {T : ℕ → Set ℕ} (hT : Antitone T)
    (hbin : ∀ e, IsBinaryTree (T e)) (hlen : ∀ e (L : ℕ), ∃ s ∈ T e, lh s = L) (L : ℕ) :
    ∃ s ∈ ⋂ e, T e, lh s = L := by
  by_contra hne
  push Not at hne
  have hex : ∀ s < Exp.exp ⟪L, 1⟫, ∃ e, lh s = L → s ∉ T e := fun s _ ↦ by
    by_cases hl : lh s = L
    · obtain ⟨e, he⟩ : ∃ e, s ∉ T e := by
        by_contra h
        push Not at h
        exact hne s (Set.mem_iInter.2 h) hl
      exact ⟨e, fun _ ↦ he⟩
    · exact ⟨0, fun h ↦ absurd h hl⟩
  obtain ⟨E, hE⟩ := exists_forall_lt_of_monotone
    (fun s e e' hee' h hl hs ↦ h hl (hT hee' hs)) _ hex
  obtain ⟨s, hs, hl⟩ := hlen E L
  exact hE s (((hbin E).isBinarySeq hs).lt_exp (le_def.2 (.inl hl))) hl hs

/-- A decreasing sequence of binary trees in `ℕ` with nodes of every length has a common path:
their intersection is a binary tree with nodes of every length. -/
theorem exists_isPath_of_antitone {T : ℕ → Set ℕ} (hT : Antitone T)
    (hbin : ∀ e, IsBinaryTree (T e)) (hlen : ∀ e (L : ℕ), ∃ s ∈ T e, lh s = L) :
    ∃ P, ∀ e, IsPath (T e) P := by
  obtain ⟨P, hP⟩ := IsBinaryTree.exists_isPath (T := ⋂ e, T e)
    ⟨⟨fun s hs ↦ (hbin 0).seq (Set.mem_iInter.1 hs 0), fun s hs t ht hts ↦
        Set.mem_iInter.2 fun e ↦ (hbin e).mem_of_subset (Set.mem_iInter.1 hs e) ht hts⟩,
      fun s hs ↦ (hbin 0).isBinarySeq (Set.mem_iInter.1 hs 0)⟩
    (exists_mem_iInter_of_antitone hT hbin hlen)
  exact ⟨P, fun e ↦ hP.mono (Set.iInter_subset _ e)⟩

/-- Every set of `ℕ` has an initial segment of each length: a binary sequence agreeing with
it.

Proof: induction on the length `m`, appending `1` if `m ∈ X` and `0` otherwise. -/
lemma exists_binarySeq_agreesWith (X : Set ℕ) (m : ℕ) :
    ∃ a, IsBinarySeq a ∧ lh a = m ∧ AgreesWith a X := by
  induction m with
  | zero => exact ⟨∅, ⟨seq_empty, fun i hi ↦ by simp at hi⟩, lh_empty, fun i hi ↦ by simp at hi⟩
  | succ m ih =>
    obtain ⟨a, ha, hl, hX⟩ := ih
    classical
    have hs := ha.1
    refine ⟨a ⁀' (if m ∈ X then 1 else 0), ⟨hs.seqCons _, fun i hi ↦ ?_⟩, ?_, fun i hi ↦ ?_⟩
    · rw [hs.lh_seqCons] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hs.znth_seqCons_of_lt hi]; exact ha.2 i hi
      · rw [hs.znth_seqCons_lh]; split_ifs <;> simp
    · rw [hs.lh_seqCons, hl]
    · rw [hs.lh_seqCons, hl] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hs.znth_seqCons_of_lt (hl ▸ hi)]; exact hX i (hl ▸ hi)
      · rw [← hl, hs.znth_seqCons_lh]; split_ifs with h <;> simp [h]

/-! ### Paths built by primitive recursion -/

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- In `RCA₀`, for a definable `g`, the sequences `p n` obtained by appending `g (p i)` for
`i < n`, starting from `∅`, form a function `p` of the model; `p n` is a sequence of length `n`
with entries `g (p i)`. The function `p` is defined by primitive recursion
([`RCA₀.primrec`](##ReverseMath.RCA₀.primrec)); induction gives the properties of `p n`. -/
theorem exists_primrecPath (g : 𝔐.N → 𝔐.N)
    (hg : Model.DefinableFn (k := 1) fun v ↦ g (v 0) := by rm_definability) :
    ∃ p ∈ 𝔐.funs, p 0 = ∅ ∧ (∀ n, p (n + 1) = p n ⁀' g (p n)) ∧
      (∀ n, Seq (p n) ∧ lh (p n) = n) ∧ ∀ n, ∀ i < n, znth (p n) i = g (p i) := by
  obtain ⟨p, hp, hp0, hpS⟩ := RCA₀.primrec (∅ : 𝔐.N) (g := fun _ s ↦ s ⁀' g s)
  have hsl (n : 𝔐.N) : Seq (p n) ∧ lh (p n) = n := by
    refine RCA₀.induction (P := fun n ↦ Seq (p n) ∧ lh (p n) = n) ?_ (fun n ⟨hs, hl⟩ ↦ ?_) n
    · simp [hp0]
    · rw [hpS]
      exact ⟨hs.seqCons _, by rw [hs.lh_seqCons, hl]⟩
  refine ⟨p, hp, hp0, hpS, hsl, fun n ↦ ?_⟩
  refine RCA₀.induction (P := fun n ↦ ∀ i < n, znth (p n) i = g (p i))
    (fun i hi ↦ absurd hi (not_neg i)) (fun n ih i hi ↦ ?_) n
  obtain ⟨hs, hl⟩ := hsl n
  rw [hpS]
  rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
  · rw [hs.znth_seqCons_of_lt (hi.trans_eq hl.symm), ih i hi]
  · exact (congrArg (znth _) hl.symm).trans hs.znth_seqCons_lh

/-- In `RCA₀`, let `E` be a set of sequences that contains the root and in which every node has a
child. Then there are a function `f` of the model and a map `p` such that `p i ∈ E` is the sequence
`⟨f 0, …, f (i - 1)⟩` and `f i` is the least `x` with `p i ⁀' x ∈ E`. They are built by primitive
recursion: `p (i + 1)` is the least child of `p i`. -/
private lemma exists_leastChild_path {E : Set 𝔐.N} (hE : E ∈ 𝔐.sets)
    (hroot : ∅ ∈ E) (hchild : ∀ s ∈ E, ∃ x, s ⁀' x ∈ E) :
    ∃ f ∈ 𝔐.funs, ∃ p : 𝔐.N → 𝔐.N, (∀ i, p i ∈ E) ∧ (∀ i, Seq (p i) ∧ lh (p i) = i) ∧
      (∀ n, ∀ i < n, znth (p n) i = f i) ∧ (∀ i, p (i + 1) = p i ⁀' f i) ∧
      ∀ i, ∀ y < f i, p i ⁀' y ∉ E := by
  -- `μ s` is the least `x` with `s ⁀' x ∈ E` if `s ∈ E`, and `0` otherwise
  let P (s x : 𝔐.N) : Prop := s ⁀' x ∈ E ∨ s ∉ E
  have hex (s : 𝔐.N) : ∃ x, P s x ∧ ∀ y < x, ¬P s y := by
    by_cases hs : s ∈ E
    · obtain ⟨x, hx⟩ := hchild s hs
      exact RCA₀.least_number (.inl hx)
    · exact RCA₀.least_number (a := 0) (.inr hs)
  choose μ hμ hμmin using hex
  have hμfn : Model.DefinableFn (k := 1) fun v ↦ μ (v 0) :=
    RCA₀.definableFn_of_least hμ hμmin
  -- `p n` is the node of length `n` of the path
  obtain ⟨p, hp, hp0, hpS, hpl, hpz⟩ := RCA₀.exists_primrecPath μ
  have hpE (n : 𝔐.N) : p n ∈ E := by
    refine RCA₀.induction (P := fun n ↦ p n ∈ E) ?_ (fun n h ↦ ?_) n
    · rw [hp0]
      exact hroot
    · rw [hpS]
      exact (hμ _).resolve_right (not_not.2 h)
  exact ⟨fun i ↦ μ (p i), RCA₀.fun_mem, p, hpE, hpl, hpz, hpS,
    fun i y hy h ↦ hμmin _ y hy (.inl h)⟩

/-- **The leftmost function path**, in `RCA₀`: a set `E` of sequences that contains the root and in
which every node has a child has a function path `f` whose values are exactly the entries of the
leftmost nodes of `E` ([`IsLeftmostNode`](##ReverseMath.IsLeftmostNode)). So the range of `f` has an
arithmetical definition from `E`, the same one for every `E`.

Proof: `f` is the path that takes the least child at each node (`exists_leastChild_path`). Its
initial segments are leftmost nodes. Conversely, by strong induction on `i`, entry `i` of every
leftmost node is `f i`. -/
theorem exists_leftmost_isFunPath {E : Set 𝔐.N} (hE : E ∈ 𝔐.sets)
    (hroot : ∅ ∈ E) (hchild : ∀ s ∈ E, ∃ x, s ⁀' x ∈ E) :
    ∃ f ∈ 𝔐.funs, IsFunPath E f ∧
      ∀ x, (∃ i, f i = x) ↔ ∃ s, IsLeftmostNode E s ∧ ∃ i < lh s, znth s i = x := by
  obtain ⟨f, hf, p, hpE, hpl, hpz, hpS, hmin⟩ := exists_leastChild_path hE hroot hchild
  have hfd := Model.DefinableFn.of_mem_funs hf
  refine ⟨f, hf, fun n ↦ ⟨p n, hpE n, (hpl n).2, hpz n⟩, fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    refine ⟨p (i + 1), ⟨(hpl _).1, fun j hj ↦ ?_⟩, i, by simp [(hpl _).2], hpz _ _ (by simp)⟩
    rw [(hpl _).2] at hj
    rw [hpz _ _ hj]
    refine ⟨p j, hpE j, (hpl j).1, (hpl j).2, ?_, hpS j ▸ hpE _, hmin j⟩
    rw [← hpS, Seq.subset_iff (hpl _).1 (hpl _).1, (hpl _).2, (hpl _).2]
    exact ⟨succ_le_iff_lt.2 hj, fun k hk ↦
      (hpz _ _ hk).trans (hpz _ _ (hk.trans_le (succ_le_iff_lt.2 hj))).symm⟩
  · rintro ⟨s, ⟨hs, hleft⟩, i, hi, rfl⟩
    suffices key : ∀ i < lh s, znth s i = f i from ⟨i, (key i hi).symm⟩
    refine RCA₀.strong_induction (P := fun i ↦ i < lh s → znth s i = f i) fun i ih hi ↦ ?_
    obtain ⟨t, -, ht, hl, hsub, hmem, hlt⟩ := hleft i hi
    obtain rfl : t = p i := by
      refine Seq.ext_znth ht (hpl i).1 (hl.trans (hpl i).2.symm) fun j hj ↦ ?_
      have := ((ht.seqCons _).subset_iff hs).1 hsub |>.2 j
        (by rw [ht.lh_seqCons]; exact hj.trans (lt_add_one _))
      rw [ht.znth_seqCons_of_lt hj] at this
      rw [this, hpz i j (hl ▸ hj)]
      exact ih j (hl ▸ hj) ((hl ▸ hj : j < i).trans hi)
    exact eq_of_le_of_not_lt (not_lt.1 fun h ↦ hlt _ h (hpS i ▸ hpE _)) fun h ↦ hmin _ _ h hmem

/-- In `RCA₀`, a set `E` of sequences that contains the root and in which every node has a child
has a function path, for example the leftmost one (`exists_leftmost_isFunPath`). -/
theorem exists_isFunPath {E : Set 𝔐.N} (hE : E ∈ 𝔐.sets)
    (hroot : ∅ ∈ E) (hchild : ∀ s ∈ E, ∃ x, s ⁀' x ∈ E) : ∃ f ∈ 𝔐.funs, IsFunPath E f :=
  let ⟨f, hf, hpath, _⟩ := exists_leftmost_isFunPath hE hroot hchild
  ⟨f, hf, hpath⟩

/-- In `RCA₀`, every node `s` of a pruned set `E` of nodes of a tree `T` is an initial segment of a
function path through `T`.

Proof: the initial segments of `s` together with the extensions of `s` in `E` form a set in which
every node has a child, so there is a path through this set. The path has the initial segment `s`,
because `s` is the only sequence of its length in the set. -/
theorem _root_.ReverseMath.IsPruned.exists_isFunPath {T E : Set 𝔐.N} (hT : IsTree T)
    (hE : E ∈ 𝔐.sets) (h : IsPruned T E) {s : 𝔐.N} (hs : s ∈ E) :
    ∃ f ∈ 𝔐.funs, IsFunPath T f ∧ ∀ i < lh s, znth s i = f i := by
  have hsT := h.1 s hs
  have hsq := hT.seq hsT
  let F : Set 𝔐.N := {t | Seq t ∧ (t ⊆ s ∨ (s ⊆ t ∧ t ∈ E))}
  have hF : F ∈ 𝔐.sets := RCA₀.setOf_mem
  obtain ⟨f, hf, hpath⟩ := RCA₀.exists_isFunPath hF ⟨seq_empty, .inl (by simp)⟩ (by
    rintro t ⟨ht, hts | ⟨hst, htE⟩⟩
    · rcases ((ht.subset_iff hsq).1 hts).1.lt_or_eq with hl | hl
      · refine ⟨znth s (lh t), ht.seqCons _, .inl (((ht.seqCons _).subset_iff hsq).2 ⟨?_, ?_⟩)⟩
        · rw [ht.lh_seqCons]; exact succ_le_iff_lt.2 hl
        · intro i hi
          rw [ht.lh_seqCons] at hi
          rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
          · rw [ht.znth_seqCons_of_lt hi]; exact ((ht.subset_iff hsq).1 hts).2 i hi
          · rw [ht.znth_seqCons_lh]
      · obtain rfl : t = s := ht.ext_znth hsq hl ((ht.subset_iff hsq).1 hts).2
        obtain ⟨x, hx⟩ := h.2 t hs
        exact ⟨x, ht.seqCons x, .inr ⟨Seq.subset_seqCons t x, hx⟩⟩
    · obtain ⟨x, hx⟩ := h.2 t htE
      exact ⟨x, ht.seqCons x, .inr ⟨subset_trans hst (Seq.subset_seqCons t x), hx⟩⟩)
  refine ⟨f, hf, hpath.mono ?_, ?_⟩
  · rintro t ⟨ht, hts | ⟨-, htE⟩⟩
    · exact hT.mem_of_subset hsT ht hts
    · exact h.1 t htE
  · obtain ⟨t, ⟨ht, hts⟩, hl, hz⟩ := hpath (lh s)
    obtain rfl : t = s := by
      rcases hts with hts | ⟨hst, -⟩
      · exact ht.ext_znth hsq hl ((ht.subset_iff hsq).1 hts).2
      · exact (hsq.ext_znth ht hl.symm ((hsq.subset_iff ht).1 hst).2).symm
    exact hz

end RCA₀

end ReverseMath
