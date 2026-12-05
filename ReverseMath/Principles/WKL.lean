module

public import ReverseMath.Model.FirstOrder
public import ReverseMath.OmegaModel.Basic
public import Foundation.FirstOrder.Arithmetic.HFS.Seq

/-!
# Weak König's Lemma and `WKL₀`

Weak König's Lemma, `WKL`: every infinite binary tree has a path, and the system `WKL₀`, which
is `RCA₀` plus `WKL` (Simpson, *Subsystems of Second Order Arithmetic*, §I.10 and Chapter IV).

## Coding

Finite sequences are coded by Foundation's hereditarily finite sets in models of `𝗜𝚺₁`
(`Foundation/FirstOrder/Arithmetic/HFS/Seq.lean`), available in the first-order part of every
model of `RCA₀` through the instance `RCA₀.models_ISigma1`:

* a number `s` codes the finite set of the positions of the `1` bits of its binary expansion
  (`i ∈ s`), with inclusion `t ⊆ s`;
* `Seq s` says that `s` codes a function with domain `{0, …, l - 1}`, i.e. a set of pairs
  `⟪i, x⟫`, one for each `i < l`; then `lh s = l` and `znth s i` is the `i`-th entry (`0` out of
  range).

For sequences `s` and `t`, `t ⊆ s` holds iff `t` is an initial segment of `s` (see
`seq_subset_iff` below), so this inclusion is the initial-segment relation of trees.

* `IsBinarySeq s`: `s` is a sequence of `0`s and `1`s (Simpson's `2^{<ℕ}`).
* `IsBinaryTree T`: `T` consists of binary sequences and is closed under initial segments.
* `IsInfinite T`: `T` is unbounded, `∀ n, ∃ s ∈ T, n < s`, which is Simpson's "infinite" for
  sets. An infinite binary tree has elements of every length, since the binary sequences of
  length at most `n` are all below `2 ^ ⟪n, 1⟫` (`IsBinaryTree.exists_le_lh`); the converse is
  easy but not proved here, as nothing needs it.
* `IsPath T X`: the set `X` is a path through `T`: for every `n`, the length-`n` initial segment
  of the characteristic function of `X` lies in `T`. Paths are sets rather than functions
  `ℕ → 2` as in Simpson, and the coding is Foundation's rather than Simpson's. Over `RCA₀` the
  versions are equivalent (the translations are `Δ⁰₁`, and initial segments `X ↾ n` exist by
  bounded `Σ⁰₁` comprehension), but this is not formalized yet; it is needed before classical
  equivalences with `WKL` can be compared with the literature statement by statement.

These notions make sense, and are stated, for any model `V` of `𝗜𝚺₁`; for a model `𝔐` of
second-order arithmetic they are used with `V = 𝔐.N`.

## Main definitions and results

* `ReverseMath.WKL 𝔐`: Weak König's Lemma holds in `𝔐`.
* `ReverseMath.WKL₀`: models of `WKL₀`, with `wkl₀_iff`.
* `ReverseMath.WKL.isPath_leftmostPath`: the leftmost path through the extendible nodes of a
  binary tree is a path, provided leftmost extendible nodes exist at every length.
* `ReverseMath.Model.full` is a model of `WKL₀` (König's lemma in the real world).
* `ReverseMath.ACA₀.wkl`: `ACA₀` proves `WKL` (Simpson, §III.7): the extendible nodes and the
  leftmost path through them are arithmetical, so the latter exists by arithmetical
  comprehension, and arithmetical induction shows that it is a path.
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

section Trees

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `s` codes a finite sequence of `0`s and `1`s. -/
def IsBinarySeq (s : V) : Prop := Seq s ∧ ∀ i < lh s, znth s i = 0 ∨ znth s i = 1

/-- `T` is a binary tree: a set of binary sequences closed under initial segments (for
sequences, `t ⊆ s` says that `t` is an initial segment of `s`). -/
def IsBinaryTree (T : Set V) : Prop :=
  (∀ s ∈ T, IsBinarySeq s) ∧ ∀ s ∈ T, ∀ t : V, Seq t → t ⊆ s → t ∈ T

/-- `T` is infinite (unbounded): it has elements above every number. -/
def IsInfinite (T : Set V) : Prop := ∀ n, ∃ s ∈ T, n < s

/-- `X` is a path through `T`: every finite initial segment of the characteristic function of
`X` is in `T`. -/
def IsPath (T : Set V) (X : Set V) : Prop :=
  ∀ n, ∃ s ∈ T, lh s = n ∧ ∀ i < n, (znth s i = 1 ↔ i ∈ X)

end Trees

/-! ### Facts about Foundation's sequences -/

section SeqLemmas

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private lemma pair_mem_iff {s i x : V} (hs : Seq s) : ⟪i, x⟫ ∈ s ↔ i < lh s ∧ x = znth s i :=
  ⟨fun h ↦ ⟨hs.lt_lh_of_mem h, (hs.znth_eq_of_mem h).symm⟩, by
    rintro ⟨hi, rfl⟩; exact hs.znth hi⟩

/-- For sequences, inclusion is the initial-segment relation. -/
private lemma seq_subset_iff {s t : V} (hs : Seq s) (ht : Seq t) :
    s ⊆ t ↔ lh s ≤ lh t ∧ ∀ i < lh s, znth s i = znth t i := by
  constructor
  · intro h
    refine ⟨not_lt.mp fun hlt ↦ ?_, fun i hi ↦ (ht.znth_eq_of_mem (h (hs.znth hi))).symm⟩
    exact _root_.lt_irrefl _ (ht.lt_lh_of_mem (h (hs.znth hlt)))
  · rintro ⟨hl, h⟩ u hu
    rw [← pair_unpair u] at hu ⊢
    obtain ⟨hi, hx⟩ := (pair_mem_iff hs).1 hu
    exact (pair_mem_iff ht).2 ⟨lt_of_lt_of_le hi hl, hx.trans (h _ hi)⟩

private lemma seq_ext {s t : V} (hs : Seq s) (ht : Seq t) (hl : lh s = lh t)
    (h : ∀ i < lh s, znth s i = znth t i) : s = t :=
  hs.eq_of_eq_of_subset ht hl ((seq_subset_iff hs ht).2 ⟨hl.le, h⟩)

private lemma znth_seqCons_of_lt {s x i : V} (hs : Seq s) (hi : i < lh s) :
    znth (s ⁀' x) i = znth s i :=
  (hs.seqCons x).znth_eq_of_mem (Seq.subset_seqCons s x (hs.znth hi))

private lemma znth_seqCons_lh {s x : V} (hs : Seq s) : znth (s ⁀' x) (lh s) = x :=
  (hs.seqCons x).znth_eq_of_mem (Seq.mem_seqCons s x)

private lemma znth_restr {s j i : V} (hs : Seq s) (hj : j ≤ lh s) (hi : i < j) :
    znth (s ↾ under j) i = znth s i :=
  (hs.restr hj).znth_eq_of_mem
    (pair_mem_restr_iff.2 ⟨hs.znth (lt_of_lt_of_le hi hj), by simpa using hi⟩)

private lemma restr_succ {s j : V} (hs : Seq s) (hj : j < lh s) :
    s ↾ under (j + 1) = (s ↾ under j) ⁀' znth s j := by
  have hj' : j + 1 ≤ lh s := succ_le_iff_lt.2 hj
  have hr := hs.restr hj.le
  refine seq_ext (hs.restr hj') (hr.seqCons _)
    (by rw [hs.restr_lh hj', hr.lh_seqCons, hs.restr_lh hj.le]) fun i hi ↦ ?_
  rw [hs.restr_lh hj'] at hi
  rcases lt_or_eq_of_le (lt_succ_iff_le.1 hi) with hi | rfl
  · rw [znth_restr hs hj' (hi.trans (lt_add_one _)),
      znth_seqCons_of_lt hr (by rwa [hs.restr_lh hj.le]), znth_restr hs hj.le hi]
  · rw [znth_restr hs hj' (lt_add_one _)]
    have := znth_seqCons_lh (x := znth s i) hr
    rw [hs.restr_lh hj.le] at this
    exact this.symm

private lemma seqCons_subset {s t : V} (ht : Seq t) (hst : s ⊆ t) (hl : lh s < lh t) :
    s ⁀' znth t (lh s) ⊆ t := by
  intro u hu
  rw [← pair_unpair u] at hu ⊢
  rcases mem_seqCons_iff.1 hu with ⟨h₁, h₂⟩ | hu
  · rw [h₁, h₂]; exact ht.znth hl
  · exact hst hu

/-- Binary sequences of length at most `n` are bounded. -/
private lemma lt_exp_of_isBinarySeq {s n : V} (hs : IsBinarySeq s) (hn : lh s ≤ n) :
    s < Exp.exp ⟪n, 1⟫ := by
  refine lt_exp_iff.2 fun u hu ↦ ?_
  rw [← pair_unpair u] at hu ⊢
  obtain ⟨hi, hx⟩ := (pair_mem_iff hs.1).1 hu
  calc ⟪π₁ u, π₂ u⟫ ≤ ⟪π₁ u, 1⟫ :=
        pair_le_pair_right _ (by rcases hs.2 _ hi with h | h <;> simp [hx, h])
    _ < ⟪n, 1⟫ := pair_lt_pair_left (lt_of_lt_of_le hi hn) 1

end SeqLemmas

/-! ### Binary trees -/

namespace IsBinaryTree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {T : Set V} {s t : V}

/-- The elements of a binary tree are binary sequences. -/
lemma isBinarySeq (hT : IsBinaryTree T) (hs : s ∈ T) : IsBinarySeq s := hT.1 s hs

/-- The elements of a binary tree are sequences. -/
lemma seq (hT : IsBinaryTree T) (hs : s ∈ T) : Seq s := (hT.1 s hs).1

/-- A binary tree is closed under initial segments. -/
lemma mem_of_subset (hT : IsBinaryTree T) (hs : s ∈ T) (ht : Seq t) (hts : t ⊆ s) : t ∈ T :=
  hT.2 s hs t ht hts

/-- An infinite binary tree has elements of every length. -/
lemma exists_le_lh (hT : IsBinaryTree T) (hinf : IsInfinite T) (n : V) :
    ∃ s ∈ T, n ≤ lh s := by
  obtain ⟨s, hs, hlt⟩ := hinf (Exp.exp ⟪n, 1⟫)
  refine ⟨s, hs, not_lt.1 fun h ↦ ?_⟩
  exact _root_.lt_asymm hlt (lt_exp_of_isBinarySeq (hT.isBinarySeq hs) h.le)

end IsBinaryTree

/-! ### The leftmost path through the extendible nodes -/

namespace WKL

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {T : Set V} {s t : V}

/-- `s` is extendible in `T`: a sequence with extensions in `T` of every length. -/
def Extendible (T : Set V) (s : V) : Prop := Seq s ∧ ∀ m, ∃ t ∈ T, s ⊆ t ∧ m ≤ lh t

/-- `s` is leftmost in `T`: it turns right (has entry `1`) only where turning left would leave
the extendible nodes. -/
def IsLeftmost (T : Set V) (s : V) : Prop :=
  ∀ t : V, Seq t → t ⊆ s → lh t < lh s → znth s (lh t) = 1 → ¬Extendible T (t ⁀' 0)

/-- The leftmost path through the extendible nodes of `T`: `i` is in it iff the leftmost
extendible node of length `i + 1` ends with `1`. -/
def leftmostPath (T : Set V) : Set V :=
  {i | ∃ s, Extendible T s ∧ lh s = i + 1 ∧ IsLeftmost T s ∧ znth s i = 1}

/-- Extendible nodes of a tree are in the tree. -/
lemma Extendible.mem (hT : IsBinaryTree T) (h : Extendible T s) : s ∈ T := by
  obtain ⟨t, ht, hst, -⟩ := h.2 0
  exact hT.mem_of_subset ht h.1 hst

/-- Initial segments of extendible nodes are extendible. -/
lemma Extendible.mono (h : Extendible T s) (ht : Seq t) (hts : t ⊆ s) : Extendible T t :=
  ⟨ht, fun m ↦ let ⟨u, hu, hsu, hm⟩ := h.2 m; ⟨u, hu, subset_trans hts hsu, hm⟩⟩

/-- The root of an infinite binary tree is extendible. -/
lemma extendible_empty (hT : IsBinaryTree T) (hinf : IsInfinite T) : Extendible T ∅ :=
  ⟨seq_empty, fun m ↦ let ⟨t, ht, hm⟩ := hT.exists_le_lh hinf m; ⟨t, ht, empty_subset t, hm⟩⟩

/-- The root is leftmost. -/
lemma isLeftmost_empty : IsLeftmost T ∅ := by
  intro t _ _ h
  rw [lh_empty] at h
  exact absurd h (not_neg _)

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
  have hsub := seqCons_subset (hT.seq ht) hst hl
  rcases (hT.isBinarySeq ht).2 _ hl with hb | hb <;> rw [hb] at hsub
  · exact absurd (h₀ t ht hsub)
      (not_lt.2 (le_trans (le_self_add.trans (le_self_add.trans le_self_add)) hm))
  · exact absurd (h₁ t ht hsub)
      (not_lt.2 (le_trans (le_add_self.trans (le_self_add.trans le_self_add)) hm))

/-- Initial segments of leftmost nodes are leftmost. -/
lemma IsLeftmost.mono (h : IsLeftmost T s) (hs : Seq s) (ht : Seq t) (hts : t ⊆ s) :
    IsLeftmost T t := by
  intro u hu hut hl h1
  have hts' := (seq_subset_iff ht hs).1 hts
  exact h u hu (subset_trans hut hts) (lt_of_lt_of_le hl hts'.1) (by rwa [← hts'.2 _ hl])

/-- Extending a leftmost node by `0`, or by `1` when its `0`-child is not extendible, gives a
leftmost node. -/
lemma IsLeftmost.seqCons (h : IsLeftmost T s) (hs : Seq s) {b : V}
    (hb : b = 1 → ¬Extendible T (s ⁀' 0)) : IsLeftmost T (s ⁀' b) := by
  intro u hu hus hl h1
  have hus' := (seq_subset_iff hu (hs.seqCons b)).1 hus
  rw [hs.lh_seqCons] at hl
  have hsub : lh u ≤ lh s → u ⊆ s := fun hle ↦ (seq_subset_iff hu hs).2
    ⟨hle, fun i hi ↦ (hus'.2 i hi).trans (znth_seqCons_of_lt hs (lt_of_lt_of_le hi hle))⟩
  rcases lt_or_eq_of_le (lt_succ_iff_le.1 hl) with hl | he
  · exact h u hu (hsub hl.le) hl (by rwa [znth_seqCons_of_lt hs hl] at h1)
  · have hu_eq : u = s := hu.eq_of_eq_of_subset hs he (hsub he.le)
    subst hu_eq
    exact hb (by rwa [znth_seqCons_lh hs] at h1)

/-- A leftmost extendible node has a leftmost extendible child. -/
lemma exists_leftmost_succ (hT : IsBinaryTree T) (h : Extendible T s) (hl : IsLeftmost T s) :
    ∃ s', Extendible T s' ∧ lh s' = lh s + 1 ∧ IsLeftmost T s' := by
  by_cases h₀ : Extendible T (s ⁀' 0)
  · exact ⟨s ⁀' 0, h₀, h.1.lh_seqCons 0,
      hl.seqCons h.1 fun e ↦ absurd e (by simp)⟩
  · exact ⟨s ⁀' 1, (h.seqCons hT).resolve_left h₀, h.1.lh_seqCons 1,
      hl.seqCons h.1 fun _ ↦ h₀⟩

private lemma eq_aux (hs : Extendible T s) (ht : IsLeftmost T t) (htseq : Seq t) {j : V}
    (hj : j < lh s) (hjt : j < lh t) (heq : s ↾ under j = t ↾ under j)
    (h₀ : znth s j = 0) (h₁ : znth t j = 1) : False := by
  have hjt' : j ≤ lh t := hjt.le
  refine ht (t ↾ under j) (htseq.restr hjt') (restr_subset_self _ _)
    (by rwa [htseq.restr_lh hjt']) (by rwa [htseq.restr_lh hjt']) ?_
  rw [← heq, ← h₀, ← restr_succ hs.1 hj]
  exact hs.mono (hs.1.restr (succ_le_iff_lt.2 hj)) (restr_subset_self _ _)

/-- There is at most one leftmost extendible node of each length. -/
lemma IsLeftmost.eq (hT : IsBinaryTree T) (hs : Extendible T s) (hsl : IsLeftmost T s)
    (ht : Extendible T t) (htl : IsLeftmost T t) (hl : lh s = lh t) : s = t := by
  by_contra hne
  have hex : ∃ j, j < lh s ∧ znth s j ≠ znth t j := by
    by_contra hc
    push Not at hc
    exact hne (seq_ext hs.1 ht.1 hl hc)
  obtain ⟨j, hj, hmin⟩ := hex
  obtain ⟨j, ⟨hj, hne⟩, hmin⟩ :=
    InductionOnHierarchy.least_number 𝚺 1 (P := fun j ↦ j < lh s ∧ znth s j ≠ znth t j)
      (by definability) ⟨hj, hmin⟩
  have hjt : j < lh t := hl ▸ hj
  have heq : s ↾ under j = t ↾ under j := by
    refine seq_ext (hs.1.restr hj.le) (ht.1.restr hjt.le)
      (by rw [hs.1.restr_lh hj.le, ht.1.restr_lh hjt.le]) fun i hi ↦ ?_
    rw [hs.1.restr_lh hj.le] at hi
    rw [znth_restr hs.1 hj.le hi, znth_restr ht.1 hjt.le hi]
    by_contra h
    exact hmin i hi ⟨hi.trans hj, h⟩
  rcases (hT.isBinarySeq (hs.mem hT)).2 j hj with b | b <;>
    rcases (hT.isBinarySeq (ht.mem hT)).2 j hjt with c | c
  · exact hne (b.trans c.symm)
  · exact eq_aux hs htl ht.1 hj hjt heq b c
  · exact eq_aux ht hsl hs.1 hjt hj heq.symm c b
  · exact hne (b.trans c.symm)

/-- The leftmost path is a path through `T`, provided that there are leftmost extendible nodes
of every length (by induction, using `extendible_empty`, `isLeftmost_empty` and
`exists_leftmost_succ`). -/
theorem isPath_leftmostPath (hT : IsBinaryTree T)
    (H : ∀ n : V, ∃ s, Extendible T s ∧ lh s = n ∧ IsLeftmost T s) :
    IsPath T (leftmostPath T) := by
  intro n
  obtain ⟨s, hs, rfl, hsl⟩ := H n
  refine ⟨s, hs.mem hT, rfl, fun i hi ↦ ?_⟩
  have hi' : i + 1 ≤ lh s := succ_le_iff_lt.2 hi
  have hr := hs.1.restr hi'
  have hrE : Extendible T (s ↾ under (i + 1)) := hs.mono hr (restr_subset_self _ _)
  have hrL : IsLeftmost T (s ↾ under (i + 1)) := hsl.mono hs.1 hr (restr_subset_self _ _)
  have hrl : lh (s ↾ under (i + 1)) = i + 1 := hs.1.restr_lh hi'
  have hrz : znth (s ↾ under (i + 1)) i = znth s i := znth_restr hs.1 hi' (lt_add_one i)
  constructor
  · intro h1
    exact ⟨_, hrE, hrl, hrL, hrz.trans h1⟩
  · rintro ⟨t, htE, htl, htL, ht1⟩
    rw [← hrz, IsLeftmost.eq hT hrE hrL htE htL (hrl.trans htl.symm), ht1]

end WKL

/-! ### Weak König's Lemma and `WKL₀` -/

/-- Weak König's Lemma holds in `𝔐`: every infinite binary tree of `𝔐` has a path in `𝔐`. -/
def WKL (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ T ∈ 𝔐.sets, IsBinaryTree T → IsInfinite T → ∃ X ∈ 𝔐.sets, IsPath T X

/-- `𝔐` is a model of `WKL₀`: `RCA₀` and Weak König's Lemma. -/
class WKL₀ (𝔐 : Model.{u}) : Prop extends RCA₀ 𝔐 where
  wkl : WKL 𝔐

/-- `WKL₀ = RCA₀ + WKL`. The statement of `WKL` uses the `𝗜𝚺₁` structure of the first-order part
given by `RCA₀`, so the conjunction is dependent. -/
lemma wkl₀_iff (𝔐 : Model.{u}) : WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, WKL 𝔐 :=
  ⟨fun h ↦ ⟨h.toRCA₀, h.wkl⟩, fun ⟨h₁, h₂⟩ ↦ { h₁ with wkl := h₂ }⟩

/-- A model of `RCA₀` is a model of `WKL₀` iff Weak König's Lemma holds in it. -/
lemma wkl₀_iff_of_rca₀ (𝔐 : Model.{u}) [RCA₀ 𝔐] : WKL₀ 𝔐 ↔ WKL 𝔐 :=
  ⟨fun h ↦ h.wkl, fun h ↦ { wkl := h }⟩

namespace Model

/-- The full ω-model satisfies `WKL₀`: in the real world every infinite binary tree has a
path, the leftmost one, built by (real) induction on the length. -/
instance : WKL₀ full where
  wkl T _ hT hinf := by
    refine ⟨WKL.leftmostPath T, Set.mem_univ _, WKL.isPath_leftmostPath hT fun n ↦ ?_⟩
    induction n with
    | zero => exact ⟨∅, WKL.extendible_empty hT hinf, lh_empty, WKL.isLeftmost_empty⟩
    | succ n ih =>
      obtain ⟨s, hs, hsl, hsL⟩ := ih
      obtain ⟨s', hs', hsl', hsL'⟩ := WKL.exists_leftmost_succ hT hs hsL
      exact ⟨s', hs', hsl'.trans (congrArg (· + 1) hsl), hsL'⟩

end Model

/-! ### `ACA₀` proves Weak König's Lemma -/

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

open Model

/-- Arithmetical induction, from arithmetical comprehension and `Σ⁰₁` (set) induction. -/
private lemma arith_induction {P : 𝔐.N → Prop} (hP : 𝔐.DefinablePred .arith P) (zero : P 0)
    (succ : ∀ x, P x → P (x + 1)) (x : 𝔐.N) : P x :=
  RCA₀.induction (P := fun x ↦ x ∈ {x | P x}) zero succ x
    (Definable.mem (ACA₀.arith_comprehension P hP) (TermFn.var 0))

omit [ACA₀ 𝔐] in
private lemma definable_of_firstOrder {k : ℕ} {P : (Fin k → 𝔐.N) → Prop}
    (h : Bounding.HierarchySymbol.Definable
      (V := 𝔐.N) (⟨((𝚺 : Polarity) : SigmaPiDelta), 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) P) :
    𝔐.Definable .arith P :=
  Definable.arith_of_arithHier (Definable.of_firstOrder h)

variable {T : Set 𝔐.N}

private lemma definable_extendible (hT : T ∈ 𝔐.sets) :
    𝔐.DefinablePred .arith (WKL.Extendible T) := by
  have h₁ : 𝔐.Definable .arith fun w : Fin 3 → 𝔐.N ↦ w 0 ∈ T ∧ (w 2 ⊆ w 0 ∧ w 1 ≤ lh (w 0)) :=
    Definable.arith_and (Definable.mem hT (TermFn.var 0))
      (definable_of_firstOrder (by definability))
  have h₂ : 𝔐.Definable .arith fun v : Fin 1 → 𝔐.N ↦ ∀ m, ∃ t, t ∈ T ∧ (v 0 ⊆ t ∧ m ≤ lh t) :=
    Definable.arith_all (P' := fun m v ↦ ∃ t, t ∈ T ∧ (v 0 ⊆ t ∧ m ≤ lh t))
      (Definable.arith_exs (P' := fun t (w : Fin 2 → 𝔐.N) ↦ t ∈ T ∧ (w 1 ⊆ t ∧ w 0 ≤ lh t)) h₁)
  have h₀ : 𝔐.Definable .arith fun v : Fin 1 → 𝔐.N ↦ Seq (v 0) :=
    definable_of_firstOrder (by definability)
  exact Definable.arith_and h₀ h₂

private lemma definable_extendible_comp (hT : T ∈ 𝔐.sets) {k : ℕ} (i : Fin k) :
    𝔐.Definable .arith fun v : Fin k → 𝔐.N ↦ WKL.Extendible T (v i) :=
  Definable.comp (R := fun v : Fin 1 → 𝔐.N ↦ WKL.Extendible T (v 0)) (definable_extendible hT)
    (t := fun _ v ↦ v i) fun _ ↦ TermFn.var i

private lemma definable_isLeftmost (hT : T ∈ 𝔐.sets) :
    𝔐.DefinablePred .arith (WKL.IsLeftmost T) := by
  have h₁ : 𝔐.Definable .arith fun x : Fin 3 → 𝔐.N ↦
      x 0 = x 1 ⁀' 0 → ¬WKL.Extendible T (x 0) :=
    Definable.arith_imp (definable_of_firstOrder (by definability))
      (Definable.arith_not (definable_extendible_comp hT 0))
  have h₂ : 𝔐.Definable .arith fun w : Fin 2 → 𝔐.N ↦
      (Seq (w 0) ∧ w 0 ⊆ w 1 ∧ lh (w 0) < lh (w 1) ∧ znth (w 1) (lh (w 0)) = 1) →
        ∀ u, u = w 0 ⁀' 0 → ¬WKL.Extendible T u :=
    Definable.arith_imp (definable_of_firstOrder (by definability))
      (Definable.arith_all
        (P' := fun u (w : Fin 2 → 𝔐.N) ↦ u = w 0 ⁀' 0 → ¬WKL.Extendible T u) h₁)
  refine (Definable.arith_all (P' := fun t (v : Fin 1 → 𝔐.N) ↦
      (Seq t ∧ t ⊆ v 0 ∧ lh t < lh (v 0) ∧ znth (v 0) (lh t) = 1) →
        ∀ u, u = t ⁀' 0 → ¬WKL.Extendible T u) h₂).of_iff fun v ↦ ?_
  exact ⟨fun h t h₁ h₂ h₃ h₄ ↦ h t ⟨h₁, h₂, h₃, h₄⟩ _ rfl,
    fun h t ⟨h₁, h₂, h₃, h₄⟩ u hu ↦ hu ▸ h t h₁ h₂ h₃ h₄⟩

private lemma definable_isLeftmost_comp (hT : T ∈ 𝔐.sets) {k : ℕ} (i : Fin k) :
    𝔐.Definable .arith fun v : Fin k → 𝔐.N ↦ WKL.IsLeftmost T (v i) :=
  Definable.comp (R := fun v : Fin 1 → 𝔐.N ↦ WKL.IsLeftmost T (v 0)) (definable_isLeftmost hT)
    (t := fun _ v ↦ v i) fun _ ↦ TermFn.var i

private lemma definable_exists_leftmost (hT : T ∈ 𝔐.sets) :
    𝔐.DefinablePred .arith fun n ↦ ∃ s, WKL.Extendible T s ∧ lh s = n ∧ WKL.IsLeftmost T s :=
  Definable.arith_exs
    (P' := fun s (v : Fin 1 → 𝔐.N) ↦ WKL.Extendible T s ∧ lh s = v 0 ∧ WKL.IsLeftmost T s)
    (Definable.arith_and (definable_extendible_comp hT 0)
      (Definable.arith_and (definable_of_firstOrder (by definability))
        (definable_isLeftmost_comp hT 0)))

private lemma definable_leftmostPath (hT : T ∈ 𝔐.sets) :
    𝔐.DefinablePred .arith (· ∈ WKL.leftmostPath T) :=
  Definable.arith_exs (P' := fun s (v : Fin 1 → 𝔐.N) ↦
      WKL.Extendible T s ∧ lh s = v 0 + 1 ∧ WKL.IsLeftmost T s ∧ znth s (v 0) = 1)
    (Definable.arith_and (definable_extendible_comp hT 0)
      (Definable.arith_and (definable_of_firstOrder (by definability))
        (Definable.arith_and (definable_isLeftmost_comp hT 0)
          (definable_of_firstOrder (by definability)))))

/-- `ACA₀` proves Weak König's Lemma: the leftmost path through the extendible nodes of an
infinite binary tree is arithmetical in the tree. -/
theorem wkl : WKL 𝔐 := by
  intro T hT hBT hinf
  refine ⟨WKL.leftmostPath T, ACA₀.arith_comprehension _ (definable_leftmostPath hT),
    WKL.isPath_leftmostPath hBT fun n ↦ ?_⟩
  refine arith_induction (definable_exists_leftmost hT)
    ⟨∅, WKL.extendible_empty hBT hinf, lh_empty, WKL.isLeftmost_empty⟩ (fun n ih ↦ ?_) n
  obtain ⟨s, hs, hsl, hsL⟩ := ih
  obtain ⟨s', hs', hsl', hsL'⟩ := WKL.exists_leftmost_succ hBT hs hsL
  exact ⟨s', hs', hsl'.trans (congrArg (· + 1) hsl), hsL'⟩

/-- Every model of `ACA₀` is a model of `WKL₀`. -/
instance (priority := 100) toWKL₀ : WKL₀ 𝔐 where
  wkl := wkl

end ACA₀

end ReverseMath
