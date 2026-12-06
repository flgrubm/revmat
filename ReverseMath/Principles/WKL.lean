module

public import ReverseMath.RCA0.Basic
public import ReverseMath.Model.DefinableFn
public import ReverseMath.Model.Seq
public import ReverseMath.OmegaModel.Basic

/-!
# Weak König's Lemma and `WKL₀`

Weak König's Lemma, `WKL`: every infinite binary tree has a path. The system `WKL₀` is
[`RCA₀`](##ReverseMath.RCA₀) plus `WKL` ([Simpson2009], §I.10 and Chapter IV).

## Main definitions

* `WKL`: Weak König's Lemma holds in the model.
* `WKL₀`: models of `WKL₀`, with `wkl₀_iff`.
* `IsBinarySeq`, `IsBinaryTree`, `IsInfinite`, `IsPath`: binary trees and their paths.

## Main results

* `WKL.isPath_leftmostPath`: the leftmost path through the extendible nodes of a binary tree is a
  path, provided leftmost extendible nodes exist at every length.
* `ACA₀.wkl`: [`ACA₀`](##ReverseMath.ACA₀) proves `WKL` ([Simpson2009], §III.7): the extendible
  nodes and the leftmost path through them are arithmetical, so the latter exists by arithmetical
  comprehension, and arithmetical induction shows that it is a path.
* `Model.full` is a model of `WKL₀` (König's lemma in the real world).

## Implementation notes

### Coding

Finite sequences are coded by Foundation's hereditarily finite sets in models of `𝗜𝚺₁`
([`HFS.Seq`](##Foundation.FirstOrder.Arithmetic.HFS.Seq)), available in the first-order part of
every
model of `RCA₀` through the instance `RCA₀.models_ISigma1`:

* a number `s` codes the finite set of the positions of the `1` bits of its binary expansion
  (`i ∈ s`), with inclusion `t ⊆ s`;
* `Seq s` says that `s` codes a function with domain `{0, …, l - 1}`, i.e. a set of pairs
  `⟪i, x⟫`, one for each `i < l`; then `lh s = l` and `znth s i` is the `i`-th entry (`0` out of
  range).

For sequences `s` and `t`, `t ⊆ s` holds iff `t` is an initial segment of `s`
(`Seq.subset_iff`, in [`Model.Seq`](##ReverseMath.Model.Seq)), so this inclusion is the
initial-segment relation of
trees.

* `IsBinarySeq s`: `s` is a sequence of `0`s and `1`s (Simpson's `2^{<ℕ}`).
* `IsBinaryTree T`: `T` consists of binary sequences and is closed under initial segments.
* `IsInfinite T`: `T` is unbounded, `∀ n, ∃ s ∈ T, n < s`, which is Simpson's "infinite" for
  sets. An infinite binary tree has elements of every length, since the binary sequences of
  length at most `n` are all below `2 ^ ⟪n, 1⟫` (`IsBinarySeq.lt_exp`,
  `IsBinaryTree.exists_le_lh`). Conversely, a binary tree with elements of every length is
  infinite ([`IsBinaryTree.isInfinite_iff`](##ReverseMath.IsBinaryTree.isInfinite_iff)).
* `IsPath T X`: the set `X` is a path through `T`: for every `n`, the length-`n` initial segment
  of the characteristic function of `X` lies in `T`. Paths are sets rather than functions
  `ℕ → 2` as in Simpson, and the coding is Foundation's rather than Simpson's. Over `RCA₀` the
  versions are equivalent: [`Principles.TreePaths`](##ReverseMath.Principles.TreePaths) defines
  Simpson's function paths and proves `WKL ↔ WKLFun`
  ([`wkl_iff_wklFun`](##ReverseMath.wkl_iff_wklFun)). Only the coding of sequences differs from
  Simpson's.

These notions make sense, and are stated, for any model `V` of `𝗜𝚺₁`; for a model `𝔐` of
second-order arithmetic they are used with `V = 𝔐.N`.

## See also

* [`Principles.SigmaSep`](##ReverseMath.Principles.SigmaSep): `Σ⁰₁` separation, equivalent to
  `WKL` over `RCA₀` ([Simpson2009], Lemma IV.4.4).
* [`Principles.KL`](##ReverseMath.Principles.KL): König's lemma for finitely branching trees,
  equivalent to `ACA₀`.
* [`OmegaModel.Separation`](##ReverseMath.OmegaModel.Separation): the computable sets are not a
  model of `WKL₀`, so `RCA₀` does not prove `WKL`.

## References

* [Simpson2009]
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

end Trees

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
  exact _root_.lt_asymm hlt ((hT.isBinarySeq hs).lt_exp h.le)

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
  have hsub := (hT.seq ht).seqCons_znth_subset hst hl
  rcases (hT.isBinarySeq ht).2 _ hl with hb | hb <;> rw [hb] at hsub
  · exact absurd (h₀ t ht hsub)
      (not_lt.2 (le_trans (le_self_add.trans (le_self_add.trans le_self_add)) hm))
  · exact absurd (h₁ t ht hsub)
      (not_lt.2 (le_trans (le_add_self.trans (le_self_add.trans le_self_add)) hm))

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

private lemma eq_aux (hs : Extendible T s) (ht : IsLeftmost T t) (htseq : Seq t) {j : V}
    (hj : j < lh s) (hjt : j < lh t) (heq : s ↾ under j = t ↾ under j)
    (h₀ : znth s j = 0) (h₁ : znth t j = 1) : False := by
  have hjt' : j ≤ lh t := hjt.le
  refine ht (t ↾ under j) (htseq.restr hjt') (restr_subset_self _ _)
    (by rwa [htseq.restr_lh hjt']) (by rwa [htseq.restr_lh hjt']) ?_
  rw [← heq, ← h₀, ← hs.1.restr_succ hj]
  exact hs.mono (hs.1.restr (succ_le_iff_lt.2 hj)) (restr_subset_self _ _)

/-- There is at most one leftmost extendible node of each length. -/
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
  have hrz : znth (s ↾ under (i + 1)) i = znth s i := hs.1.znth_restr hi' (lt_add_one i)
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
  /-- Weak König's Lemma holds in `𝔐`. -/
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

/-- Arithmetical induction, from arithmetical comprehension and `Σ⁰₁` (set) induction.
(`ACA₀.induction`, in [`Principles.ACA`](##ReverseMath.Principles.ACA), is not available here.) -/
private lemma arith_induction {P : 𝔐.N → Prop} (hP : 𝔐.DefinablePred .arith P) (zero : P 0)
    (succ : ∀ x, P x → P (x + 1)) (x : 𝔐.N) : P x :=
  RCA₀.induction (P := fun x ↦ x ∈ {x | P x}) zero succ x
    (Definable.mem (ACA₀.arith_comprehension P hP) (TermFn.var 0))

/-- `ACA₀` proves Weak König's Lemma: the leftmost path through the extendible nodes of an
infinite binary tree is arithmetical in the tree. -/
theorem wkl : WKL 𝔐 := by
  intro T hT hBT hinf
  refine ⟨WKL.leftmostPath T, ACA₀.arith_comprehension _ ?_,
    WKL.isPath_leftmostPath hBT fun n ↦ ?_⟩
  · simp only [WKL.Extendible, WKL.IsLeftmost]
    rm_definability
  refine arith_induction (P := fun n ↦ ∃ s, WKL.Extendible T s ∧ lh s = n ∧ WKL.IsLeftmost T s)
    (by simp only [WKL.Extendible, WKL.IsLeftmost]; rm_definability)
    ⟨∅, WKL.extendible_empty hBT hinf, lh_empty, WKL.isLeftmost_empty⟩ (fun n ih ↦ ?_) n
  obtain ⟨s, hs, hsl, hsL⟩ := ih
  obtain ⟨s', hs', hsl', hsL'⟩ := WKL.exists_leftmost_succ hBT hs hsL
  exact ⟨s', hs', hsl'.trans (congrArg (· + 1) hsl), hsL'⟩

/-- Every model of `ACA₀` is a model of `WKL₀`. -/
instance (priority := 100) toWKL₀ : WKL₀ 𝔐 where
  wkl := wkl

end ACA₀

end ReverseMath
