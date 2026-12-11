module

public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.Trees

/-!
# König's lemma

König's lemma says that every infinite, finitely branching tree has a path. Over
[`RCA₀`](##ReverseMath.RCA₀) it is equivalent to arithmetical comprehension ([Simpson2009], Theorem
III.7.2; stated by [Friedman1975]). The lemma is due to [Konig1927].

## Main definitions

* `KL`: König's lemma holds in the model.

## Main results

* `ACA₀.kl`: [`ACA₀`](##ReverseMath.ACA₀) proves König's lemma.
* `RCA₀.rangeInj_of_kl`: König's lemma gives the range of every injection.
* `RCA₀.kl_iff_aca`: over `RCA₀`, `KL ↔ ACA` ([Simpson2009], Theorem III.7.2).
* `IsTree.exists_le_lh`, `IsTree.exists_extendible_seqCons`: in `ACA₀`, an infinite, finitely
  branching tree has nodes of every length, and its extendible nodes have extendible children.

## Implementation notes

Trees, finite branching and function paths (`IsTree`, `IsFinitelyBranching`, `IsFunPath`) are
defined in [`Principles.Trees`](##ReverseMath.Principles.Trees), with the notation for finite
sequences. Paths are functions of the model.

* `ACA₀ ⊢ KL`. Arithmetical comprehension gives the set of nodes with infinitely many
  extensions. Every such node has such a child, because the tree is finitely branching
  (arithmetical bounding). The leftmost path through these nodes is built by primitive
  recursion ([`RCA₀.exists_isFunPath`](##ReverseMath.RCA₀.exists_isFunPath)).
* `KL → ACA`, through the ranges of injections
  ([`Principles.ACA`](##ReverseMath.Principles.ACA)). Given an injective `f`, take the tree of
  sequences `σ` such that, for each `i < lh σ`, either `σ i = 0` and no `j < lh σ` has `f j = i`,
  or `σ i = j + 1` with `f j = i`. It is infinite and finitely branching (by injectivity, at most
  two values at each node). Along a path `g`, `i ∈ range f ↔ g i ≠ 0`.

## See also

* [`Principles.ACA`](##ReverseMath.Principles.ACA): arithmetical comprehension and `RangeInj`.
* [`Principles.Trees`](##ReverseMath.Principles.Trees): trees and paths.
* [`Principles.WKL`](##ReverseMath.Principles.WKL): weak König's lemma, for binary trees.

## References

* [Friedman1975]
* [Konig1927]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- König's lemma holds in `𝔐`: every infinite, finitely branching tree of `𝔐` has a path that
is a function of `𝔐`. -/
def KL (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ T ∈ 𝔐.sets, IsTree T → IsFinitelyBranching T → IsInfinite T → ∃ f ∈ 𝔐.funs, IsFunPath T f

variable {𝔐 : Model.{u}}

/-! ### `ACA₀` proves König's lemma -/

namespace IsTree

variable [ACA₀ 𝔐] {T : Set 𝔐.N}

/-- In `ACA₀`, an infinite, finitely branching tree has elements of every length. Otherwise all
its elements are shorter than some `n`, and arithmetical induction on `l ≤ n`, with arithmetical
bounding over the finitely many children of each node, bounds the elements shorter than `l`. -/
theorem exists_le_lh (hT : IsTree T) (hTs : T ∈ 𝔐.sets) (hfb : IsFinitelyBranching T)
    (hinf : IsInfinite T) (n : 𝔐.N) : ∃ s ∈ T, n ≤ lh s := by
  by_contra! hn
  have key (l : 𝔐.N) : ∃ b, ∀ t ∈ T, lh t < l → t < b := by
    refine ACA₀.induction (P := fun l ↦ ∃ b, ∀ t ∈ T, lh t < l → t < b)
      ⟨0, fun t _ h ↦ absurd h (not_neg _)⟩ (fun l ⟨b, hb⟩ ↦ ?_) l
    have hc (s : 𝔐.N) (_ : s < b) : ∃ c, s ∈ T → ∀ x, s ⁀' x ∈ T → x < c := by
      by_cases hs : s ∈ T
      · exact (hfb s hs).imp fun c hc _ ↦ hc
      · exact ⟨0, fun h ↦ absurd h hs⟩
    obtain ⟨C, hC⟩ := ACA₀.bounding hc
    -- the elements of a node of length `≤ l` are below `b + ⟪l, C⟫`
    refine ⟨Exp.exp (b + ⟪l, C⟫), fun t ht hlt ↦ lt_exp_iff.2 fun u hu ↦ ?_⟩
    rcases (hT.seq ht).cases with rfl | ⟨x, s, hs, rfl⟩
    · exact absurd hu (not_mem_empty u)
    have hsl : lh s < l := by rwa [hs.lh_seqCons, lt_succ_iff_le, succ_le_iff_lt] at hlt
    have hsT : s ∈ T := hT.mem_of_subset ht hs (Seq.subset_seqCons s x)
    obtain ⟨c, hcC, hc⟩ := hC s (hb s hsT hsl)
    obtain ⟨i, y, rfl⟩ : ∃ i y, u = ⟪i, y⟫ := ⟨π₁ u, π₂ u, (pair_unpair u).symm⟩
    rcases mem_seqCons_iff.1 hu with ⟨rfl, rfl⟩ | hu
    · exact (pair_lt_pair hsl ((hc hsT y ht).trans hcC)).trans_le le_add_self
    · exact ((lt_of_mem hu).trans (hb s hsT hsl)).trans_le le_self_add
  obtain ⟨b, hb⟩ := key n
  obtain ⟨t, ht, hbt⟩ := hinf b
  exact lt_asymm hbt (hb t ht (hn t ht))

/-- In `ACA₀`, the root of an infinite, finitely branching tree is extendible. -/
theorem extendible_empty (hT : IsTree T) (hTs : T ∈ 𝔐.sets) (hfb : IsFinitelyBranching T)
    (hinf : IsInfinite T) : Extendible T ∅ :=
  ⟨seq_empty, fun m ↦
    let ⟨t, ht, hm⟩ := hT.exists_le_lh hTs hfb hinf m; ⟨t, ht, empty_subset t, hm⟩⟩

/-- In `ACA₀`, every extendible node of a finitely branching tree has an extendible child:
otherwise arithmetical bounding over its finitely many children bounds the lengths of its
extensions. -/
theorem exists_extendible_seqCons (hT : IsTree T) (hTs : T ∈ 𝔐.sets)
    (hfb : IsFinitelyBranching T) {s : 𝔐.N} (hs : Extendible T s) :
    ∃ x, Extendible T (s ⁀' x) := by
  by_contra! hne
  obtain ⟨c, hc⟩ := hfb s (hs.mem hT)
  have hm (x : 𝔐.N) (_ : x < c) : ∃ m, ∀ t ∈ T, s ⁀' x ⊆ t → lh t < m := by
    simpa [Extendible, hs.1.seqCons x] using hne x
  obtain ⟨M, hM⟩ := ACA₀.bounding hm
  obtain ⟨t, ht, hst, hlt⟩ := hs.2 (M + (lh s + 1))
  have hl : lh s < lh t := (lt_add_one _).trans_le (le_add_self.trans hlt)
  have hsub := (hT.seq ht).seqCons_znth_subset hst hl
  obtain ⟨m, hmM, hm⟩ := hM _ (hc _ (hT.mem_of_subset ht (hs.1.seqCons _) hsub))
  exact absurd ((hm t ht hsub).trans hmM) (not_lt.2 (le_self_add.trans hlt))

end IsTree

/-- `ACA₀` proves König's lemma ([Simpson2009], Theorem III.7.2, (1) → (2)): the extendible nodes
form a set by arithmetical comprehension, and the leftmost path through them is a path through the
tree. -/
theorem ACA₀.kl [ACA₀ 𝔐] : KL 𝔐 := by
  intro T hTs hT hfb hinf
  obtain ⟨f, hf, hpath⟩ := RCA₀.exists_isFunPath (E := {s | Extendible T s})
    (ACA₀.setOf_mem (P := fun s ↦ Seq s ∧ ∀ m, ∃ t ∈ T, s ⊆ t ∧ m ≤ lh t))
    (hT.extendible_empty hTs hfb hinf) fun _ hs ↦ hT.exists_extendible_seqCons hTs hfb hs
  exact ⟨f, hf, hpath.mono fun _ hs ↦ hs.mem hT⟩

/-! ### König's lemma implies arithmetical comprehension -/

section RangeTree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {f : V → V}

/-- The tree of the reversal `KL → ACA` for `f`: the sequences `σ` whose entry `σ i` is `j + 1`
for some `j` with `f j = i`, or `0` if no `j < lh σ` has `f j = i`. -/
private def rangeTree (f : V → V) : Set V :=
  {σ | Seq σ ∧ ∀ i < lh σ,
    (znth σ i = 0 ∧ ∀ j < lh σ, f j ≠ i) ∨ ∃ j < znth σ i, znth σ i = j + 1 ∧ f j = i}

/-- `rangeTree f` is a tree: an initial segment satisfies the conditions on fewer entries, with
fewer `j < lh σ` to rule out. -/
private lemma isTree_rangeTree : IsTree (rangeTree f) := by
  refine ⟨fun σ hσ ↦ hσ.1, fun σ ⟨hσ, h⟩ t ht hts ↦ ⟨ht, fun i hi ↦ ?_⟩⟩
  obtain ⟨hl, hz⟩ := (ht.subset_iff hσ).1 hts
  rw [hz i hi]
  exact (h i (hi.trans_le hl)).imp (fun ⟨h₀, hj⟩ ↦ ⟨h₀, fun j hj' ↦ hj j (hj'.trans_le hl)⟩) id

/-- By injectivity, a node of `rangeTree f` has at most two children. -/
private lemma isFinitelyBranching_rangeTree (hf : Function.Injective f) :
    IsFinitelyBranching (rangeTree f) := by
  rintro s ⟨hs, -⟩
  have key (x : V) (hx : s ⁀' x ∈ rangeTree f) : x = 0 ∨ ∃ j, x = j + 1 ∧ f j = lh s := by
    have := hx.2 (lh s) (by rw [hs.lh_seqCons]; exact lt_add_one _)
    rw [hs.znth_seqCons_lh] at this
    exact this.imp And.left fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩
  by_cases hex : ∃ j, f j = lh s
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j + 1 + 1, fun x hx ↦ ?_⟩
    rcases key x hx with rfl | ⟨j', rfl, hj'⟩
    · simp
    · rw [hf (hj'.trans hj.symm)]
      exact lt_add_one _
  · refine ⟨1, fun x hx ↦ ?_⟩
    rcases key x hx with rfl | ⟨j, -, hj⟩
    · exact one_pos
    · exact absurd ⟨j, hj⟩ hex

end RangeTree

/-- `rangeTree f` is `Δ⁰₁` in `f`. -/
private lemma rangeTree_mem [RCA₀ 𝔐] {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) :
    rangeTree f ∈ 𝔐.sets :=
  RCA₀.setOf_mem

/-- Over `RCA₀`, `rangeTree f` has nodes of every length `l`: entry `i` is `j + 1` if `f j = i`
for some `j < l`, and `0` otherwise. -/
private lemma exists_mem_rangeTree [RCA₀ 𝔐] {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hinj : Function.Injective f) (l : 𝔐.N) : ∃ σ ∈ rangeTree f, lh σ = l := by
  -- the graph of the entries
  let R (i y : 𝔐.N) : Prop := (∃ j < l, f j = i ∧ y = j + 1) ∨ (∀ j < l, f j ≠ i) ∧ y = 0
  have hR : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 2 → 𝔐.N ↦ R (v 1) (v 0) := by rm_definability
  classical
  let w (i : 𝔐.N) : 𝔐.N := if ∃ j < l, f j = i then Function.invFun f i + 1 else 0
  have hw (i y : 𝔐.N) : y = w i ↔ R i y := by
    by_cases h : ∃ j < l, f j = i
    · obtain ⟨j, hj, rfl⟩ := h
      simp only [w, R, ite_eq_left (⟨j, hj, rfl⟩ : ∃ j' < l, f j' = f j),
        Function.leftInverse_invFun hinj j]
      constructor
      · rintro rfl
        exact .inl ⟨j, hj, rfl, rfl⟩
      · rintro (⟨j', -, hj', rfl⟩ | ⟨h', -⟩)
        · rw [hinj hj']
        · exact absurd rfl (h' j hj)
    · simp only [w, R, ite_eq_right h]
      push Not at h
      constructor
      · exact fun hy ↦ .inr ⟨h, hy⟩
      · rintro (⟨j, hj, hfj, -⟩ | ⟨-, hy⟩)
        · exact absurd hfj (h j hj)
        · exact hy
  obtain ⟨σ, hσ, hl, hz⟩ := RCA₀.exists_seq (f := w) l (hR.of_iff fun v ↦ (hw _ _).symm)
  refine ⟨σ, ⟨hσ, fun i hi ↦ ?_⟩, hl⟩
  rw [hl] at hi ⊢
  rcases (hw i (znth σ i)).1 (hz i hi) with ⟨j, -, hfj, h⟩ | ⟨h, h0⟩
  · exact .inr ⟨j, h ▸ lt_add_one j, h, hfj⟩
  · exact .inl ⟨h0, h⟩

/-- Over `RCA₀`, `rangeTree f` is infinite: it has nodes of every length. -/
private lemma isInfinite_rangeTree [RCA₀ 𝔐] {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hinj : Function.Injective f) : IsInfinite (rangeTree f) := by
  intro n
  obtain ⟨σ, hσ, hl⟩ := exists_mem_rangeTree hf hinj (2 * n + 1)
  refine ⟨σ, hσ, not_le.1 fun h ↦ ?_⟩
  have hlh : 2 * n + 1 ≤ 2 * σ := hl ▸ lh_bound σ
  exact (lt_add_one (2 * n)).not_ge (hlh.trans (by gcongr))

/-- Over `RCA₀`, König's lemma gives the ranges of injective functions ([Simpson2009], Theorem
III.7.2).

Proof: `rangeTree f` is an infinite finitely branching tree; along a path `g` through it,
`i` is in the range of `f` iff `g i ≠ 0`. So the range is the set `{i | g i ≠ 0}` of the model. -/
theorem RCA₀.rangeInj_of_kl [RCA₀ 𝔐] (h : KL 𝔐) : RangeInj 𝔐 := by
  intro f hf hinj
  obtain ⟨g, hg, hpath⟩ := h _ (rangeTree_mem hf) isTree_rangeTree
    (isFinitelyBranching_rangeTree hinj) (isInfinite_rangeTree hf hinj)
  -- along the path `g`, `i ∈ range f ↔ g i ≠ 0`
  have hrange : Set.range f = {i | g i ≠ 0} := by
    ext i
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨s, ⟨-, hs⟩, hl, hsg⟩ := hpath (f j + j + 1)
      have hi : f j < f j + j + 1 := le_self_add.trans_lt (lt_add_one _)
      rcases hs (f j) (hl ▸ hi) with ⟨-, hne⟩ | ⟨j', -, hj', -⟩
      · exact absurd rfl (hne j (hl ▸ le_add_self.trans_lt (lt_add_one _)))
      · rw [← hsg _ hi, hj']
        simp
    · intro hi
      obtain ⟨s, ⟨-, hs⟩, hl, hsg⟩ := hpath (i + 1)
      rcases hs i (hl ▸ lt_add_one i) with ⟨h0, -⟩ | ⟨j, -, -, hj⟩
      · exact absurd ((hsg i (lt_add_one i)).symm.trans h0) hi
      · exact ⟨j, hj⟩
  rw [hrange]
  exact RCA₀.setOf_mem

/-- **[Simpson2009], Theorem III.7.2**: over `RCA₀`, König's lemma is equivalent to arithmetical
comprehension. -/
theorem RCA₀.kl_iff_aca [RCA₀ 𝔐] : KL 𝔐 ↔ ACA 𝔐 := by
  refine ⟨fun h ↦ RCA₀.aca_iff_rangeInj.2 (RCA₀.rangeInj_of_kl h), fun h ↦ ?_⟩
  have : ACA₀ 𝔐 := (aca₀_iff 𝔐).2 ⟨inferInstance, h⟩
  exact ACA₀.kl

end ReverseMath
