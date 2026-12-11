module

public import ReverseMath.Principles.WKL

/-!
# Paths through binary trees: sets versus functions

Over `RCA₀`, paths through binary trees given as sets (`IsPath`, as in
[`Principles.Trees`](##ReverseMath.Principles.Trees), used by
[`Principles.WKL`](##ReverseMath.Principles.WKL)) and as functions `ℕ → {0, 1}` of the model
(`IsFunPath`, Simpson's form, [Simpson2009], §I.10 and §IV.1) are interchangeable.

## Main definitions

* `WKLFun`: Weak König's Lemma with function paths.

## Main results

* `RCA₀.exists_isPath_iff_exists_isFunPath`: over `RCA₀`, a binary tree has a set path iff it has
  a function path.
* `RCA₀.wkl_iff_wklFun`: over `RCA₀`, `WKL` is equivalent to `WKLFun`.
* `RCA₀.exists_chain_of_isFunPath`: a function path in a tree has its initial segments as a
  function of the model.
* `RCA₀.exists_isFunPath_iff_exists_isPruned`: a tree, binary or not, has a function path iff it has
  a set of nodes that contains the empty sequence and with every node also a child of it. This
  shows that "`T` has a path" is a `Σ¹₁` property of `T`.

## Implementation notes

A set path `X` gives the function path `i ↦ if i ∈ X then 1 else 0`, and a function path `f`
gives the set path `{i | f i = 1}`. Both are in the model by `Δ⁰₁` comprehension
([`RCA₀.fun_mem`](##ReverseMath.RCA₀.fun_mem), [`RCA₀.setOf_mem`](##ReverseMath.RCA₀.setOf_mem)).
A function path through a binary tree has values in `{0, 1}`, since its initial segments are
binary sequences.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- Weak König's Lemma with function paths: every infinite binary tree of `𝔐` has a function
path in `𝔐`. -/
def WKLFun (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ T ∈ 𝔐.sets, IsBinaryTree T → IsInfinite T → ∃ f ∈ 𝔐.funs, IsFunPath T f

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {T : Set 𝔐.N}

open Classical in
/-- A set path through a binary tree gives a function path: its characteristic function. -/
theorem exists_isFunPath_of_isPath {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hT : IsBinaryTree T)
    (hp : IsPath T X) :
    ∃ f ∈ 𝔐.funs, IsFunPath T f := by
  refine ⟨fun i ↦ if i ∈ X then 1 else 0, RCA₀.fun_mem (by rm_definability), fun n ↦ ?_⟩
  obtain ⟨s, hs, hl, h⟩ := hp n
  refine ⟨s, hs, hl, fun i hi ↦ ?_⟩
  have hb := (hT.isBinarySeq hs).2 i (hl ▸ hi)
  have := h i (hl ▸ hi)
  by_cases hiX : i ∈ X
  · simp only [hiX, ite_true]; exact this.2 hiX
  · simp only [hiX, ite_false]
    rcases hb with hb | hb
    · exact hb
    · exact absurd (this.1 hb) hiX

/-- A function path gives a set path: `{i | f i = 1}`, a set of `𝔐`. -/
theorem exists_isPath_of_isFunPath {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (h : IsFunPath T f) :
    ∃ X ∈ 𝔐.sets, IsPath T X := by
  have := Model.DefinableFn.of_mem_funs hf
  refine ⟨{i | f i = 1}, RCA₀.setOf_mem (by rm_definability), fun n ↦ ?_⟩
  obtain ⟨s, hs, hl, hz⟩ := h n
  exact ⟨s, hs, hl, fun i hi ↦ by simp [hz i hi]⟩

/-- Over `RCA₀`, a binary tree has a set path iff it has a function path. -/
theorem exists_isPath_iff_exists_isFunPath (hT : IsBinaryTree T) :
    (∃ X ∈ 𝔐.sets, IsPath T X) ↔ ∃ f ∈ 𝔐.funs, IsFunPath T f :=
  ⟨fun ⟨_, hX, hp⟩ ↦ exists_isFunPath_of_isPath hX hT hp,
    fun ⟨_, hf, h⟩ ↦ exists_isPath_of_isFunPath hf h⟩

/-- Over `RCA₀`, `WKL` (set paths) is equivalent to `WKLFun` (function paths). -/
theorem wkl_iff_wklFun : WKL 𝔐 ↔ WKLFun 𝔐 :=
  ⟨fun h T hT hB hI ↦ (exists_isPath_iff_exists_isFunPath hB).1 (h T hT hB hI),
   fun h T hT hB hI ↦ (exists_isPath_iff_exists_isFunPath hB).2 (h T hT hB hI)⟩

/-- A function path `f` through a tree gives its initial segments `p k = ⟨f 0, …, f (k - 1)⟩` as a
function `p` of the model; they are nodes of the tree, extending each other. -/
theorem exists_chain_of_isFunPath (hT : IsTree T) {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (h : IsFunPath T f) :
    ∃ p ∈ 𝔐.funs, (∀ k, p k ∈ T ∧ lh (p k) = k) ∧ ∀ k i, i < k → znth (p k) i = f i := by
  have := Model.DefinableFn.of_mem_funs hf
  obtain ⟨p, hp, -, -, hpl, hpz⟩ := RCA₀.exists_primrecPath (fun s ↦ f (lh s))
  have hz (k i : 𝔐.N) (hi : i < k) : znth (p k) i = f i := by
    rw [hpz k i hi, (hpl i).2]
  refine ⟨p, hp, fun k ↦ ⟨?_, (hpl k).2⟩, hz⟩
  obtain ⟨s, hs, hl, hsz⟩ := h k
  have : s = p k := (hT.seq hs).ext_znth (hpl k).1 (hl.trans (hpl k).2.symm)
    fun i hi ↦ (hsz i (hl ▸ hi)).trans (hz k i (hl ▸ hi)).symm
  exact this ▸ hs

/-- A tree `T` has a path iff there is a set `E` of nodes of `T` that contains the empty sequence
and is *pruned*: every node in `E` has a child in `E`, that is, an extension by one entry. The
initial segments of a path form such a set. Conversely, going from child to child in `E`, starting
at the empty sequence, gives a path.

So "`T` has a path" is a `Σ¹₁` property of `T`: it says that there is a set `E` with a property that
is arithmetical, that is, defined without quantifiers over sets. -/
theorem exists_isFunPath_iff_exists_isPruned (hT : IsTree T) :
    (∃ f ∈ 𝔐.funs, IsFunPath T f) ↔ ∃ E ∈ 𝔐.sets, ∅ ∈ E ∧ IsPruned T E := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨p, hp, hpT, hpz⟩ := exists_chain_of_isFunPath hT hf h
    refine ⟨{s | p (lh s) = s}, setOf_mem, ?_, fun t ht ↦ ht ▸ (hpT _).1, fun t ht ↦ ?_⟩
    · exact (hT.seq (hpT _).1).ext_znth seq_empty (by rw [(hpT _).2])
        fun i hi ↦ absurd hi (by simp [(hpT _).2])
    · have hts : Seq t := by have := hT.seq (hpT (lh t)).1; rwa [ht] at this
      have htf : ∀ i < lh t, znth t i = f i := fun i hi ↦ by
        have := hpz (lh t) i hi; rwa [ht] at this
      refine ⟨f (lh t), (hT.seq (hpT _).1).ext_znth (hts.seqCons _) (hpT _).2 fun i hi ↦ ?_⟩
      rw [(hpT _).2] at hi
      rw [hpz _ i hi, znth_seqCons_eq_of_forall hts htf i hi]
  · rintro ⟨E, hE, h0, h⟩
    obtain ⟨f, hf, hp, -⟩ := h.exists_isFunPath hT hE h0
    exact ⟨f, hf, hp⟩

end RCA₀

end ReverseMath
