module

public import ReverseMath.Principles.WKL
public import ReverseMath.RCA0.Functions

/-!
# Paths through binary trees: sets versus functions

Over `RCA₀`, paths through binary trees given as sets (as in [`Principles.WKL`](##ReverseMath.WKL))
and as functions `ℕ → {0, 1}` of the model (Simpson's form, [Simpson2009], §I.10 and §IV.1)
are interchangeable, and a binary tree is infinite iff it has elements of every length.

## Main definitions

* `IsFunPath T f`: the function `f` of the model is a path through `T`.
* `WKLFun`: Weak König's Lemma with function paths.

## Main results

* `exists_isPath_iff_exists_isFunPath`: over `RCA₀`, a binary tree has a set path iff it has a
  function path.
* `wkl_iff_wklFun`: over `RCA₀`, `WKL` is equivalent to `WKLFun`.
* `IsBinaryTree.isInfinite_iff`: a binary tree is infinite iff it has elements of every length
  (in any model of `𝗜𝚺₁`).

## Implementation notes

The sequence `⟨f 0, …, f (n - 1)⟩` is the sequence `s` with `lh s = n` and `znth s i = f i` for
`i < n`; it exists by [`RCA₀.exists_seq`](##ReverseMath.RCA₀.exists_seq).

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

section Length

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {T : Set V}

/-- A binary tree is infinite iff it has elements of every length. -/
theorem IsBinaryTree.isInfinite_iff (hT : IsBinaryTree T) :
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

end Length

section FunPath

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `f` is a function path through `T` (Simpson's paths): `f` is a function of `𝔐` with values in
`{0, 1}` such that, for every `n`, the sequence `⟨f 0, …, f (n - 1)⟩` is in `T`. -/
def IsFunPath (T : Set 𝔐.N) (f : 𝔐.N → 𝔐.N) : Prop :=
  f ∈ 𝔐.funs ∧ (∀ i, f i = 0 ∨ f i = 1) ∧
    ∀ n, ∃ s ∈ T, Seq s ∧ lh s = n ∧ ∀ i < n, znth s i = f i

/-- Weak König's Lemma with function paths: every infinite binary tree of `𝔐` has a function
path in `𝔐`. -/
def WKLFun (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ T ∈ 𝔐.sets, IsBinaryTree T → IsInfinite T → ∃ f, IsFunPath T f

end FunPath

section RCA

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {T : Set 𝔐.N}

open Classical in
/-- A set path through a binary tree gives a function path: its characteristic function. -/
theorem IsPath.isFunPath {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hT : IsBinaryTree T)
    (hp : IsPath T X) :
    IsFunPath T (fun i ↦ if i ∈ X then 1 else 0) := by
  refine ⟨RCA₀.fun_mem (by rm_definability), fun i ↦ ?_, ?_⟩
  · by_cases h : i ∈ X <;> simp only [h, ite_true, ite_false, true_or, or_true]
  intro n
  obtain ⟨s, hs, hl, h⟩ := hp n
  refine ⟨s, hs, hT.seq hs, hl, fun i hi ↦ ?_⟩
  have hb := (hT.isBinarySeq hs).2 i (hl ▸ hi)
  have := h i hi
  by_cases hiX : i ∈ X
  · simp only [hiX, ite_true]; exact this.2 hiX
  · simp only [hiX, ite_false]
    rcases hb with hb | hb
    · exact hb
    · exact absurd (this.1 hb) hiX

/-- A function path gives a set path: `{i | f i = 1}`, a set of `𝔐`. -/
theorem IsFunPath.isPath {f : 𝔐.N → 𝔐.N} (hf : IsFunPath T f) :
    {i | f i = 1} ∈ 𝔐.sets ∧ IsPath T {i | f i = 1} := by
  obtain ⟨hmem, hb, h⟩ := hf
  refine ⟨?_, fun n ↦ ?_⟩
  · have := Model.DefinableFn.of_mem_funs hmem
    exact RCA₀.setOf_mem (by rm_definability)
  · obtain ⟨s, hs, -, hl, hz⟩ := h n
    exact ⟨s, hs, hl, fun i hi ↦ by simp [hz i hi]⟩

/-- Over `RCA₀`, a binary tree has a set path iff it has a function path. -/
theorem exists_isPath_iff_exists_isFunPath (hT : IsBinaryTree T) :
    (∃ X ∈ 𝔐.sets, IsPath T X) ↔ ∃ f, IsFunPath T f :=
  ⟨fun ⟨_, hX, hp⟩ ↦ ⟨_, hp.isFunPath hX hT⟩, fun ⟨_, hf⟩ ↦ ⟨_, hf.isPath⟩⟩

/-- Over `RCA₀`, `WKL` (set paths) is equivalent to `WKLFun` (function paths). -/
theorem wkl_iff_wklFun : WKL 𝔐 ↔ WKLFun 𝔐 :=
  ⟨fun h T hT hB hI ↦ (exists_isPath_iff_exists_isFunPath hB).1 (h T hT hB hI),
   fun h T hT hB hI ↦ (exists_isPath_iff_exists_isFunPath hB).2 (h T hT hB hI)⟩

/-- Over `RCA₀`, a function `f` of the model with values in `{0, 1}` is a path through `T` as soon
as every sequence `⟨f 0, …, f (n - 1)⟩` is in `T`; these sequences exist by
[`RCA₀.exists_seq`](##ReverseMath.RCA₀.exists_seq). -/
theorem IsFunPath.of_forall {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (hb : ∀ i, f i = 0 ∨ f i = 1)
    (h : ∀ n s : 𝔐.N, Seq s → lh s = n → (∀ i < n, znth s i = f i) → s ∈ T) : IsFunPath T f := by
  have hd := Model.DefinableFn.of_mem_funs hf
  refine ⟨hf, hb, fun n ↦ ?_⟩
  obtain ⟨s, hs, hl, hz⟩ := RCA₀.exists_seq (f := f) n
  exact ⟨s, h n s hs hl hz, hs, hl, hz⟩

end RCA

end ReverseMath
