module

public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.WKL

/-!
# König's lemma

König's lemma: every infinite, finitely branching tree has a path. Simpson's Theorem III.7.2
shows that over `RCA₀` it is equivalent to arithmetical comprehension.

* `ACA₀ ⊢ KL`. Arithmetical comprehension gives the set of nodes with infinitely many
  extensions. Every such node has such a child, because the tree is finitely branching
  (arithmetical bounding). The leftmost path through these nodes is built by primitive
  recursion.
* `KL → ACA`, through the ranges of injections (`Principles/ACA.lean`). Given an injective `f`,
  take the tree of sequences `σ` such that, for each `i < lh σ`, either `σ i = 0` and no `j < lh σ`
  has `f j = i`, or `σ i = j + 1` with `f j = i`. It is infinite and finitely branching (by
  injectivity, at most two values at each node). Along a path `g`, `i ∈ range f ↔ g i ≠ 0`.

Trees consist of finite sequences coded by Foundation's `Seq`. Paths are functions of the
model.

## Main definitions and results

* `IsTree`, `IsFinitelyBranching`, `IsPathFn`.
* `KL 𝔐`: König's lemma holds in `𝔐`.
* `ACA₀.kl`, `RCA₀.rangeInj_of_kl`, `RCA₀.kl_iff_aca`.
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

section Trees

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `T` is a tree: a set of finite sequences closed under initial segments. -/
def IsTree (T : Set V) : Prop :=
  (∀ s ∈ T, Seq s) ∧ ∀ s ∈ T, ∀ t : V, Seq t → t ⊆ s → t ∈ T

/-- Each node of `T` has only finitely many immediate successors: their last entries are
bounded. -/
def IsFinitelyBranching (T : Set V) : Prop :=
  ∀ s ∈ T, ∃ b, ∀ x, s ⁀' x ∈ T → x < b

/-- The function `f` is a path through `T`: every finite initial segment of `f` is in `T`. -/
def IsPathFn (T : Set V) (f : V → V) : Prop :=
  ∀ n, ∃ s ∈ T, lh s = n ∧ ∀ i < n, znth s i = f i

end Trees

/-- König's lemma holds in `𝔐`: every infinite, finitely branching tree of `𝔐` has a path that
is a function of `𝔐`. -/
def KL (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ T ∈ 𝔐.sets, IsTree T → IsFinitelyBranching T → IsInfinite T → ∃ f ∈ 𝔐.funs, IsPathFn T f

variable {𝔐 : Model.{u}}

/-- `ACA₀` proves König's lemma. -/
theorem ACA₀.kl [ACA₀ 𝔐] : KL 𝔐 := by
  sorry

/-- Over `RCA₀`, König's lemma gives the ranges of injective functions. -/
theorem RCA₀.rangeInj_of_kl [RCA₀ 𝔐] (h : KL 𝔐) : RangeInj 𝔐 := by
  sorry

/-- **Simpson, Theorem III.7.2**: over `RCA₀`, König's lemma is equivalent to arithmetical
comprehension. -/
theorem RCA₀.kl_iff_aca [RCA₀ 𝔐] : KL 𝔐 ↔ ACA 𝔐 := by
  sorry

end ReverseMath
