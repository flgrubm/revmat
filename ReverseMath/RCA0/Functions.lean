module

public import ReverseMath.Model.DefinableFn
public import ReverseMath.RCA0.Basic

/-!
# Functions in models of `RCA₀`

In `L₂` a function `f : ℕ → ℕ` is a set of pairs: one pair `⟪n, m⟫` for each `n` (Simpson,
§II.3). Here a function of a model is a Lean function `f : 𝔐.N → 𝔐.N` whose graph is a set of
the model, `f ∈ 𝔐.funs`; it can then be applied, composed and rewritten with as in Lean, and
`rm_definability` treats `f x` as a definable function. Every set-coded function in Simpson's
sense is `graph f` for exactly one such `f`.

## Main definitions and results

* `Model.graph f`, `Model.funs`: the functions of a model.
* `RCA₀.fun_mem`: a function with a `Σ⁰₁`-definable graph is a function of the model
  (Simpson, Lemma II.3.?: `Δ⁰₁` comprehension for graphs).
* `RCA₀.exists_seq`: the values of a definable function below `l` form a finite sequence.
* `RCA₀.primrec`: definition by primitive recursion (Simpson, Theorem II.3.4).
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The graph `{⟪n, f n⟫ | n}` of a function, coded with Foundation's pairing. -/
def graph (f : 𝔐.N → 𝔐.N) : Set 𝔐.N := {p | ∃ n, p = ⟪n, f n⟫}

@[simp] lemma pair_mem_graph {f : 𝔐.N → 𝔐.N} {n m : 𝔐.N} : ⟪n, m⟫ ∈ graph f ↔ m = f n := by
  sorry

lemma graph_injective : Function.Injective (graph : (𝔐.N → 𝔐.N) → Set 𝔐.N) := by
  sorry

variable (𝔐) in
/-- The functions of `𝔐`: those whose graph is a set of `𝔐`. -/
def funs : Set (𝔐.N → 𝔐.N) := {f | graph f ∈ 𝔐.sets}

/-- A set of `𝔐` that codes a total function in Simpson's sense is the graph of a function of
`𝔐`. -/
lemma exists_mem_funs_of_isFunction {F : Set 𝔐.N} (hF : F ∈ 𝔐.sets)
    (htot : ∀ n, ∃ m, ⟪n, m⟫ ∈ F) (huniq : ∀ n m m', ⟪n, m⟫ ∈ F → ⟪n, m'⟫ ∈ F → m = m')
    (hpair : ∀ p ∈ F, ∃ n m, p = ⟪n, m⟫) : ∃ f ∈ 𝔐.funs, graph f = F := by
  sorry

/-- The functions of `𝔐` are definable functions. -/
lemma DefinableFn.of_mem_funs {F : 𝔐.N → 𝔐.N} (hF : F ∈ 𝔐.funs) :
    DefinableFn (k := 1) fun v ↦ F (v 0) := by
  sorry

end Model

attribute [aesop safe apply (rule_sets := [RMDefinability])] Model.DefinableFn.of_mem_funs

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- A function whose graph is `Σ⁰₁`-definable with parameters is a function of the model:
`Δ⁰₁` comprehension applied to its graph. -/
theorem fun_mem {f : 𝔐.N → 𝔐.N}
    (hf : Model.DefinableFn (k := 1) fun v ↦ f (v 0) := by rm_definability) : f ∈ 𝔐.funs := by
  sorry

/-- The values of a definable function below `l` form a finite sequence of length `l`. -/
theorem exists_seq {f : 𝔐.N → 𝔐.N} (l : 𝔐.N)
    (hf : Model.DefinableFn (k := 1) fun v ↦ f (v 0) := by rm_definability) :
    ∃ s, Seq s ∧ lh s = l ∧ ∀ i < l, znth s i = f i := by
  sorry

/-- **Primitive recursion** (Simpson, Theorem II.3.4): a function of the model with `f 0 = a`
and `f (n + 1) = g n (f n)`, for `g` with a definable graph. -/
theorem primrec (a : 𝔐.N) {g : 𝔐.N → 𝔐.N → 𝔐.N}
    (hg : Model.DefinableFn (k := 2) fun v ↦ g (v 0) (v 1) := by rm_definability) :
    ∃ f ∈ 𝔐.funs, f 0 = a ∧ ∀ n, f (n + 1) = g n (f n) := by
  sorry

end RCA₀

end ReverseMath
