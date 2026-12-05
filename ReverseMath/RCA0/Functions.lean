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

/-- The pair `⟪n, m⟫` is in the graph of `f` iff `m = f n`. -/
@[simp] lemma pair_mem_graph {f : 𝔐.N → 𝔐.N} {n m : 𝔐.N} : ⟪n, m⟫ ∈ graph f ↔ m = f n := by
  simp [graph]

/-- A function is determined by its graph. -/
lemma graph_injective : Function.Injective (graph : (𝔐.N → 𝔐.N) → Set 𝔐.N) := by
  intro f g h
  funext n
  exact pair_mem_graph.1 (h ▸ pair_mem_graph.2 rfl)

variable (𝔐) in
/-- The functions of `𝔐`: those whose graph is a set of `𝔐`. -/
def funs : Set (𝔐.N → 𝔐.N) := {f | graph f ∈ 𝔐.sets}

/-- A set of `𝔐` that codes a total function in Simpson's sense is the graph of a function of
`𝔐`. -/
lemma exists_mem_funs_of_isFunction {F : Set 𝔐.N} (hF : F ∈ 𝔐.sets)
    (htot : ∀ n, ∃ m, ⟪n, m⟫ ∈ F) (huniq : ∀ n m m', ⟪n, m⟫ ∈ F → ⟪n, m'⟫ ∈ F → m = m')
    (hpair : ∀ p ∈ F, ∃ n m, p = ⟪n, m⟫) : ∃ f ∈ 𝔐.funs, graph f = F := by
  choose f hf using htot
  have hgraph : graph f = F := by
    ext p
    constructor
    · rintro ⟨n, rfl⟩
      exact hf n
    · intro hp
      obtain ⟨n, m, rfl⟩ := hpair p hp
      exact pair_mem_graph.2 (huniq n m (f n) hp (hf n))
  exact ⟨f, show graph f ∈ 𝔐.sets from hgraph ▸ hF, hgraph⟩

omit [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
/-- A unary function is definable iff the relation `y = f x` is `Σ⁰₁`-definable. -/
private lemma definableFn_iff_definableRel {f : 𝔐.N → 𝔐.N} :
    DefinableFn (k := 1) (fun v ↦ f (v 0)) ↔ 𝔐.DefinableRel (𝚺⁰ 1) fun y x ↦ y = f x :=
  Iff.rfl

/-- The functions of `𝔐` are definable functions. -/
lemma DefinableFn.of_mem_funs {F : 𝔐.N → 𝔐.N} (hF : F ∈ 𝔐.funs) :
    DefinableFn (k := 1) fun v ↦ F (v 0) :=
  definableFn_iff_definableRel.2 <|
    (Definable.mem_fn (X := graph F) hF (by simp) (.pair (.var 1) (.var 0))).of_iff
      fun _ ↦ pair_mem_graph

end Model

/- Unsafe, not safe: the conclusion matches every unary head applied to `v 0`, such as
`π₁ (v 0)` or `znth s (v 0)`. A safe rule is never backtracked, and would leave the unprovable
goal `pi₁ ∈ 𝔐.funs`. -/
attribute [aesop unsafe 80% apply (rule_sets := [RMDefinability])] Model.DefinableFn.of_mem_funs

/-! ### Facts about Foundation's sequences -/

section Seq

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private lemma znth_seqCons_of_lt {s x i : V} (hs : Seq s) (hi : i < lh s) :
    znth (s ⁀' x) i = znth s i :=
  (hs.seqCons x).znth_eq_of_mem (Seq.subset_seqCons s x (hs.znth hi))

private lemma znth_seqCons_lh {s x : V} (hs : Seq s) : znth (s ⁀' x) (lh s) = x :=
  (hs.seqCons x).znth_eq_of_mem (Seq.mem_seqCons s x)

/-- `s` lists the values at `0, …, n` of the function defined by primitive recursion from `a`
and `g`. -/
private structure IsPrimrecSeq (a : V) (g : V → V → V) (n s : V) : Prop where
  seq : Seq s
  lh_eq : lh s = n + 1
  znth_zero : znth s 0 = a
  znth_succ : ∀ i < n, znth s (i + 1) = g i (znth s i)

private lemma isPrimrecSeq_iff {a n s : V} {g : V → V → V} :
    IsPrimrecSeq a g n s ↔
      Seq s ∧ lh s = n + 1 ∧ znth s 0 = a ∧ ∀ i < n, znth s (i + 1) = g i (znth s i) :=
  ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

private lemma isPrimrecSeq_zero (a : V) (g : V → V → V) : IsPrimrecSeq a g 0 (∅ ⁀' a) where
  seq := seq_empty.seqCons a
  lh_eq := by simp
  znth_zero := by simpa using znth_seqCons_lh (x := a) (seq_empty : Seq (∅ : V))
  znth_succ i hi := absurd hi (not_neg i)

private lemma IsPrimrecSeq.seqCons {a n s : V} {g : V → V → V} (h : IsPrimrecSeq a g n s) :
    IsPrimrecSeq a g (n + 1) (s ⁀' g n (znth s n)) := by
  obtain ⟨hs, hl, h0, hstep⟩ := h
  have hn : n < lh s := hl ▸ lt_add_one n
  refine ⟨hs.seqCons _, by rw [hs.lh_seqCons, hl], ?_, fun i hi ↦ ?_⟩
  · rw [znth_seqCons_of_lt hs (pos_of_gt hn), h0]
  · rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
    · have hi' : i + 1 < lh s := hl ▸ lt_succ_iff_le.2 (succ_le_iff_lt.2 hi)
      rw [znth_seqCons_of_lt hs hi', znth_seqCons_of_lt hs ((lt_add_one i).trans hi'),
        hstep i hi]
    · rw [znth_seqCons_of_lt hs hn, ← hl, znth_seqCons_lh hs]

end Seq

section Primrec

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- Sequences listing the values of a primitive recursion agree where both are defined. -/
private lemma IsPrimrecSeq.znth_eq {a n m s t : 𝔐.N} {g : 𝔐.N → 𝔐.N → 𝔐.N}
    (hs : IsPrimrecSeq a g n s) (ht : IsPrimrecSeq a g m t) {i : 𝔐.N} (hin : i ≤ n)
    (him : i ≤ m) : znth s i = znth t i := by
  have key : ∀ i, i ≤ n → i ≤ m → znth s i = znth t i := by
    intro i
    -- Not `rm_definability`: its safe rule `DefinableFn.of_mem_funs` fires on `znth s i`.
    refine RCA₀.induction (P := fun i ↦ i ≤ n → i ≤ m → znth s i = znth t i)
      (fun _ _ ↦ hs.znth_zero.trans ht.znth_zero.symm) ?_ i <|
      .imp_sigma (.le (.var 0) (.const n)) <| .imp_sigma (.le (.var 0) (.const m)) <|
        .eq_fn (by simp) (.znth (.const s) (.var 0)) (.znth (.const t) (.var 0))
    intro i ih hin him
    have hin : i < n := succ_le_iff_lt.1 hin
    have him : i < m := succ_le_iff_lt.1 him
    rw [hs.znth_succ i hin, ht.znth_succ i him, ih hin.le him.le]
  exact key i hin him

end Primrec

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- A function whose graph is `Σ⁰₁`-definable with parameters is a function of the model:
`Δ⁰₁` comprehension applied to its graph. -/
theorem fun_mem {f : 𝔐.N → 𝔐.N}
    (hf : Model.DefinableFn (k := 1) fun v ↦ f (v 0) := by rm_definability) : f ∈ 𝔐.funs := by
  -- Not `rm_definability`: its safe rule `DefinableFn.of_mem_funs` fires on `π₂ p`.
  have hdef {c : FormulaClass} (hc : c.ContainsDelta01) :
      𝔐.DefinablePred c fun p ↦ π₂ p = f (π₁ p) :=
    .eq_fn hc (.pi₂ (.var 0)) (.comp₁ hf (.pi₁ (.var 0)))
  have h : Model.graph f = {p | π₂ p = f (π₁ p)} := by
    ext p
    constructor
    · rintro ⟨n, rfl⟩
      simp
    · intro hp
      rw [← pair_unpair p]
      exact Model.pair_mem_graph.2 hp
  change Model.graph f ∈ 𝔐.sets
  rw [h]
  exact setOf_mem (hdef (by simp)) (hdef (by simp))

/-- The values of a definable function below `l` form a finite sequence of length `l`. -/
theorem exists_seq {f : 𝔐.N → 𝔐.N} (l : 𝔐.N)
    (hf : Model.DefinableFn (k := 1) fun v ↦ f (v 0) := by rm_definability) :
    ∃ s, Seq s ∧ lh s = l ∧ ∀ i < l, znth s i = f i := by
  refine induction (P := fun l ↦ ∃ s, Seq s ∧ lh s = l ∧ ∀ i < l, znth s i = f i)
    ⟨∅, seq_empty, lh_empty, fun i hi ↦ absurd hi (not_neg i)⟩ ?_ l
  rintro l ⟨s, hs, hl, h⟩
  refine ⟨s ⁀' f l, hs.seqCons _, by rw [hs.lh_seqCons, hl], fun i hi ↦ ?_⟩
  rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
  · rw [znth_seqCons_of_lt hs (hl ▸ hi), h i hi]
  · rw [← hl, znth_seqCons_lh hs]

/-- **Primitive recursion** (Simpson, Theorem II.3.4): a function of the model with `f 0 = a`
and `f (n + 1) = g n (f n)`, for `g` with a definable graph. -/
theorem primrec (a : 𝔐.N) {g : 𝔐.N → 𝔐.N → 𝔐.N}
    (hg : Model.DefinableFn (k := 2) fun v ↦ g (v 0) (v 1) := by rm_definability) :
    ∃ f ∈ 𝔐.funs, f 0 = a ∧ ∀ n, f (n + 1) = g n (f n) := by
  have hex (n : 𝔐.N) : ∃ s, IsPrimrecSeq a g n s :=
    induction (P := fun n ↦ ∃ s, IsPrimrecSeq a g n s) ⟨_, isPrimrecSeq_zero a g⟩
      (fun _ ⟨_, hs⟩ ↦ ⟨_, hs.seqCons⟩) n (by simp only [isPrimrecSeq_iff]; rm_definability)
  choose s hs using hex
  -- `f n` is the last entry of the sequence listing `f 0, …, f n`
  have hgraph : 𝔐.DefinableRel (𝚺⁰ 1) fun y x ↦ y = znth (s x) x := by
    have h : 𝔐.DefinableRel (𝚺⁰ 1) fun y x ↦ ∃ t, IsPrimrecSeq a g x t ∧ znth t x = y := by
      simp only [isPrimrecSeq_iff]
      rm_definability
    refine h.of_iff fun v ↦ ⟨fun ⟨t, ht, hy⟩ ↦ ?_, fun hy ↦ ⟨s (v 1), hs _, hy.symm⟩⟩
    exact hy.symm.trans (ht.znth_eq (hs _) le_rfl le_rfl)
  have hsucc (n : 𝔐.N) : znth (s (n + 1)) (n + 1) = g n (znth (s n) n) := by
    rw [(hs (n + 1)).znth_succ n (lt_add_one n),
      (hs (n + 1)).znth_eq (hs n) (lt_add_one n).le le_rfl]
  exact ⟨fun n ↦ znth (s n) n, fun_mem (Model.definableFn_iff_definableRel.2 hgraph),
    (hs 0).znth_zero, hsucc⟩

end RCA₀

end ReverseMath
