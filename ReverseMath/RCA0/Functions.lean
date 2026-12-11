module

public import ReverseMath.Model.DefinableFn
public import ReverseMath.Model.Seq
public import ReverseMath.RCA0.Basic

/-!
# Functions in models of `RCA₀`

In `L₂` a function `f : ℕ → ℕ` is a set of pairs: one pair `⟪n, m⟫` for each `n`
([Simpson2009], §II.3). In this library a function of a model is a Lean function
`f : 𝔐.N → 𝔐.N` whose graph is a set of the model, `f ∈ 𝔐.funs`; it can be applied, composed and
rewritten with as in Lean, and `rm_definability` treats `f x` as a definable function. Every
set-coded function in Simpson's sense is `graph f` for exactly one such `f`.

## Main definitions

* `Model.graph f`, `Model.funs`: the set coding a function, and the functions of a model.
* `Model.graph_injective`, `Model.exists_mem_funs_of_isFunction`: the bridge to [Simpson2009]. A
  set of the model that is total, single-valued and consists of pairs is `graph f` for a function
  `f` of the model, and `f` is unique.

## Main results

* `RCA₀.fun_mem`: a function with a `Σ⁰₁`-definable graph is a function of the model
  ([Simpson2009], §II.3: `Δ⁰₁` comprehension for graphs).
* `RCA₀.exists_seq`: the values of a definable function below `l` form a finite sequence.
* `RCA₀.exists_seq_fun`: a function of the model whose values are finite sequences with given
  definable lengths and entries.
* `RCA₀.exists_seq_prepend`: putting a number in front of a finite sequence.
* `RCA₀.primrec`: definition by primitive recursion ([Simpson2009], Theorem II.3.4).
* `RCA₀.exists_rec₂`: primitive recursion on the second coordinate of a pair, with a parameter.
* `RCA₀.exists_strictMono_mem`: a strictly increasing function whose graph runs through a set
  that has infinitely many elements in each row.

## See also

* [`RCA0.Basic`](##ReverseMath.RCA0.Basic): induction and comprehension in `RCA₀`.
* [`Model.DefinableFn`](##ReverseMath.Model.DefinableFn): definable functions.
* [`Model.Seq`](##ReverseMath.Model.Seq): facts about finite sequences used in the proof.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Functions as sets -/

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

/-- A set of `𝔐` that codes a total function in the sense of [Simpson2009], §II.3, is the graph
of a function of `𝔐`. -/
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

/-- The functions of `𝔐` are definable functions. -/
lemma DefinableFn.of_mem_funs {F : 𝔐.N → 𝔐.N} (hF : F ∈ 𝔐.funs) :
    DefinableFn (k := 1) fun v ↦ F (v 0) :=
  (Definable.mem_fn (X := graph F) hF (by simp) (.pair (.var 1) (.var 0))).of_iff
    fun _ ↦ pair_mem_graph

end Model

/-! ### Computation sequences of primitive recursion -/

section Primrec

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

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
  znth_zero := by simpa only [lh_empty] using (seq_empty : Seq (∅ : V)).znth_seqCons_lh (x := a)
  znth_succ i hi := absurd hi (not_neg i)

private lemma IsPrimrecSeq.seqCons {a n s : V} {g : V → V → V} (h : IsPrimrecSeq a g n s) :
    IsPrimrecSeq a g (n + 1) (s ⁀' g n (znth s n)) := by
  obtain ⟨hs, hl, h0, hstep⟩ := h
  have hn : n < lh s := hl ▸ lt_add_one n
  refine ⟨hs.seqCons _, by rw [hs.lh_seqCons, hl], ?_, fun i hi ↦ ?_⟩
  · rw [hs.znth_seqCons_of_lt (pos_of_gt hn), h0]
  · rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
    · have hi' : i + 1 < lh s := hl ▸ lt_succ_iff_le.2 (succ_le_iff_lt.2 hi)
      rw [hs.znth_seqCons_of_lt hi', hs.znth_seqCons_of_lt ((lt_add_one i).trans hi'),
        hstep i hi]
    · rw [hs.znth_seqCons_of_lt hn, ← hl, hs.znth_seqCons_lh]

/-- Sequences listing the values of a primitive recursion agree where both are defined. -/
private lemma IsPrimrecSeq.znth_eq {𝔐 : Model.{u}} [RCA₀ 𝔐] {a n m s t : 𝔐.N}
    {g : 𝔐.N → 𝔐.N → 𝔐.N} (hs : IsPrimrecSeq a g n s) (ht : IsPrimrecSeq a g m t) {i : 𝔐.N} :
    i ≤ n → i ≤ m → znth s i = znth t i := by
  refine RCA₀.induction (P := fun i ↦ i ≤ n → i ≤ m → znth s i = znth t i)
    (fun _ _ ↦ hs.znth_zero.trans ht.znth_zero.symm) (fun i ih hin him ↦ ?_) i
  have hin : i < n := succ_le_iff_lt.1 hin
  have him : i < m := succ_le_iff_lt.1 him
  rw [hs.znth_succ i hin, ht.znth_succ i him, ih hin.le him.le]

end Primrec

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- A function whose graph is `Σ⁰₁`-definable with parameters is a function of the model:
`Δ⁰₁` comprehension applied to its graph. -/
theorem fun_mem {f : 𝔐.N → 𝔐.N}
    (hf : Model.DefinableFn (k := 1) fun v ↦ f (v 0) := by rm_definability) : f ∈ 𝔐.funs := by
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
  exact setOf_mem

/-- A function picking the least witness of a relation `P` is a definable function, provided
that "`y` is the least witness for `x`" is `Σ⁰₁`. -/
theorem definableFn_of_least {P : 𝔐.N → 𝔐.N → Prop} {μ : 𝔐.N → 𝔐.N}
    (hμ : ∀ x, P x (μ x)) (hμmin : ∀ x, ∀ y < μ x, ¬P x y)
    (hP : 𝔐.Definable (𝚺⁰ 1) (fun v : Fin 2 → 𝔐.N ↦ P (v 1) (v 0) ∧ ∀ y < v 0, ¬P (v 1) y) := by
      rm_definability) :
    Model.DefinableFn (k := 1) fun v ↦ μ (v 0) := by
  refine hP.of_iff fun v ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact le_antisymm (not_lt.1 fun h ↦ h₂ _ h (hμ _)) (not_lt.1 fun h ↦ hμmin _ _ h h₁)
  · rw [h]
    exact ⟨hμ _, hμmin _⟩

/-- The values of a definable function below `l` form a finite sequence of length `l`. -/
theorem exists_seq {f : 𝔐.N → 𝔐.N} (l : 𝔐.N)
    (hf : Model.DefinableFn (k := 1) fun v ↦ f (v 0) := by rm_definability) :
    ∃ s, Seq s ∧ lh s = l ∧ ∀ i < l, znth s i = f i := by
  refine induction (P := fun l ↦ ∃ s, Seq s ∧ lh s = l ∧ ∀ i < l, znth s i = f i)
    ⟨∅, seq_empty, lh_empty, fun i hi ↦ absurd hi (not_neg i)⟩ ?_ l
  rintro l ⟨s, hs, hl, h⟩
  refine ⟨s ⁀' f l, hs.seqCons _, by rw [hs.lh_seqCons, hl], fun i hi ↦ ?_⟩
  rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
  · rw [hs.znth_seqCons_of_lt (hl ▸ hi), h i hi]
  · rw [← hl, hs.znth_seqCons_lh]

/-- A function whose values are finite sequences: for definable functions `l` and `g`, the function
that maps `n` to the sequence `⟨g n 0, …, g n (l n - 1)⟩` of length `l n` is a function of the
model. -/
theorem exists_seq_fun {l : 𝔐.N → 𝔐.N} {g : 𝔐.N → 𝔐.N → 𝔐.N}
    (hl : Model.DefinableFn (k := 1) fun v ↦ l (v 0) := by rm_definability)
    (hg : Model.DefinableFn (k := 2) fun v ↦ g (v 0) (v 1) := by rm_definability) :
    ∃ h ∈ 𝔐.funs, ∀ n, Seq (h n) ∧ lh (h n) = l n ∧ ∀ i < l n, znth (h n) i = g n i := by
  have hex (n : 𝔐.N) : ∃ s, Seq s ∧ lh s = l n ∧ ∀ i < l n, znth s i = g n i :=
    exists_seq (f := fun i ↦ g n i) (l n)
  choose h hh using hex
  refine ⟨h, fun_mem ?_, hh⟩
  have hd : 𝔐.DefinableRel (𝚺⁰ 1) fun s n ↦
      Seq s ∧ lh s = l n ∧ ∀ i < l n, znth s i = g n i := by
    rm_definability
  refine hd.of_iff fun v ↦ ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨hs, hlh, hval⟩ := hh (v 1)
    exact h₁.ext_znth hs (h₂.trans hlh.symm) fun i hi ↦
      (h₃ i (h₂ ▸ hi)).trans (hval i (h₂ ▸ hi)).symm
  · change v 0 = h (v 1) at hv
    rw [hv]
    exact hh _

/-- **Primitive recursion** ([Simpson2009], Theorem II.3.4): a function of the model with `f 0 = a`
and `f (n + 1) = g n (f n)`, for `g` with a definable graph.

The proof follows [Simpson2009]: by `Σ⁰₁` induction on `n`, a computation sequence listing
`f 0, …, f n` exists, and any two agree on their common length. So `f n` is the last entry of
the sequence of length `n + 1`, which gives a `Σ⁰₁` definable graph; `RCA₀.fun_mem` turns it into a
set. -/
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
  exact ⟨fun n ↦ znth (s n) n, fun_mem hgraph, (hs 0).znth_zero, hsucc⟩

/-- Subtraction of definable functions (truncated at `0`) is definable. -/
private lemma definableFn_sub {k : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N} (hf : Model.DefinableFn f)
    (hg : Model.DefinableFn g) : Model.DefinableFn fun v ↦ f v - g v :=
  Model.DefinableFn.comp₂ (g := fun a b ↦ a - b) (Model.DefinableFn.of_firstOrder inferInstance)
    hf hg

attribute [local rm_definability] definableFn_sub

/-- Putting a number `x` in front of a finite sequence `t = ⟨t₀, t₁, …⟩`: the sequence
`⟨x, t₀, t₁, …⟩` exists. -/
theorem exists_seq_prepend (x t : 𝔐.N) : ∃ s, Seq s ∧ lh s = lh t + 1 ∧ znth s 0 = x ∧
    ∀ i < lh t, znth s (i + 1) = znth t i := by
  classical
  obtain ⟨s, hs, hl, h⟩ := exists_seq (f := fun i ↦ if i = 0 then x else znth t (i - 1)) (lh t + 1)
  exact ⟨s, hs, hl, by simpa using h 0, fun i hi ↦ by simpa using h (i + 1) (by simpa using hi)⟩

/-- **Recursion on the second coordinate with a parameter**: the function `S ⟪n, k⟫` with
`S ⟪n, 0⟫ = a n` and `S ⟪n, k + 1⟫ = g n k (S ⟪n, k⟫)` for `g` with a definable graph. It is
obtained from primitive recursion on the pair `⟪n, k⟫` with the sequence of earlier values as the
state. -/
theorem exists_rec₂ (a : 𝔐.N → 𝔐.N) {g : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N}
    (ha : Model.DefinableFn (k := 1) fun v ↦ a (v 0) := by rm_definability)
    (hg : Model.DefinableFn (k := 3) fun v ↦ g (v 0) (v 1) (v 2) := by rm_definability) :
    ∃ S ∈ 𝔐.funs, (∀ n, S ⟪n, 0⟫ = a n) ∧ ∀ n k, S ⟪n, k + 1⟫ = g n k (S ⟪n, k⟫) := by
  classical
  -- the table of the values below `p`
  obtain ⟨t, ht, ht0, htS⟩ := RCA₀.primrec (∅ : 𝔐.N)
    (g := fun p s ↦ s ⁀' (if π₂ p = 0 then a (π₁ p)
      else g (π₁ p) (π₂ p - 1) (znth s ⟪π₁ p, π₂ p - 1⟫)))
  have htE (n : 𝔐.N) : Seq (t n) ∧ lh (t n) = n := by
    refine RCA₀.induction (P := fun n ↦ Seq (t n) ∧ lh (t n) = n) ?_ (fun n ⟨h₁, h₂⟩ ↦ ?_) n
    · rw [ht0]
      exact ⟨seq_empty, lh_empty⟩
    · rw [htS]
      exact ⟨h₁.seqCons _, by rw [h₁.lh_seqCons, h₂]⟩
  have htstable (n : 𝔐.N) : ∀ i < n, znth (t n) i = znth (t (i + 1)) i := by
    refine RCA₀.induction (P := fun n ↦ ∀ i < n, znth (t n) i = znth (t (i + 1)) i)
      (fun i hi ↦ absurd hi (not_neg i)) (fun n ih i hi ↦ ?_) n
    rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
    · rw [← ih i hi, htS, (htE n).1.znth_seqCons_of_lt (by rwa [(htE n).2])]
    · rfl
  have hval (p : 𝔐.N) : znth (t (p + 1)) p = if π₂ p = 0 then a (π₁ p)
      else g (π₁ p) (π₂ p - 1) (znth (t p) ⟪π₁ p, π₂ p - 1⟫) := by
    have h := (htE p).1.znth_seqCons_lh
      (x := if π₂ p = 0 then a (π₁ p) else g (π₁ p) (π₂ p - 1) (znth (t p) ⟪π₁ p, π₂ p - 1⟫))
    rw [(htE p).2] at h
    rw [htS]
    exact h
  refine ⟨fun p ↦ znth (t (p + 1)) p, RCA₀.fun_mem, fun n ↦ ?_, fun n k ↦ ?_⟩
  · change znth (t (⟪n, 0⟫ + 1)) ⟪n, 0⟫ = a n
    simp only [hval, pi₁_pair, pi₂_pair, ite_true]
  · have hk : ¬(k + 1 = 0) := by simp
    change znth (t (⟪n, k + 1⟫ + 1)) ⟪n, k + 1⟫ = g n k (znth (t (⟪n, k⟫ + 1)) ⟪n, k⟫)
    rw [hval ⟪n, k + 1⟫, pi₁_pair, pi₂_pair]
    simp only [hk, ↓reduceIte, add_sub_self]
    rw [htstable ⟪n, k + 1⟫ ⟪n, k⟫ (pair_lt_pair_right n (lt_add_one k))]

/-- A function of the model with `f n < f (n + 1)` for all `n` is strictly increasing, by induction
on the distance. -/
theorem strictMono_of_lt_succ {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (h : ∀ n, f n < f (n + 1)) :
    StrictMono f := by
  have hP (n i : 𝔐.N) : f n < f (n + i + 1) := by
    refine induction (P := fun i ↦ f n < f (n + i + 1)) ?_ (fun i ih ↦ ?_) i
    · simpa using h n
    · calc f n < f (n + i + 1) := ih
        _ < f (n + i + 1 + 1) := h _
        _ = f (n + (i + 1) + 1) := by rw [_root_.add_assoc n i 1]
  intro n m hnm
  obtain ⟨i, rfl⟩ := le_iff_exists_add.1 hnm.le
  have hi : 0 < i := by simpa using hnm
  obtain ⟨j, rfl⟩ := eq_succ_of_pos hi
  rw [← _root_.add_assoc]
  exact hP n j

/-- A strictly increasing function of the model satisfies `n ≤ f n`, by induction on `n`. -/
theorem le_apply_of_strictMono {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (h : StrictMono f)
    (n : 𝔐.N) : n ≤ f n := by
  refine induction (P := fun n ↦ n ≤ f n) zero_le (fun n ih ↦ ?_) n
  exact succ_le_iff_lt.2 (ih.trans_lt (h (lt_add_one n)))

/-- **An increasing sequence through a set**: let `W` be a set of the model such that for all
`k, s` some `n > s` has `⟪k, n⟫ ∈ W`. Then a strictly increasing function `f` of the model has
`⟪k, f k⟫ ∈ W` for all `k`. The values are chosen by primitive recursion:
`f 0` is the least `n > 0` with `⟪0, n⟫ ∈ W`, and `f (k + 1)` the least `n > f k` with
`⟪k + 1, n⟫ ∈ W`. -/
theorem exists_strictMono_mem {W : Set 𝔐.N} (hW : W ∈ 𝔐.sets)
    (hex : ∀ k s, ∃ n, s < n ∧ ⟪k, n⟫ ∈ W) :
    ∃ f ∈ 𝔐.funs, StrictMono f ∧ ∀ k, ⟪k, f k⟫ ∈ W := by
  have hleast (p : 𝔐.N) : ∃ n, (π₂ p < n ∧ ⟪π₁ p, n⟫ ∈ W) ∧
      ∀ n' < n, ¬(π₂ p < n' ∧ ⟪π₁ p, n'⟫ ∈ W) := by
    obtain ⟨n, hn⟩ := hex (π₁ p) (π₂ p)
    exact least_number (P := fun n ↦ π₂ p < n ∧ ⟪π₁ p, n⟫ ∈ W) hn
  choose μ hμ hμmin using hleast
  have := hW
  have hμfun : μ ∈ 𝔐.funs := fun_mem (hf := definableFn_of_least
    (P := fun p n ↦ π₂ p < n ∧ ⟪π₁ p, n⟫ ∈ W) hμ hμmin)
  obtain ⟨f, hf, hf0, hfs⟩ := primrec (μ ⟪0, 0⟫) (g := fun k s ↦ μ ⟪k + 1, s⟫)
  have hfW (k : 𝔐.N) : ⟪k, f k⟫ ∈ W := by
    refine induction (P := fun k ↦ ⟪k, f k⟫ ∈ W) ?_ (fun k _ ↦ ?_) k
    · rw [hf0]
      simpa using (hμ ⟪0, 0⟫).2
    · rw [hfs]
      simpa using (hμ ⟪k + 1, f k⟫).2
  refine ⟨f, hf, strictMono_of_lt_succ hf fun k ↦ ?_, hfW⟩
  rw [hfs]
  simpa using (hμ ⟪k + 1, f k⟫).1

end RCA₀

end ReverseMath
