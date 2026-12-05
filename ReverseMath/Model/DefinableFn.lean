module

public import ReverseMath.Model.FirstOrder

/-!
# Definable functions

`DefinableFn f` says that `f : (Fin k → 𝔐.N) → 𝔐.N` has a `Σ⁰₁`-definable graph, with
parameters. A total function with a `Σ⁰₁` graph also has a `Π⁰₁` graph
(`y = f v ↔ ∀ z, z = f v → z = y`), so such functions can be substituted into definitions at
every level `≥ 1` (`Definable.compFn`). This is how the functions of a model and Foundation's
coding functions enter definitions.

`rm_definability` knows the definable functions built from

* variables, constants, `+` and `·` (and so every term function);
* `if P v then f v else g v` for a `Δ⁰₁` condition `P`;
* Foundation's pairing `⟪x, y⟫` and its inverses `π₁`, `π₂`;
* Foundation's finite sequences: `lh s`, `znth s i`, `s ⁀' x`, and exponentiation `Exp.exp`;
* hypotheses `DefinableFn (fun v ↦ g (v 0))` (and the binary analogue) about Lean functions `g`,
  and the functions of the model (`RCA0/Functions.lean`);

and the atomic formulas `f v = g v`, `f v < g v`, `f v ∈ X`, `Seq (f v)`, `f v ∈ g v` (Foundation's
finite-set membership), … over them, at every class containing the `Δ⁰₁` predicates
(`FormulaClass.ContainsDelta01`). Atomic formulas over term functions stay bounded, as before.

## Main definitions

* `Model.DefinableFn f`: `f` has a `Σ⁰₁`-definable graph with parameters.
* `FormulaClass.ContainsDelta01 c`: `c` contains every `Δ⁰₁` predicate.
* `Model.tup v`: the code `⟪v 0, ⟪v 1, …⟪v (k-1), 0⟫…⟫⟫` of a tuple, an injective definable
  function.
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- The classes containing every `Δ⁰₁` predicate: everything except `Σ⁰₀ = Π⁰₀`. -/
def FormulaClass.ContainsDelta01 : FormulaClass → Prop
  | arithHier _ s => 0 < s
  | arith => True
  | analHier _ _ => True
  | all => True

@[simp] lemma FormulaClass.containsDelta01_arithHier {Γ : Polarity} {s : ℕ} :
    (FormulaClass.arithHier Γ s).ContainsDelta01 ↔ 0 < s := Iff.rfl

@[simp] lemma FormulaClass.containsDelta01_arith : FormulaClass.arith.ContainsDelta01 := trivial

@[simp] lemma FormulaClass.containsDelta01_analHier {Γ : Polarity} {s : ℕ} :
    (FormulaClass.analHier Γ s).ContainsDelta01 := trivial

@[simp] lemma FormulaClass.containsDelta01_all : FormulaClass.all.ContainsDelta01 := trivial

namespace Model

variable {𝔐 : Model.{u}} {k : ℕ}

/-- `f` has a `Σ⁰₁`-definable graph, with parameters from `𝔐`. -/
def DefinableFn (f : (Fin k → 𝔐.N) → 𝔐.N) : Prop :=
  𝔐.Definable (𝚺⁰ 1) fun v ↦ v 0 = f fun i ↦ v i.succ

namespace Definable

variable {c : FormulaClass} {Γ : Polarity} {s : ℕ} {P : (Fin k → 𝔐.N) → Prop}

/-- A `Δ⁰₁` predicate belongs to every class containing the `Δ⁰₁` predicates. -/
lemma of_delta01 (hc : c.ContainsDelta01) (hσ : 𝔐.Definable (𝚺⁰ 1) P)
    (hπ : 𝔐.Definable (𝚷⁰ 1) P) : 𝔐.Definable c P := by
  sorry

end Definable

namespace DefinableFn

variable {f g : (Fin k → 𝔐.N) → 𝔐.N}

/-- The graph of a definable function is `Π⁰₁` as well. -/
lemma graph_pi (hf : DefinableFn f) :
    𝔐.Definable (𝚷⁰ 1) fun v ↦ v 0 = f fun i ↦ v i.succ := by
  sorry

lemma of_termFn (hf : TermFn f) : DefinableFn f := by
  sorry

lemma var (i : Fin k) : DefinableFn fun v : Fin k → 𝔐.N ↦ v i :=
  of_termFn (TermFn.var i)

lemma const (c : 𝔐.N) : DefinableFn fun _ : Fin k → 𝔐.N ↦ c :=
  of_termFn (TermFn.const c)

lemma add (hf : DefinableFn f) (hg : DefinableFn g) : DefinableFn fun v ↦ f v + g v := by
  sorry

lemma mul (hf : DefinableFn f) (hg : DefinableFn g) : DefinableFn fun v ↦ f v * g v := by
  sorry

/-- Substitution of definable functions into a definable function. -/
lemma comp {m : ℕ} {g : (Fin m → 𝔐.N) → 𝔐.N} (hg : DefinableFn g)
    {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N} (ht : ∀ i, DefinableFn (t i)) :
    DefinableFn fun v ↦ g fun i ↦ t i v := by
  sorry

/-- A unary function with definable graph, applied to a definable function. -/
lemma comp₁ {g : 𝔐.N → 𝔐.N} (hg : DefinableFn (k := 1) fun v ↦ g (v 0))
    (hf : DefinableFn f) : DefinableFn fun v ↦ g (f v) := by
  sorry

/-- A binary function with definable graph, applied to definable functions. -/
lemma comp₂ {g : 𝔐.N → 𝔐.N → 𝔐.N} (hg : DefinableFn (k := 2) fun v ↦ g (v 0) (v 1))
    {f₁ f₂ : (Fin k → 𝔐.N) → 𝔐.N} (hf₁ : DefinableFn f₁) (hf₂ : DefinableFn f₂) :
    DefinableFn fun v ↦ g (f₁ v) (f₂ v) := by
  sorry

/-- Definition by cases on a `Δ⁰₁` condition. -/
lemma ite {P : (Fin k → 𝔐.N) → Prop} [∀ v, Decidable (P v)] (hP : 𝔐.DeltaDefinable 1 P)
    (hf : DefinableFn f) (hg : DefinableFn g) : DefinableFn fun v ↦ if P v then f v else g v := by
  sorry

/-- Functions that Foundation shows `𝚺₁`-definable (with parameters) are definable. -/
lemma of_firstOrder {g : (Fin k → 𝔐.N) → 𝔐.N} (h : 𝚺ᴬ₁.DefinableFunction g) :
    DefinableFn g := by
  sorry

section ISigma1

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma pair (hf : DefinableFn f) (hg : DefinableFn g) : DefinableFn fun v ↦ ⟪f v, g v⟫ := by
  sorry

lemma pi₁ (hf : DefinableFn f) : DefinableFn fun v ↦ π₁ (f v) := by
  sorry

lemma pi₂ (hf : DefinableFn f) : DefinableFn fun v ↦ π₂ (f v) := by
  sorry

lemma lh (hf : DefinableFn f) : DefinableFn fun v ↦ lh (f v) := by
  sorry

lemma znth (hf : DefinableFn f) (hg : DefinableFn g) : DefinableFn fun v ↦ znth (f v) (g v) := by
  sorry

lemma seqCons (hf : DefinableFn f) (hg : DefinableFn g) : DefinableFn fun v ↦ f v ⁀' g v := by
  sorry

lemma exponential (hf : DefinableFn f) : DefinableFn fun v ↦ Exp.exp (f v) := by
  sorry

end ISigma1

end DefinableFn

namespace Definable

variable {c : FormulaClass} {Γ : Polarity} {s : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N}

/-- Substituting definable functions for the variables of a definition, at levels `≥ 1`. -/
lemma compFn {m : ℕ} {R : (Fin m → 𝔐.N) → Prop} (hs : 0 < s)
    (hR : 𝔐.Definable (.arithHier Γ s) R) {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N}
    (ht : ∀ i, DefinableFn (t i)) : 𝔐.Definable (.arithHier Γ s) fun v ↦ R fun i ↦ t i v := by
  sorry

/-- Substituting definable functions into an arithmetical definition. -/
lemma arith_compFn {m : ℕ} {R : (Fin m → 𝔐.N) → Prop} (hR : 𝔐.Definable .arith R)
    {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N} (ht : ∀ i, DefinableFn (t i)) :
    𝔐.Definable .arith fun v ↦ R fun i ↦ t i v := by
  sorry

/-! Atomic formulas over definable functions. -/

lemma eq_fn (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ f v = g v := by
  sorry

lemma ne_fn (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ f v ≠ g v := by
  sorry

lemma lt_fn (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ f v < g v := by
  sorry

lemma not_lt_fn (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ ¬f v < g v := by
  sorry

lemma le_fn [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hc : c.ContainsDelta01) (hf : DefinableFn f)
    (hg : DefinableFn g) : 𝔐.Definable c fun v ↦ f v ≤ g v := by
  sorry

lemma not_le_fn [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hc : c.ContainsDelta01) (hf : DefinableFn f)
    (hg : DefinableFn g) : 𝔐.Definable c fun v ↦ ¬f v ≤ g v := by
  sorry

lemma mem_fn {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hc : c.ContainsDelta01) (hf : DefinableFn f) :
    𝔐.Definable c fun v ↦ f v ∈ X := by
  sorry

lemma not_mem_fn {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hc : c.ContainsDelta01)
    (hf : DefinableFn f) : 𝔐.Definable c fun v ↦ f v ∉ X := by
  sorry

/-! Bounded quantifiers with a definable bound. -/

lemma ball_fn {P' : 𝔐.N → (Fin k → 𝔐.N) → Prop} (hs : 0 < s) (hf : DefinableFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∀ x < f v, P' x v := by
  sorry

lemma bexs_fn {P' : 𝔐.N → (Fin k → 𝔐.N) → Prop} (hs : 0 < s) (hf : DefinableFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∃ x < f v, P' x v := by
  sorry

lemma ball_le_fn [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {P' : 𝔐.N → (Fin k → 𝔐.N) → Prop} (hs : 0 < s)
    (hf : DefinableFn f) (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∀ x ≤ f v, P' x v := by
  sorry

lemma bexs_le_fn [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {P' : 𝔐.N → (Fin k → 𝔐.N) → Prop} (hs : 0 < s)
    (hf : DefinableFn f) (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∃ x ≤ f v, P' x v := by
  sorry

/-! Foundation's predicates on codes, over definable functions. -/

section ISigma1

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma seq (hc : c.ContainsDelta01) (hf : DefinableFn f) : 𝔐.Definable c fun v ↦ Seq (f v) := by
  sorry

lemma not_seq (hc : c.ContainsDelta01) (hf : DefinableFn f) :
    𝔐.Definable c fun v ↦ ¬Seq (f v) := by
  sorry

/-- Foundation's membership of hereditarily finite sets coded by numbers. -/
lemma hfsMem (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ f v ∈ g v := by
  sorry

lemma not_hfsMem (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ f v ∉ g v := by
  sorry

/-- Foundation's inclusion of hereditarily finite sets; for sequences, the initial-segment
relation. -/
lemma hfsSubset (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ f v ⊆ g v := by
  sorry

end ISigma1

end Definable

/-! ### Tuples -/

section Tuple

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The code of a tuple: `tup ![] = 0` and `tup (x :> v) = ⟪x, tup v⟫`. -/
noncomputable def tup : {k : ℕ} → (Fin k → V) → V
  | 0, _ => 0
  | _ + 1, v => ⟪v 0, tup fun i ↦ v i.succ⟫

@[simp] lemma tup_zero (v : Fin 0 → V) : tup v = 0 := rfl

@[simp] lemma tup_succ (v : Fin (k + 1) → V) : tup v = ⟪v 0, tup fun i ↦ v i.succ⟫ := rfl

lemma tup_injective : Function.Injective (tup : (Fin k → V) → V) := by
  sorry

@[simp] lemma tup_inj {v w : Fin k → V} : tup v = tup w ↔ v = w := tup_injective.eq_iff

end Tuple

lemma DefinableFn.tup [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {m : ℕ} {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N}
    (ht : ∀ i, DefinableFn (t i)) : DefinableFn fun v ↦ tup fun i ↦ t i v := by
  sorry

end Model

/-! ### `rm_definability` rules -/

attribute [aesop safe apply (rule_sets := [RMDefinability])]
  Model.DefinableFn.var Model.DefinableFn.const Model.DefinableFn.add Model.DefinableFn.mul
  Model.DefinableFn.ite
  Model.DefinableFn.pair Model.DefinableFn.pi₁ Model.DefinableFn.pi₂
  Model.DefinableFn.lh Model.DefinableFn.znth Model.DefinableFn.seqCons
  Model.DefinableFn.exponential

attribute [aesop unsafe 50% apply (rule_sets := [RMDefinability])]
  Model.DefinableFn.comp₁ Model.DefinableFn.comp₂
  Model.Definable.eq_fn Model.Definable.ne_fn Model.Definable.lt_fn Model.Definable.not_lt_fn
  Model.Definable.le_fn Model.Definable.not_le_fn Model.Definable.mem_fn
  Model.Definable.not_mem_fn
  Model.Definable.ball_fn Model.Definable.bexs_fn Model.Definable.ball_le_fn
  Model.Definable.bexs_le_fn

-- Foundation's predicates are definitions (`Seq s` is a conjunction, `t ⊆ s` a bounded
-- quantification) that the connective rules would unfold at default transparency, committing
-- to goals about Foundation's internals; these rules must come first.
attribute [aesop safe 0 apply (rule_sets := [RMDefinability])]
  Model.Definable.seq Model.Definable.not_seq Model.Definable.hfsMem Model.Definable.not_hfsMem
  Model.Definable.hfsSubset

end ReverseMath
