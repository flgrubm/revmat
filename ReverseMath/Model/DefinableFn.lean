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
  cases c with
  | arithHier Γ s =>
    cases Γ with
    | sigma => exact hσ.arithHier_mono hc
    | pi => exact hπ.arithHier_mono hc
  | arith => exact arith_of_arithHier hσ
  | analHier Γ s => exact analHier_of_arith (arith_of_arithHier hσ)
  | all => exact all_of hσ

/-- Renaming the variables of a definition. -/
private lemma comp_var {m : ℕ} {R : (Fin m → 𝔐.N) → Prop} (hR : 𝔐.Definable c R)
    (e : Fin m → Fin k) : 𝔐.Definable c fun v ↦ R fun i ↦ v (e i) :=
  hR.comp fun i ↦ .var (e i)

end Definable

/-- Renaming the variables of a definable function. -/
private lemma DefinableFn.comp_var {n : ℕ} {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : DefinableFn f)
    (e : Fin k → Fin n) : DefinableFn fun v : Fin n → 𝔐.N ↦ f fun i ↦ v (e i) :=
  (Definable.comp_var hf (Fin.cases 0 fun i ↦ (e i).succ)).of_iff fun w ↦ by simp

/-! ### Substituting definable functions

`R (f v :> v)` is `∃ y, y = f v ∧ R (y :> v)` and `∀ y, y = f v → R (y :> v)`; this substitutes
one definable function at levels `≥ 1` (`compFn_cons`), and an induction on the number of
functions substitutes them all (`compFn_of_cons`). -/

namespace Definable

variable {c : FormulaClass} {Γ : Polarity} {s : ℕ}

/-- Substituting a definable function for the first variable, at levels `≥ 1`. -/
private lemma compFn_cons (hs : 0 < s) {Q : (Fin (k + 1) → 𝔐.N) → Prop}
    {f : (Fin k → 𝔐.N) → 𝔐.N} (hQ : 𝔐.Definable (.arithHier Γ s) Q) (hf : DefinableFn f) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ Q (f v :> v) := by
  have hgraph : 𝔐.Definable (𝚺⁰ s) fun w : Fin (k + 1) → 𝔐.N ↦ w 0 = f fun i ↦ w i.succ :=
    arithHier_mono hf hs
  cases Γ with
  | sigma =>
    refine (exs hs (P' := fun y v ↦ y = f v ∧ Q (y :> v)) ?_).of_iff fun v ↦ by simp
    exact (and hgraph hQ).of_iff fun w ↦ by simp
  | pi =>
    refine (all hs (P' := fun y v ↦ y = f v → Q (y :> v)) ?_).of_iff fun v ↦ by simp
    exact (imp_pi hgraph hQ).of_iff fun w ↦ by simp

/-- Substituting a definable function for the first variable of an arithmetical definition. -/
private lemma arith_compFn_cons {Q : (Fin (k + 1) → 𝔐.N) → Prop} {f : (Fin k → 𝔐.N) → 𝔐.N}
    (hQ : 𝔐.Definable .arith Q) (hf : DefinableFn f) :
    𝔐.Definable .arith fun v ↦ Q (f v :> v) := by
  refine (arith_exs (P' := fun y v ↦ y = f v ∧ Q (y :> v)) ?_).of_iff fun v ↦ by simp
  exact (arith_and (arith_of_arithHier hf) hQ).of_iff fun w ↦ by simp

/-- Substituting definable functions `t` of the first `k` variables for the last `m` variables
of a definition in a class `c` that allows substituting one function (`hcons`): by induction
on `m`, moving the first function into the variables. -/
private lemma compFn_aux
    (hcons : ∀ {k : ℕ} {Q : (Fin (k + 1) → 𝔐.N) → Prop} {f : (Fin k → 𝔐.N) → 𝔐.N},
      𝔐.Definable c Q → DefinableFn f → 𝔐.Definable c fun v ↦ Q (f v :> v))
    {m : ℕ} : ∀ {k : ℕ} {R : (Fin k → 𝔐.N) → (Fin m → 𝔐.N) → Prop},
      𝔐.Definable c (fun w : Fin (k + m) → 𝔐.N ↦
        R (fun j ↦ w (Fin.castAdd m j)) fun i ↦ w (Fin.natAdd k i)) →
      ∀ {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N}, (∀ i, DefinableFn (t i)) →
        𝔐.Definable c fun v ↦ R v fun i ↦ t i v := by
  induction m with
  | zero =>
    -- `Fin (k + 0) = Fin k`, and there is only one vector of length `0`.
    exact fun hR _ _ ↦ hR.of_iff fun w ↦ iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  | succ m ih =>
    intro k R hR t ht
    have hR' : 𝔐.Definable c fun w : Fin (k + 1 + m) → 𝔐.N ↦
        R (fun j ↦ w (Fin.castAdd m j.succ))
          (w (Fin.castAdd m 0) :> fun i ↦ w (Fin.natAdd (k + 1) i)) := by
      refine (comp_var hR (Fin.append (fun j ↦ Fin.castAdd m j.succ)
        (Fin.castAdd m 0 :> fun i ↦ Fin.natAdd (k + 1) i))).of_iff fun w ↦ ?_
      simp only [Fin.append_left, Fin.append_right]
      refine iff_of_eq (congrArg _ (funext fun i ↦ ?_))
      cases i using Fin.cases <;> simp
    have := ih (R := fun u y ↦ R (fun j ↦ u j.succ) (u 0 :> y)) hR'
      (t := fun i u ↦ t i.succ fun j ↦ u j.succ) fun i ↦ (ht i.succ).comp_var Fin.succ
    exact (hcons this (ht 0)).of_iff fun v ↦
      iff_of_eq (congrArg (R v) (Matrix.zero_cons_succ_eq_self fun i ↦ t i v))

/-- Substituting definable functions into a definition in a class `c` that allows substituting
one function. -/
private lemma compFn_of_cons
    (hcons : ∀ {k : ℕ} {Q : (Fin (k + 1) → 𝔐.N) → Prop} {f : (Fin k → 𝔐.N) → 𝔐.N},
      𝔐.Definable c Q → DefinableFn f → 𝔐.Definable c fun v ↦ Q (f v :> v))
    {m : ℕ} {R : (Fin m → 𝔐.N) → Prop} (hR : 𝔐.Definable c R)
    {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N} (ht : ∀ i, DefinableFn (t i)) :
    𝔐.Definable c fun v ↦ R fun i ↦ t i v :=
  compFn_aux hcons (R := fun _ y ↦ R y) (comp_var hR (Fin.natAdd k)) ht

end Definable

namespace DefinableFn

variable {f g : (Fin k → 𝔐.N) → 𝔐.N}

/-- The graph of a definable function is `Π⁰₁` as well. -/
lemma graph_pi (hf : DefinableFn f) :
    𝔐.Definable (𝚷⁰ 1) fun v ↦ v 0 = f fun i ↦ v i.succ :=
  (Definable.compFn_cons one_pos (Definable.eq (.var 0) (.var 1)) (hf.comp_var Fin.succ)).of_iff
    fun v ↦ by simp [eq_comm]

/-- Term functions are definable. -/
lemma of_termFn (hf : TermFn f) : DefinableFn f := by
  obtain ⟨t, -, ht⟩ := hf.exists_positive
  exact Definable.eq (.var 0) ⟨t, fun w ↦ by simpa using ht (w 0) fun i ↦ w i.succ⟩

/-- Variables are definable functions. -/
lemma var (i : Fin k) : DefinableFn fun v : Fin k → 𝔐.N ↦ v i :=
  of_termFn (TermFn.var i)

/-- Constants are definable functions. -/
lemma const (c : 𝔐.N) : DefinableFn fun _ : Fin k → 𝔐.N ↦ c :=
  of_termFn (TermFn.const c)

/-- Substitution of definable functions into a definable function. -/
lemma comp {m : ℕ} {g : (Fin m → 𝔐.N) → 𝔐.N} (hg : DefinableFn g)
    {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N} (ht : ∀ i, DefinableFn (t i)) :
    DefinableFn fun v ↦ g fun i ↦ t i v := by
  let t' : Fin (m + 1) → (Fin (k + 1) → 𝔐.N) → 𝔐.N :=
    (· 0) :> fun i w ↦ t i fun j ↦ w j.succ
  have ht' : ∀ i, DefinableFn (t' i) := Fin.cases (var 0) fun i ↦ (ht i).comp_var Fin.succ
  exact (Definable.compFn_of_cons (Definable.compFn_cons one_pos) hg ht').of_iff fun w ↦ by
    simp [t']

/-- A unary function with definable graph, applied to a definable function. -/
lemma comp₁ {g : 𝔐.N → 𝔐.N} (hg : DefinableFn (k := 1) fun v ↦ g (v 0))
    (hf : DefinableFn f) : DefinableFn fun v ↦ g (f v) := by
  simpa using comp hg (t := ![f]) (Fin.forall_fin_one.mpr hf)

/-- A binary function with definable graph, applied to definable functions. -/
lemma comp₂ {g : 𝔐.N → 𝔐.N → 𝔐.N} (hg : DefinableFn (k := 2) fun v ↦ g (v 0) (v 1))
    {f₁ f₂ : (Fin k → 𝔐.N) → 𝔐.N} (hf₁ : DefinableFn f₁) (hf₂ : DefinableFn f₂) :
    DefinableFn fun v ↦ g (f₁ v) (f₂ v) := by
  simpa using comp hg (t := ![f₁, f₂]) (Fin.forall_fin_two.mpr ⟨hf₁, hf₂⟩)

/-- Sums of definable functions are definable. -/
lemma add (hf : DefinableFn f) (hg : DefinableFn g) : DefinableFn fun v ↦ f v + g v :=
  comp₂ (g := (· + ·)) (of_termFn ((TermFn.var 0).add (.var 1))) hf hg

/-- Products of definable functions are definable. -/
lemma mul (hf : DefinableFn f) (hg : DefinableFn g) : DefinableFn fun v ↦ f v * g v :=
  comp₂ (g := (· * ·)) (of_termFn ((TermFn.var 0).mul (.var 1))) hf hg

/-- Definition by cases on a `Δ⁰₁` condition. -/
lemma ite {P : (Fin k → 𝔐.N) → Prop} [∀ v, Decidable (P v)] (hP : 𝔐.DeltaDefinable 1 P)
    (hf : DefinableFn f) (hg : DefinableFn g) : DefinableFn fun v ↦ if P v then f v else g v := by
  obtain ⟨hσ, hπ⟩ := hP
  refine (Definable.or (Definable.and (Definable.comp_var hσ Fin.succ) hf)
    (Definable.and (Definable.not_sigma (Definable.comp_var hπ Fin.succ)) hg)).of_iff
    fun w ↦ ?_
  by_cases h : P fun i ↦ w i.succ <;> simp [h]

/-- Functions that Foundation shows `𝚺₁`-definable (with parameters) are definable. -/
lemma of_firstOrder {g : (Fin k → 𝔐.N) → 𝔐.N} (h : 𝚺ᴬ₁.DefinableFunction g) :
    DefinableFn g :=
  Definable.of_firstOrder (Γ := 𝚺) (s := 1) h

section ISigma1

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Foundation's pairing `⟪x, y⟫` of definable functions is definable. -/
lemma pair (hf : DefinableFn f) (hg : DefinableFn g) : DefinableFn fun v ↦ ⟪f v, g v⟫ :=
  comp₂ (of_firstOrder pair_definable.of_zero) hf hg

/-- The first projection `π₁` of a definable function is definable. -/
lemma pi₁ (hf : DefinableFn f) : DefinableFn fun v ↦ π₁ (f v) :=
  comp₁ (of_firstOrder pi₁_definable.of_zero) hf

/-- The second projection `π₂` of a definable function is definable. -/
lemma pi₂ (hf : DefinableFn f) : DefinableFn fun v ↦ π₂ (f v) :=
  comp₁ (of_firstOrder pi₂_definable.of_zero) hf

/-- The length of a finite sequence, applied to a definable function, is definable. -/
lemma lh (hf : DefinableFn f) : DefinableFn fun v ↦ lh (f v) :=
  comp₁ (of_firstOrder (lh_definable' _)) hf

/-- The `i`-th element of a finite sequence (`0` if out of range) is definable. -/
lemma znth (hf : DefinableFn f) (hg : DefinableFn g) : DefinableFn fun v ↦ znth (f v) (g v) :=
  comp₂ (of_firstOrder (znth_definable' _)) hf hg

/-- Appending an element to a finite sequence is definable. -/
lemma seqCons (hf : DefinableFn f) (hg : DefinableFn g) : DefinableFn fun v ↦ f v ⁀' g v :=
  comp₂ (of_firstOrder (seqCons_definable' _)) hf hg

/-- Exponentiation `Exp.exp x = 2 ^ x`, applied to a definable function, is definable. -/
lemma exponential (hf : DefinableFn f) : DefinableFn fun v ↦ Exp.exp (f v) :=
  comp₁ (of_firstOrder exp_definable_deltaZero.of_zero) hf

end ISigma1

end DefinableFn

namespace Definable

variable {c : FormulaClass} {Γ : Polarity} {s : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N}

/-- Substituting definable functions for the variables of a definition, at levels `≥ 1`. -/
lemma compFn {m : ℕ} {R : (Fin m → 𝔐.N) → Prop} (hs : 0 < s)
    (hR : 𝔐.Definable (.arithHier Γ s) R) {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N}
    (ht : ∀ i, DefinableFn (t i)) : 𝔐.Definable (.arithHier Γ s) fun v ↦ R fun i ↦ t i v :=
  compFn_of_cons (compFn_cons hs) hR ht

/-- Substituting definable functions into an arithmetical definition. -/
lemma arith_compFn {m : ℕ} {R : (Fin m → 𝔐.N) → Prop} (hR : 𝔐.Definable .arith R)
    {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N} (ht : ∀ i, DefinableFn (t i)) :
    𝔐.Definable .arith fun v ↦ R fun i ↦ t i v :=
  compFn_of_cons arith_compFn_cons hR ht

/-- A `Δ⁰₁` predicate, applied to a definable function. -/
private lemma pred_fn {R : 𝔐.N → Prop} (hc : c.ContainsDelta01)
    (hσ : 𝔐.DefinablePred (𝚺⁰ 1) R) (hπ : 𝔐.DefinablePred (𝚷⁰ 1) R) (hf : DefinableFn f) :
    𝔐.Definable c fun v ↦ R (f v) :=
  have ht : ∀ i, DefinableFn (![f] i) := Fin.forall_fin_one.mpr hf
  of_delta01 hc ((compFn one_pos hσ ht).of_iff fun v ↦ by simp)
    ((compFn one_pos hπ ht).of_iff fun v ↦ by simp)

/-- A `Δ⁰₁` relation, applied to definable functions. -/
private lemma rel_fn {R : 𝔐.N → 𝔐.N → Prop} (hc : c.ContainsDelta01)
    (hσ : 𝔐.DefinableRel (𝚺⁰ 1) R) (hπ : 𝔐.DefinableRel (𝚷⁰ 1) R) (hf : DefinableFn f)
    (hg : DefinableFn g) : 𝔐.Definable c fun v ↦ R (f v) (g v) :=
  have ht : ∀ i, DefinableFn (![f, g] i) := Fin.forall_fin_two.mpr ⟨hf, hg⟩
  of_delta01 hc ((compFn one_pos hσ ht).of_iff fun v ↦ by simp)
    ((compFn one_pos hπ ht).of_iff fun v ↦ by simp)

/-! Atomic formulas over definable functions. -/

/-- Equality of definable functions. -/
lemma eq_fn (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ f v = g v :=
  rel_fn hc (eq (.var 0) (.var 1)) (eq (.var 0) (.var 1)) hf hg

/-- Inequality of definable functions. -/
lemma ne_fn (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ f v ≠ g v :=
  rel_fn hc (ne (.var 0) (.var 1)) (ne (.var 0) (.var 1)) hf hg

/-- `<` between definable functions. -/
lemma lt_fn (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ f v < g v :=
  rel_fn hc (lt (.var 0) (.var 1)) (lt (.var 0) (.var 1)) hf hg

/-- The negation of `<` between definable functions. -/
lemma not_lt_fn (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ ¬f v < g v :=
  rel_fn (R := fun x y ↦ ¬x < y) hc (not_lt (.var 0) (.var 1)) (not_lt (.var 0) (.var 1)) hf hg

/-- `≤` between definable functions. -/
lemma le_fn [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hc : c.ContainsDelta01) (hf : DefinableFn f)
    (hg : DefinableFn g) : 𝔐.Definable c fun v ↦ f v ≤ g v :=
  rel_fn hc (le (.var 0) (.var 1)) (le (.var 0) (.var 1)) hf hg

/-- The negation of `≤` between definable functions. -/
lemma not_le_fn [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hc : c.ContainsDelta01) (hf : DefinableFn f)
    (hg : DefinableFn g) : 𝔐.Definable c fun v ↦ ¬f v ≤ g v :=
  rel_fn (R := fun x y ↦ ¬x ≤ y) hc (not_sigma (le (.var 0) (.var 1)))
    (not_pi (le (.var 0) (.var 1))) hf hg

/-- Membership of a definable function in a set of the model. -/
lemma mem_fn {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hc : c.ContainsDelta01) (hf : DefinableFn f) :
    𝔐.Definable c fun v ↦ f v ∈ X :=
  pred_fn hc (mem hX (.var 0)) (mem hX (.var 0)) hf

/-- Non-membership of a definable function in a set of the model. -/
lemma not_mem_fn {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hc : c.ContainsDelta01)
    (hf : DefinableFn f) : 𝔐.Definable c fun v ↦ f v ∉ X :=
  pred_fn (R := (· ∉ X)) hc (not_mem hX (.var 0)) (not_mem hX (.var 0)) hf

/-! Bounded quantifiers with a definable bound. -/

/-- A bounded quantifier `∀ x < y`, with `y` a new first variable. -/
private lemma ball_var {P' : 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun u : Fin (k + 1) → 𝔐.N ↦
      ∀ x < u 0, P' x fun i ↦ u i.succ :=
  ball (.var 0) ((comp_var hP (Fin.cases 0 fun i ↦ i.succ.succ)).of_iff fun w ↦ by simp)

/-- A bounded quantifier `∃ x < y`, with `y` a new first variable. -/
private lemma bexs_var {P' : 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun u : Fin (k + 1) → 𝔐.N ↦
      ∃ x < u 0, P' x fun i ↦ u i.succ :=
  bexs (.var 0) ((comp_var hP (Fin.cases 0 fun i ↦ i.succ.succ)).of_iff fun w ↦ by simp)

/-- A bounded universal quantifier with a definable bound. -/
lemma ball_fn {P' : 𝔐.N → (Fin k → 𝔐.N) → Prop} (hs : 0 < s) (hf : DefinableFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∀ x < f v, P' x v :=
  (compFn_cons hs (ball_var hP) hf).of_iff fun v ↦ by simp

/-- A bounded existential quantifier with a definable bound. -/
lemma bexs_fn {P' : 𝔐.N → (Fin k → 𝔐.N) → Prop} (hs : 0 < s) (hf : DefinableFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∃ x < f v, P' x v :=
  (compFn_cons hs (bexs_var hP) hf).of_iff fun v ↦ by simp

/-- A bounded universal quantifier `∀ x ≤ f v` with a definable bound. -/
lemma ball_le_fn [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {P' : 𝔐.N → (Fin k → 𝔐.N) → Prop} (hs : 0 < s)
    (hf : DefinableFn f) (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∀ x ≤ f v, P' x v :=
  (ball_fn hs (hf.add (.const 1)) hP).of_iff fun v ↦ by
    simp only [FFL.FirstOrder.Arithmetic.le_iff_lt_succ]

/-- A bounded existential quantifier `∃ x ≤ f v` with a definable bound. -/
lemma bexs_le_fn [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {P' : 𝔐.N → (Fin k → 𝔐.N) → Prop} (hs : 0 < s)
    (hf : DefinableFn f) (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∃ x ≤ f v, P' x v :=
  (bexs_fn hs (hf.add (.const 1)) hP).of_iff fun v ↦ by
    simp only [FFL.FirstOrder.Arithmetic.le_iff_lt_succ]

/-! Foundation's predicates on codes, over definable functions. -/

section ISigma1

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Foundation's finite sequences: `Seq (f v)`. -/
lemma seq (hc : c.ContainsDelta01) (hf : DefinableFn f) : 𝔐.Definable c fun v ↦ Seq (f v) :=
  pred_fn hc (of_firstOrder (Γ := 𝚺) (s := 1) (seq_definable' _))
    (of_firstOrder (Γ := 𝚷) (s := 1) (seq_definable' _)) hf

/-- The negation of `Seq (f v)`. -/
lemma not_seq (hc : c.ContainsDelta01) (hf : DefinableFn f) :
    𝔐.Definable c fun v ↦ ¬Seq (f v) :=
  pred_fn (R := fun x ↦ ¬Seq x) hc (not_sigma (of_firstOrder (Γ := 𝚷) (s := 1) (seq_definable' _)))
    (not_pi (of_firstOrder (Γ := 𝚺) (s := 1) (seq_definable' _))) hf

/-- Foundation's membership of hereditarily finite sets coded by numbers. -/
lemma hfsMem (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ f v ∈ g v :=
  rel_fn (R := (· ∈ ·)) hc (of_firstOrder (Γ := 𝚺) (s := 1) (mem_definable' _))
    (of_firstOrder (Γ := 𝚷) (s := 1) (mem_definable' _)) hf hg

/-- The negation of Foundation's membership of hereditarily finite sets. -/
lemma not_hfsMem (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ f v ∉ g v :=
  rel_fn (R := (· ∉ ·)) hc (not_sigma (of_firstOrder (Γ := 𝚷) (s := 1) (mem_definable' _)))
    (not_pi (of_firstOrder (Γ := 𝚺) (s := 1) (mem_definable' _))) hf hg

/-- Foundation's inclusion of hereditarily finite sets; for sequences, the initial-segment
relation. -/
lemma hfsSubset (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ f v ⊆ g v :=
  rel_fn hc (of_firstOrder (Γ := 𝚺) (s := 1) (bitSubset_definable' _))
    (of_firstOrder (Γ := 𝚷) (s := 1) (bitSubset_definable' _)) hf hg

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

/-- Different tuples of the same length have different codes. -/
lemma tup_injective : Function.Injective (tup : (Fin k → V) → V) := by
  induction k with
  | zero => exact fun v w _ ↦ Subsingleton.elim v w
  | succ k ih =>
    intro v w h
    obtain ⟨h₀, hs⟩ := pair_ext_iff.mp h
    exact funext fun i ↦ i.cases h₀ (congrFun (ih hs))

@[simp] lemma tup_inj {v w : Fin k → V} : tup v = tup w ↔ v = w := tup_injective.eq_iff

end Tuple

/-- The code of a tuple of definable functions is definable. -/
lemma DefinableFn.tup [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {m : ℕ} {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N}
    (ht : ∀ i, DefinableFn (t i)) : DefinableFn fun v ↦ tup fun i ↦ t i v := by
  induction m with
  | zero => exact DefinableFn.const 0
  | succ m ih => exact DefinableFn.pair (ht 0) (ih fun i ↦ ht i.succ)

end Model

/-! ### `rm_definability` rules -/

attribute [aesop norm simp (rule_sets := [RMDefinability])]
  FormulaClass.containsDelta01_arithHier FormulaClass.containsDelta01_arith
  FormulaClass.containsDelta01_analHier FormulaClass.containsDelta01_all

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
