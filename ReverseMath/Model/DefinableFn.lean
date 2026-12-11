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
* Foundation's finite sequences: `lh s`, `znth s i`, `s ⁀' x`, the finite set `insert x s`, and
  exponentiation `Exp.exp`;
* hypotheses `DefinableFn (fun v ↦ g (v 0))` (and the binary analogue) about Lean functions `g`,
  and the functions of the model ([`RCA0.Functions`](##ReverseMath.RCA0.Functions));

and the atomic formulas `f v = g v`, `f v < g v`, `f v ∈ X`, `Seq (f v)`, `f v ∈ g v` (Foundation's
finite-set membership), … over them, at every class containing the `Δ⁰₁` predicates
(`FormulaClass.ContainsDelta01`). Atomic formulas over term functions remain bounded.

## Main definitions

* `Model.DefinableFn f`: `f` has a `Σ⁰₁`-definable graph with parameters.
* `Model.tup v`: the code `⟪v 0, ⟪v 1, …⟪v (k-1), 0⟫…⟫⟫` of a tuple, an injective definable
  function; `Model.untup` decodes it.

## Main results

* `Model.DefinableFn.add`, `mul`, `ite`, `pair`, `pi₁`, `pi₂`, `lh`, `znth`, `seqCons`,
  `hfsInsert`, `exponential`: closure of definable functions under the operations above.
* `Model.Definable.compFn`: substituting definable functions into a definition.
* `Model.Definable.eq_fn`, `lt_fn`, `mem_fn`, `ball_fn`, `seq`, `hfsMem`, …: atomic formulas and
  bounded quantifiers over definable functions.

## See also

* [`Model.Definable`](##ReverseMath.Model.Definable): definability of predicates.
* [`Meta.Definability`](##ReverseMath.Meta.Definability): the tactic that uses these rules.
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} {k : ℕ}

/-- `f` has a `Σ⁰₁`-definable graph, with parameters from `𝔐`. -/
def DefinableFn (f : (Fin k → 𝔐.N) → 𝔐.N) : Prop :=
  𝔐.Definable (𝚺⁰ 1) fun v ↦ v 0 = f fun i ↦ v i.succ

/-- Renaming the variables of a definable function. -/
lemma DefinableFn.comp_var {n : ℕ} {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : DefinableFn f)
    (e : Fin k → Fin n) : DefinableFn fun v : Fin n → 𝔐.N ↦ f fun i ↦ v (e i) :=
  (Definable.comp_var hf (Fin.cases 0 fun i ↦ (e i).succ)).of_iff fun w ↦ by simp

/-! ### Substituting definable functions

`R (f v :> v)` is `∃ y, y = f v ∧ R (y :> v)` and `∀ y, y = f v → R (y :> v)`; this substitutes
one definable function at levels `≥ 1` (`compFn_cons`), and an induction on the number of
functions substitutes them all (`compFn_aux`). All of it is for families `R V v` with `m` set
variables `V`. -/

namespace DefinableFamily

variable {c : FormulaClass} {Γ : Polarity} {s m : ℕ} {f : (Fin k → 𝔐.N) → 𝔐.N}

/-- Substituting a definable function for the first variable, at levels `≥ 1`. -/
private lemma compFn_cons (hs : 0 < s) {R : (Fin m → Set 𝔐.N) → (Fin (k + 1) → 𝔐.N) → Prop}
    (hR : 𝔐.DefinableFamily (.arithHier Γ s) R) (hf : DefinableFn f) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ R V (f v :> v) := by
  have hgraph : 𝔐.DefinableFamily (𝚺⁰ s) fun (_ : Fin m → Set 𝔐.N) (w : Fin (k + 1) → 𝔐.N) ↦
      w 0 = f fun i ↦ w i.succ := arithHier_mono hf.to_family hs
  cases Γ with
  | sigma =>
    refine (exs hs (P' := fun V y v ↦ y = f v ∧ R V (y :> v)) ?_).of_iff fun V v ↦ by simp
    exact (and hgraph hR).of_iff fun V w ↦ by simp
  | pi =>
    refine (all hs (P' := fun V y v ↦ y = f v → R V (y :> v)) ?_).of_iff fun V v ↦ by simp
    exact (imp_pi hgraph hR).of_iff fun V w ↦ by simp

/-- Substituting a definable function for the first variable of an arithmetical family. -/
private lemma arith_compFn_cons {R : (Fin m → Set 𝔐.N) → (Fin (k + 1) → 𝔐.N) → Prop}
    (hR : 𝔐.DefinableFamily .arith R) (hf : DefinableFn f) :
    𝔐.DefinableFamily .arith fun V v ↦ R V (f v :> v) := by
  refine (arith_exs (P' := fun V y v ↦ y = f v ∧ R V (y :> v)) ?_).of_iff fun V v ↦ by simp
  exact (arith_and (arith_of_arithHier hf.to_family) hR).of_iff fun V w ↦ by simp

/-- Substituting definable functions `t` of the first `k` variables for the last `n` variables
of a family in a class `c` that allows substituting one function (`hcons`): by induction on `n`,
moving the first function into the variables. -/
private lemma compFn_aux
    (hcons : ∀ {k : ℕ} {R : (Fin m → Set 𝔐.N) → (Fin (k + 1) → 𝔐.N) → Prop}
      {f : (Fin k → 𝔐.N) → 𝔐.N},
      𝔐.DefinableFamily c R → DefinableFn f → 𝔐.DefinableFamily c fun V v ↦ R V (f v :> v))
    {n : ℕ} : ∀ {k : ℕ} {R : (Fin m → Set 𝔐.N) → (Fin k → 𝔐.N) → (Fin n → 𝔐.N) → Prop},
      𝔐.DefinableFamily c (fun V (w : Fin (k + n) → 𝔐.N) ↦
        R V (fun j ↦ w (Fin.castAdd n j)) fun i ↦ w (Fin.natAdd k i)) →
      ∀ {t : Fin n → (Fin k → 𝔐.N) → 𝔐.N}, (∀ i, DefinableFn (t i)) →
        𝔐.DefinableFamily c fun V v ↦ R V v fun i ↦ t i v := by
  induction n with
  | zero =>
    -- `Fin (k + 0) = Fin k`, and there is only one vector of length `0`.
    exact fun hR _ _ ↦ hR.of_iff fun V w ↦ iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  | succ n ih =>
    intro k R hR t ht
    have hR' : 𝔐.DefinableFamily c fun V (w : Fin (k + 1 + n) → 𝔐.N) ↦
        R V (fun j ↦ w (Fin.castAdd n j.succ))
          (w (Fin.castAdd n 0) :> fun i ↦ w (Fin.natAdd (k + 1) i)) := by
      refine (hR.comp_var (Fin.append (fun j ↦ Fin.castAdd n j.succ)
        (Fin.castAdd n 0 :> fun i ↦ Fin.natAdd (k + 1) i))).of_iff fun V w ↦ ?_
      simp only [Fin.append_left, Fin.append_right]
      refine iff_of_eq (congrArg _ (funext fun i ↦ ?_))
      cases i using Fin.cases <;> simp
    have := ih (R := fun V u y ↦ R V (fun j ↦ u j.succ) (u 0 :> y)) hR'
      (t := fun i u ↦ t i.succ fun j ↦ u j.succ) fun i ↦ (ht i.succ).comp_var Fin.succ
    exact (hcons this (ht 0)).of_iff fun V v ↦
      iff_of_eq (congrArg (R V v) (Matrix.zero_cons_succ_eq_self fun i ↦ t i v))

/-- Substituting definable functions for the number variables of a family, at levels `≥ 1`. -/
lemma compFn {n : ℕ} {R : (Fin m → Set 𝔐.N) → (Fin n → 𝔐.N) → Prop} (hs : 0 < s)
    (hR : 𝔐.DefinableFamily (.arithHier Γ s) R) {t : Fin n → (Fin k → 𝔐.N) → 𝔐.N}
    (ht : ∀ i, DefinableFn (t i)) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ R V fun i ↦ t i v :=
  compFn_aux (fun hR hf ↦ compFn_cons hs hR hf) (R := fun V _ y ↦ R V y)
    (hR.comp_var (Fin.natAdd k)) ht

/-- Substituting definable functions for the number variables of an arithmetical family. -/
lemma arith_compFn {n : ℕ} {R : (Fin m → Set 𝔐.N) → (Fin n → 𝔐.N) → Prop}
    (hR : 𝔐.DefinableFamily .arith R) {t : Fin n → (Fin k → 𝔐.N) → 𝔐.N}
    (ht : ∀ i, DefinableFn (t i)) : 𝔐.DefinableFamily .arith fun V v ↦ R V fun i ↦ t i v :=
  compFn_aux arith_compFn_cons (R := fun V _ y ↦ R V y) (hR.comp_var (Fin.natAdd k)) ht

/-- Membership of a definable function in the `i`-th set variable. -/
lemma memVar_fn (i : Fin m) (hc : c.ContainsDelta01) (hf : DefinableFn f) :
    𝔐.DefinableFamily c fun V v ↦ f v ∈ V i := by
  have ht : ∀ j, DefinableFn (![f] j) := Fin.forall_fin_one.mpr hf
  refine of_delta01 hc ?_ ?_ <;>
  · exact (compFn (R := fun V (w : Fin 1 → 𝔐.N) ↦ w 0 ∈ V i) one_pos (memVar i (.var 0))
      ht).of_iff fun V v ↦ by simp

/-! #### Bounded quantifiers with a definable bound -/

variable {P' : (Fin m → Set 𝔐.N) → 𝔐.N → (Fin k → 𝔐.N) → Prop}

/-- A bounded quantifier `∀ x < y`, with `y` a new first variable. -/
private lemma ball_var
    (hP : 𝔐.DefinableFamily (.arithHier Γ s) fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V (u : Fin (k + 1) → 𝔐.N) ↦
      ∀ x < u 0, P' V x fun i ↦ u i.succ :=
  ball (.var 0) ((hP.comp_var (Fin.cases 0 fun i ↦ i.succ.succ)).of_iff fun V w ↦ by simp)

/-- A bounded quantifier `∃ x < y`, with `y` a new first variable. -/
private lemma bexs_var
    (hP : 𝔐.DefinableFamily (.arithHier Γ s) fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V (u : Fin (k + 1) → 𝔐.N) ↦
      ∃ x < u 0, P' V x fun i ↦ u i.succ :=
  bexs (.var 0) ((hP.comp_var (Fin.cases 0 fun i ↦ i.succ.succ)).of_iff fun V w ↦ by simp)

/-- A bounded universal quantifier with a definable bound. -/
lemma ball_fn (hs : 0 < s) (hf : DefinableFn f)
    (hP : 𝔐.DefinableFamily (.arithHier Γ s) fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ ∀ x < f v, P' V x v :=
  (compFn_cons hs (ball_var hP) hf).of_iff fun V v ↦ by simp

/-- A bounded existential quantifier with a definable bound. -/
lemma bexs_fn (hs : 0 < s) (hf : DefinableFn f)
    (hP : 𝔐.DefinableFamily (.arithHier Γ s) fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ ∃ x < f v, P' V x v :=
  (compFn_cons hs (bexs_var hP) hf).of_iff fun V v ↦ by simp

end DefinableFamily

namespace Definable

variable {c : FormulaClass} {Γ : Polarity} {s : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N}

/-- Substituting definable functions for the variables of a definition, at levels `≥ 1`. -/
lemma compFn {n : ℕ} {R : (Fin n → 𝔐.N) → Prop} (hs : 0 < s)
    (hR : 𝔐.Definable (.arithHier Γ s) R) {t : Fin n → (Fin k → 𝔐.N) → 𝔐.N}
    (ht : ∀ i, DefinableFn (t i)) : 𝔐.Definable (.arithHier Γ s) fun v ↦ R fun i ↦ t i v :=
  of_family (DefinableFamily.compFn hs hR.to_family ht)

/-- Substituting definable functions into an arithmetical definition. -/
lemma arith_compFn {n : ℕ} {R : (Fin n → 𝔐.N) → Prop} (hR : 𝔐.Definable .arith R)
    {t : Fin n → (Fin k → 𝔐.N) → 𝔐.N} (ht : ∀ i, DefinableFn (t i)) :
    𝔐.Definable .arith fun v ↦ R fun i ↦ t i v :=
  of_family (DefinableFamily.arith_compFn hR.to_family ht)

/-- A `Δ⁰₁` predicate belongs to every class containing the `Δ⁰₁` predicates. -/
lemma of_delta01 {P : (Fin k → 𝔐.N) → Prop} (hc : c.ContainsDelta01)
    (hσ : 𝔐.Definable (𝚺⁰ 1) P) (hπ : 𝔐.Definable (𝚷⁰ 1) P) : 𝔐.Definable c P :=
  of_family (DefinableFamily.of_delta01 hc hσ.to_family hπ.to_family)

end Definable

namespace DefinableFn

variable {f g : (Fin k → 𝔐.N) → 𝔐.N}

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
  exact (Definable.compFn one_pos hg ht').of_iff fun w ↦ by simp [t']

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
  refine (Definable.or (Definable.and (hσ.comp_var Fin.succ) hf)
    (Definable.and (Definable.not_sigma (hπ.comp_var Fin.succ)) hg)).of_iff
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

/-- Adding an element to a finite set is definable. -/
lemma hfsInsert (hf : DefinableFn f) (hg : DefinableFn g) :
    DefinableFn fun v ↦ insert (f v) (g v) :=
  comp₂ (of_firstOrder insert_definable.of_zero) hf hg

/-- Subtraction of definable functions, truncated at `0`, is definable. -/
lemma sub (hf : DefinableFn f) (hg : DefinableFn g) : DefinableFn fun v ↦ f v - g v :=
  comp₂ (g := fun a b ↦ a - b) (of_firstOrder inferInstance) hf hg

/-- Exponentiation `Exp.exp x = 2 ^ x`, applied to a definable function, is definable. -/
lemma exponential (hf : DefinableFn f) : DefinableFn fun v ↦ Exp.exp (f v) :=
  comp₁ (of_firstOrder exp_definable_deltaZero.of_zero) hf

end ISigma1

end DefinableFn

namespace DefinableFamily

variable {c : FormulaClass} {Γ : Polarity} {s m : ℕ} {f : (Fin k → 𝔐.N) → 𝔐.N}
  {P' : (Fin m → Set 𝔐.N) → 𝔐.N → (Fin k → 𝔐.N) → Prop}

/-- A bounded universal quantifier `∀ x ≤ f v` with a definable bound. -/
lemma ball_le_fn [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hs : 0 < s) (hf : DefinableFn f)
    (hP : 𝔐.DefinableFamily (.arithHier Γ s) fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ ∀ x ≤ f v, P' V x v :=
  (ball_fn hs (hf.add (.const 1)) hP).of_iff fun _ _ ↦ by
    simp only [FFL.FirstOrder.Arithmetic.le_iff_lt_succ]

/-- A bounded existential quantifier `∃ x ≤ f v` with a definable bound. -/
lemma bexs_le_fn [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hs : 0 < s) (hf : DefinableFn f)
    (hP : 𝔐.DefinableFamily (.arithHier Γ s) fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ ∃ x ≤ f v, P' V x v :=
  (bexs_fn hs (hf.add (.const 1)) hP).of_iff fun _ _ ↦ by
    simp only [FFL.FirstOrder.Arithmetic.le_iff_lt_succ]

end DefinableFamily

namespace Definable

variable {c : FormulaClass} {Γ : Polarity} {s : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N}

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

/-- `≤` between definable functions. -/
lemma le_fn [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hc : c.ContainsDelta01) (hf : DefinableFn f)
    (hg : DefinableFn g) : 𝔐.Definable c fun v ↦ f v ≤ g v :=
  rel_fn hc (le (.var 0) (.var 1)) (le (.var 0) (.var 1)) hf hg

/-- Divisibility between definable functions. -/
lemma dvd_fn [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hc : c.ContainsDelta01) (hf : DefinableFn f)
    (hg : DefinableFn g) : 𝔐.Definable c fun v ↦ f v ∣ g v :=
  rel_fn (R := (· ∣ ·)) hc (of_firstOrder (Γ := 𝚺) (s := 1) (dvd_definable _))
    (of_firstOrder (Γ := 𝚷) (s := 1) (dvd_definable _)) hf hg

/-- Membership of a definable function in a set of the model. -/
lemma mem_fn {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hc : c.ContainsDelta01) (hf : DefinableFn f) :
    𝔐.Definable c fun v ↦ f v ∈ X :=
  pred_fn hc (mem hX (.var 0)) (mem hX (.var 0)) hf

/-! Foundation's predicates on codes, over definable functions. -/

section ISigma1

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Foundation's finite sequences: `Seq (f v)`. -/
lemma seq (hc : c.ContainsDelta01) (hf : DefinableFn f) : 𝔐.Definable c fun v ↦ Seq (f v) :=
  pred_fn hc (of_firstOrder (Γ := 𝚺) (s := 1) (seq_definable' _))
    (of_firstOrder (Γ := 𝚷) (s := 1) (seq_definable' _)) hf

/-- Foundation's membership of hereditarily finite sets coded by numbers. -/
lemma hfsMem (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ f v ∈ g v :=
  rel_fn (R := (· ∈ ·)) hc (of_firstOrder (Γ := 𝚺) (s := 1) (mem_definable' _))
    (of_firstOrder (Γ := 𝚷) (s := 1) (mem_definable' _)) hf hg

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

/-- The code of the empty tuple is `0`. -/
@[simp] lemma tup_zero (v : Fin 0 → V) : tup v = 0 := rfl

/-- The code of `(x, v)` is the pair `⟪x, tup v⟫`. -/
@[simp] lemma tup_succ (v : Fin (k + 1) → V) : tup v = ⟪v 0, tup fun i ↦ v i.succ⟫ := rfl

/-- Different tuples of the same length have different codes. -/
lemma tup_injective : Function.Injective (tup : (Fin k → V) → V) := by
  induction k with
  | zero => exact fun v w _ ↦ Subsingleton.elim v w
  | succ k ih =>
    intro v w h
    obtain ⟨h₀, hs⟩ := pair_ext_iff.mp h
    exact funext fun i ↦ i.cases h₀ (congrFun (ih hs))

/-- Tuples of the same length are equal iff their codes are. -/
@[simp] lemma tup_inj {v w : Fin k → V} : tup v = tup w ↔ v = w := tup_injective.eq_iff

/-- The `i`-th entry of the tuple coded by `x` (see `tup`), computed with the projections `π₁` and
`π₂` of pairs. -/
noncomputable def untup : {k : ℕ} → Fin k → V → V
  | 0, i, _ => i.elim0
  | _ + 1, i, x => Fin.cases (π₁ x) (fun j ↦ untup j (π₂ x)) i

/-- Decoding the code of a tuple returns its entries. -/
@[simp] lemma untup_tup (i : Fin k) (v : Fin k → V) : untup i (tup v) = v i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp [untup]
    | succ j => simp [untup, ih]

end Tuple

/-- The code of a tuple of definable functions is definable. -/
lemma DefinableFn.tup [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {m : ℕ} {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N}
    (ht : ∀ i, DefinableFn (t i)) : DefinableFn fun v ↦ tup fun i ↦ t i v := by
  induction m with
  | zero => exact DefinableFn.const 0
  | succ m ih => exact DefinableFn.pair (ht 0) (ih fun i ↦ ht i.succ)

/-- If `f` is a definable function whose values code tuples, then the `i`-th entry of `f v` is a
definable function of `v`. -/
lemma DefinableFn.untup [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {m : ℕ} (i : Fin m) {f : (Fin k → 𝔐.N) → 𝔐.N}
    (hf : DefinableFn f) : DefinableFn fun v ↦ untup i (f v) := by
  induction m generalizing f with
  | zero => exact i.elim0
  | succ m ih =>
    cases i using Fin.cases with
    | zero => exact hf.pi₁
    | succ j => exact ih j hf.pi₂

end Model

/-! ### `rm_definability` rules -/

attribute [rm_definability]
  Model.DefinableFn.add Model.DefinableFn.mul Model.DefinableFn.sub Model.DefinableFn.ite
  Model.DefinableFn.pair Model.DefinableFn.pi₁ Model.DefinableFn.pi₂
  Model.DefinableFn.lh Model.DefinableFn.znth Model.DefinableFn.seqCons
  Model.DefinableFn.hfsInsert Model.DefinableFn.exponential
  Model.Definable.eq_fn Model.Definable.ne_fn Model.Definable.lt_fn Model.Definable.le_fn
  Model.Definable.dvd_fn Model.Definable.mem_fn Model.Definable.seq Model.Definable.hfsMem
  Model.Definable.hfsSubset

end ReverseMath
