module

public import ReverseMath.Syntax.FormulaClass
public import ReverseMath.Model.Substitution
public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic

/-!
# Models of second-order arithmetic

A `ReverseMath.Model` is a structure for the language `L₂` of second-order arithmetic in the
general (*Henkin*) sense: a first-order part `𝔐.N` with `0, 1, +, ·, <`, and a second-order part
`𝔐.sets ⊆ 𝒫(𝔐.N)` over which the set quantifiers range ([Simpson2009], §I.2). Second-order
objects are literal Lean sets of numbers, so membership and extensionality are Lean's own.

Formulas *with parameters* from `𝔐` are Foundation's second-order formulas whose free set
variables are the sets of `𝔐` and whose free number variables are the numbers of `𝔐`:
`𝔐.Formula k` has `k` further (de Bruijn) number variables, and `𝔐.Realize φ v` evaluates it
at `v : Fin k → 𝔐`. This is how schemes "with parameters" are stated throughout. A formula with
`m` free set variables, `𝔐.SFormula m k`, is evaluated at `m` sets `V : Fin m → Set 𝔐` by
`𝔐.SRealize φ V v`; `𝔐.Realize` is the case `m = 0`.

## Main definitions

* `ReverseMath.Model`: a model, with coercion to the type of numbers.
* `Model.toStruc`: the model as a Foundation second-order Tarski structure, and
  `Model.Models` for satisfaction of `L₂` sentences.
* `Model.Formula`, `Model.SFormula`, `Model.Term`: formulas (with `m` free set variables) and
  terms with parameters.
* `Model.Realize`, `Model.SRealize`, `Model.termVal`: their truth and value, with simp lemmas
  `srealize_and`, `srealize_all`, `srealize_ball`, … for each constructor.
* `Model.TermFn`: functions `(Fin k → 𝔐) → 𝔐` given by `L₂` terms with parameters.

## Implementation notes

`sets` is an arbitrary set of sets and may be empty (see `Model`), unlike in the usual two-sorted
semantics.

## See also

* [`Syntax.Hierarchy`](##ReverseMath.Syntax.Hierarchy): the classes of formulas.
* [`Model.Definable`](##ReverseMath.Model.Definable): formulas with parameters that define a
  predicate.
* [`Theories.Basic`](##ReverseMath.Theories.Basic): the subsystems as classes of models.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- A structure for the language of second-order arithmetic: a first-order part with
`0, 1, +, ·, <` and a second-order part `sets ⊆ 𝒫(N)`.

Unlike the usual two-sorted semantics, `sets` may be empty. Every theory in the library
contains `Δ⁰₁` comprehension, which puts `∅` in `sets` (`RCA₀.empty_mem`), so this matters
only for entailments from theories weaker than `RCA₀`. -/
structure Model : Type (u + 1) where
  /-- The first-order part (the "numbers"). -/
  N : Type u
  /-- The arithmetical operations of the first-order part. -/
  [instORing : ORingStructure N]
  /-- The second-order part: the sets of the model. -/
  sets : Set (Set N)

/-! ## Evaluation of atoms and bounded quantifiers in any structure

`𝔐.SRealize` and the evaluations in the other models of the library are special
cases of these lemmas about Foundation's `Eval` for an arbitrary `ORingStructure`. -/

section Eval

variable {Ξ ξ M : Type*} [ORingStructure M] {𝓢 : Set (Set M)} {F : Ξ → Set M} {f : ξ → M}
  {N n : ℕ} {E : Fin N → Set M} {e : Fin n → M}

/-- `t < u` is evaluated with the order of the structure. -/
lemma eval_ltFormula {t u : Semiterm ℒₒᵣ ξ n} :
    (ltFormula t u : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n).Eval 𝓢 F f E e ↔
      t.val e f < u.val e f := by
  simp only [ltFormula, SecondOrder.Semiformula.eval_rel]
  exact Iff.rfl

/-- `t = u` is evaluated as equality in the structure. -/
lemma eval_eqFormula {t u : Semiterm ℒₒᵣ ξ n} :
    (eqFormula t u : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n).Eval 𝓢 F f E e ↔
      t.val e f = u.val e f := by
  simp only [eqFormula, SecondOrder.Semiformula.eval_rel]
  exact Iff.rfl

/-- A bounded universal quantifier `∀x < t` ranges over the elements below the value of `t`. -/
lemma eval_ball_lt {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} {t : Semiterm ℒₒᵣ ξ (n + 1)} :
    (∀¹[ltFormula #0 t] φ).Eval 𝓢 F f E e ↔
      ∀ x, x < t.val (x :> e) f → φ.Eval 𝓢 F f E (x :> e) := by
  simp only [FirstOrder.ball, ltFormula, SecondOrder.Semiformula.eval_fal₀, Nat.succ_eq_add_one,
    LogicalConnective.HomClass.map_imply, SecondOrder.Semiformula.eval_rel, Matrix.comp₂,
    Nat.reduceAdd, Semiterm.val_bvar, Matrix.cons_val_zero, LogicalConnective.Prop.arrow_eq]
  exact Iff.rfl

/-- A bounded existential quantifier `∃x < t` ranges over the elements below the value of `t`. -/
lemma eval_bexs_lt {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} {t : Semiterm ℒₒᵣ ξ (n + 1)} :
    (∃¹[ltFormula #0 t] φ).Eval 𝓢 F f E e ↔
      ∃ x, x < t.val (x :> e) f ∧ φ.Eval 𝓢 F f E (x :> e) := by
  simp only [FirstOrder.bexs, ltFormula, SecondOrder.Semiformula.eval_exs₀, Nat.succ_eq_add_one,
    LogicalConnective.HomClass.map_and, SecondOrder.Semiformula.eval_rel, Matrix.comp₂,
    Nat.reduceAdd, Semiterm.val_bvar, Matrix.cons_val_zero, LogicalConnective.Prop.and_eq]
  exact Iff.rfl

end Eval

namespace Model

attribute [instance] Model.instORing

/-- Numbers of a model are the elements of its first-order part `𝔐.N`. -/
instance : CoeSort Model.{u} (Type u) := ⟨Model.N⟩

variable (𝔐 : Model.{u})

/-- The first-order part of a model is nonempty, since it contains `0`. -/
instance : Nonempty 𝔐.N := ⟨0⟩

/-- The model as a structure in Foundation's second-order Tarski semantics. -/
abbrev toStruc : SecondOrder.Tarski.Struc ℒₒᵣ := 𝔐.sets↓[ℒₒᵣ]

/-- `𝔐.Models σ`: the sentence `σ` of `L₂` holds in `𝔐`. -/
abbrev Models (σ : SecondOrder.Sentence ℒₒᵣ) : Prop := 𝔐.toStruc ⊧ σ

/-- Terms of `L₂` with number parameters from `𝔐` and `k` number variables. -/
abbrev Term (k : ℕ) := Semiterm ℒₒᵣ 𝔐.N k

/-- Formulas of `L₂` with parameters from `𝔐` (sets of `𝔐` and numbers of `𝔐` as free
variables), `m` bound set variables (the free set variables of a family of predicates) and `k`
number variables. -/
abbrev SFormula (m k : ℕ) := SecondOrder.Semiformula ℒₒᵣ 𝔐.sets 𝔐.N m k

/-- Formulas of `L₂` with parameters from `𝔐` (sets of `𝔐` and numbers of `𝔐` as free
variables) and `k` number variables. -/
abbrev Formula (k : ℕ) := 𝔐.SFormula 0 k

variable {𝔐}

/-! ## Truth of formulas with parameters -/

/-- The value of a term with parameters at `v`. -/
abbrev termVal {k : ℕ} (t : 𝔐.Term k) (v : Fin k → 𝔐.N) : 𝔐.N := t.val v id

/-- Truth of a formula with parameters, with the set variables read as the sets `V` (arbitrary
sets of numbers, not necessarily sets of `𝔐`) and the number variables as `v`. -/
def SRealize {m k : ℕ} (φ : 𝔐.SFormula m k) (V : Fin m → Set 𝔐.N) (v : Fin k → 𝔐.N) : Prop :=
  φ.Eval 𝔐.sets Subtype.val id V v

/-- Truth of a formula with parameters (and no set variables) at `v`. -/
abbrev Realize {k : ℕ} (φ : 𝔐.Formula k) (v : Fin k → 𝔐.N) : Prop :=
  𝔐.SRealize φ ![] v

section SRealize

variable {m k : ℕ} {φ ψ : 𝔐.SFormula m k} {V : Fin m → Set 𝔐.N} {v : Fin k → 𝔐.N}

/-- `⊤` holds. -/
@[simp] lemma srealize_verum : 𝔐.SRealize ⊤ V v := by
  simp [SRealize]

/-- `⊥` fails. -/
@[simp] lemma srealize_falsum : ¬𝔐.SRealize ⊥ V v := by
  simp [SRealize]

/-- A conjunction holds iff both conjuncts hold. -/
@[simp] lemma srealize_and : 𝔐.SRealize (φ ⋏ ψ) V v ↔ 𝔐.SRealize φ V v ∧ 𝔐.SRealize ψ V v := by
  simp [SRealize]

/-- A disjunction holds iff one of the disjuncts holds. -/
@[simp] lemma srealize_or : 𝔐.SRealize (φ ⋎ ψ) V v ↔ 𝔐.SRealize φ V v ∨ 𝔐.SRealize ψ V v := by
  simp [SRealize]

/-- A negation holds iff the negated formula fails. -/
@[simp] lemma srealize_neg : 𝔐.SRealize (∼φ) V v ↔ ¬𝔐.SRealize φ V v := by
  simp [SRealize]

/-- An implication holds iff the conclusion holds whenever the hypothesis does. -/
@[simp] lemma srealize_imp : 𝔐.SRealize (φ 🡒 ψ) V v ↔ (𝔐.SRealize φ V v → 𝔐.SRealize ψ V v) := by
  simp [SRealize]

/-- A universal number quantifier ranges over all numbers of `𝔐`. -/
@[simp] lemma srealize_all {φ : 𝔐.SFormula m (k + 1)} :
    𝔐.SRealize (∀¹ φ) V v ↔ ∀ x, 𝔐.SRealize φ V (x :> v) := by
  simp [SRealize]

/-- An existential number quantifier ranges over all numbers of `𝔐`. -/
@[simp] lemma srealize_exs {φ : 𝔐.SFormula m (k + 1)} :
    𝔐.SRealize (∃¹ φ) V v ↔ ∃ x, 𝔐.SRealize φ V (x :> v) := by
  simp [SRealize]

/-- A universal set quantifier ranges over the sets of `𝔐`; it binds the new first set
variable. -/
@[simp] lemma srealize_all₂ {φ : 𝔐.SFormula (m + 1) k} :
    𝔐.SRealize (∀² φ) V v ↔ ∀ Y ∈ 𝔐.sets, 𝔐.SRealize φ (Y :> V) v := by
  simp [SRealize]

/-- An existential set quantifier ranges over the sets of `𝔐`; it binds the new first set
variable. -/
@[simp] lemma srealize_exs₂ {φ : 𝔐.SFormula (m + 1) k} :
    𝔐.SRealize (∃² φ) V v ↔ ∃ Y ∈ 𝔐.sets, 𝔐.SRealize φ (Y :> V) v := by
  simp [SRealize]

/-- `t < u` is evaluated with the order of `𝔐`. -/
@[simp] lemma srealize_lt {t u : 𝔐.Term k} :
    𝔐.SRealize (ltFormula t u) V v ↔ termVal t v < termVal u v :=
  eval_ltFormula

/-- `t = u` is evaluated as equality in `𝔐`. -/
@[simp] lemma srealize_eq {t u : 𝔐.Term k} :
    𝔐.SRealize (eqFormula t u) V v ↔ termVal t v = termVal u v :=
  eval_eqFormula

/-- `t ∈ X` holds iff the value of `t` belongs to the set `X` of `𝔐`. -/
@[simp] lemma srealize_mem {X : 𝔐.sets} {t : 𝔐.Term k} :
    𝔐.SRealize (.fvar X t) V v ↔ termVal t v ∈ (X : Set 𝔐.N) := by
  simp [SRealize]

/-- `t ∉ X` holds iff the value of `t` does not belong to the set `X` of `𝔐`. -/
@[simp] lemma srealize_nmem {X : 𝔐.sets} {t : 𝔐.Term k} :
    𝔐.SRealize (.nfvar X t) V v ↔ termVal t v ∉ (X : Set 𝔐.N) := by
  simp [SRealize]

/-- The atom `t ∈ V i` of the `i`-th set variable. -/
@[simp] lemma srealize_var {i : Fin m} {t : 𝔐.Term k} :
    𝔐.SRealize (.bvar i t) V v ↔ termVal t v ∈ V i := by
  simp [SRealize]

/-- The atom `t ∉ V i` of the `i`-th set variable. -/
@[simp] lemma srealize_nvar {i : Fin m} {t : 𝔐.Term k} :
    𝔐.SRealize (.nbvar i t) V v ↔ termVal t v ∉ V i := by
  simp [SRealize]

/-- A bounded universal quantifier `∀x < t` ranges over the numbers below the value of `t`. -/
@[simp] lemma srealize_ball {φ : 𝔐.SFormula m (k + 1)} {t : 𝔐.Term (k + 1)} :
    𝔐.SRealize (∀¹[ltFormula #0 t] φ) V v ↔
      ∀ x, x < termVal t (x :> v) → 𝔐.SRealize φ V (x :> v) :=
  eval_ball_lt

/-- A bounded existential quantifier `∃x < t` ranges over the numbers below the value of `t`. -/
@[simp] lemma srealize_bexs {φ : 𝔐.SFormula m (k + 1)} {t : 𝔐.Term (k + 1)} :
    𝔐.SRealize (∃¹[ltFormula #0 t] φ) V v ↔
      ∃ x, x < termVal t (x :> v) ∧ 𝔐.SRealize φ V (x :> v) :=
  eval_bexs_lt

/-- Renaming the set variables of a formula. -/
lemma srealize_bmap {m' : ℕ} (g : Fin m → Fin m') (φ : 𝔐.SFormula m k) (V : Fin m' → Set 𝔐.N) :
    𝔐.SRealize (SecondOrder.Semiformula.bmap g φ) V v ↔ 𝔐.SRealize φ (V ∘ g) v :=
  eval_bmap g φ V v

/-- Realizing a formula after substituting terms for its number variables. -/
lemma srealize_subst {m' : ℕ} (φ : 𝔐.SFormula m m') (u : Fin m' → 𝔐.Term k) :
    𝔐.SRealize (FirstOrder.Rew.subst u ▹ φ) V v ↔ 𝔐.SRealize φ V fun i ↦ termVal (u i) v := by
  unfold SRealize
  rw [eval_rew]
  have h₁ : (Semiterm.val v id ∘ FirstOrder.Rew.subst u ∘ Semiterm.fvar : 𝔐.N → 𝔐.N) = id := by
    funext x; simp
  have h₂ : (Semiterm.val v id ∘ FirstOrder.Rew.subst u ∘ Semiterm.bvar) =
      fun i ↦ termVal (u i) v := by
    funext i; simp
  rw [h₁, h₂]

end SRealize

section Realize

variable {k : ℕ} {φ ψ : 𝔐.Formula k} {v : Fin k → 𝔐.N}

/-- A conjunction holds iff both conjuncts hold. -/
lemma realize_and : 𝔐.Realize (φ ⋏ ψ) v ↔ 𝔐.Realize φ v ∧ 𝔐.Realize ψ v := srealize_and

/-- A disjunction holds iff one of the disjuncts holds. -/
lemma realize_or : 𝔐.Realize (φ ⋎ ψ) v ↔ 𝔐.Realize φ v ∨ 𝔐.Realize ψ v := srealize_or

/-- A negation holds iff the negated formula fails. -/
lemma realize_neg : 𝔐.Realize (∼φ) v ↔ ¬𝔐.Realize φ v := srealize_neg

/-- A universal number quantifier ranges over all numbers of `𝔐`. -/
lemma realize_all {φ : 𝔐.Formula (k + 1)} :
    𝔐.Realize (∀¹ φ) v ↔ ∀ x, 𝔐.Realize φ (x :> v) := srealize_all

/-- An existential number quantifier ranges over all numbers of `𝔐`. -/
lemma realize_exs {φ : 𝔐.Formula (k + 1)} :
    𝔐.Realize (∃¹ φ) v ↔ ∃ x, 𝔐.Realize φ (x :> v) := srealize_exs

/-- `t < u` is evaluated with the order of `𝔐`. -/
lemma realize_lt {t u : 𝔐.Term k} :
    𝔐.Realize (ltFormula t u) v ↔ termVal t v < termVal u v := srealize_lt

/-- `t = u` is evaluated as equality in `𝔐`. -/
lemma realize_eq {t u : 𝔐.Term k} :
    𝔐.Realize (eqFormula t u) v ↔ termVal t v = termVal u v := srealize_eq

/-- `t ∈ X` holds iff the value of `t` belongs to the set `X`. -/
lemma realize_mem {X : 𝔐.sets} {t : 𝔐.Term k} :
    𝔐.Realize (.fvar X t) v ↔ termVal t v ∈ (X : Set 𝔐.N) := srealize_mem

/-- `t ∉ X` holds iff the value of `t` does not belong to the set `X`. -/
lemma realize_nmem {X : 𝔐.sets} {t : 𝔐.Term k} :
    𝔐.Realize (.nfvar X t) v ↔ termVal t v ∉ (X : Set 𝔐.N) := srealize_nmem

/-- A bounded universal quantifier `∀x < t` ranges over the numbers below the value of `t`. -/
lemma realize_ball {φ : 𝔐.Formula (k + 1)} {t : 𝔐.Term (k + 1)} :
    𝔐.Realize (∀¹[ltFormula #0 t] φ) v ↔
      ∀ x, x < termVal t (x :> v) → 𝔐.Realize φ (x :> v) := srealize_ball

/-- A bounded existential quantifier `∃x < t` ranges over the numbers below the value of `t`. -/
lemma realize_bexs {φ : 𝔐.Formula (k + 1)} {t : 𝔐.Term (k + 1)} :
    𝔐.Realize (∃¹[ltFormula #0 t] φ) v ↔
      ∃ x, x < termVal t (x :> v) ∧ 𝔐.Realize φ (x :> v) := srealize_bexs

end Realize

/-! ## Term functions -/

/-- `f` is given by an `L₂` term with parameters from `𝔐`. -/
def TermFn {k : ℕ} (f : (Fin k → 𝔐.N) → 𝔐.N) : Prop :=
  ∃ t : 𝔐.Term k, ∀ v, f v = termVal t v

namespace TermFn

variable {k : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N}

/-- Constants are term functions. -/
lemma const (c : 𝔐.N) : TermFn (fun _ : Fin k → 𝔐.N ↦ c) := by
  exact ⟨&c, fun v ↦ by simp⟩

/-- Coordinate projections are term functions. -/
lemma var (i : Fin k) : TermFn (fun v : Fin k → 𝔐.N ↦ v i) := by
  exact ⟨#i, fun v ↦ by simp⟩

/-- The constant `1` is a term function. -/
lemma one : TermFn (fun _ : Fin k → 𝔐.N ↦ (1 : 𝔐.N)) := const 1

/-- Term functions are closed under addition. -/
lemma add (hf : TermFn f) (hg : TermFn g) : TermFn (fun v ↦ f v + g v) := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  exact ⟨Semiterm.Operator.Add.add.operator ![t, u], fun v ↦ by simp [ht, hu]⟩

/-- Term functions are closed under multiplication. -/
lemma mul (hf : TermFn f) (hg : TermFn g) : TermFn (fun v ↦ f v * g v) := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  exact ⟨Semiterm.Operator.Mul.mul.operator ![t, u], fun v ↦ by simp [ht, hu]⟩

/-- A term function can be read with one more variable in front, as needed under a quantifier;
the term witnessing this does not mention the new variable. -/
lemma exists_positive (hf : TermFn f) :
    ∃ t : 𝔐.Term (k + 1), t.Positive ∧ ∀ (x : 𝔐.N) v, f v = termVal t (x :> v) := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨Rew.bShift t, by simp, fun x v ↦ by simp [ht]⟩

/-- A term function read at the tail of the variables: it does not mind a new first variable. -/
lemma tail (hf : TermFn f) : TermFn fun w : Fin (k + 1) → 𝔐.N ↦ f fun i ↦ w i.succ := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨Rew.bShift t, fun w ↦ by simp [ht, Semiterm.val_bShift']⟩

/-- A term function in front of a vector of term functions. -/
lemma cons {m : ℕ} {g : Fin m → (Fin k → 𝔐.N) → 𝔐.N} (hf : TermFn f) (hg : ∀ i, TermFn (g i)) :
    ∀ i, TermFn fun v ↦ (f v :> fun j ↦ g j v) i :=
  Fin.cases hf hg

/-- A term of `L₂` evaluated at term functions is a term function. -/
lemma semitermVal {n : ℕ} (t : Semiterm ℒₒᵣ 𝔐.N n) {e : (Fin k → 𝔐.N) → Fin n → 𝔐.N}
    (he : ∀ i, TermFn fun v ↦ e v i) : TermFn fun v ↦ t.val (e v) id := by
  choose w hw using he
  refine ⟨FirstOrder.Rew.subst w t, fun v ↦ ?_⟩
  simp only [termVal, Semiterm.val_substs]
  congr 1
  funext i
  exact hw i v

end TermFn

end Model

end ReverseMath
