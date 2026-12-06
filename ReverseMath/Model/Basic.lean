module

public import ReverseMath.Syntax.FormulaClass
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
at `v : Fin k → 𝔐`. This is how schemes "with parameters" are stated throughout.

## Main definitions

* `ReverseMath.Model`: a model, with coercion to the type of numbers.
* `Model.toStruc`: the model as a Foundation second-order Tarski structure, and
  `Model.Models` for satisfaction of `L₂` sentences.
* `Model.Formula`, `Model.Term`: formulas and terms with parameters.
* `Model.Realize`, `Model.termVal`: their truth and value, with simp lemmas `realize_and`,
  `realize_all`, `realize_ball`, … for each constructor.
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

`𝔐.Realize`, `𝔐.URealize` and the evaluations in the other models of the library are special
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
variables) and `k` number variables. -/
abbrev Formula (k : ℕ) := SecondOrder.Semiformula ℒₒᵣ 𝔐.sets 𝔐.N 0 k

variable {𝔐}

/-! ## Truth of formulas with parameters -/

/-- The value of a term with parameters at `v`. -/
abbrev termVal {k : ℕ} (t : 𝔐.Term k) (v : Fin k → 𝔐.N) : 𝔐.N := t.val v id

/-- Truth of a formula with parameters at `v`. -/
def Realize {k : ℕ} (φ : 𝔐.Formula k) (v : Fin k → 𝔐.N) : Prop :=
  φ.Eval 𝔐.sets Subtype.val id ![] v

section Realize

variable {k : ℕ} {φ ψ : 𝔐.Formula k} {v : Fin k → 𝔐.N}

/-- `⊤` holds. -/
@[simp] lemma realize_verum : 𝔐.Realize ⊤ v := by
  simp [Realize]

/-- `⊥` fails. -/
@[simp] lemma realize_falsum : ¬𝔐.Realize ⊥ v := by
  simp [Realize]

/-- A conjunction holds iff both conjuncts hold. -/
@[simp] lemma realize_and : 𝔐.Realize (φ ⋏ ψ) v ↔ 𝔐.Realize φ v ∧ 𝔐.Realize ψ v := by
  simp [Realize]

/-- A disjunction holds iff one of the disjuncts holds. -/
@[simp] lemma realize_or : 𝔐.Realize (φ ⋎ ψ) v ↔ 𝔐.Realize φ v ∨ 𝔐.Realize ψ v := by
  simp [Realize]

/-- A negation holds iff the negated formula fails. -/
@[simp] lemma realize_neg : 𝔐.Realize (∼φ) v ↔ ¬𝔐.Realize φ v := by
  simp [Realize]

/-- An implication holds iff the conclusion holds whenever the hypothesis does. -/
@[simp] lemma realize_imp : 𝔐.Realize (φ 🡒 ψ) v ↔ (𝔐.Realize φ v → 𝔐.Realize ψ v) := by
  simp [Realize]

/-- A universal number quantifier ranges over all numbers of `𝔐`. -/
@[simp] lemma realize_all {φ : 𝔐.Formula (k + 1)} :
    𝔐.Realize (∀¹ φ) v ↔ ∀ x, 𝔐.Realize φ (x :> v) := by
  simp [Realize]

/-- An existential number quantifier ranges over all numbers of `𝔐`. -/
@[simp] lemma realize_exs {φ : 𝔐.Formula (k + 1)} :
    𝔐.Realize (∃¹ φ) v ↔ ∃ x, 𝔐.Realize φ (x :> v) := by
  simp [Realize]

/-- `t < u` is evaluated with the order of `𝔐`. -/
@[simp] lemma realize_lt {t u : 𝔐.Term k} :
    𝔐.Realize (ltFormula t u) v ↔ termVal t v < termVal u v :=
  eval_ltFormula

/-- `t = u` is evaluated as equality in `𝔐`. -/
@[simp] lemma realize_eq {t u : 𝔐.Term k} :
    𝔐.Realize (eqFormula t u) v ↔ termVal t v = termVal u v :=
  eval_eqFormula

/-- `t ∈ X` holds iff the value of `t` belongs to the set `X`. -/
@[simp] lemma realize_mem {X : 𝔐.sets} {t : 𝔐.Term k} :
    𝔐.Realize (.fvar X t) v ↔ termVal t v ∈ (X : Set 𝔐.N) := by
  simp [Realize]

/-- `t ∉ X` holds iff the value of `t` does not belong to the set `X`. -/
@[simp] lemma realize_nmem {X : 𝔐.sets} {t : 𝔐.Term k} :
    𝔐.Realize (.nfvar X t) v ↔ termVal t v ∉ (X : Set 𝔐.N) := by
  simp [Realize]

/-- A bounded universal quantifier `∀x < t` ranges over the numbers below the value of `t`. -/
@[simp] lemma realize_ball {φ : 𝔐.Formula (k + 1)} {t : 𝔐.Term (k + 1)} :
    𝔐.Realize (∀¹[ltFormula #0 t] φ) v ↔
      ∀ x, x < termVal t (x :> v) → 𝔐.Realize φ (x :> v) :=
  eval_ball_lt

/-- A bounded existential quantifier `∃x < t` ranges over the numbers below the value of `t`. -/
@[simp] lemma realize_bexs {φ : 𝔐.Formula (k + 1)} {t : 𝔐.Term (k + 1)} :
    𝔐.Realize (∃¹[ltFormula #0 t] φ) v ↔
      ∃ x, x < termVal t (x :> v) ∧ 𝔐.Realize φ (x :> v) :=
  eval_bexs_lt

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
