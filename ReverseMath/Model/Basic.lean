import ReverseMath.Syntax.Hierarchy
import Foundation.FirstOrder.Arithmetic.PeanoMinus.Basic

/-!
# Models of second-order arithmetic

A `ReverseMath.Model` is a structure for the language `L₂` of second-order arithmetic in the
general (Henkin) sense of Simpson's *Subsystems of Second Order Arithmetic*, §I.2: a
first-order part `𝔐.N` with `0, 1, +, ·, <`, and a second-order part `𝔐.sets ⊆ 𝒫(𝔐.N)`
over which the set quantifiers range. Second-order objects are literal Lean sets of numbers,
so membership and extensionality are Lean's own.

Formulas *with parameters* from `𝔐` are Foundation's second-order formulas whose free set
variables are the sets of `𝔐` and whose free number variables are the numbers of `𝔐`:
`𝔐.Formula k` has `k` further (de Bruijn) number variables, and `𝔐.Realize φ v` evaluates it
at `v : Fin k → 𝔐`. This is how schemes "with parameters" are stated throughout.

## Main definitions

* `ReverseMath.Model`, with coercion to the type of numbers.
* `Model.toStruc`: the model as a Foundation second-order Tarski structure, and
  `Model.Models` for satisfaction of `L₂` sentences.
* `Model.Formula`, `Model.Term`, `Model.Realize`, `Model.termVal`.
* `Model.TermFn`: functions `(Fin k → 𝔐) → 𝔐` given by `L₂` terms with parameters.
-/

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- A structure for the language of second-order arithmetic: a first-order part with
`0, 1, +, ·, <` and a second-order part `sets ⊆ 𝒫(N)`. -/
structure Model : Type (u + 1) where
  /-- The first-order part (the "numbers"). -/
  N : Type u
  /-- The arithmetical operations of the first-order part. -/
  [instORing : ORingStructure N]
  /-- The second-order part: the sets of the model. -/
  sets : Set (Set N)

namespace Model

attribute [instance] Model.instORing

instance : CoeSort Model.{u} (Type u) := ⟨Model.N⟩

variable (𝔐 : Model.{u})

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

/-- The value of a term with parameters at `v`. -/
abbrev termVal {k : ℕ} (t : 𝔐.Term k) (v : Fin k → 𝔐.N) : 𝔐.N := t.val v id

/-- Truth of a formula with parameters at `v`. -/
def Realize {k : ℕ} (φ : 𝔐.Formula k) (v : Fin k → 𝔐.N) : Prop :=
  φ.Eval 𝔐.sets Subtype.val id ![] v

section Realize

variable {k : ℕ} {φ ψ : 𝔐.Formula k} {v : Fin k → 𝔐.N}

@[simp] lemma realize_verum : 𝔐.Realize ⊤ v := by
  sorry

@[simp] lemma realize_falsum : ¬𝔐.Realize ⊥ v := by
  sorry

@[simp] lemma realize_and : 𝔐.Realize (φ ⋏ ψ) v ↔ 𝔐.Realize φ v ∧ 𝔐.Realize ψ v := by
  sorry

@[simp] lemma realize_or : 𝔐.Realize (φ ⋎ ψ) v ↔ 𝔐.Realize φ v ∨ 𝔐.Realize ψ v := by
  sorry

@[simp] lemma realize_neg : 𝔐.Realize (∼φ) v ↔ ¬𝔐.Realize φ v := by
  sorry

@[simp] lemma realize_imp : 𝔐.Realize (φ 🡒 ψ) v ↔ (𝔐.Realize φ v → 𝔐.Realize ψ v) := by
  sorry

@[simp] lemma realize_all {φ : 𝔐.Formula (k + 1)} :
    𝔐.Realize (∀¹ φ) v ↔ ∀ x, 𝔐.Realize φ (x :> v) := by
  sorry

@[simp] lemma realize_exs {φ : 𝔐.Formula (k + 1)} :
    𝔐.Realize (∃¹ φ) v ↔ ∃ x, 𝔐.Realize φ (x :> v) := by
  sorry

@[simp] lemma realize_lt {t u : 𝔐.Term k} :
    𝔐.Realize (ltFormula t u) v ↔ termVal t v < termVal u v := by
  sorry

@[simp] lemma realize_eq {t u : 𝔐.Term k} :
    𝔐.Realize (.rel Language.ORing.Rel.eq ![t, u]) v ↔ termVal t v = termVal u v := by
  sorry

@[simp] lemma realize_mem {X : 𝔐.sets} {t : 𝔐.Term k} :
    𝔐.Realize (.fvar X t) v ↔ termVal t v ∈ (X : Set 𝔐.N) := by
  sorry

@[simp] lemma realize_nmem {X : 𝔐.sets} {t : 𝔐.Term k} :
    𝔐.Realize (.nfvar X t) v ↔ termVal t v ∉ (X : Set 𝔐.N) := by
  sorry

@[simp] lemma realize_ball {φ : 𝔐.Formula (k + 1)} {t : 𝔐.Term (k + 1)} (ht : t.Positive) :
    𝔐.Realize (∀¹[ltFormula #0 t] φ) v ↔
      ∀ x, x < termVal t (x :> v) → 𝔐.Realize φ (x :> v) := by
  sorry

@[simp] lemma realize_bexs {φ : 𝔐.Formula (k + 1)} {t : 𝔐.Term (k + 1)} (ht : t.Positive) :
    𝔐.Realize (∃¹[ltFormula #0 t] φ) v ↔
      ∃ x, x < termVal t (x :> v) ∧ 𝔐.Realize φ (x :> v) := by
  sorry

end Realize

/-- `f` is given by an `L₂` term with parameters from `𝔐`. -/
def TermFn {k : ℕ} (f : (Fin k → 𝔐.N) → 𝔐.N) : Prop :=
  ∃ t : 𝔐.Term k, ∀ v, f v = termVal t v

namespace TermFn

variable {k : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N}

lemma const (c : 𝔐.N) : TermFn (fun _ : Fin k → 𝔐.N ↦ c) := by
  sorry

lemma var (i : Fin k) : TermFn (fun v : Fin k → 𝔐.N ↦ v i) := by
  sorry

lemma zero : TermFn (fun _ : Fin k → 𝔐.N ↦ (0 : 𝔐.N)) := const 0

lemma one : TermFn (fun _ : Fin k → 𝔐.N ↦ (1 : 𝔐.N)) := const 1

lemma add (hf : TermFn f) (hg : TermFn g) : TermFn (fun v ↦ f v + g v) := by
  sorry

lemma mul (hf : TermFn f) (hg : TermFn g) : TermFn (fun v ↦ f v * g v) := by
  sorry

/-- A term function can be read with one more variable in front, as needed under a quantifier;
the term witnessing this does not mention the new variable. -/
lemma exists_positive (hf : TermFn f) :
    ∃ t : 𝔐.Term (k + 1), t.Positive ∧ ∀ (x : 𝔐.N) v, f v = termVal t (x :> v) := by
  sorry

end TermFn

end Model

end ReverseMath
