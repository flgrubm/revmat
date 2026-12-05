import Foundation.SecondOrder.Tarski.Basic
import Foundation.SecondOrder.Syntax.BinderNotation
import Foundation.FirstOrder.Arithmetic.Basic.Model

/-!
# Formula classes of second-order arithmetic

Syntactic classes of formulas of the language `L₂` of second-order arithmetic, on top of
Foundation's `FFL.SecondOrder.Semiformula ℒₒᵣ`:

* `IsBounded`: the bounded (`Σ⁰₀ = Π⁰₀ = Δ⁰₀`) formulas: no set quantifiers, every number
  quantifier bounded, `∀ x < t` or `∃ x < t`, by a term `t` not mentioning `x`.
* `IsArithHier Γ s`: the `s`-th level `Σ⁰ₛ` / `Π⁰ₛ` of the arithmetical hierarchy.
* `IsArith`: the arithmetical formulas (no set quantifiers): Foundation's
  `IsSecondOrderQuantifierFree`.
* `IsAnalHier Γ s`: the `s`-th level `Σ¹ₛ` / `Π¹ₛ` of the analytical hierarchy.

## Conventions

The arithmetical hierarchy follows Foundation's `FirstOrder.Bounding.Hierarchy` (and
[HP98]): bounded quantifiers may occur anywhere, so, for example, `∀ x < t, ∃ y, φ` with `φ`
bounded is `Σ⁰₁`. Simpson's strict classes (a block of unbounded quantifiers in front of a
bounded matrix) are a subclass, and over `RCA₀`, which proves `BΣ⁰₁`, every formula of this
`Σ⁰₁` is provably equivalent to a strict `Σ⁰₁` formula; the theories `RCA₀`, `WKL₀`, … defined
with either version therefore have the same models. Unlike Simpson, quantifier blocks of the
same kind are allowed (`∃ x ∃ y φ` is `Σ⁰₁`); over `RCA₀` pairing collapses them.

The analytical classes are strict: a block of set quantifiers in front of an arithmetical
matrix. Lower levels are included in higher ones (`lift`), as by dummy quantifiers.
-/

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder

variable {Ξ ξ : Type*} {N : ℕ}

/-- The atomic formula `t < u` of `L₂`. -/
abbrev ltFormula {n : ℕ} (t u : Semiterm ℒₒᵣ ξ n) : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n :=
  .rel Language.ORing.Rel.lt ![t, u]

/-- Bounded (`Σ⁰₀`) formulas: no set quantifiers, and every number quantifier is bounded,
`∀¹[#0 < t] φ` or `∃¹[#0 < t] φ`, with `t` not mentioning the bound variable. Free and bound
set variables may occur in atomic formulas. -/
inductive IsBounded : {n : ℕ} → SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n → Prop
  | verum {n : ℕ} : IsBounded (⊤ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n)
  | falsum {n : ℕ} : IsBounded (⊥ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n)
  | rel {n k : ℕ} (R : (ℒₒᵣ).Rel k) (v : Fin k → Semiterm ℒₒᵣ ξ n) :
    IsBounded (SecondOrder.Semiformula.rel (Ξ := Ξ) (N := N) R v)
  | nrel {n k : ℕ} (R : (ℒₒᵣ).Rel k) (v : Fin k → Semiterm ℒₒᵣ ξ n) :
    IsBounded (SecondOrder.Semiformula.nrel (Ξ := Ξ) (N := N) R v)
  | bvar {n : ℕ} (X : Fin N) (t : Semiterm ℒₒᵣ ξ n) :
    IsBounded (SecondOrder.Semiformula.bvar (Ξ := Ξ) X t)
  | nbvar {n : ℕ} (X : Fin N) (t : Semiterm ℒₒᵣ ξ n) :
    IsBounded (SecondOrder.Semiformula.nbvar (Ξ := Ξ) X t)
  | fvar {n : ℕ} (X : Ξ) (t : Semiterm ℒₒᵣ ξ n) :
    IsBounded (SecondOrder.Semiformula.fvar (N := N) X t)
  | nfvar {n : ℕ} (X : Ξ) (t : Semiterm ℒₒᵣ ξ n) :
    IsBounded (SecondOrder.Semiformula.nfvar (N := N) X t)
  | and {n : ℕ} {φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} :
    IsBounded φ → IsBounded ψ → IsBounded (φ ⋏ ψ)
  | or {n : ℕ} {φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} :
    IsBounded φ → IsBounded ψ → IsBounded (φ ⋎ ψ)
  | ball {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} {t : Semiterm ℒₒᵣ ξ (n + 1)} :
    t.Positive → IsBounded φ → IsBounded (∀¹[ltFormula #0 t] φ)
  | bexs {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} {t : Semiterm ℒₒᵣ ξ (n + 1)} :
    t.Positive → IsBounded φ → IsBounded (∃¹[ltFormula #0 t] φ)

/-- The arithmetical hierarchy: `IsArithHier 𝚺 s φ` says `φ` is `Σ⁰ₛ`, `IsArithHier 𝚷 s φ` that
it is `Π⁰ₛ`. Bounded quantifiers may be inserted anywhere (see the module docstring). -/
inductive IsArithHier : Polarity → ℕ → {n : ℕ} → SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n → Prop
  | bounded (Γ : Polarity) (s : ℕ) {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} :
    IsBounded φ → IsArithHier Γ s φ
  | and {Γ : Polarity} {s n : ℕ} {φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} :
    IsArithHier Γ s φ → IsArithHier Γ s ψ → IsArithHier Γ s (φ ⋏ ψ)
  | or {Γ : Polarity} {s n : ℕ} {φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} :
    IsArithHier Γ s φ → IsArithHier Γ s ψ → IsArithHier Γ s (φ ⋎ ψ)
  | ball {Γ : Polarity} {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)}
    {t : Semiterm ℒₒᵣ ξ (n + 1)} :
    t.Positive → IsArithHier Γ s φ → IsArithHier Γ s (∀¹[ltFormula #0 t] φ)
  | bexs {Γ : Polarity} {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)}
    {t : Semiterm ℒₒᵣ ξ (n + 1)} :
    t.Positive → IsArithHier Γ s φ → IsArithHier Γ s (∃¹[ltFormula #0 t] φ)
  | exs {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} :
    IsArithHier 𝚺 (s + 1) φ → IsArithHier 𝚺 (s + 1) (∃¹ φ)
  | all {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} :
    IsArithHier 𝚷 (s + 1) φ → IsArithHier 𝚷 (s + 1) (∀¹ φ)
  | sigma {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} :
    IsArithHier 𝚷 s φ → IsArithHier 𝚺 (s + 1) (∃¹ φ)
  | pi {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} :
    IsArithHier 𝚺 s φ → IsArithHier 𝚷 (s + 1) (∀¹ φ)
  | dummy_sigma {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} :
    IsArithHier 𝚷 (s + 1) φ → IsArithHier 𝚺 (s + 1 + 1) (∀¹ φ)
  | dummy_pi {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} :
    IsArithHier 𝚺 (s + 1) φ → IsArithHier 𝚷 (s + 1 + 1) (∃¹ φ)

/-- Arithmetical formulas: those without set quantifiers. -/
abbrev IsArith {n : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n) : Prop :=
  φ.IsSecondOrderQuantifierFree

/-- The analytical hierarchy: `IsAnalHier 𝚺 s φ` says `φ` is `Σ¹ₛ`, i.e. a block of set
quantifiers, `s` alternations starting with `∃²`, in front of an arithmetical matrix. -/
inductive IsAnalHier : Polarity → ℕ → {N n : ℕ} → SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n → Prop
  | arith (Γ : Polarity) (s : ℕ) {N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} :
    IsArith φ → IsAnalHier Γ s φ
  | exs {s N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) n} :
    IsAnalHier 𝚺 (s + 1) φ → IsAnalHier 𝚺 (s + 1) (∃² φ)
  | all {s N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) n} :
    IsAnalHier 𝚷 (s + 1) φ → IsAnalHier 𝚷 (s + 1) (∀² φ)
  | sigma {s N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) n} :
    IsAnalHier 𝚷 s φ → IsAnalHier 𝚺 (s + 1) (∃² φ)
  | pi {s N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) n} :
    IsAnalHier 𝚺 s φ → IsAnalHier 𝚷 (s + 1) (∀² φ)
  | lift (Γ Γ' : Polarity) {s N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} :
    IsAnalHier Γ s φ → IsAnalHier Γ' (s + 1) φ

namespace IsBounded

variable {n : ℕ} {φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}

/-- Bounded formulas are arithmetical. -/
lemma isArith (h : IsBounded φ) : IsArith φ := by
  sorry

/-- Bounded formulas are closed under negation. -/
lemma neg (h : IsBounded φ) : IsBounded (∼φ) := by
  sorry

end IsBounded

namespace IsArithHier

variable {Γ Γ' : Polarity} {s n : ℕ} {φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}

/-- Negation swaps `Σ⁰ₛ` and `Π⁰ₛ`. -/
lemma neg (h : IsArithHier Γ s φ) : IsArithHier Γ.alt s (∼φ) := by
  sorry

/-- The hierarchy is cumulative. -/
lemma succ (h : IsArithHier Γ s φ) : IsArithHier Γ' (s + 1) φ := by
  sorry

lemma mono {s' : ℕ} (h : IsArithHier Γ s φ) (hs : s < s') : IsArithHier Γ' s' φ := by
  sorry

/-- Formulas of the arithmetical hierarchy are arithmetical. -/
lemma isArith (h : IsArithHier Γ s φ) : IsArith φ := by
  sorry

end IsArithHier

/-- Every arithmetical formula lies at some level of the arithmetical hierarchy. -/
lemma IsArith.exists_isArithHier {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : IsArith φ) : ∃ s, IsArithHier 𝚺 s φ := by
  sorry

namespace IsAnalHier

variable {Γ : Polarity} {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}

/-- Negation swaps `Σ¹ₛ` and `Π¹ₛ`. -/
lemma neg (h : IsAnalHier Γ s φ) : IsAnalHier Γ.alt s (∼φ) := by
  sorry

end IsAnalHier

end ReverseMath
