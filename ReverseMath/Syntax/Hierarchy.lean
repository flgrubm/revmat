module

public import Foundation.SecondOrder.Tarski.Basic
public import Foundation.SecondOrder.Syntax.BinderNotation
public import Foundation.FirstOrder.Arithmetic.Basic.Model

/-!
# Formula classes of second-order arithmetic

Syntactic classes of formulas of the language `L₂` of second-order arithmetic, on top of
Foundation's `FFL.SecondOrder.Semiformula ℒₒᵣ`: the bounded formulas, the levels `Σ⁰ₛ`, `Π⁰ₛ` of the
arithmetical hierarchy and `Σ¹ₛ`, `Π¹ₛ` of the analytical hierarchy ([Simpson2009], Definition I.7.8
and §I.5). These classes restrict the comprehension and induction schemes of the subsystems.

## Main definitions

* `IsBounded`: the bounded (`Σ⁰₀ = Π⁰₀ = Δ⁰₀`) formulas: no set quantifiers, every number
  quantifier bounded, `∀ x < t` or `∃ x < t`, by a term `t` not mentioning `x`.
* `IsArithHier Γ s`: the `s`-th level `Σ⁰ₛ` / `Π⁰ₛ` of the arithmetical hierarchy.
* `IsArith`: the arithmetical formulas (no set quantifiers): Foundation's
  `IsSecondOrderQuantifierFree`.
* `IsAnalHier Γ s`: the `s`-th level `Σ¹ₛ` / `Π¹ₛ` of the analytical hierarchy.
* `ltFormula t u`, `eqFormula t u`: the atomic formulas `t < u`, `t = u`.

## Main results

* `IsBounded.neg`, `IsArithHier.neg`, `IsAnalHier.neg`: negation swaps `Σ` and `Π`.
* `IsArithHier.mono`, `IsArithHier.succ`: lower levels are included in higher ones.
* `IsArithHier.isArith`, `IsBounded.isArith`: every level is arithmetical.
* `IsArith.exists_isArithHier`: every arithmetical formula is in some level.

## Implementation notes

The arithmetical hierarchy follows Foundation's `FirstOrder.Bounding.Hierarchy` and
[HajekPudlak1993]: bounded quantifiers may occur anywhere, so, for example, `∀ x < t, ∃ y, φ`
with `φ` bounded is `Σ⁰₁`. The strict classes of [Simpson2009] are a subclass: strict `Σ⁰ₛ` is
`∃ x φ` with `φ` strict `Π⁰ₛ₋₁`, strict `Π⁰ₛ` is `∀ x φ` with `φ` strict `Σ⁰ₛ₋₁`, and strict
`Σ⁰₀ = Π⁰₀` is bounded: one unbounded quantifier per level in front of a bounded matrix. Unlike
[Simpson2009], quantifier blocks of the same kind are allowed (`∃ x ∃ y φ` is `Σ⁰₁`). The
arithmetical formulas (`IsArith`) are the same in both conventions.

At level `1` the difference is harmless. In a model of `RCA₀`, every predicate defined by a
generalized `Σ⁰₁` formula with parameters is defined by a strict one
([`RCA₀.sigma01_normalForm`](##ReverseMath.RCA₀.sigma01_normalForm)), and Simpson's `RCA₀`, with
strict classes throughout, has the same models as the library's
([`rca₀_iff_strictRCA₀`](##ReverseMath.rca₀_iff_strictRCA₀)); both are in
[`RCA0.NormalForm`](##ReverseMath.RCA0.NormalForm). Since `WKL₀` adds a single axiom to `RCA₀`, it
too has the same models in both conventions.

At level `s ≥ 2` the classes differ over `RCA₀`. The formula `∀ x < a, ∃ y, ψ` with `ψ` in
`Π⁰ₛ₋₁` is generalized `Σ⁰ₛ`; for `s = 2` an example is `∀ x < a, ∃ y, ∀ z, θ` with `θ` bounded.
A strict `Σ⁰ₛ` formula starts with its unbounded `∃`, so the first step towards strict form moves
`∃ y` in front of `∀ x < a`, as a common bound `b` for the witnesses:
`∃ b, ∀ x < a, ∃ y < b, ψ`. That such a `b` exists is an instance of the bounding scheme `BΣ⁰ₛ`,
which `RCA₀` does not prove. So over `RCA₀` the generalized `Σ⁰ₛ` is larger than Simpson's,
and a principle stated with the library's `𝚺⁰ s` or `𝚷⁰ s` for `s ≥ 2` over a theory weaker than
`ACA₀` may be stronger than Simpson's version of it.

The fragments of [`Theories.Induction`](##ReverseMath.Theories.Induction) are principles of this
kind: induction, the least number principle and bounding at level `n` (`ISigma0 n`,
`BSigma0 n`, …) use the generalized classes and are studied over `RCA₀`, for example in Hirst's
theorem [`RCA₀.rt1_all_iff_bSigma0_two`](##ReverseMath.RCA₀.rt1_all_iff_bSigma0_two). For them
the difference does not matter, because each fragment at level `n ≥ 1`, already in Simpson's
strict form, proves the bounding it needs, `BΣ⁰ₙ` ([HajekPudlak1993], Chapter I; for the
library's generalized induction scheme, [`ISigma0.bSigma0`](##ReverseMath.ISigma0.bSigma0)).
With `BΣ⁰ₙ`, the step above, applied at each bounded quantifier, brings an unbounded `∃` to the
front ([`Model.SigmaNormalForm.of_definable`](##ReverseMath.Model.SigmaNormalForm.of_definable),
in [`Theories.Collection`](##ReverseMath.Theories.Collection), stated with the equivalent
`BΠ⁰ₙ₋₁`). The levels below follow in the same way from `BΣ⁰ₙ₋₁`, which `BΣ⁰ₙ` implies, so every
generalized `Σ⁰ₙ` formula is equivalent to a strict one. Over `RCA₀`, therefore, the generalized
and the strict version of each fragment are equivalent ([HajekPudlak1993], Chapter I); the
library does not formalize this equivalence for `n ≥ 2`.

The analytical classes are strict: a block of set quantifiers in front of an arithmetical
matrix. Lower levels are included in higher ones (`lift`), as by dummy quantifiers (which needs
a set to exist; see [`Model`](##ReverseMath.Model)).

## See also

* [`Model.Definable`](##ReverseMath.Model.Definable): predicates defined by formulas of these
  classes.
* [`RCA0.NormalForm`](##ReverseMath.RCA0.NormalForm): strict versus generalized `Σ⁰₁`.
* [`Theories.Collection`](##ReverseMath.Theories.Collection): the normal form of generalized
  `Σ⁰ₛ₊₁` predicates under bounding.

## References

* [Simpson2009]
* [HajekPudlak1993]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder

variable {Ξ ξ : Type*} {N : ℕ}

/-! ## Definitions -/

/-- The atomic formula `t < u` of `L₂`. -/
abbrev ltFormula {n : ℕ} (t u : Semiterm ℒₒᵣ ξ n) : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n :=
  .rel Language.ORing.Rel.lt ![t, u]

/-- The atomic formula `t = u` of `L₂`. -/
abbrev eqFormula {n : ℕ} (t u : Semiterm ℒₒᵣ ξ n) : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n :=
  .rel Language.ORing.Rel.eq ![t, u]

/-- Bounded (`Σ⁰₀`) formulas: no set quantifiers, and every number quantifier is bounded,
`∀¹[#0 < t] φ` or `∃¹[#0 < t] φ`, with `t` not mentioning the bound variable. Free and bound
set variables may occur in atomic formulas. -/
inductive IsBounded : {n : ℕ} → SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n → Prop
  /-- `⊤` is bounded. -/
  | verum {n : ℕ} : IsBounded (⊤ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n)
  /-- `⊥` is bounded. -/
  | falsum {n : ℕ} : IsBounded (⊥ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n)
  /-- An atomic formula is bounded. -/
  | rel {n k : ℕ} (R : (ℒₒᵣ).Rel k) (v : Fin k → Semiterm ℒₒᵣ ξ n) :
    IsBounded (SecondOrder.Semiformula.rel (Ξ := Ξ) (N := N) R v)
  /-- A negated atomic formula is bounded. -/
  | nrel {n k : ℕ} (R : (ℒₒᵣ).Rel k) (v : Fin k → Semiterm ℒₒᵣ ξ n) :
    IsBounded (SecondOrder.Semiformula.nrel (Ξ := Ξ) (N := N) R v)
  /-- Membership `t ∈ X` in a bound set variable is bounded. -/
  | bvar {n : ℕ} (X : Fin N) (t : Semiterm ℒₒᵣ ξ n) :
    IsBounded (SecondOrder.Semiformula.bvar (Ξ := Ξ) X t)
  /-- Non-membership `t ∉ X` in a bound set variable is bounded. -/
  | nbvar {n : ℕ} (X : Fin N) (t : Semiterm ℒₒᵣ ξ n) :
    IsBounded (SecondOrder.Semiformula.nbvar (Ξ := Ξ) X t)
  /-- Membership `t ∈ X` in a free set variable is bounded. -/
  | fvar {n : ℕ} (X : Ξ) (t : Semiterm ℒₒᵣ ξ n) :
    IsBounded (SecondOrder.Semiformula.fvar (N := N) X t)
  /-- Non-membership `t ∉ X` in a free set variable is bounded. -/
  | nfvar {n : ℕ} (X : Ξ) (t : Semiterm ℒₒᵣ ξ n) :
    IsBounded (SecondOrder.Semiformula.nfvar (N := N) X t)
  /-- Bounded formulas are closed under conjunction. -/
  | and {n : ℕ} {φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} :
    IsBounded φ → IsBounded ψ → IsBounded (φ ⋏ ψ)
  /-- Bounded formulas are closed under disjunction. -/
  | or {n : ℕ} {φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} :
    IsBounded φ → IsBounded ψ → IsBounded (φ ⋎ ψ)
  /-- Bounded formulas are closed under `∀ x < t`, for a term `t` not mentioning `x`. -/
  | ball {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} {t : Semiterm ℒₒᵣ ξ (n + 1)} :
    t.Positive → IsBounded φ → IsBounded (∀¹[ltFormula #0 t] φ)
  /-- Bounded formulas are closed under `∃ x < t`, for a term `t` not mentioning `x`. -/
  | bexs {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} {t : Semiterm ℒₒᵣ ξ (n + 1)} :
    t.Positive → IsBounded φ → IsBounded (∃¹[ltFormula #0 t] φ)

/-- The arithmetical hierarchy: `IsArithHier 𝚺 s φ` says `φ` is `Σ⁰ₛ`, `IsArithHier 𝚷 s φ` that
it is `Π⁰ₛ`. Bounded quantifiers may be inserted anywhere (see the module docstring). -/
inductive IsArithHier : Polarity → ℕ → {n : ℕ} → SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n → Prop
  /-- Every bounded formula is `Σ⁰ₛ` and `Π⁰ₛ`, for every `s`. -/
  | bounded (Γ : Polarity) (s : ℕ) {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} :
    IsBounded φ → IsArithHier Γ s φ
  /-- `Γ⁰ₛ` formulas are closed under conjunction. -/
  | and {Γ : Polarity} {s n : ℕ} {φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} :
    IsArithHier Γ s φ → IsArithHier Γ s ψ → IsArithHier Γ s (φ ⋏ ψ)
  /-- `Γ⁰ₛ` formulas are closed under disjunction. -/
  | or {Γ : Polarity} {s n : ℕ} {φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} :
    IsArithHier Γ s φ → IsArithHier Γ s ψ → IsArithHier Γ s (φ ⋎ ψ)
  /-- `Γ⁰ₛ` formulas are closed under `∀ x < t`, for a term `t` not mentioning `x`. -/
  | ball {Γ : Polarity} {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)}
    {t : Semiterm ℒₒᵣ ξ (n + 1)} :
    t.Positive → IsArithHier Γ s φ → IsArithHier Γ s (∀¹[ltFormula #0 t] φ)
  /-- `Γ⁰ₛ` formulas are closed under `∃ x < t`, for a term `t` not mentioning `x`. -/
  | bexs {Γ : Polarity} {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)}
    {t : Semiterm ℒₒᵣ ξ (n + 1)} :
    t.Positive → IsArithHier Γ s φ → IsArithHier Γ s (∃¹[ltFormula #0 t] φ)
  /-- `Σ⁰ₛ₊₁` formulas are closed under `∃`. -/
  | exs {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} :
    IsArithHier 𝚺 (s + 1) φ → IsArithHier 𝚺 (s + 1) (∃¹ φ)
  /-- `Π⁰ₛ₊₁` formulas are closed under `∀`. -/
  | all {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} :
    IsArithHier 𝚷 (s + 1) φ → IsArithHier 𝚷 (s + 1) (∀¹ φ)
  /-- `∃` in front of a `Π⁰ₛ` formula is `Σ⁰ₛ₊₁`. -/
  | sigma {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} :
    IsArithHier 𝚷 s φ → IsArithHier 𝚺 (s + 1) (∃¹ φ)
  /-- `∀` in front of a `Σ⁰ₛ` formula is `Π⁰ₛ₊₁`. -/
  | pi {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} :
    IsArithHier 𝚺 s φ → IsArithHier 𝚷 (s + 1) (∀¹ φ)
  /-- `∀` in front of a `Π⁰ₛ₊₁` formula is `Σ⁰ₛ₊₂` (a dummy block of `∃` is added). -/
  | dummy_sigma {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} :
    IsArithHier 𝚷 (s + 1) φ → IsArithHier 𝚺 (s + 1 + 1) (∀¹ φ)
  /-- `∃` in front of a `Σ⁰ₛ₊₁` formula is `Π⁰ₛ₊₂` (a dummy block of `∀` is added). -/
  | dummy_pi {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} :
    IsArithHier 𝚺 (s + 1) φ → IsArithHier 𝚷 (s + 1 + 1) (∃¹ φ)

/-- Arithmetical formulas: those without set quantifiers. -/
abbrev IsArith {n : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n) : Prop :=
  φ.IsSecondOrderQuantifierFree

/-- The analytical hierarchy: `IsAnalHier 𝚺 s φ` says `φ` is `Σ¹ₛ`, i.e. a block of set
quantifiers, `s` alternations starting with `∃²`, in front of an arithmetical matrix. -/
inductive IsAnalHier : Polarity → ℕ → {N n : ℕ} → SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n → Prop
  /-- Every arithmetical formula is `Σ¹ₛ` and `Π¹ₛ`, for every `s`. -/
  | arith (Γ : Polarity) (s : ℕ) {N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} :
    IsArith φ → IsAnalHier Γ s φ
  /-- `Σ¹ₛ₊₁` formulas are closed under the set quantifier `∃²`. -/
  | exs {s N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) n} :
    IsAnalHier 𝚺 (s + 1) φ → IsAnalHier 𝚺 (s + 1) (∃² φ)
  /-- `Π¹ₛ₊₁` formulas are closed under the set quantifier `∀²`. -/
  | all {s N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) n} :
    IsAnalHier 𝚷 (s + 1) φ → IsAnalHier 𝚷 (s + 1) (∀² φ)
  /-- `∃²` in front of a `Π¹ₛ` formula is `Σ¹ₛ₊₁`. -/
  | sigma {s N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) n} :
    IsAnalHier 𝚷 s φ → IsAnalHier 𝚺 (s + 1) (∃² φ)
  /-- `∀²` in front of a `Σ¹ₛ` formula is `Π¹ₛ₊₁`. -/
  | pi {s N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) n} :
    IsAnalHier 𝚺 s φ → IsAnalHier 𝚷 (s + 1) (∀² φ)
  /-- A `Γ¹ₛ` formula is `Γ'¹ₛ₊₁`, for either polarity `Γ'`. -/
  | lift (Γ Γ' : Polarity) {s N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} :
    IsAnalHier Γ s φ → IsAnalHier Γ' (s + 1) φ

/-! ## Negation, inclusions and normal forms -/

section Neg

variable {n : ℕ}

private lemma neg_ball₁ (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1))
    (t : Semiterm ℒₒᵣ ξ (n + 1)) :
    ∼(∀¹[ltFormula #0 t] φ) = ∃¹[ltFormula #0 t] ∼φ := by
  change ∃¹ (∼∼(ltFormula #0 t) ⋏ ∼φ) = _
  rw [SecondOrder.Semiformula.neg_neg]
  rfl

private lemma neg_bexs₁ (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1))
    (t : Semiterm ℒₒᵣ ξ (n + 1)) :
    ∼(∃¹[ltFormula #0 t] φ) = ∀¹[ltFormula #0 t] ∼φ := by
  change ∀¹ (∼(ltFormula #0 t) ⋎ ∼φ) = _
  rfl

end Neg

namespace IsBounded

variable {n : ℕ} {φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}

/-- Bounded formulas are arithmetical. -/
lemma isArith (h : IsBounded φ) : IsArith φ := by
  induction h with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel R v => exact .rel R v
  | nrel R v => exact .nrel R v
  | bvar X t => exact .bvar
  | nbvar X t => exact .nbvar
  | fvar X t => exact .fvar
  | nfvar X t => exact .nfvar
  | and _ _ ih₁ ih₂ => exact .and _ _ ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or _ _ ih₁ ih₂
  | ball _ _ ih => exact .all₁ _ (.or _ _ (.nrel _ _) ih)
  | bexs _ _ ih => exact .exs₁ _ (.and _ _ (.rel _ _) ih)

/-- Bounded formulas are closed under negation. -/
lemma neg (h : IsBounded φ) : IsBounded (∼φ) := by
  induction h with
  | verum => exact .falsum
  | falsum => exact .verum
  | rel R v => exact .nrel R v
  | nrel R v => exact .rel R v
  | bvar X t => exact .nbvar X t
  | nbvar X t => exact .bvar X t
  | fvar X t => exact .nfvar X t
  | nfvar X t => exact .fvar X t
  | and _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | ball ht _ ih =>
    simpa only [neg_ball₁] using IsBounded.bexs ht ih
  | bexs ht _ ih =>
    simpa only [neg_bexs₁] using IsBounded.ball ht ih

end IsBounded

namespace IsArithHier

variable {Γ Γ' : Polarity} {s n : ℕ} {φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}

/-- Negation swaps `Σ⁰ₛ` and `Π⁰ₛ`. -/
lemma neg (h : IsArithHier Γ s φ) : IsArithHier Γ.alt s (∼φ) := by
  induction h with
  | bounded Γ s h => exact .bounded _ _ h.neg
  | and _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | ball ht _ ih =>
    simpa only [neg_ball₁] using IsArithHier.bexs ht ih
  | bexs ht _ ih =>
    simpa only [neg_bexs₁] using IsArithHier.ball ht ih
  | exs _ ih => exact .all ih
  | all _ ih => exact .exs ih
  | sigma _ ih => exact .pi ih
  | pi _ ih => exact .sigma ih
  | dummy_sigma _ ih => exact .dummy_pi ih
  | dummy_pi _ ih => exact .dummy_sigma ih

/-- A `Γ⁰ₛ` formula is `Γ'⁰ₛ₊₁` for both polarities `Γ'`, by induction on the derivation.
Connectives and bounded quantifiers keep their rule at the higher level. For a formula `∃ φ` or
`∀ φ` the target polarity decides: if the quantifier already matches it (`∃` for `Σ`, `∀` for
`Π`), `φ` is raised one level, so that the same rule applies at the next level; otherwise the
quantifier becomes a dummy block (`dummy_sigma`, `dummy_pi`) and `φ` keeps its level. The rules
`sigma` and `pi`, whose matrix has the opposite polarity, first raise the matrix twice, to the
polarity of the quantifier. -/
private lemma succ_aux {Γ : Polarity} {s : ℕ} :
    ∀ {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n},
      IsArithHier Γ s φ → ∀ Γ', IsArithHier Γ' (s + 1) φ
  | _, _, .bounded _ _ h, _ => .bounded _ _ h
  | _, _, .and hp hq, _ => .and (succ_aux hp _) (succ_aux hq _)
  | _, _, .or hp hq, _ => .or (succ_aux hp _) (succ_aux hq _)
  | _, _, .ball ht hp, _ => .ball ht (succ_aux hp _)
  | _, _, .bexs ht hp, _ => .bexs ht (succ_aux hp _)
  | _, _, .all hp, Γ => by
    cases Γ
    · exact .dummy_sigma hp
    · exact .all (succ_aux hp _)
  | _, _, .exs hp, Γ => by
    cases Γ
    · exact .exs (succ_aux hp _)
    · exact .dummy_pi hp
  | _, _, .sigma hp, Γ => by
    cases Γ
    · exact .exs (succ_aux (succ_aux hp 𝚺) 𝚺)
    · exact .dummy_pi (succ_aux hp 𝚺)
  | _, _, .pi hp, Γ => by
    cases Γ
    · exact .dummy_sigma (succ_aux hp 𝚷)
    · exact .all (succ_aux (succ_aux hp 𝚷) 𝚷)
  | _, _, .dummy_sigma hp, Γ => by
    cases Γ
    · exact .dummy_sigma (succ_aux hp 𝚷)
    · exact .all (succ_aux (succ_aux hp 𝚷) 𝚷)
  | _, _, .dummy_pi hp, Γ => by
    cases Γ
    · exact .exs (succ_aux (succ_aux hp 𝚺) 𝚺)
    · exact .dummy_pi (succ_aux hp 𝚺)

/-- The hierarchy is cumulative. -/
lemma succ (h : IsArithHier Γ s φ) : IsArithHier Γ' (s + 1) φ := succ_aux h _

/-- The hierarchy is cumulative: a formula at level `s` is at every level `s' > s`. -/
lemma mono {s' : ℕ} (h : IsArithHier Γ s φ) (hs : s < s') : IsArithHier Γ' s' φ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hs
  clear hs
  induction d generalizing Γ' with
  | zero => exact h.succ
  | succ d ih => exact (ih (Γ' := Γ')).succ

/-- Formulas of the arithmetical hierarchy are arithmetical. -/
lemma isArith (h : IsArithHier Γ s φ) : IsArith φ := by
  induction h with
  | bounded Γ s h => exact h.isArith
  | and _ _ ih₁ ih₂ => exact .and _ _ ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or _ _ ih₁ ih₂
  | ball _ _ ih => exact .all₁ _ (.or _ _ (.nrel _ _) ih)
  | bexs _ _ ih => exact .exs₁ _ (.and _ _ (.rel _ _) ih)
  | exs _ ih => exact .exs₁ _ ih
  | all _ ih => exact .all₁ _ ih
  | sigma _ ih => exact .exs₁ _ ih
  | pi _ ih => exact .all₁ _ ih
  | dummy_sigma _ ih => exact .all₁ _ ih
  | dummy_pi _ ih => exact .exs₁ _ ih

/-- `Σ⁰₀` and `Π⁰₀` formulas are bounded. -/
lemma isBounded_of_zero (h : IsArithHier Γ 0 φ) : IsBounded φ := by
  generalize hs : (0 : ℕ) = s at h
  induction h with
  | bounded _ _ h => exact h
  | and _ _ ih₁ ih₂ => exact .and (ih₁ hs) (ih₂ hs)
  | or _ _ ih₁ ih₂ => exact .or (ih₁ hs) (ih₂ hs)
  | ball ht _ ih => exact .ball ht (ih hs)
  | bexs ht _ ih => exact .bexs ht (ih hs)
  | exs | all | sigma | pi | dummy_sigma | dummy_pi => simp at hs

end IsArithHier

/-- Arithmetical formulas are closed under negation. -/
lemma IsArith.neg {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (h : IsArith φ) :
    IsArith (∼φ) := by
  induction h with
  | rel R v => exact .nrel R v
  | nrel R v => exact .rel R v
  | bvar => exact .nbvar
  | nbvar => exact .bvar
  | fvar => exact .nfvar
  | nfvar => exact .fvar
  | verum => exact .falsum
  | falsum => exact .verum
  | and _ _ _ _ ih₁ ih₂ => exact .or _ _ ih₁ ih₂
  | or _ _ _ _ ih₁ ih₂ => exact .and _ _ ih₁ ih₂
  | all₁ _ _ ih => exact .exs₁ _ ih
  | exs₁ _ _ ih => exact .all₁ _ ih

/-- Every arithmetical formula lies at some level of the arithmetical hierarchy. -/
lemma IsArith.exists_isArithHier {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : IsArith φ) : ∃ s, IsArithHier 𝚺 s φ := by
  induction h with
  | rel R v => exact ⟨0, .bounded _ _ (.rel R v)⟩
  | nrel R v => exact ⟨0, .bounded _ _ (.nrel R v)⟩
  | bvar => exact ⟨0, .bounded _ _ (.bvar _ _)⟩
  | nbvar => exact ⟨0, .bounded _ _ (.nbvar _ _)⟩
  | fvar => exact ⟨0, .bounded _ _ (.fvar _ _)⟩
  | nfvar => exact ⟨0, .bounded _ _ (.nfvar _ _)⟩
  | verum => exact ⟨0, .bounded _ _ .verum⟩
  | falsum => exact ⟨0, .bounded _ _ .falsum⟩
  | and _ _ _ _ ih₁ ih₂ =>
    obtain ⟨s₁, h₁⟩ := ih₁
    obtain ⟨s₂, h₂⟩ := ih₂
    exact ⟨max s₁ s₂ + 1, .and (h₁.mono (by omega)) (h₂.mono (by omega))⟩
  | or _ _ _ _ ih₁ ih₂ =>
    obtain ⟨s₁, h₁⟩ := ih₁
    obtain ⟨s₂, h₂⟩ := ih₂
    exact ⟨max s₁ s₂ + 1, .or (h₁.mono (by omega)) (h₂.mono (by omega))⟩
  | all₁ _ _ ih =>
    obtain ⟨s, h⟩ := ih
    exact ⟨s + 2, .dummy_sigma (h.succ (Γ' := 𝚷))⟩
  | exs₁ _ _ ih =>
    obtain ⟨s, h⟩ := ih
    exact ⟨s + 1, .exs (h.succ (Γ' := 𝚺))⟩

namespace IsAnalHier

variable {Γ : Polarity} {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}

/-- Negation swaps `Σ¹ₛ` and `Π¹ₛ`. -/
lemma neg (h : IsAnalHier Γ s φ) : IsAnalHier Γ.alt s (∼φ) := by
  induction h with
  | arith Γ s h => exact .arith _ _ h.neg
  | exs _ ih => exact .all ih
  | all _ ih => exact .exs ih
  | sigma _ ih => exact .pi ih
  | pi _ ih => exact .sigma ih
  | lift Γ Γ' _ ih => exact .lift _ _ ih

/-- The levels of the analytical hierarchy are cumulative, within one polarity. -/
lemma of_le {t : ℕ} (h : IsAnalHier Γ s φ) (hst : s ≤ t) : IsAnalHier Γ t φ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  clear hst
  induction d with
  | zero => exact h
  | succ d ih => exact .lift Γ Γ ih

/-- `Σ¹₀` and `Π¹₀` formulas are arithmetical. -/
lemma isArith_of_zero (h : IsAnalHier Γ 0 φ) : IsArith φ := by
  cases h with
  | arith _ _ h => exact h

end IsAnalHier

end ReverseMath
