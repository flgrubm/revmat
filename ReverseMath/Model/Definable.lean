module

public import ReverseMath.Model.Basic
public import ReverseMath.Meta.Rules

/-!
# Definability with parameters

`𝔐.Definable c P` says that the predicate `P : (Fin k → 𝔐) → Prop` is defined in the model `𝔐`
by a formula of the class `c` (e.g. `𝚺⁰ 1`) with parameters from `𝔐`. This is the side
condition of every comprehension and induction scheme. The more general
`𝔐.DefinableFamily c Θ` defines a *family* of predicates `Θ V : (Fin k → 𝔐) → Prop`, indexed by
`m` sets `V : Fin m → Set 𝔐`, by one formula with `m` free set variables. The closure lemmas are
proved once, for families; the tactic [`rm_definability`](##ReverseMath.Meta.Definability)
proves definability goals by applying them:

```
example (X : Set 𝔐) (hX : X ∈ 𝔐.sets) (a : 𝔐) :
    𝔐.DefinablePred (𝚺⁰ 1) (fun x ↦ ∃ y, x + y ∈ X ∧ ∀ z < a, z ≠ y) := by
  rm_definability

example (A : Set 𝔐) (hA : A ∈ 𝔐.sets) :
    𝔐.UDefinablePred .arith fun X n ↦ n ∈ A ∨ ∃ m, ⟪n, m⟫ ∈ X := by
  rm_definability
```

## Main definitions

* `FormulaClass`: the classes of formulas ([Simpson2009], Definition I.7.8 and §I.5), with notation
  `𝚺⁰ s`, `𝚷⁰ s`, `𝚺¹ s`, `𝚷¹ s`; `FormulaClass.arith` (all arithmetical formulas) and
  `FormulaClass.all`.
* `Model.Definable`, `Model.DefinablePred`, `Model.DefinableRel`, and `Model.DeltaDefinable`
  (`Δ⁰ₛ`: both `Σ⁰ₛ`- and `Π⁰ₛ`-definable).
* `Model.DefinableFamily`: families indexed by `m` sets, defined by one formula. `Model.Definable`
  is the case `m = 0` (`Definable.iff_family`) and `Model.UDefinable` the case `m = 1`.

## Main results

The closure lemmas for `DefinableFamily`; those with a number of sets `m = 0` are corollaries for
`Definable` where other files use them.

* Classes: `arithHier_succ`, `arithHier_mono`, `arith_of_arithHier`, `analHier_of_arith`, …
* Connectives: `and`, `or`, `not`, `imp`, `iff`, with the class dualities (`not_sigma`, `not_pi`,
  `imp_sigma`, …).
* Number quantifiers: `ball`, `bexs`, `exs`, `all`, bounded and unbounded.
* Substitution of term functions (`comp`) and renaming of set variables (`comp_sets`).
* Set quantifiers (`exs_sets`, `all_sets`): `m + 1` set variables to `m`.
* The class of all formulas: `all_class_not`, `all_class_and`, `all_class_exs`,
  `all_class_exs_sets`.
* `Definability.exs_comm`, `Definability.all_comm`: a number quantifier commutes with a quantifier
  over a collection of sets (used by `rm_definability` for `Σ¹ₛ`, `Π¹ₛ`).

## Implementation notes

The agreement `Θ V v ↔ φ(V, v)` of a family is required for *every* assignment `V` of sets of
numbers, not only for sets of the model. For a formula `φ` this is no restriction (its family
`fun V v ↦ φ(V, v)` qualifies), and it lets a family be evaluated at sets defined from other
sets, such as the columns of a set, without proving that they belong to the model.

`Definable` keeps its own definition, so that the statement of every axiom scheme is readable
without the general notion.

## See also

* [`Model.DefinableFn`](##ReverseMath.Model.DefinableFn): definable functions, and substitution
  of them.
* [`Model.Uniform`](##ReverseMath.Model.Uniform): substituting families of sets for set
  variables.
* [`Syntax.Hierarchy`](##ReverseMath.Syntax.Hierarchy): the formula classes themselves.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable (𝔐 : Model.{u})

/-- `P` is defined in `𝔐` by a formula of class `c` with parameters from `𝔐`: there is a formula
`φ` in the class `c`, with numbers and sets of `𝔐` as parameters, such that `P v` holds iff `φ`
holds in `𝔐` with the number variables read as `v`. -/
def Definable (c : FormulaClass) {k : ℕ} (P : (Fin k → 𝔐.N) → Prop) : Prop :=
  ∃ φ : 𝔐.Formula k, c.Mem φ ∧ ∀ v, P v ↔ 𝔐.Realize φ v

/-- A unary predicate on the numbers of `𝔐` is definable. -/
abbrev DefinablePred (c : FormulaClass) (P : 𝔐.N → Prop) : Prop :=
  𝔐.Definable c (k := 1) fun v ↦ P (v 0)

/-- A binary relation on the numbers of `𝔐` is definable. -/
abbrev DefinableRel (c : FormulaClass) (R : 𝔐.N → 𝔐.N → Prop) : Prop :=
  𝔐.Definable c (k := 2) fun v ↦ R (v 0) (v 1)

/-- `Δ⁰ₛ`-definability: definable both by a `Σ⁰ₛ` and by a `Π⁰ₛ` formula with parameters. -/
def DeltaDefinable (s : ℕ) {k : ℕ} (P : (Fin k → 𝔐.N) → Prop) : Prop :=
  𝔐.Definable (𝚺⁰ s) P ∧ 𝔐.Definable (𝚷⁰ s) P

/-- A unary predicate is `Δ⁰ₛ`-definable. -/
abbrev DeltaDefinablePred (s : ℕ) (P : 𝔐.N → Prop) : Prop :=
  𝔐.DeltaDefinable s (k := 1) fun v ↦ P (v 0)

/-- The family of predicates `Θ V`, for `m` sets `V : Fin m → Set 𝔐.N`, is defined by one formula
`φ` of class `c`, with parameters from `𝔐` and `m` free set variables: `Θ V v` holds iff `φ`
holds with the set variables read as `V`. This is required for every `V`, not only for sets of
`𝔐`. -/
def DefinableFamily (c : FormulaClass) {m k : ℕ}
    (Θ : (Fin m → Set 𝔐.N) → (Fin k → 𝔐.N) → Prop) : Prop :=
  ∃ φ : 𝔐.SFormula m k, c.Mem φ ∧ ∀ V v, Θ V v ↔ 𝔐.SRealize φ V v

/-- A family of predicates `Θ X` indexed by one set `X`, defined uniformly by one formula with a
free set variable: the formulas `θ(n, X)` of [Simpson2009], §V.2. This is `DefinableFamily` for
`m = 1`. -/
abbrev UDefinable (c : FormulaClass) {k : ℕ} (Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop) : Prop :=
  𝔐.DefinableFamily c (m := 1) fun V v ↦ Θ (V 0) v

/-- A family of unary predicates is uniformly definable. -/
abbrev UDefinablePred (c : FormulaClass) (Θ : Set 𝔐.N → 𝔐.N → Prop) : Prop :=
  𝔐.UDefinable c (k := 1) fun X v ↦ Θ X (v 0)

variable {𝔐}

namespace Definable

variable {c : FormulaClass} {k : ℕ} {P Q : (Fin k → 𝔐.N) → Prop}

/-- Definability depends only on the extension of the predicate. -/
lemma of_iff (h : 𝔐.Definable c P) (e : ∀ v, P v ↔ Q v) : 𝔐.Definable c Q := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, hφ, fun v ↦ (e v).symm.trans (hP v)⟩

/-- A definable predicate defines a family that does not depend on its `m` sets. -/
lemma to_family {m : ℕ} (h : 𝔐.Definable c P) : 𝔐.DefinableFamily c (m := m) fun _ v ↦ P v := by
  obtain ⟨φ, hφ, hP⟩ := h
  refine ⟨SecondOrder.Semiformula.bmap Fin.elim0 φ, hφ.bmap, fun V v ↦ ?_⟩
  rw [srealize_bmap, Subsingleton.elim (V ∘ Fin.elim0) ![]]
  exact hP v

/-- A family of predicates without sets is a predicate. -/
lemma of_family (h : 𝔐.DefinableFamily c (m := 0) fun _ v ↦ P v) : 𝔐.Definable c P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, hφ, fun v ↦ hP ![] v⟩

/-- `Definable` is the case `m = 0` of `DefinableFamily`. -/
lemma iff_family : 𝔐.Definable c P ↔ 𝔐.DefinableFamily c (m := 0) fun _ v ↦ P v :=
  ⟨to_family, of_family⟩

end Definable

namespace DefinableFamily

variable {c : FormulaClass} {Γ Γ' : Polarity} {s s' m k : ℕ}
  {P Q : (Fin m → Set 𝔐.N) → (Fin k → 𝔐.N) → Prop}
  {P' : (Fin m → Set 𝔐.N) → 𝔐.N → (Fin k → 𝔐.N) → Prop} {f g : (Fin k → 𝔐.N) → 𝔐.N}

/-- Definability of a family depends only on its extension. -/
lemma of_iff (h : 𝔐.DefinableFamily c P) (e : ∀ V v, P V v ↔ Q V v) :
    𝔐.DefinableFamily c Q := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, hφ, fun V v ↦ (e V v).symm.trans (hP V v)⟩

/-! ### Inclusions between classes -/

/-- A `Γ⁰ₛ` definable family is `Γ'⁰ₛ₊₁` definable, for either polarity `Γ'`. -/
lemma arithHier_succ (h : 𝔐.DefinableFamily (.arithHier Γ s) P) :
    𝔐.DefinableFamily (.arithHier Γ' (s + 1)) P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, IsArithHier.succ hφ, hP⟩

/-- `arithHier_succ` with the level `s` and the hypothesis at `s - 1`, the form `rm_definability`
uses (numeric literals do not match `s + 1`). -/
lemma arithHier_of_pred (hs : 0 < s) (h : 𝔐.DefinableFamily (.arithHier Γ (s - 1)) P) :
    𝔐.DefinableFamily (.arithHier Γ' s) P := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  exact arithHier_succ (by simpa using h)

/-- Definability in `Γ⁰ₛ` implies definability in `Γ⁰ₛ'` for `s ≤ s'`. -/
lemma arithHier_mono (h : 𝔐.DefinableFamily (.arithHier Γ s) P) (hs : s ≤ s') :
    𝔐.DefinableFamily (.arithHier Γ s') P := by
  rcases hs.lt_or_eq with hs | rfl
  · obtain ⟨φ, hφ, hP⟩ := h
    exact ⟨φ, IsArithHier.mono hφ hs, hP⟩
  · exact h

/-- Inclusion of classes of different levels: `Γ s ⊆ Γ' s'` for `s < s'`. -/
lemma arithHier_of_lt (h : s < s') (hP : 𝔐.DefinableFamily (.arithHier Γ s) P) :
    𝔐.DefinableFamily (.arithHier Γ' s') P := by
  obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
  exact (hP.arithHier_mono (Nat.lt_succ_iff.mp h)).arithHier_succ

/-- `Σ⁰₀ = Π⁰₀`: the bounded formulas. -/
lemma arithHier_zero (h : 𝔐.DefinableFamily (.arithHier Γ 0) P) :
    𝔐.DefinableFamily (.arithHier Γ' s) P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, .bounded Γ' s (hφ.isBounded_of_zero), hP⟩

/-- Every `Σ⁰ₛ` or `Π⁰ₛ` definable family is arithmetically definable. -/
lemma arith_of_arithHier (h : 𝔐.DefinableFamily (.arithHier Γ s) P) :
    𝔐.DefinableFamily .arith P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, IsArithHier.isArith hφ, hP⟩

/-- Every arithmetically definable family is `Σ¹ₛ` and `Π¹ₛ` definable. -/
lemma analHier_of_arith (h : 𝔐.DefinableFamily .arith P) :
    𝔐.DefinableFamily (.analHier Γ s) P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, .arith Γ s hφ, hP⟩

/-- Every definable family is definable in the class of all formulas. -/
lemma to_all_class (h : 𝔐.DefinableFamily c P) : 𝔐.DefinableFamily .all P := by
  obtain ⟨φ, -, hP⟩ := h
  exact ⟨φ, trivial, hP⟩

/-- A `Δ⁰₁` family belongs to every class containing the `Δ⁰₁` predicates. -/
lemma of_delta01 (hc : c.ContainsDelta01) (hσ : 𝔐.DefinableFamily (𝚺⁰ 1) P)
    (hπ : 𝔐.DefinableFamily (𝚷⁰ 1) P) : 𝔐.DefinableFamily c P := by
  cases c with
  | arithHier Γ s =>
    cases Γ with
    | sigma => exact hσ.arithHier_mono hc
    | pi => exact hπ.arithHier_mono hc
  | arith => exact arith_of_arithHier hσ
  | analHier Γ s => exact analHier_of_arith (arith_of_arithHier hσ)
  | all => exact to_all_class hσ

/-! ### Atomic formulas -/

/-- A proposition not depending on the sets or the numbers is definable in every class. -/
lemma const (p : Prop) :
    𝔐.DefinableFamily c fun (_ : Fin m → Set 𝔐.N) (_ : Fin k → 𝔐.N) ↦ p := by
  by_cases hp : p
  · exact ⟨⊤, FormulaClass.mem_of_isBounded .verum, fun V v ↦ by simpa using hp⟩
  · exact ⟨⊥, FormulaClass.mem_of_isBounded .falsum, fun V v ↦ by simpa using hp⟩

/-- Membership of a term function in the `i`-th set variable is definable in every class. -/
lemma memVar (i : Fin m) (hf : TermFn f) : 𝔐.DefinableFamily c fun V v ↦ f v ∈ V i := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨.bvar i t, FormulaClass.mem_of_isBounded (.bvar _ _),
    fun V v ↦ by simp only [srealize_var, ht]⟩

/-! ### Connectives -/

/-- `Σ⁰ₛ` (resp. `Π⁰ₛ`) definability is closed under conjunction. -/
lemma and (hP : 𝔐.DefinableFamily (.arithHier Γ s) P) (hQ : 𝔐.DefinableFamily (.arithHier Γ s) Q) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ P V v ∧ Q V v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, hQ⟩ := hQ
  exact ⟨φ ⋏ ψ, IsArithHier.and hφ hψ, fun V v ↦ by simp only [srealize_and, hP, hQ]⟩

/-- `Σ⁰ₛ` (resp. `Π⁰ₛ`) definability is closed under disjunction. -/
lemma or (hP : 𝔐.DefinableFamily (.arithHier Γ s) P) (hQ : 𝔐.DefinableFamily (.arithHier Γ s) Q) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ P V v ∨ Q V v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, hQ⟩ := hQ
  exact ⟨φ ⋎ ψ, IsArithHier.or hφ hψ, fun V v ↦ by simp only [srealize_or, hP, hQ]⟩

/-- Negation turns `Γ⁰ₛ` definability into `Γ.alt⁰ₛ` definability (`Γ.alt` is the dual
polarity). -/
lemma not (hP : 𝔐.DefinableFamily (.arithHier Γ s) P) :
    𝔐.DefinableFamily (.arithHier Γ.alt s) fun V v ↦ ¬P V v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  exact ⟨∼φ, IsArithHier.neg hφ, fun V v ↦ by simp only [srealize_neg, hP]⟩

/-- The negation of a `Π⁰ₛ` definable family is `Σ⁰ₛ` definable. -/
lemma not_sigma (hP : 𝔐.DefinableFamily (𝚷⁰ s) P) : 𝔐.DefinableFamily (𝚺⁰ s) fun V v ↦ ¬P V v :=
  not hP

/-- The negation of a `Σ⁰ₛ` definable family is `Π⁰ₛ` definable. -/
lemma not_pi (hP : 𝔐.DefinableFamily (𝚺⁰ s) P) : 𝔐.DefinableFamily (𝚷⁰ s) fun V v ↦ ¬P V v :=
  not hP

/-- Negation, with the polarity of the hypothesis written `Γ.alt` and that of the result `Γ`. -/
lemma not_of_alt (hP : 𝔐.DefinableFamily (.arithHier Γ.alt s) P) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ ¬P V v := by
  simpa only [Polarity.alt_alt] using not hP

/-- `Γ⁰ₛ` definability is closed under implication whose hypothesis is `Γ.alt⁰ₛ` definable. -/
lemma imp (hP : 𝔐.DefinableFamily (.arithHier Γ.alt s) P)
    (hQ : 𝔐.DefinableFamily (.arithHier Γ s) Q) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ P V v → Q V v :=
  (or (not_of_alt hP) hQ).of_iff fun _ _ ↦ imp_iff_not_or.symm

/-- If `P` is `Π⁰ₛ` and `Q` is `Σ⁰ₛ` definable, then `P → Q` is `Σ⁰ₛ` definable. -/
lemma imp_sigma (hP : 𝔐.DefinableFamily (𝚷⁰ s) P) (hQ : 𝔐.DefinableFamily (𝚺⁰ s) Q) :
    𝔐.DefinableFamily (𝚺⁰ s) fun V v ↦ P V v → Q V v :=
  imp (Γ := 𝚺) hP hQ

/-- If `P` is `Σ⁰ₛ` and `Q` is `Π⁰ₛ` definable, then `P → Q` is `Π⁰ₛ` definable. -/
lemma imp_pi (hP : 𝔐.DefinableFamily (𝚺⁰ s) P) (hQ : 𝔐.DefinableFamily (𝚷⁰ s) Q) :
    𝔐.DefinableFamily (𝚷⁰ s) fun V v ↦ P V v → Q V v :=
  imp (Γ := 𝚷) hP hQ

/-- An implication from a `Γ⁰ₛ` to a `Γ.alt⁰ₛ` definable family is `Γ.alt⁰ₛ` definable. -/
lemma imp_alt (hP : 𝔐.DefinableFamily (.arithHier Γ s) P)
    (hQ : 𝔐.DefinableFamily (.arithHier Γ.alt s) Q) :
    𝔐.DefinableFamily (.arithHier Γ.alt s) fun V v ↦ P V v → Q V v :=
  imp (by rwa [Polarity.alt_alt]) hQ

/-- `↔` of two families that are both `Σ⁰ₛ` and `Π⁰ₛ` definable is `Γ⁰ₛ` definable. -/
lemma iff (hP : 𝔐.DefinableFamily (.arithHier Γ s) P)
    (hP' : 𝔐.DefinableFamily (.arithHier Γ.alt s) P) (hQ : 𝔐.DefinableFamily (.arithHier Γ s) Q)
    (hQ' : 𝔐.DefinableFamily (.arithHier Γ.alt s) Q) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ P V v ↔ Q V v :=
  (or (and hP hQ) (and (not_of_alt hP') (not_of_alt hQ'))).of_iff fun _ _ ↦ by tauto

/-- Arithmetical definability is closed under conjunction. -/
lemma arith_and (hP : 𝔐.DefinableFamily .arith P) (hQ : 𝔐.DefinableFamily .arith Q) :
    𝔐.DefinableFamily .arith fun V v ↦ P V v ∧ Q V v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, hQ⟩ := hQ
  exact ⟨φ ⋏ ψ, SecondOrder.Semiformula.IsSecondOrderQuantifierFree.and _ _ hφ hψ,
    fun V v ↦ by simp only [srealize_and, hP, hQ]⟩

/-- Arithmetical definability is closed under disjunction. -/
lemma arith_or (hP : 𝔐.DefinableFamily .arith P) (hQ : 𝔐.DefinableFamily .arith Q) :
    𝔐.DefinableFamily .arith fun V v ↦ P V v ∨ Q V v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, hQ⟩ := hQ
  exact ⟨φ ⋎ ψ, SecondOrder.Semiformula.IsSecondOrderQuantifierFree.or _ _ hφ hψ,
    fun V v ↦ by simp only [srealize_or, hP, hQ]⟩

/-- Arithmetical definability is closed under negation. -/
lemma arith_not (hP : 𝔐.DefinableFamily .arith P) : 𝔐.DefinableFamily .arith fun V v ↦ ¬P V v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  exact ⟨∼φ, hφ.neg, fun V v ↦ by simp only [srealize_neg, hP]⟩

/-- Arithmetical definability is closed under implication. -/
lemma arith_imp (hP : 𝔐.DefinableFamily .arith P) (hQ : 𝔐.DefinableFamily .arith Q) :
    𝔐.DefinableFamily .arith fun V v ↦ P V v → Q V v :=
  (arith_or (arith_not hP) hQ).of_iff fun _ _ ↦ imp_iff_not_or.symm

/-- Arithmetical definability is closed under `↔`. -/
lemma arith_iff (hP : 𝔐.DefinableFamily .arith P) (hQ : 𝔐.DefinableFamily .arith Q) :
    𝔐.DefinableFamily .arith fun V v ↦ P V v ↔ Q V v :=
  (arith_or (arith_and hP hQ) (arith_and (arith_not hP) (arith_not hQ))).of_iff
    fun _ _ ↦ by tauto

/-! ### Number quantifiers -/

/-- `Γ⁰ₛ` definability is closed under bounded universal quantification `∀x < f`. -/
lemma ball (hf : TermFn f)
    (hP : 𝔐.DefinableFamily (.arithHier Γ s) fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ ∀ x < f v, P' V x v := by
  obtain ⟨t, ht, hft⟩ := hf.exists_positive
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∀¹[ltFormula #0 t] φ, IsArithHier.ball ht hφ, fun V v ↦ ?_⟩
  rw [srealize_ball]
  refine forall_congr' fun x ↦ ?_
  rw [← hft x v, ← hP]
  simp

/-- `Γ⁰ₛ` definability is closed under bounded existential quantification `∃x < f`. -/
lemma bexs (hf : TermFn f)
    (hP : 𝔐.DefinableFamily (.arithHier Γ s) fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ ∃ x < f v, P' V x v := by
  obtain ⟨t, ht, hft⟩ := hf.exists_positive
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∃¹[ltFormula #0 t] φ, IsArithHier.bexs ht hφ, fun V v ↦ ?_⟩
  rw [srealize_bexs]
  refine exists_congr fun x ↦ ?_
  rw [← hft x v, ← hP]
  simp

/-- `Γ⁰ₛ` definability is closed under `∀x ≤ f`, in models of `PA⁻`. -/
lemma ball_le [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hf : TermFn f)
    (hP : 𝔐.DefinableFamily (.arithHier Γ s) fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ ∀ x ≤ f v, P' V x v :=
  (ball (hf.add .one) hP).of_iff fun _ _ ↦ by
    simp only [FFL.FirstOrder.Arithmetic.le_iff_lt_succ]

/-- `Γ⁰ₛ` definability is closed under `∃x ≤ f`, in models of `PA⁻`. -/
lemma bexs_le [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hf : TermFn f)
    (hP : 𝔐.DefinableFamily (.arithHier Γ s) fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily (.arithHier Γ s) fun V v ↦ ∃ x ≤ f v, P' V x v :=
  (bexs (hf.add .one) hP).of_iff fun _ _ ↦ by
    simp only [FFL.FirstOrder.Arithmetic.le_iff_lt_succ]

/-- For `s > 0`, `Σ⁰ₛ` definability is closed under unbounded existential quantification. -/
lemma exs (hs : 0 < s)
    (hP : 𝔐.DefinableFamily (𝚺⁰ s) fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily (𝚺⁰ s) fun V v ↦ ∃ x, P' V x v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∃¹ φ, IsArithHier.exs hφ, fun V v ↦ ?_⟩
  rw [srealize_exs]
  refine exists_congr fun x ↦ ?_
  rw [← hP]
  simp

/-- For `s > 0`, `Π⁰ₛ` definability is closed under unbounded universal quantification. -/
lemma all (hs : 0 < s)
    (hP : 𝔐.DefinableFamily (𝚷⁰ s) fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily (𝚷⁰ s) fun V v ↦ ∀ x, P' V x v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∀¹ φ, IsArithHier.all hφ, fun V v ↦ ?_⟩
  rw [srealize_all]
  refine forall_congr' fun x ↦ ?_
  rw [← hP]
  simp

/-- For `s > 0`, universal quantification of a `Σ⁰ₛ₋₁` definable family is `Π⁰ₛ` definable. -/
lemma all_of_sigma (hs : 0 < s)
    (hP : 𝔐.DefinableFamily (𝚺⁰ (s - 1)) fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily (𝚷⁰ s) fun V v ↦ ∀ x, P' V x v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∀¹ φ, IsArithHier.pi hφ, fun V v ↦ ?_⟩
  rw [srealize_all]
  refine forall_congr' fun x ↦ ?_
  rw [← hP]
  simp

/-- Arithmetical definability is closed under existential number quantification. -/
lemma arith_exs (hP : 𝔐.DefinableFamily .arith fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily .arith fun V v ↦ ∃ x, P' V x v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∃¹ φ, SecondOrder.Semiformula.IsSecondOrderQuantifierFree.exs₁ _ hφ, fun V v ↦ ?_⟩
  rw [srealize_exs]
  refine exists_congr fun x ↦ ?_
  rw [← hP]
  simp

/-- Arithmetical definability is closed under universal number quantification. -/
lemma arith_all (hP : 𝔐.DefinableFamily .arith fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily .arith fun V v ↦ ∀ x, P' V x v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∀¹ φ, SecondOrder.Semiformula.IsSecondOrderQuantifierFree.all₁ _ hφ, fun V v ↦ ?_⟩
  rw [srealize_all]
  refine forall_congr' fun x ↦ ?_
  rw [← hP]
  simp

/-! ### Substitution -/

/-- Definability is preserved by substituting term functions for the number variables. -/
lemma comp {n : ℕ} {R : (Fin m → Set 𝔐.N) → (Fin n → 𝔐.N) → Prop} (hR : 𝔐.DefinableFamily c R)
    {t : Fin n → (Fin k → 𝔐.N) → 𝔐.N} (ht : ∀ i, TermFn (t i)) :
    𝔐.DefinableFamily c fun V v ↦ R V fun i ↦ t i v := by
  obtain ⟨φ, hφ, hR⟩ := hR
  choose u hu using ht
  refine ⟨FirstOrder.Rew.subst u ▹ φ, FormulaClass.Mem.rew hφ _, fun V v ↦ ?_⟩
  rw [srealize_subst, ← hR]
  simp only [hu]

/-- Renaming the number variables of a family: `R` read at `v ∘ e` instead of `v`. -/
lemma comp_var {n : ℕ} {R : (Fin m → Set 𝔐.N) → (Fin n → 𝔐.N) → Prop}
    (hR : 𝔐.DefinableFamily c R) (e : Fin n → Fin k) :
    𝔐.DefinableFamily c fun V v ↦ R V fun i ↦ v (e i) :=
  hR.comp fun i ↦ .var (e i)

/-- Renaming the set variables of a family: the `i`-th set variable of `R` is read as the
`σ i`-th. -/
lemma comp_sets {m' : ℕ} {R : (Fin m' → Set 𝔐.N) → (Fin k → 𝔐.N) → Prop}
    (hR : 𝔐.DefinableFamily c R) (σ : Fin m' → Fin m) :
    𝔐.DefinableFamily c fun V v ↦ R (fun i ↦ V (σ i)) v := by
  obtain ⟨φ, hφ, hR⟩ := hR
  exact ⟨SecondOrder.Semiformula.bmap σ φ, hφ.bmap, fun V v ↦ by
    rw [srealize_bmap]; exact hR _ v⟩

/-! ### Set quantifiers -/

/-- `∃ Y ∈ 𝔐.sets` in front of a `Σ¹ₛ` family (`s > 0`) in the new set variable is `Σ¹ₛ`. The
new variable is the first set variable of the body; `Φ V Y v` is the body with the set variables
`V` and `Y`. -/
lemma exs_sets {Φ : (Fin m → Set 𝔐.N) → Set 𝔐.N → (Fin k → 𝔐.N) → Prop} (hs : 0 < s)
    (h : 𝔐.DefinableFamily (𝚺¹ s) (m := m + 1) fun W v ↦ Φ (fun i ↦ W i.succ) (W 0) v) :
    𝔐.DefinableFamily (𝚺¹ s) fun V v ↦ ∃ Y ∈ 𝔐.sets, Φ V Y v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨φ, hφ, hΦ⟩ := h
  refine ⟨∃² φ, IsAnalHier.exs hφ, fun V v ↦ ?_⟩
  rw [srealize_exs₂]
  exact exists_congr fun Y ↦ and_congr_right fun _ ↦ by simpa using hΦ (Y :> V) v

/-- `∀ Y ∈ 𝔐.sets` in front of a `Π¹ₛ` family (`s > 0`) in the new set variable is `Π¹ₛ`. -/
lemma all_sets {Φ : (Fin m → Set 𝔐.N) → Set 𝔐.N → (Fin k → 𝔐.N) → Prop} (hs : 0 < s)
    (h : 𝔐.DefinableFamily (𝚷¹ s) (m := m + 1) fun W v ↦ Φ (fun i ↦ W i.succ) (W 0) v) :
    𝔐.DefinableFamily (𝚷¹ s) fun V v ↦ ∀ Y ∈ 𝔐.sets, Φ V Y v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨φ, hφ, hΦ⟩ := h
  refine ⟨∀² φ, IsAnalHier.all hφ, fun V v ↦ ?_⟩
  rw [srealize_all₂]
  exact forall_congr' fun Y ↦ imp_congr_right fun _ ↦ by simpa using hΦ (Y :> V) v

/-- `∃ Y ∈ 𝔐.sets` in front of a `Π¹ₛ₋₁` family is `Σ¹ₛ`, for `s > 0`. -/
lemma exs_sets_of_pi {Φ : (Fin m → Set 𝔐.N) → Set 𝔐.N → (Fin k → 𝔐.N) → Prop} (hs : 0 < s)
    (h : 𝔐.DefinableFamily (𝚷¹ (s - 1)) (m := m + 1) fun W v ↦ Φ (fun i ↦ W i.succ) (W 0) v) :
    𝔐.DefinableFamily (𝚺¹ s) fun V v ↦ ∃ Y ∈ 𝔐.sets, Φ V Y v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  obtain ⟨φ, hφ, hΦ⟩ := h
  refine ⟨∃² φ, IsAnalHier.sigma hφ, fun V v ↦ ?_⟩
  rw [srealize_exs₂]
  exact exists_congr fun Y ↦ and_congr_right fun _ ↦ by simpa using hΦ (Y :> V) v

/-- `∀ Y ∈ 𝔐.sets` in front of a `Σ¹ₛ₋₁` family is `Π¹ₛ`, for `s > 0`. -/
lemma all_sets_of_sigma {Φ : (Fin m → Set 𝔐.N) → Set 𝔐.N → (Fin k → 𝔐.N) → Prop} (hs : 0 < s)
    (h : 𝔐.DefinableFamily (𝚺¹ (s - 1)) (m := m + 1) fun W v ↦ Φ (fun i ↦ W i.succ) (W 0) v) :
    𝔐.DefinableFamily (𝚷¹ s) fun V v ↦ ∀ Y ∈ 𝔐.sets, Φ V Y v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  obtain ⟨φ, hφ, hΦ⟩ := h
  refine ⟨∀² φ, IsAnalHier.pi hφ, fun V v ↦ ?_⟩
  rw [srealize_all₂]
  exact forall_congr' fun Y ↦ imp_congr_right fun _ ↦ by simpa using hΦ (Y :> V) v

/-! ### The class of all formulas -/

/-- Definability by any formula is closed under negation. -/
lemma all_class_not (hP : 𝔐.DefinableFamily .all P) :
    𝔐.DefinableFamily .all fun V v ↦ ¬P V v := by
  obtain ⟨φ, -, hP⟩ := hP
  exact ⟨∼φ, trivial, fun V v ↦ by simp only [srealize_neg, hP]⟩

/-- Definability by any formula is closed under conjunction. -/
lemma all_class_and (hP : 𝔐.DefinableFamily .all P) (hQ : 𝔐.DefinableFamily .all Q) :
    𝔐.DefinableFamily .all fun V v ↦ P V v ∧ Q V v := by
  obtain ⟨φ, -, hP⟩ := hP
  obtain ⟨ψ, -, hQ⟩ := hQ
  exact ⟨φ ⋏ ψ, trivial, fun V v ↦ by simp only [srealize_and, hP, hQ]⟩

/-- Definability by any formula is closed under existential number quantification. -/
lemma all_class_exs {P' : (Fin m → Set 𝔐.N) → 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (hP : 𝔐.DefinableFamily .all fun V w ↦ P' V (w 0) fun i ↦ w i.succ) :
    𝔐.DefinableFamily .all fun V v ↦ ∃ x, P' V x v := by
  obtain ⟨φ, -, hP⟩ := hP
  refine ⟨∃¹ φ, trivial, fun V v ↦ ?_⟩
  rw [srealize_exs]
  exact exists_congr fun x ↦ by simpa using hP V (x :> v)

/-- Definability by any formula is closed under existential set quantification. -/
lemma all_class_exs_sets {Φ : (Fin m → Set 𝔐.N) → Set 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (h : 𝔐.DefinableFamily .all (m := m + 1) fun W v ↦ Φ (fun i ↦ W i.succ) (W 0) v) :
    𝔐.DefinableFamily .all fun V v ↦ ∃ Y ∈ 𝔐.sets, Φ V Y v := by
  obtain ⟨φ, -, hΦ⟩ := h
  refine ⟨∃² φ, trivial, fun V v ↦ ?_⟩
  rw [srealize_exs₂]
  exact exists_congr fun Y ↦ and_congr_right fun _ ↦ by simpa using hΦ (Y :> V) v

end DefinableFamily

namespace Definable

variable {c : FormulaClass} {k : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N}

/-! ### Atomic formulas (in every class) -/

/-- The constant predicate `True` is definable in every class. -/
lemma const_true : 𝔐.Definable c fun _ : Fin k → 𝔐.N ↦ True := by
  exact ⟨⊤, FormulaClass.mem_of_isBounded .verum, fun v ↦ by simp⟩

/-- The constant predicate `False` is definable in every class. -/
lemma const_false : 𝔐.Definable c fun _ : Fin k → 𝔐.N ↦ False := by
  exact ⟨⊥, FormulaClass.mem_of_isBounded .falsum, fun v ↦ by simp⟩

/-- A proposition not depending on the variables is defined by `⊤` or by `⊥`. -/
lemma const (p : Prop) : 𝔐.Definable c fun _ : Fin k → 𝔐.N ↦ p := by
  by_cases hp : p
  · exact const_true.of_iff fun _ ↦ (iff_true_intro hp).symm
  · exact const_false.of_iff fun _ ↦ (iff_false_intro hp).symm

/-- Equality of term functions is definable in every class. -/
lemma eq (hf : TermFn f) (hg : TermFn g) : 𝔐.Definable c fun v ↦ f v = g v := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  exact ⟨eqFormula t u, FormulaClass.mem_of_isBounded (.rel _ _),
    fun v ↦ by simp only [realize_eq, ht, hu]⟩

/-- Inequality of term functions is definable in every class. -/
lemma ne (hf : TermFn f) (hg : TermFn g) : 𝔐.Definable c fun v ↦ f v ≠ g v := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  exact ⟨∼(eqFormula t u), FormulaClass.mem_of_isBounded (.nrel _ _),
    fun v ↦ by simp only [realize_neg, realize_eq, ht, hu, ne_eq]⟩

/-- `<` between term functions is definable in every class. -/
lemma lt (hf : TermFn f) (hg : TermFn g) : 𝔐.Definable c fun v ↦ f v < g v := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  exact ⟨ltFormula t u, FormulaClass.mem_of_isBounded (.rel _ _),
    fun v ↦ by simp only [realize_lt, ht, hu]⟩

/-- `≤` is read as `< · + 1`, which is correct in models of `PA⁻`. -/
lemma le [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hf : TermFn f) (hg : TermFn g) :
    𝔐.Definable c fun v ↦ f v ≤ g v := by
  exact (lt hf (hg.add .one)).of_iff fun v ↦ FFL.FirstOrder.Arithmetic.le_iff_lt_succ.symm

/-- Membership of a term function in a set of the model is definable in every class. -/
lemma mem {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hf : TermFn f) :
    𝔐.Definable c fun v ↦ f v ∈ X := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨.fvar ⟨X, hX⟩ t, FormulaClass.mem_of_isBounded (.fvar _ _),
    fun v ↦ by simp only [realize_mem, ht]⟩

/-- Non-membership of a term function in a set of the model is definable in every class. -/
lemma not_mem {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hf : TermFn f) :
    𝔐.Definable c fun v ↦ f v ∉ X := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨.nfvar ⟨X, hX⟩ t, FormulaClass.mem_of_isBounded (.nfvar _ _),
    fun v ↦ by simp only [realize_nmem, ht]⟩

end Definable

/-! ### Closure lemmas for predicates

The closure lemmas of `DefinableFamily` for the case `m = 0`, for the statements that other files
use by name. -/

namespace Definable

variable {c : FormulaClass} {Γ Γ' : Polarity} {s s' k : ℕ} {P Q : (Fin k → 𝔐.N) → Prop}
  {P' : 𝔐.N → (Fin k → 𝔐.N) → Prop} {f : (Fin k → 𝔐.N) → 𝔐.N}

/-- `Σ⁰₀ = Π⁰₀`: the bounded formulas. -/
lemma arithHier_zero (h : 𝔐.Definable (.arithHier Γ 0) P) : 𝔐.Definable (.arithHier Γ' s) P :=
  of_family (DefinableFamily.arithHier_zero h.to_family)

/-- Definability in `Γ⁰ₛ` implies definability in `Γ⁰ₛ'` for `s ≤ s'`. -/
lemma arithHier_mono (h : 𝔐.Definable (.arithHier Γ s) P) (hs : s ≤ s') :
    𝔐.Definable (.arithHier Γ s') P :=
  of_family (DefinableFamily.arithHier_mono h.to_family hs)

/-- Definability in `Γ⁰ₛ` implies definability in `Γ.alt⁰ₛ₊₁`. -/
lemma arithHier_succ (h : 𝔐.Definable (.arithHier Γ s) P) :
    𝔐.Definable (.arithHier Γ' (s + 1)) P :=
  of_family (DefinableFamily.arithHier_succ h.to_family)

/-- Definability in `Γ⁰ₛ` implies definability in `Γ'⁰ₛ'` for `s < s'`. -/
lemma arithHier_of_lt (h : s < s') (hP : 𝔐.Definable (.arithHier Γ s) P) :
    𝔐.Definable (.arithHier Γ' s') P :=
  of_family (DefinableFamily.arithHier_of_lt h hP.to_family)

/-- Every `Σ⁰ₛ` or `Π⁰ₛ` definable predicate is arithmetically definable. -/
lemma arith_of_arithHier (h : 𝔐.Definable (.arithHier Γ s) P) : 𝔐.Definable .arith P :=
  of_family (DefinableFamily.arith_of_arithHier h.to_family)

/-- Every arithmetically definable predicate is `Σ¹ₛ` and `Π¹ₛ` definable. -/
lemma analHier_of_arith (h : 𝔐.Definable .arith P) : 𝔐.Definable (.analHier Γ s) P :=
  of_family (DefinableFamily.analHier_of_arith h.to_family)

/-- Every definable predicate is definable in the class of all formulas. -/
lemma to_all_class (h : 𝔐.Definable c P) : 𝔐.Definable .all P :=
  of_family (DefinableFamily.to_all_class h.to_family)

/-- `Σ⁰ₛ` (resp. `Π⁰ₛ`) definability is closed under conjunction. -/
lemma and (hP : 𝔐.Definable (.arithHier Γ s) P) (hQ : 𝔐.Definable (.arithHier Γ s) Q) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ P v ∧ Q v :=
  of_family (DefinableFamily.and hP.to_family hQ.to_family)

/-- `Σ⁰ₛ` (resp. `Π⁰ₛ`) definability is closed under disjunction. -/
lemma or (hP : 𝔐.Definable (.arithHier Γ s) P) (hQ : 𝔐.Definable (.arithHier Γ s) Q) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ P v ∨ Q v :=
  of_family (DefinableFamily.or hP.to_family hQ.to_family)

/-- Negation turns `Γ⁰ₛ` definability into `Γ.alt⁰ₛ` definability. -/
lemma not (hP : 𝔐.Definable (.arithHier Γ s) P) :
    𝔐.Definable (.arithHier Γ.alt s) fun v ↦ ¬P v :=
  of_family (DefinableFamily.not hP.to_family)

/-- The negation of a `Π⁰ₛ` definable predicate is `Σ⁰ₛ` definable. -/
lemma not_sigma (hP : 𝔐.Definable (𝚷⁰ s) P) : 𝔐.Definable (𝚺⁰ s) fun v ↦ ¬P v :=
  not hP

/-- The negation of a `Σ⁰ₛ` definable predicate is `Π⁰ₛ` definable. -/
lemma not_pi (hP : 𝔐.Definable (𝚺⁰ s) P) : 𝔐.Definable (𝚷⁰ s) fun v ↦ ¬P v :=
  not hP

/-- Negation, with the polarity of the hypothesis written `Γ.alt` and that of the result `Γ`. -/
lemma not_of_alt (hP : 𝔐.Definable (.arithHier Γ.alt s) P) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ¬P v :=
  of_family (DefinableFamily.not_of_alt hP.to_family)

/-- `Γ⁰ₛ` definability is closed under implication whose hypothesis is `Γ.alt⁰ₛ` definable. -/
lemma imp (hP : 𝔐.Definable (.arithHier Γ.alt s) P) (hQ : 𝔐.Definable (.arithHier Γ s) Q) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ P v → Q v :=
  of_family (DefinableFamily.imp hP.to_family hQ.to_family)

/-- If `P` is `Σ⁰ₛ` and `Q` is `Π⁰ₛ` definable, then `P → Q` is `Π⁰ₛ` definable. -/
lemma imp_pi (hP : 𝔐.Definable (𝚺⁰ s) P) (hQ : 𝔐.Definable (𝚷⁰ s) Q) :
    𝔐.Definable (𝚷⁰ s) fun v ↦ P v → Q v :=
  imp (Γ := 𝚷) hP hQ

/-- `Γ⁰ₛ` definability is closed under bounded universal quantification `∀x < f`. -/
lemma ball (hf : TermFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∀ x < f v, P' x v :=
  of_family (DefinableFamily.ball (P' := fun _ x v ↦ P' x v) hf hP.to_family)

/-- `Γ⁰ₛ` definability is closed under bounded existential quantification `∃x < f`. -/
lemma bexs (hf : TermFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∃ x < f v, P' x v :=
  of_family (DefinableFamily.bexs (P' := fun _ x v ↦ P' x v) hf hP.to_family)

/-- `Γ⁰ₛ` definability is closed under `∃x ≤ f`, in models of `PA⁻`. -/
lemma bexs_le [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hf : TermFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∃ x ≤ f v, P' x v :=
  of_family (DefinableFamily.bexs_le (P' := fun _ x v ↦ P' x v) hf hP.to_family)

/-- For `s > 0`, `Σ⁰ₛ` definability is closed under unbounded existential quantification. -/
lemma exs (hs : 0 < s) (hP : 𝔐.Definable (𝚺⁰ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (𝚺⁰ s) fun v ↦ ∃ x, P' x v :=
  of_family (DefinableFamily.exs (P' := fun _ x v ↦ P' x v) hs hP.to_family)

/-- For `s > 0`, `Π⁰ₛ` definability is closed under unbounded universal quantification. -/
lemma all (hs : 0 < s) (hP : 𝔐.Definable (𝚷⁰ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (𝚷⁰ s) fun v ↦ ∀ x, P' x v :=
  of_family (DefinableFamily.all (P' := fun _ x v ↦ P' x v) hs hP.to_family)

/-- For `s > 0`, universal quantification of a `Σ⁰ₛ₋₁` definable predicate is `Π⁰ₛ` definable. -/
lemma all_of_sigma (hs : 0 < s)
    (hP : 𝔐.Definable (𝚺⁰ (s - 1)) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (𝚷⁰ s) fun v ↦ ∀ x, P' x v :=
  of_family (DefinableFamily.all_of_sigma (P' := fun _ x v ↦ P' x v) hs hP.to_family)

/-- Definability is preserved by substituting term functions for the variables. -/
lemma comp {n : ℕ} {R : (Fin n → 𝔐.N) → Prop} (hR : 𝔐.Definable c R)
    {t : Fin n → (Fin k → 𝔐.N) → 𝔐.N} (ht : ∀ i, TermFn (t i)) :
    𝔐.Definable c fun v ↦ R fun i ↦ t i v :=
  of_family (DefinableFamily.comp hR.to_family ht)

/-- Renaming the variables of a definition: `R` read at `v ∘ e` instead of `v`. -/
lemma comp_var {n : ℕ} {R : (Fin n → 𝔐.N) → Prop} (hR : 𝔐.Definable c R) (e : Fin n → Fin k) :
    𝔐.Definable c fun v ↦ R fun i ↦ v (e i) :=
  hR.comp fun i ↦ .var (e i)

end Definable

namespace DeltaDefinable

variable {s k : ℕ} {P : (Fin k → 𝔐.N) → Prop}

/-- Bounded definitions give `Δ⁰ₛ` definitions at every level. -/
lemma of_zero {Γ : Polarity} (h : 𝔐.Definable (.arithHier Γ 0) P) : 𝔐.DeltaDefinable s P :=
  ⟨Definable.arithHier_zero h, Definable.arithHier_zero h⟩

end DeltaDefinable

end Model

/-! ### Support for `rm_definability`

The atomic formulas over term functions are rules of `rm_definability`; its other steps use the
closure lemmas above directly. The two lemmas below prove the hypotheses `∀ i, TermFn (t i)` of
`Definable.comp` when `t` is a vector literal `![t₀, …, tₘ]`, as the tactic builds it when it
substitutes terms into a hypothesis `𝔐.DefinableRel c θ`. -/

attribute [rm_definability]
  Model.Definable.eq Model.Definable.ne Model.Definable.lt Model.Definable.le Model.Definable.mem

namespace Definability

/-- A property holds of every entry of `Matrix.vecCons a f` if it holds of `a` and of every
entry of `f`. -/
theorem forall_vecCons {α : Type u} {p : α → Prop} {n : ℕ} {a : α} {f : Fin n → α} (ha : p a)
    (hf : ∀ i, p (f i)) : ∀ i, p (Matrix.vecCons a f i) :=
  fun i ↦ Fin.cases (motive := fun i ↦ p (Matrix.vecCons a f i)) ha hf i

/-- Every entry of the empty vector has every property. -/
theorem forall_vecEmpty {α : Type u} {p : α → Prop} : ∀ i, p (Matrix.vecEmpty i : α) :=
  fun i ↦ i.elim0

/-- An existential number quantifier commutes with an existential quantifier over a collection
`S`. -/
theorem exs_comm {α β : Type*} (S : Set β) (P : α → β → Prop) :
    (∃ x, ∃ Y ∈ S, P x Y) ↔ ∃ Y ∈ S, ∃ x, P x Y :=
  ⟨fun ⟨x, Y, hY, h⟩ ↦ ⟨Y, hY, x, h⟩, fun ⟨Y, hY, x, h⟩ ↦ ⟨x, Y, hY, h⟩⟩

/-- A universal number quantifier commutes with a universal quantifier over a collection `S`. -/
theorem all_comm {α β : Type*} (S : Set β) (P : α → β → Prop) :
    (∀ x, ∀ Y ∈ S, P x Y) ↔ ∀ Y ∈ S, ∀ x, P x Y :=
  ⟨fun h Y hY x ↦ h x Y hY, fun h x Y hY ↦ h Y hY x⟩

end Definability

end ReverseMath
