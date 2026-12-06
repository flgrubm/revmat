module

public import ReverseMath.Model.Definable
public import ReverseMath.Meta.Definability

/-!
# Subsystems of second-order arithmetic

The axiom schemes of second-order arithmetic, stated semantically for a model `𝔐` with
parameters ([Simpson2009], §I.2, §I.7), and the subsystems as typeclasses on models:

| class | axioms |
|---|---|
| [`RCA₀ 𝔐`](##ReverseMath.RCA₀) | basic axioms, `Σ⁰₁` induction, `Δ⁰₁` comprehension |
| [`ACA₀ 𝔐`](##ReverseMath.ACA₀) | `RCA₀` + arithmetical comprehension |
| [`Pi11CA₀ 𝔐`](##ReverseMath.Pi11CA₀) | `ACA₀` + `Π¹₁` comprehension |
| [`Z₂ 𝔐`](##ReverseMath.Z₂) | `ACA₀` + comprehension for all formulas |

`RCA₀`, [`RCA₀*`](##ReverseMath.RCA₀Star) and Simpson's strict
[`StrictRCA₀`](##ReverseMath.StrictRCA₀) share their basic axioms, Foundation's `𝗣𝗔⁻`, by
design. They differ in the induction scheme (`Σ⁰₁`; `Σ⁰₀` with exponentiation; strict `Σ⁰₁`) and
in the formula classes of `Δ⁰₁` comprehension.

`WKL₀` and `ATR₀` need codings of trees and well-orderings and are defined with them, in
[`Principles.WKL`](##ReverseMath.Principles.WKL) and
[`Principles.ATR`](##ReverseMath.Principles.ATR).

## Main definitions

* `Model.InductionScheme c`, `Model.BoundingScheme c`, `Model.LeastNumberScheme c`,
  `Model.ComprehensionScheme c`, `Model.DeltaComprehensionScheme s`: the schemes for a class `c`
  of formulas, with parameters.
* `RCA₀`, `ACA₀`, `Pi11CA₀`, `Z₂`: the subsystems.
* `ACA`, `Sigma01CA`: arithmetical and `Σ⁰₁` comprehension as principles (properties of models).
  `ACA 𝔐` is the scheme `𝔐.ComprehensionScheme .arith`, the axiom of `ACA₀` over `RCA₀`
  (`aca₀_iff`).
* `Entails T P` (notation `T ⊨ₛ P`): every model of `T` has the property `P`.

## Main results

* `Model.DeltaComprehensionScheme.setOf_mem` and the closure of `𝔐.sets` under `∅`, complement,
  `∩`, `∪`, `\`, initial segments and singletons, from `Δ⁰₁` comprehension.
* `Entails.trans`, `Entails.mono`, `not_entails_of_entails`, `not_entails_of_model`: reasoning
  with `⊨ₛ`.

## Semantic consequence

`T ⊨ₛ P` (`Entails`) says that the property `P` of models holds in every model of `T`. When `T`
and `P` are the meanings of an `L₂` theory and an `L₂` sentence or scheme, this is semantic
consequence in Henkin semantics, which is provability in `T` by the completeness theorem for
(two-sorted) first-order logic; neither the translation nor completeness is formalized.
Nothing enforces that `P` is of this form: `P` may use notions of the metatheory with no `L₂`
meaning, such as Lean's `Set.Finite`, which in a nonstandard model differs from the "finite" of
[Simpson2009] (bounded). Models are taken in `Type`: by the downward Löwenheim–Skolem theorem,
countable models suffice. Countermodels need none of this: `¬(T ⊨ₛ P)` exhibits a structure.

## Design notes

* The basic axioms are Foundation's `𝗣𝗔⁻` (discretely ordered commutative semirings with least
  element) rather than the list of [Simpson2009]; over `Σ⁰₁` induction the two are equivalent,
  and `𝗣𝗔⁻` comes with Foundation's algebraic library.
* `ACA₀` and `Pi11CA₀` extend `RCA₀` rather than adding only the set-induction axiom, as
  [Simpson2009] does; with the stronger comprehension the resulting classes of models coincide.

## See also

* [`Theories.Induction`](##ReverseMath.Theories.Induction): fragments of induction and bounding,
  and the relations between the schemes.
* [`RCA0.Basic`](##ReverseMath.RCA0.Basic): working inside a model of `RCA₀`.
* [`Model.Definable`](##ReverseMath.Model.Definable): the side condition of every scheme.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## The schemes -/

namespace Model

variable (𝔐 : Model.{u})

/-- Induction for all formulas of class `c`, with parameters. -/
def InductionScheme (c : FormulaClass) : Prop :=
  ∀ P : 𝔐.N → Prop, 𝔐.DefinablePred c P → P 0 → (∀ x, P x → P (x + 1)) → ∀ x, P x

/-- Bounding (collection) for all relations of class `c`, with parameters: if `R` is total on
`[0, a)`, the witnesses are bounded. -/
def BoundingScheme (c : FormulaClass) : Prop :=
  ∀ R : 𝔐.N → 𝔐.N → Prop, 𝔐.DefinableRel c R →
    ∀ a, (∀ x < a, ∃ y, R x y) → ∃ b, ∀ x < a, ∃ y < b, R x y

/-- The least number principle for all formulas of class `c`, with parameters. -/
def LeastNumberScheme (c : FormulaClass) : Prop :=
  ∀ P : 𝔐.N → Prop, 𝔐.DefinablePred c P → (∃ x, P x) → ∃ x, P x ∧ ∀ y < x, ¬P y

/-- Comprehension for all formulas of class `c`, with parameters: every set they define is in
the model. -/
def ComprehensionScheme (c : FormulaClass) : Prop :=
  ∀ P : 𝔐.N → Prop, 𝔐.DefinablePred c P → {x | P x} ∈ 𝔐.sets

/-- `Δ⁰ₛ` comprehension: a set defined both by a `Σ⁰ₛ` and by a `Π⁰ₛ` formula with parameters is
in the model. -/
def DeltaComprehensionScheme (s : ℕ) : Prop :=
  ∀ P : 𝔐.N → Prop, 𝔐.DefinablePred (𝚺⁰ s) P → 𝔐.DefinablePred (𝚷⁰ s) P → {x | P x} ∈ 𝔐.sets

namespace DeltaComprehensionScheme

variable {𝔐}

/-- `Δ⁰₁` comprehension with the side conditions found by
[`rm_definability`](##ReverseMath.Meta.Definability). -/
theorem setOf_mem (h : 𝔐.DeltaComprehensionScheme 1) {P : 𝔐.N → Prop}
    (hσ : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability)
    (hπ : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : {x | P x} ∈ 𝔐.sets :=
  h P hσ hπ

/-- `Δ⁰₁` comprehension, as an existence statement. -/
theorem exists_set (h : 𝔐.DeltaComprehensionScheme 1) {P : 𝔐.N → Prop}
    (hσ : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability)
    (hπ : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) :
    ∃ X ∈ 𝔐.sets, ∀ x, x ∈ X ↔ P x :=
  ⟨{x | P x}, h.setOf_mem hσ hπ, fun _ ↦ Iff.rfl⟩

section Closure

variable (h : 𝔐.DeltaComprehensionScheme 1) {X Y : Set 𝔐.N}

include h

/-- `∅` is a set of the model. -/
lemma empty_mem : (∅ : Set 𝔐.N) ∈ 𝔐.sets := by
  have : (∅ : Set 𝔐.N) = {_x | False} := by ext; simp
  rw [this]; exact h.setOf_mem

/-- The universe `ℕ` of the model is a set of the model. -/
lemma univ_mem : (Set.univ : Set 𝔐.N) ∈ 𝔐.sets := by
  have : (Set.univ : Set 𝔐.N) = {_x | True} := by ext; simp
  rw [this]; exact h.setOf_mem

/-- Sets of the model are closed under complement. -/
lemma compl_mem (hX : X ∈ 𝔐.sets) : Xᶜ ∈ 𝔐.sets := by
  have : Xᶜ = {x | x ∉ X} := rfl
  rw [this]; exact h.setOf_mem

/-- Sets of the model are closed under intersection. -/
lemma inter_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X ∩ Y ∈ 𝔐.sets := by
  have : X ∩ Y = {x | x ∈ X ∧ x ∈ Y} := rfl
  rw [this]; exact h.setOf_mem

/-- Sets of the model are closed under union. -/
lemma union_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X ∪ Y ∈ 𝔐.sets := by
  have : X ∪ Y = {x | x ∈ X ∨ x ∈ Y} := rfl
  rw [this]; exact h.setOf_mem

/-- Sets of the model are closed under difference. -/
lemma diff_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X \ Y ∈ 𝔐.sets := by
  have : X \ Y = {x | x ∈ X ∧ x ∉ Y} := rfl
  rw [this]; exact h.setOf_mem

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] in
/-- Every initial segment `{x | x < a}` is a set of the model. -/
lemma Iio_mem (a : 𝔐.N) : Set.Iio a ∈ 𝔐.sets := by
  have : Set.Iio a = {x | x < a} := rfl
  rw [this]; exact h.setOf_mem

/-- Every singleton `{a}` is a set of the model. -/
lemma singleton_mem (a : 𝔐.N) : ({a} : Set 𝔐.N) ∈ 𝔐.sets := by
  have : ({a} : Set 𝔐.N) = {x | x = a} := rfl
  rw [this]; exact h.setOf_mem

end Closure

end DeltaComprehensionScheme

end Model

/-! ## The subsystems -/

/-- `𝔐` is a model of `RCA₀`: basic axioms, `Σ⁰₁` induction and `Δ⁰₁` comprehension. -/
class RCA₀ (𝔐 : Model.{u}) : Prop where
  /-- The first-order part satisfies the basic axioms `𝗣𝗔⁻`. -/
  basic : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻
  /-- `Σ⁰₁` induction. -/
  sigma01_induction : 𝔐.InductionScheme (𝚺⁰ 1)
  /-- `Δ⁰₁` comprehension. -/
  delta01_comprehension : 𝔐.DeltaComprehensionScheme 1

/-- `𝔐` is a model of `ACA₀`: `RCA₀` and arithmetical comprehension. -/
class ACA₀ (𝔐 : Model.{u}) : Prop extends RCA₀ 𝔐 where
  /-- Comprehension for arithmetical formulas. -/
  arith_comprehension : 𝔐.ComprehensionScheme .arith

/-- `𝔐` is a model of `Π¹₁-CA₀`: `ACA₀` and `Π¹₁` comprehension. -/
class Pi11CA₀ (𝔐 : Model.{u}) : Prop extends ACA₀ 𝔐 where
  /-- Comprehension for `Π¹₁` formulas. -/
  pi11_comprehension : 𝔐.ComprehensionScheme (𝚷¹ 1)

/-- `𝔐` is a model of `Z₂`: comprehension for all formulas. -/
class Z₂ (𝔐 : Model.{u}) : Prop extends ACA₀ 𝔐 where
  /-- Comprehension for all formulas of `L₂`. -/
  full_comprehension : 𝔐.ComprehensionScheme .all

/-- The first-order part of a model of `RCA₀` satisfies the basic axioms `𝗣𝗔⁻`. -/
instance (𝔐 : Model.{u}) [RCA₀ 𝔐] : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := RCA₀.basic

/-- `Z₂` implies `Π¹₁-CA₀`: `Π¹₁` formulas are among all formulas. -/
instance (𝔐 : Model.{u}) [Z₂ 𝔐] : Pi11CA₀ 𝔐 where
  pi11_comprehension P hP := Z₂.full_comprehension P (Model.Definable.to_all_class hP)

/-! ### Principles and semantic consequence -/

/-- Arithmetical comprehension, as a principle (a property of models). -/
def ACA (𝔐 : Model.{u}) : Prop := 𝔐.ComprehensionScheme .arith

/-- `Σ⁰₁` comprehension. -/
def Sigma01CA (𝔐 : Model.{u}) : Prop := 𝔐.ComprehensionScheme (𝚺⁰ 1)

/-- `ACA₀` is `RCA₀` plus the arithmetical comprehension principle `ACA`. -/
lemma aca₀_iff (𝔐 : Model.{u}) : ACA₀ 𝔐 ↔ RCA₀ 𝔐 ∧ ACA 𝔐 :=
  ⟨fun h ↦ ⟨h.toRCA₀, h.arith_comprehension⟩, fun ⟨h₁, h₂⟩ ↦ { h₁ with arith_comprehension := h₂ }⟩

/-- `T ⊨ₛ P`: the property `P` holds in every model of `T`. -/
def Entails (T P : Model.{0} → Prop) : Prop := ∀ 𝔐, T 𝔐 → P 𝔐

@[inherit_doc] infix:40 " ⊨ₛ " => Entails

/-- Transitivity of `⊨ₛ`: if `T` proves `P` and `P` proves `Q`, then `T` proves `Q`. -/
lemma Entails.trans {T P Q : Model.{0} → Prop} (h₁ : T ⊨ₛ P) (h₂ : P ⊨ₛ Q) : T ⊨ₛ Q :=
  fun 𝔐 h ↦ h₂ 𝔐 (h₁ 𝔐 h)

/-- If `T` proves `P` and `P` implies `Q` in every model of `T`, then `T` proves `Q`. -/
lemma Entails.mono {T P Q : Model.{0} → Prop} (h₁ : T ⊨ₛ P) (h₂ : ∀ 𝔐, T 𝔐 → P 𝔐 → Q 𝔐) :
    T ⊨ₛ Q := fun 𝔐 h ↦ h₂ 𝔐 h (h₁ 𝔐 h)

/-- **Transfer of non-provability.** If `T` does not prove `P`, `T` proves `T'`, and `Q` proves
`P`, then `T'` does not prove `Q`: otherwise `T` would prove `T'`, hence `Q`, hence `P`. -/
lemma not_entails_of_entails {T T' P Q : Model.{0} → Prop} (hn : ¬(T ⊨ₛ P)) (hT : T ⊨ₛ T')
    (hQ : Q ⊨ₛ P) : ¬(T' ⊨ₛ Q) :=
  fun h ↦ hn ((hT.trans h).trans hQ)

/-- A countermodel refutes semantic consequence. -/
lemma not_entails_of_model {T P : Model.{0} → Prop} (𝔐 : Model.{0}) (hT : T 𝔐) (hP : ¬P 𝔐) :
    ¬(T ⊨ₛ P) := fun h ↦ hP (h 𝔐 hT)

end ReverseMath
