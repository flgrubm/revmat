module

public import ReverseMath

/-!
# A tour of the library for reverse mathematicians

This file is a worked introduction for readers who know Simpson's *Subsystems of Second Order
Arithmetic* but not this library. It compiles, so every statement below is checked.

The point of view is semantic. A structure for the language `L₂` of second-order arithmetic is a
`Model`: a type of numbers `𝔐.N` (with `0, 1, +, ·, <`) and a collection of sets
`𝔐.sets : Set (Set 𝔐.N)`. The sets are honest Lean sets of numbers, and a model may be
nonstandard. A subsystem such as `RCA₀` is a typeclass `RCA₀ 𝔐` on models; the statement
`T ⊨ₛ P` means that `P` holds in every model of `T`. When `T` and `P` express an `L₂` theory and
an `L₂` sentence or scheme, the completeness theorem for Henkin semantics (not formalized here)
makes this provability in `T`; so state `P` in terms with an `L₂` meaning (e.g. "bounded" rather
than Lean's `Set.Finite`). Non-implications are proved by exhibiting a countermodel.

Sections:

1. Models and sets: "working in `RCA₀`".
2. Definability: side conditions of comprehension and induction.
3. Proving in `RCA₀`: induction, least number principle, bounding, `Δ⁰₁` comprehension,
   and Foundation's `𝗜𝚺₁` library.
4. Countermodels and entailments.
-/

@[expose] public section

namespace ReverseMath.Tutorial

open ReverseMath FFL FFL.FirstOrder.Arithmetic

/-! ## 1. Models and sets

On paper one says "we argue in `RCA₀`". Here this is the context
`{𝔐 : Model} [RCA₀ 𝔐]`: `𝔐` is an arbitrary model of `RCA₀`, so a number `x : 𝔐.N` may be
nonstandard, and "`X` is a set" is the hypothesis `X ∈ 𝔐.sets`. Quantifiers over numbers range
over `𝔐.N`; set quantifiers must be restricted to `𝔐.sets` by hand.

The basic axioms (`𝗣𝗔⁻`) give the usual algebra of `+`, `·`, `<` on `𝔐.N` through Mathlib's
ordered-semiring classes, so lemmas such as `lt_add_one`, `lt_iff_succ_le` and `zero_le`
are available.
-/

section Models

variable {𝔐 : Model} [RCA₀ 𝔐] {X Y : Set 𝔐.N}

/-- Numbers are those of the model, `0 < 1`, and `<` is discretely ordered. -/
example (x y : 𝔐.N) (h : x < y) : x + 1 ≤ y := lt_iff_succ_le.mp h

end Models

/-! ## 2. Definability

A scheme of Simpson's, say `Σ⁰₁` induction, speaks of all `Σ⁰₁` formulas *with parameters*. Here a
"formula" is a predicate `P : 𝔐.N → Prop`, and the hypothesis is
`𝔐.DefinablePred (𝚺⁰ 1) P`: some `Σ⁰₁` formula of `L₂`, whose free number and set variables are
instantiated by elements of `𝔐.N` and members of `𝔐.sets`, defines `P`. Predicates of several
variables are `DefinableRel` and `Definable`. The classes are `𝚺⁰ s`, `𝚷⁰ s` (arithmetical
hierarchy), `𝚺¹ s`, `𝚷¹ s` (analytical), `.arith` and `.all`; `𝔐.DeltaDefinablePred s P` means
both `𝚺⁰ s` and `𝚷⁰ s`.

The tactic `rm_definability` proves such statements, as long as every set parameter is known
to be in `𝔐.sets` (a hypothesis `X ∈ 𝔐.sets` in context). `rm_definability?` additionally
prints the term it found, which is useful when a goal fails.
-/

section Definability

variable (𝔐 : Model) (X Y : Set 𝔐.N) (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) (a : 𝔐.N)

include hX in
/-- Bounded quantifiers are free; the unbounded `∃` gives `Σ⁰₁`. -/
example : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ ∃ y, ∀ z < a, x + y ∈ X ∧ z ≠ y := by
  rm_definability

include hX hY in
/-- A relation: `Π⁰₂`, with set parameters `X`, `Y` and a number parameter `a`. -/
example : 𝔐.DefinableRel (𝚷⁰ 2) fun x z ↦ ∀ y, ∃ w ≤ z + a, x * y = w ∨ (w ∈ Y ∧ x ∉ X) := by
  rm_definability

include hX in
/-- `Δ⁰₁`: both `Σ⁰₁` and `Π⁰₁`, since the quantifier is bounded. -/
example : 𝔐.DeltaDefinablePred 1 fun x ↦ ∀ y < x, y ∈ X → y + y ∈ X := by
  rm_definability

include hX in
/-- Arbitrarily many alternations: arithmetical. -/
example : 𝔐.DefinablePred .arith fun x ↦ ∀ y, ∃ z, ∀ w, x * y + w = z ∨ z ∈ X := by
  rm_definability

end Definability

/-! ## 3. Proving in `RCA₀`

Each result of `ReverseMath/RCA0/Basic.lean` has its definability hypotheses as trailing
`autoParam`s, so on paper-sized arguments they are invisible: `rm_definability` fills them in.
-/

section RCA₀

variable {𝔐 : Model} [RCA₀ 𝔐] {X Y : Set 𝔐.N}

/-- **`Δ⁰₁` comprehension.** The even numbers form a set: `x` is even iff `∃ y ≤ x, x = y + y`
(`Σ⁰₁` and, the quantifier being bounded, `Π⁰₁`). -/
theorem evens_mem : {x : 𝔐.N | ∃ y ≤ x, x = y + y} ∈ 𝔐.sets :=
  RCA₀.setOf_mem

/-- The set `{x | x + 1 ∈ X}` (the shift of `X`) exists. Compare `RCA₀.inter_mem`, `compl_mem`,
`union_mem`, `Iio_mem`, `join_mem` for the Boolean operations, initial segments and joins. -/
theorem shift_mem (hX : X ∈ 𝔐.sets) : {x | x + 1 ∈ X} ∈ 𝔐.sets :=
  RCA₀.setOf_mem

/-- A set built by `Δ⁰₁` comprehension and then characterised, via `exists_set`. -/
theorem exists_common_set (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) :
    ∃ Z ∈ 𝔐.sets, ∀ x, x ∈ Z ↔ (x ∈ X ∧ ∀ y < x, y ∈ Y → y ∈ X) :=
  RCA₀.exists_set

/-- **Set induction**, a proof by `Σ⁰₁` induction: a set containing `0` and closed under
successor contains everything. Here the formula is `x ∈ X`, which is `Δ⁰₀` with parameter `X`. -/
theorem set_induction (hX : X ∈ 𝔐.sets) (h0 : 0 ∈ X) (hs : ∀ x ∈ X, x + 1 ∈ X) (x : 𝔐.N) :
    x ∈ X :=
  RCA₀.induction (P := (· ∈ X)) h0 hs x

/-- A genuinely `Σ⁰₁` induction, with a quantifier: if every `x` of `X` has a larger element of
`X`, then every number is below some element of `X`, provided `X` is nonempty. -/
theorem exists_above (hX : X ∈ 𝔐.sets) (h : ∀ x ∈ X, ∃ y ∈ X, x < y) (hne : ∃ a, a ∈ X) (x : 𝔐.N) :
    ∃ y ∈ X, x < y := by
  obtain ⟨a, ha⟩ := hne
  refine RCA₀.induction (P := fun x ↦ ∃ y, y ∈ X ∧ x < y) ?_ ?_ x
  · obtain ⟨y, hy, hay⟩ := h a ha
    exact ⟨y, hy, lt_of_le_of_lt zero_le hay⟩
  · rintro x ⟨y, hy, hxy⟩
    obtain ⟨z, hz, hyz⟩ := h y hy
    exact ⟨z, hz, lt_of_le_of_lt (lt_iff_succ_le.mp hxy) hyz⟩

/-- **The least number principle** for a nonempty set of the model. On paper: `RCA₀` proves
that every nonempty set has a least element (this is `Σ⁰₁`-LNP applied to `x ∈ X`). -/
theorem exists_least (hX : X ∈ 𝔐.sets) (hne : ∃ a, a ∈ X) : ∃ x ∈ X, ∀ y < x, y ∉ X := by
  obtain ⟨a, ha⟩ := hne
  exact RCA₀.least_number (P := (· ∈ X)) ha

/-- **`Σ⁰₁` bounding** (`BΣ⁰₁`). If every `x < a` has an element `y ∈ X` above it, then one
bound works for all `x < a` simultaneously. Here `R x y := y ∈ X ∧ x ≤ y` is `Σ⁰₁` (the relation
is actually `Δ⁰₀`), and `bounding` finds it automatically once `R` is spelled out. -/
theorem bounded_witnesses (hX : X ∈ 𝔐.sets) (a : 𝔐.N) (h : ∀ x < a, ∃ y ∈ X, x ≤ y) :
    ∃ b, ∀ x < a, ∃ y < b, y ∈ X ∧ x ≤ y :=
  RCA₀.bounding (R := fun x y ↦ y ∈ X ∧ x ≤ y) h

/-! ### Using Foundation's `𝗜𝚺₁` library

`ReverseMath/Model/FirstOrder.lean` proves that the first-order part of every model of `RCA₀`
satisfies `𝗜𝚺₁` (the instance `RCA₀.models_ISigma1`). Therefore Foundation's library on
exponentiation, coding of sequences, etc. applies verbatim to `𝔐.N`, and
`Model.Definable.of_firstOrder` turns Foundation's definability facts into definability in `𝔐`.
This is how `RCA₀` proves that the first-order coding machinery exists.
-/

/-- **Powers of two form a set** in any model of `RCA₀`. The predicate `Pow2` is `Δ⁰₀` by
Foundation, which `of_firstOrder` transfers at both levels `Σ⁰₁`, `Π⁰₁`, so `Δ⁰₁`
comprehension applies. -/
theorem pow2_mem : {x : 𝔐.N | Pow2 x} ∈ 𝔐.sets :=
  RCA₀.setOf_mem (Model.Definable.of_firstOrder (Γ := 𝚺) (s := 1) inferInstance)
    (Model.Definable.of_firstOrder (Γ := 𝚷) (s := 1) inferInstance)

/-- **The powers of two are unbounded.** This uses `Exp.exp` and its properties from Foundation
(totality of exponentiation is the classical `𝗜𝚺₁` theorem), at `𝔐.N`. -/
theorem pow2_unbounded (a : 𝔐.N) : ∃ b, Pow2 b ∧ a < b :=
  ⟨Exp.exp a, (exponential_exp a).range_pow2, lt_exp a⟩

/-- Combining the two: the set of powers of two is a set that is unbounded in the model. -/
example : ∃ P ∈ 𝔐.sets, ∀ a : 𝔐.N, ∃ b ∈ P, a < b :=
  ⟨_, pow2_mem, fun a ↦ let ⟨b, hb, hab⟩ := pow2_unbounded a; ⟨b, hb, hab⟩⟩

end RCA₀

/-! ## 4. Countermodels and entailments

`T ⊨ₛ P` is `∀ 𝔐, T 𝔐 → P 𝔐` for models in `Type`. Here `T` and `P` are properties of models;
`RCA₀`, `ACA₀`, … are such properties, and principles such as `ACA` (arithmetical comprehension),
`Sigma01CA` are defined as properties too. `Entails.trans` chains consequences, and
`not_entails_of_model` is the countermodel rule: a model of `T` where `P` fails shows `T ⊭ P`.

### A positive entailment
-/

/-- `ACA₀` proves `ACA`: part of `aca₀_iff`. -/
theorem aca₀_entails_aca : ACA₀ ⊨ₛ ACA :=
  fun _ h ↦ h.arith_comprehension

/-- `ACA₀` proves `Σ⁰₁` comprehension: a `Σ⁰₁` formula is arithmetical. Obtained by chaining
`aca₀_entails_aca` with `Entails.trans`. -/
theorem aca₀_entails_sigma01CA : ACA₀ ⊨ₛ Sigma01CA :=
  aca₀_entails_aca.trans fun _ _ hACA P hP ↦ hACA P (Model.Definable.arith_of_arithHier hP)

/-! The converse over `RCA₀`, `RCA₀ ⊨ₛ fun 𝔐 ↦ Sigma01CA 𝔐 → ACA 𝔐` (Simpson, Lemma III.1.3),
needs a genuine induction on the number of quantifiers and is not in the library yet. -/

/-! ### A toy separation with `Model.full`

`Model.full` is the ω-model whose sets are all subsets of `ℕ`; it is a model of `Z₂` (hence of
`Pi11CA₀`, `ACA₀`, `RCA₀`) by `inferInstance`. To refute `Z₂ ⊨ₛ P` it suffices to show `P`
fails there. For instance `Z₂` does not prove that every set is finite, in Simpson's sense
of bounded. (Lean's `Set.Finite` would also give a true theorem, but not one about `L₂`: in a
nonstandard model, a bounded set can be infinite in Lean's sense.)
-/

/-- `Z₂` does not prove that every set is bounded: `ℕ ∈ Model.full.sets`. -/
theorem not_z₂_entails_bounded : ¬(Z₂ ⊨ₛ fun 𝔐 ↦ ∀ X ∈ 𝔐.sets, ∃ a, ∀ x ∈ X, x < a) :=
  not_entails_of_model Model.full inferInstance fun h ↦
    let ⟨a, ha⟩ := h Set.univ (Set.mem_univ _)
    _root_.lt_irrefl a (ha a (Set.mem_univ _))

/-! ### A real separation: `RCA₀ ⊬ ACA`

The model `Model.REC` is the ω-model of the computable sets. It satisfies `RCA₀`
(`Model.rec_rca₀`, an instance), but not `ACA₀` (`Model.not_aca₀_rec`, since the halting set is
arithmetical but not computable). The theorem `not_rca₀_entails_aca` is the one-line
application of `not_entails_of_model` to it.
-/

/-- `RCA₀` does not prove arithmetical comprehension. -/
example : ¬(RCA₀ ⊨ₛ ACA) := not_rca₀_entails_aca

/-- The same statement, unfolded: this is how the proof goes. -/
example : ¬(RCA₀ ⊨ₛ ACA) :=
  not_entails_of_model Model.REC inferInstance fun h ↦
    Model.not_aca₀_rec ((aca₀_iff _).2 ⟨inferInstance, h⟩)

/-- Via `Entails.trans` the separation propagates: `RCA₀ ⊭ P` whenever `P` implies `ACA` over
`RCA₀`. For instance, `ACA₀`'s defining principle. -/
example (P : Model → Prop) (h : ∀ 𝔐, RCA₀ 𝔐 → P 𝔐 → ACA 𝔐) : ¬(RCA₀ ⊨ₛ P) :=
  fun hP ↦ not_rca₀_entails_aca (hP.trans h)

end ReverseMath.Tutorial
