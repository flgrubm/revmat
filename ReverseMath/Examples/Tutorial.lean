module

public import ReverseMath

-- The tables below have one row per line, as Markdown requires.
set_option linter.style.longLine false

/-!
# A tour of the library for reverse mathematicians

An introduction for readers who know [Simpson2009] but have not used Lean. Every statement
below is checked by Lean when the file is compiled; each section shows how a textbook statement
is written, and what a reader can reuse in their own proofs. The overview of the library is the
[landing page](##ReverseMath); the declarations below carry source links that show the proofs.
The [worked examples](https://flgrubm.github.io/revmat/examples/) on the library's website treat
several results of this tour in more depth, with the paper proof beside the Lean proof.

## Reading this file

`theorem name (h : P) : Q := proof` states and proves a result: from a hypothesis `h` named for
the statement `P`, it derives `Q`. If the file compiles, the proof is correct, so a reader needs
only the statements; the source link of each theorem shows the proof.

| Lean | meaning |
|---|---|
| `∀ x, P x`, `∃ x, P x`, `x ∈ X` | the quantifiers and membership |
| `fun x ↦ t` | the function `x ↦ t` |
| `⟪i, j⟫` | the pairing function (`π₁`, `π₂` are its projections) |
| `{x \| P x}` | the set of `x` with `P x` |
| `{𝔐 : Model}` | the argument `𝔐`, a structure for `L₂`, is implicit: Lean infers it from the other arguments |
| `[RCA₀ 𝔐]` | the hypothesis that `𝔐` satisfies `RCA₀`; Lean supplies its proof by itself (type class inference), so lemmas about `RCA₀` need no named hypothesis, and a context with `[ACA₀ 𝔐]` also provides `[RCA₀ 𝔐]` |
| `inferInstance` | "let Lean find this proof by type class inference"; it proves `ACA₀ 𝔐 → WKL₀ 𝔐` because the library registers that implication |
| `(hP : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability)` | an argument with a default (an `autoParam`): if the caller gives no proof, Lean runs the tactic `rm_definability` to find one |
| `by tac` | a proof written as a sequence of tactics; `obtain ⟨x, hx⟩ := h` unpacks an `∃`, `exact t` closes the goal with the term `t` |

## The point of view

The library is semantic. A structure for the language `L₂` of second-order arithmetic is a
`Model`: a type of numbers `𝔐.N` with `0, 1, +, ·, <`, and a collection of sets
`𝔐.sets : Set (Set 𝔐.N)`. The sets are Lean sets of numbers, and the model may be nonstandard.
A subsystem such as `RCA₀` is a class of models, written `RCA₀ 𝔐`. The statement `T ⊨ₛ P`
means that the property `P` of models holds in every model of `T`; a non-implication is proved by
exhibiting a model of `T` in which `P` fails.

When `T` and `P` express an `L₂` theory and an `L₂` sentence or scheme, Gödel's completeness
theorem for Henkin semantics (not formalized) turns `T ⊨ₛ P` into provability in `T`; state `P`
in terms with an `L₂` meaning, for instance "bounded" rather than Lean's `Set.Finite`
([`Theories.Basic`](##ReverseMath.Theories.Basic) has the proviso).

## Sections

1. Models and sets: the working context `{𝔐 : Model} [RCA₀ 𝔐]` ("argue in `RCA₀`").
2. Definability: the formula classes of comprehension and induction (`DefinablePred`,
   `rm_definability`), and where the library's classes differ from Simpson's.
3. Proving in `RCA₀` ([Simpson2009], §II.3): `Δ⁰₁` comprehension, `Σ⁰₁` induction, the least
   number principle, bounding, exponentiation.
4. Countermodels and entailments (§VIII.1): `T ⊨ₛ P`, `Z₂ ⊬ P`, `RCA₀ ⊬ ACA`.
5. Functions, recursion and reversals (§II.3, §III.1, §III.7, §IV.4, §VIII.2): primitive
   recursion, `ACA₀` as `RCA₀` plus König's lemma, `RCA₀ ⊬ WKL₀`, `WKL₀ ⊬ ACA₀`.
6. A reversal beside its paper proof (Lemma III.1.3): Simpson's steps next to the Lean steps.
7. Well-orderings and `ATR₀` (§V.1, §V.2): `WO(X)` and the hierarchies `H_θ(X, Y)`.
8. A nonstandard model (§IX.1): `RCA₀ ⊬ Con(𝗜𝚺₁)`, which no ω-model can show.
9. State your own reversal: a template.
-/

@[expose] public section

namespace ReverseMath.Tutorial

open ReverseMath FFL FFL.FirstOrder.Arithmetic

/-! ## 1. Models and sets

On paper, a proof in `RCA₀` starts "argue in `RCA₀`". Here this is the context
`{𝔐 : Model} [RCA₀ 𝔐]`: `𝔐` is an arbitrary model of `RCA₀`, so a number `x : 𝔐.N` may be
nonstandard, and "`X` is a set" is the hypothesis `X ∈ 𝔐.sets`. Quantifiers over numbers range
over `𝔐.N`; "for every set `X`" is `∀ X ∈ 𝔐.sets, …`, and "there is a set `X`" is
`∃ X ∈ 𝔐.sets, …`.

The basic axioms (`𝗣𝗔⁻`) give the usual algebra of `+`, `·`, `<` on `𝔐.N` through Mathlib's
ordered-semiring classes, so lemmas such as `lt_add_one`, `lt_iff_succ_le` and `zero_le` are
available. This section shows only the setting; its theorem is the discreteness of `<`.
-/

section Models

variable {𝔐 : Model} [RCA₀ 𝔐] {X Y : Set 𝔐.N}

/-- The order of `𝔐.N` is discrete: `x < y` implies `x + 1 ≤ y`. -/
theorem order_discrete (x y : 𝔐.N) (h : x < y) : x + 1 ≤ y := lt_iff_succ_le.mp h

end Models

/-! ## 2. Definability

A scheme such as `Σ⁰₁` induction or `Δ⁰₁` comprehension speaks of all formulas of a class *with
parameters*. Here a "formula" is a predicate `P : 𝔐.N → Prop`, and "`P` is `Σ⁰₁`" is the
hypothesis `𝔐.DefinablePred (𝚺⁰ 1) P`: some `Σ⁰₁` formula of `L₂`, whose free number and set
variables are instantiated by elements of `𝔐.N` and members of `𝔐.sets`, defines `P`.
Predicates of several variables are `DefinableRel` (two variables) and `Definable` (any number).
The library's theorems take such hypotheses as `autoParam`s (see the table above), so a proof
rarely mentions them.

The classes are `𝚺⁰ s` and `𝚷⁰ s` (arithmetical hierarchy), `𝚺¹ s` and `𝚷¹ s` (analytical
hierarchy), `.arith` (all arithmetical formulas) and `.all`. `𝔐.DeltaDefinablePred s P` means
that `P` is both `𝚺⁰ s` and `𝚷⁰ s`.

**Where the classes differ from Simpson's.** In [Simpson2009] a `Σ⁰ₙ` formula is a block of
unbounded quantifiers in front of a `Π⁰ₙ₋₁` formula, and bounded quantifiers occur only in the
innermost `Σ⁰₀` part. The library's classes (those of Foundation and of Hájek–Pudlák, the
*generalized* hierarchy) allow bounded quantifiers anywhere, so `∀ x < a, ∃ y, ∀ z, θ` is
`Σ⁰₂`. This changes nothing at level 1: every generalized `Σ⁰₁` formula is `RCA₀`-equivalent to
a strict one ([`RCA0.NormalForm`](##ReverseMath.RCA0.NormalForm)), so `RCA₀` has the same models
as Simpson's. At level `n ≥ 2` the generalized classes are larger over a weak theory: the two
agree when `BΣ⁰ₙ` holds, which `RCA₀` does not prove for `n = 2`. Only principles that use `𝚺⁰ s`
or `𝚷⁰ s` with `s ≥ 2` over a theory below `ACA₀` can be affected, such as the fragments
`IΣ⁰ₙ` and `BΣ⁰ₙ` ([`Theories.Induction`](##ReverseMath.Theories.Induction)); every arithmetical
formula is `Δ⁰₁` in `ACA₀`, so from `ACA₀` on the two hierarchies give the same schemes.
The analytical classes `𝚺¹ s`, `𝚷¹ s` are Simpson's.

The tactic `rm_definability` proves such statements, provided every set parameter is known to be
in `𝔐.sets` (a hypothesis `X ∈ 𝔐.sets` in context). `rm_definability?` also prints the proof
term it found, which helps when a goal fails.
-/

section Definability

variable (𝔐 : Model) (X Y : Set 𝔐.N) (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) (a : 𝔐.N)

include hX in
/-- Bounded quantifiers cost nothing; the one unbounded `∃` makes the predicate `Σ⁰₁`. -/
theorem definable_sigma01_with_bounded_quantifiers :
    𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ ∃ y, ∀ z < a, x + y ∈ X ∧ z ≠ y := by
  rm_definability

include hX hY in
/-- A binary relation that is `Π⁰₂`, with set parameters `X`, `Y` and a number parameter `a`. -/
theorem definable_pi02_relation :
    𝔐.DefinableRel (𝚷⁰ 2) fun x z ↦ ∀ y, ∃ w ≤ z + a, x * y = w ∨ (w ∈ Y ∧ x ∉ X) := by
  rm_definability

include hX in
/-- A predicate that is `Δ⁰₁`: it is both `Σ⁰₁` and `Π⁰₁`, since the quantifier is bounded. -/
theorem deltaDefinable_bounded_quantifier :
    𝔐.DeltaDefinablePred 1 fun x ↦ ∀ y < x, y ∈ X → y + y ∈ X := by
  rm_definability

include hX in
/-- A predicate with three alternating unbounded quantifiers is arithmetical. -/
theorem definable_arith_three_quantifiers :
    𝔐.DefinablePred .arith fun x ↦ ∀ y, ∃ z, ∀ w, x * y + w = z ∨ z ∈ X := by
  rm_definability

end Definability

/-! ## 3. Proving in `RCA₀`

This section proves the first results of [Simpson2009], §II.3, inside an arbitrary model of
`RCA₀`. The results of [`RCA0.Basic`](##ReverseMath.RCA0.Basic) take their definability
hypotheses as trailing default arguments (`autoParam`s) that `rm_definability` fills in, so a
short argument reads like its paper version: the reader sees the statement and the predicate,
not the side condition.
-/

section RCA₀

variable {𝔐 : Model} [RCA₀ 𝔐] {X Y : Set 𝔐.N}

/-- **`Δ⁰₁` comprehension.** The even numbers form a set. The defining formula
`∃ y ≤ x, x = y + y` is `Σ⁰₁`, and `Π⁰₁` as well since the quantifier is bounded. -/
theorem evens_mem : {x : 𝔐.N | ∃ y ≤ x, x = y + y} ∈ 𝔐.sets :=
  RCA₀.setOf_mem

/-- The shift `{x | x + 1 ∈ X}` of a set `X` is a set. The library also has `RCA₀.inter_mem`,
`compl_mem`, `union_mem`, `Iio_mem` and `join_mem` for Boolean operations, initial segments and
joins. -/
theorem shift_mem (hX : X ∈ 𝔐.sets) : {x | x + 1 ∈ X} ∈ 𝔐.sets :=
  RCA₀.setOf_mem

/-- `Δ⁰₁` comprehension as an existence statement (`RCA₀.exists_set`): there is a set `Z` whose
members are exactly the `x ∈ X` such that every `y < x` in `Y` lies in `X`. -/
theorem exists_common_set (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) :
    ∃ Z ∈ 𝔐.sets, ∀ x, x ∈ Z ↔ (x ∈ X ∧ ∀ y < x, y ∈ Y → y ∈ X) :=
  RCA₀.exists_set

/-- **Set induction.** A set containing `0` and closed under successor contains every number.
This is `Σ⁰₁` induction for the formula `x ∈ X`, which is `Δ⁰₀` with the parameter `X`. -/
theorem set_induction (hX : X ∈ 𝔐.sets) (h0 : 0 ∈ X) (hs : ∀ x ∈ X, x + 1 ∈ X) (x : 𝔐.N) :
    x ∈ X :=
  RCA₀.induction (P := (· ∈ X)) h0 hs x

/-- A `Σ⁰₁` induction with an unbounded quantifier. If `X` is nonempty and every element of `X`
has a larger element in `X`, then every number is below some element of `X`. The induction
formula is `∃ y, y ∈ X ∧ x < y`. -/
theorem exists_above (hX : X ∈ 𝔐.sets) (h : ∀ x ∈ X, ∃ y ∈ X, x < y) (hne : ∃ a, a ∈ X) (x : 𝔐.N) :
    ∃ y ∈ X, x < y := by
  obtain ⟨a, ha⟩ := hne
  refine RCA₀.induction (P := fun x ↦ ∃ y, y ∈ X ∧ x < y) ?_ ?_ x
  · obtain ⟨y, hy, hay⟩ := h a ha
    exact ⟨y, hy, lt_of_le_of_lt zero_le hay⟩
  · rintro x ⟨y, hy, hxy⟩
    obtain ⟨z, hz, hyz⟩ := h y hy
    exact ⟨z, hz, lt_of_le_of_lt (lt_iff_succ_le.mp hxy) hyz⟩

/-- **The least number principle for sets.** Every nonempty set `X` has a least element. This is
the `Σ⁰₁` least number principle `LΣ⁰₁` ([Simpson2009], §II.3) applied to `x ∈ X`. -/
theorem exists_least (hX : X ∈ 𝔐.sets) (hne : ∃ a, a ∈ X) : ∃ x ∈ X, ∀ y < x, y ∉ X := by
  obtain ⟨a, ha⟩ := hne
  exact RCA₀.least_number (P := (· ∈ X)) ha

/-- **`Σ⁰₁` bounding** (`BΣ⁰₁`, [Simpson2009], §II.3). If every `x < a` has some `y ∈ X` with
`x ≤ y`, then a single bound `b` serves all `x < a`. The relation `R x y := y ∈ X ∧ x ≤ y` is
`Δ⁰₀` with parameter `X`; once `R` is written out, `RCA₀.bounding` checks its complexity
automatically. -/
theorem bounded_witnesses (hX : X ∈ 𝔐.sets) (a : 𝔐.N) (h : ∀ x < a, ∃ y ∈ X, x ≤ y) :
    ∃ b, ∀ x < a, ∃ y < b, y ∈ X ∧ x ≤ y :=
  RCA₀.bounding (R := fun x y ↦ y ∈ X ∧ x ≤ y) h

/-! ### Using Foundation's `𝗜𝚺₁` library

Foundation is the Lean library of logic and first-order arithmetic on which this library builds.
[`Theories.Induction`](##ReverseMath.Theories.Induction) proves that the first-order part of
every model of `RCA₀` satisfies `𝗜𝚺₁` (the instance `RCA₀.models_ISigma1`). Hence Foundation's
results on exponentiation, coding of sequences and the like apply to `𝔐.N` unchanged, and
`Model.Definable.of_firstOrder` ([`Model.FirstOrder`](##ReverseMath.Model.FirstOrder)) turns
Foundation's definability facts into definability in `𝔐`. This is how `RCA₀` obtains the coding machinery of [Simpson2009], §II.2. (`Pow2 x` says that `x`
is a power of two; `Exp.exp a` is `2 ^ a`, whose existence for every `a` is the totality of
exponentiation.)
-/

/-- **The powers of two form a set** in every model of `RCA₀`. Foundation shows that `Pow2`
is `Δ⁰₀`; `of_firstOrder` transfers this to `Σ⁰₁` and to `Π⁰₁` in `𝔐`, so `Δ⁰₁` comprehension
applies. -/
theorem pow2_mem : {x : 𝔐.N | Pow2 x} ∈ 𝔐.sets :=
  RCA₀.setOf_mem (Model.Definable.of_firstOrder (Γ := 𝚺) (s := 1) inferInstance)
    (Model.Definable.of_firstOrder (Γ := 𝚷) (s := 1) inferInstance)

/-- **The powers of two are unbounded.** The witness is `2 ^ a`, written `Exp.exp a`:
totality of exponentiation is a classical theorem of `𝗜𝚺₁`, taken from Foundation. -/
theorem pow2_unbounded (a : 𝔐.N) : ∃ b, Pow2 b ∧ a < b :=
  ⟨Exp.exp a, (exponential_exp a).range_pow2, lt_exp a⟩

/-- The two results combined: some set of the model is unbounded in `𝔐.N`. -/
theorem exists_unbounded_set : ∃ P ∈ 𝔐.sets, ∀ a : 𝔐.N, ∃ b ∈ P, a < b :=
  ⟨_, pow2_mem, fun a ↦ let ⟨b, hb, hab⟩ := pow2_unbounded a; ⟨b, hb, hab⟩⟩

end RCA₀

/-! ## 4. Countermodels and entailments

`T ⊨ₛ P` is `∀ 𝔐, T 𝔐 → P 𝔐`, for models in `Type` (countable models suffice, by the
Löwenheim–Skolem theorem). `T` and `P` are properties of models: `RCA₀`, `ACA₀`, … are such
properties, and so are principles such as `ACA` (arithmetical comprehension) and `Sigma01CA`
(`Σ⁰₁` comprehension). `Entails.trans` chains consequences, and `Entails.mono` adds a
consequence that holds in every model of `T`. `not_entails_of_model` is the countermodel rule: a
model of `T` in which `P` fails shows `T ⊭ P`.

### A positive entailment
-/

/-- `ACA₀` proves arithmetical comprehension (one direction of `aca₀_iff`). -/
theorem aca₀_entails_aca : ACA₀ ⊨ₛ ACA :=
  fun _ h ↦ h.arith_comprehension

/-- `ACA₀` proves `Σ⁰₁` comprehension, because a `Σ⁰₁` formula is arithmetical. The proof
chains `aca₀_entails_aca` with `Entails.mono`. -/
theorem aca₀_entails_sigma01CA : ACA₀ ⊨ₛ Sigma01CA :=
  aca₀_entails_aca.mono fun _ _ hACA P hP ↦ hACA P (Model.Definable.arith_of_arithHier hP)

/-! Over `RCA₀` the converse holds: `RCA₀.aca_iff_sigma01CA` ([Simpson2009], Lemma III.1.3),
proved in [`Principles.ACA`](##ReverseMath.Principles.ACA) by induction on arithmetical formulas
(section 5). -/

/-! ### A toy separation with `Model.full`

`Model.full` is the ω-model whose sets are all subsets of `ℕ`. It is a model of `Z₂`, hence of
`Pi11CA₀`, `ACA₀` and `RCA₀`, and Lean finds these facts by `inferInstance`. To refute
`Z₂ ⊨ₛ P`, it suffices to show that `P` fails in `Model.full`. For example, `Z₂` does not prove
that every set is finite in Simpson's sense (bounded): `ℕ` is a set of `Model.full` and is
unbounded. The statement uses "bounded" rather than Lean's `Set.Finite`, which has no `L₂`
meaning: in a nonstandard model a bounded set can be infinite in Lean's sense.
-/

/-- `Z₂` does not prove that every set is bounded, since `ℕ` is a set of `Model.full`. -/
theorem not_z₂_entails_bounded : ¬(Z₂ ⊨ₛ fun 𝔐 ↦ ∀ X ∈ 𝔐.sets, ∃ a, ∀ x ∈ X, x < a) :=
  not_entails_of_model Model.full inferInstance fun h ↦
    let ⟨a, ha⟩ := h Set.univ (Set.mem_univ _)
    _root_.lt_irrefl a (ha a (Set.mem_univ _))

/-! ### A real separation: `RCA₀ ⊬ ACA`

The model `Model.REC` is the ω-model of the computable sets, the minimal ω-model of `RCA₀`
([Simpson2009], §VIII.1). It satisfies `RCA₀` (`Model.rec_rca₀`, an instance) but not `ACA₀`
(`Model.not_aca₀_rec`): the halting set is `Σ⁰₁` but not computable. The theorem
`not_rca₀_entails_aca` applies `not_entails_of_model` to it.
-/

/-- `RCA₀` does not prove arithmetical comprehension. -/
theorem rca₀_not_proves_aca : ¬(RCA₀ ⊨ₛ ACA) := not_rca₀_entails_aca

/-- The same statement with the proof written out: `REC` is a model of `RCA₀` but not of
`ACA₀`. -/
theorem rca₀_not_proves_aca_explicit : ¬(RCA₀ ⊨ₛ ACA) :=
  not_entails_of_model Model.REC inferInstance fun h ↦
    Model.not_aca₀_rec ((aca₀_iff _).2 ⟨inferInstance, h⟩)

/-- The separation transfers along implications: if `P` implies `ACA` over `RCA₀`, then `RCA₀`
does not prove `P`. -/
theorem not_rca₀_entails_of_implies_aca (P : Model → Prop) (h : ∀ 𝔐, RCA₀ 𝔐 → P 𝔐 → ACA 𝔐) :
    ¬(RCA₀ ⊨ₛ P) :=
  fun hP ↦ not_rca₀_entails_aca (hP.mono h)

/-! ## 5. Functions, recursion and reversals

In `L₂` a function is a set of pairs ([Simpson2009], §II.3). Here a function of `𝔐` is a Lean
function `f : 𝔐.N → 𝔐.N` whose graph `{⟪n, f n⟫ | n}` is a set of `𝔐`; this is written
`f ∈ 𝔐.funs` ([`RCA0.Functions`](##ReverseMath.RCA0.Functions)). Such functions are applied and
composed as in Lean.
`rm_definability` treats `f x` as a term, at the cost of one quantifier: an atomic formula
mentioning `f` is `Δ⁰₁` rather than bounded. Pairs `⟪x, y⟫` and finite sequences (`Seq s`
says that `s` codes a sequence, `lh s` is its length, `znth s i` its `i`-th entry,
`s ⁀' x` appends `x`) are handled the same way.
-/

section Functions

variable {𝔐 : Model} [RCA₀ 𝔐] {X : Set 𝔐.N} {f g : 𝔐.N → 𝔐.N}

/-- The fixed points `{x | f x = x}` of a function of the model form a set. -/
theorem fixedPoints_mem (hf : f ∈ 𝔐.funs) : {x | f x = x} ∈ 𝔐.sets := RCA₀.setOf_mem

/-- The preimage of a set under a function of the model is a set. -/
theorem preimage_mem (hf : f ∈ 𝔐.funs) (hX : X ∈ 𝔐.sets) : f ⁻¹' X ∈ 𝔐.sets :=
  RCA₀.setOf_mem

/-- Functions of the model are closed under composition: `g ∘ f ∈ 𝔐.funs`. -/
theorem comp_mem_funs (hf : f ∈ 𝔐.funs) (hg : g ∈ 𝔐.funs) : g ∘ f ∈ 𝔐.funs := RCA₀.fun_mem

/-- **Primitive recursion** ([Simpson2009], Theorem II.3.4): every model of `RCA₀` has a factorial
function. The recursion step `(n, y) ↦ (n + 1) * y` is a term, so its definability is checked
automatically. -/
theorem exists_factorial : ∃ f ∈ 𝔐.funs, f 0 = 1 ∧ ∀ n, f (n + 1) = (n + 1) * f n :=
  RCA₀.primrec 1 (g := fun n y ↦ (n + 1) * y)

/-- The values `f 0, …, f (l - 1)` of a function of the model form a finite sequence `s` of
length `l`. -/
theorem exists_seq_of_fun (hf : f ∈ 𝔐.funs) (l : 𝔐.N) :
    ∃ s, Seq s ∧ lh s = l ∧ ∀ i < l, znth s i = f i :=
  RCA₀.exists_seq l

end Functions

/-! ### Arithmetical comprehension

In `ACA₀` every arithmetical predicate is `Δ⁰₁` with parameters (`ACA₀.deltaDefinable`), so the
`RCA₀` toolkit extends to arithmetical predicates: `ACA₀.setOf_mem`, `ACA₀.induction`,
`ACA₀.least_number` and `ACA₀.bounding`, with side conditions again found by
`rm_definability`.
-/

section ACA

variable {𝔐 : Model} [ACA₀ 𝔐] {X : Set 𝔐.N}

/-- In `ACA₀` the projection `{e | ∃ s, ⟪e, s⟫ ∈ X}` of a set of pairs is a set. This is an
instance of `Σ⁰₁` comprehension; in `RCA₀` the projection need not exist. -/
theorem projection_mem (hX : X ∈ 𝔐.sets) : {e | ∃ s, ⟪e, s⟫ ∈ X} ∈ 𝔐.sets := ACA₀.setOf_mem

/-- In `ACA₀` the set of `x` such that `X` has elements above `x + y` for every `y` exists. The
defining formula is `Π⁰₂`. -/
theorem exists_pi02_set (hX : X ∈ 𝔐.sets) : {x | ∀ y, ∃ z, x + y < z ∧ z ∈ X} ∈ 𝔐.sets :=
  ACA₀.setOf_mem

end ACA

/-! ### Reversals

The files in `Principles/` prove equivalences over `RCA₀`, written `P 𝔐 ↔ Q 𝔐` in the context
`[RCA₀ 𝔐]`:

* `RCA₀.aca_iff_sigma01CA`, `RCA₀.aca_iff_rangeInj` ([Simpson2009], Lemma III.1.3,
  [`Principles.ACA`](##ReverseMath.Principles.ACA));
* `RCA₀.kl_iff_aca`, König's lemma ([Simpson2009], Theorem III.7.2,
  [`Principles.KL`](##ReverseMath.Principles.KL));
* `RCA₀.wkl_iff_sigma01Sep`, weak König's lemma and `Σ⁰₁` separation ([Simpson2009], Lemma IV.4.4,
  [`Principles.SigmaSep`](##ReverseMath.Principles.SigmaSep)).

Equivalences compose like any other Lean statements. The files also show how a complete
reversal reads in the library: trees are sets of finite sequences, paths are built with
`RCA₀.primrec`, and every comprehension or induction step names its predicate and lets
`rm_definability` check its complexity. Section 6 works one reversal through in full.
-/

/-- Over `RCA₀`, König's lemma implies `Σ⁰₁` comprehension: the two equivalences above, chained. -/
theorem kl_implies_sigma01CA {𝔐 : Model} [RCA₀ 𝔐] (h : KL 𝔐) : Sigma01CA 𝔐 :=
  RCA₀.aca_iff_sigma01CA.1 (RCA₀.kl_iff_aca.1 h)

/-- `ACA₀` is `RCA₀` together with König's lemma `KL`. -/
theorem aca₀_iff_kl (𝔐 : Model) : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, KL 𝔐 :=
  ⟨fun h ↦ ⟨h.toRCA₀, RCA₀.kl_iff_aca.2 h.arith_comprehension⟩,
    fun ⟨_, h⟩ ↦ (aca₀_iff 𝔐).2 ⟨inferInstance, RCA₀.kl_iff_aca.1 h⟩⟩

/-! ### `RCA₀ ⊊ WKL₀ ⊊ ACA₀`

`REC` fails `Σ⁰₁` separation, because two computably enumerable sets are computably inseparable
(`Model.not_sigma01Sep_rec`). By Simpson's Lemma IV.4.4, `WKL₀` proves `Σ⁰₁` separation, so
`REC` is not a model of `WKL₀`, and `RCA₀` does not prove weak König's lemma. `ACA₀` does prove
it (`ACA₀.wkl`, an instance).

`WKL₀` does not prove `ACA₀` either ([Simpson2009], §VIII.2): some ω-model of `WKL₀` omits the
halting set, which every ω-model of `ACA₀` contains. The model comes from the cone-avoidance
basis theorem of Jockusch and Soare ([JockuschSoare1972],
`Model.exists_isPath_not_mem_deltaClosure`): an infinite binary tree computable from a countable
family `𝓐` of sets has a path `P` such that a set `C` that is not computable from `𝓐` is not
computable from `𝓐` and `P` together. Adding such a path for each tree, one at a time, yields
the model (`Model.exists_wkl₀_not_mem`). "Computable from" means `Δ⁰₁`-definable with
parameters (`Model.deltaClosure`), so no oracle machines occur.
-/

/-- `RCA₀` does not prove weak König's lemma: `REC` is a countermodel. -/
theorem rca₀_not_proves_wkl₀ : ¬(RCA₀ ⊨ₛ WKL₀) := not_rca₀_entails_wkl₀

/-- `ACA₀` proves weak König's lemma (an instance, found by `inferInstance`). -/
theorem aca₀_proves_wkl₀ : ACA₀ ⊨ₛ WKL₀ := fun _ _ ↦ inferInstance

/-- `WKL₀` does not prove arithmetical comprehension ([Simpson2009], §VIII.2). -/
theorem wkl₀_not_proves_aca : ¬(WKL₀ ⊨ₛ ACA) := not_wkl₀_entails_aca

/-- The same statement with the proof written out: the ω-model of `WKL₀` without the halting set
is a countermodel, since every ω-model of `ACA` contains the halting set. -/
theorem wkl₀_not_proves_aca_explicit : ¬(WKL₀ ⊨ₛ ACA) := by
  obtain ⟨𝓢, h𝓢, hK⟩ := Model.exists_wkl₀_not_mem Model.not_computablePred_haltingSet
  exact not_entails_of_model (Model.omega 𝓢) h𝓢 fun h ↦ hK (Model.haltingSet_mem_of_aca h)

/-- `WKL₀` does not prove `ACA₀`. Since `ACA₀` proves `WKL₀`, the system `WKL₀` is strictly
weaker. -/
theorem wkl₀_not_proves_aca₀ : ¬(WKL₀ ⊨ₛ ACA₀) := fun h ↦
  not_wkl₀_entails_aca (h.mono fun _ _ h ↦ h.arith_comprehension)

/-! ## 6. A reversal beside its paper proof

Lemma III.1.3 of [Simpson2009] shows that, over `RCA₀`, arithmetical comprehension is equivalent
to `Σ⁰₁` comprehension and to the existence of the range of every one-to-one function. The step
(range of every injection) ⇒ (`Σ⁰₁` comprehension) is a reversal in miniature. The table sets
the paper argument beside the Lean steps of the theorem below.

| step | on paper | in Lean |
|---|---|---|
| 0 | Assume the range of every one-to-one function exists. Let `φ(n)` be a `Σ⁰₁` formula. | `h : RangeInj 𝔐`, and `P`, `hP : 𝔐.DefinablePred (𝚺⁰ 1) P` |
| 1 | Write `φ(n) ≡ ∃ m, θ(n, m)` with `θ` bounded. By `Δ⁰₁` comprehension the set `Θ = {⟪n, m⟫ ∣ θ(n, m)}` exists. | `RCA₀.sigma01_normalForm₁`, `RCA₀.exists_set_pair` |
| 2 | Define `f(⟪n, m⟫) = 2n + 1` if `m` is the least witness for `n`, and `f(p) = 2p` otherwise. | `RCA₀.fun_mem` turns this definition by cases into a function of the model |
| 3 | `f` is one-to-one: odd and even values differ, and two least witnesses of the same `n` agree. | `hinj`, by cases on the two `if`s |
| 4 | `φ(n)` holds iff `2n + 1` is in the range of `f`. | `key`, using `RCA₀.least_number` for the least witness |
| 5 | The range of `f` exists, so by `Δ⁰₁` comprehension does `{n ∣ 2n + 1 ∈ range f}`, which is `{n ∣ φ(n)}`. | `h f hf hinj`, then `RCA₀.setOf_mem` |

The paper proof leaves steps 2 to 4 to the reader; the Lean proof checks them. What the formal
version adds is also what a reader can skip: every "this is `Δ⁰₁`" in steps 1 and 5 is found by
`rm_definability`. The library states this result as `RCA₀.aca_iff_rangeInj`.
-/

section Reversal

variable {𝔐 : Model} [RCA₀ 𝔐]

/-- **`RangeInj → Σ⁰₁-CA` over `RCA₀`** ([Simpson2009], Lemma III.1.3, (3) → (2)). If the range
of every one-to-one function of the model is a set, then every `Σ⁰₁` predicate defines a set. -/
theorem sigma01CA_of_rangeInj (h : RangeInj 𝔐) : Sigma01CA 𝔐 := by
  intro P hP
  -- Step 1: `P n ↔ ∃ m, ⟪n, m⟫ ∈ Θ` for a set `Θ`.
  obtain ⟨θ, hθ, hPθ⟩ := RCA₀.sigma01_normalForm₁ hP
  obtain ⟨Θ, hΘ, hθΘ⟩ := RCA₀.exists_set_pair hθ
  -- Step 2: the function `f`.
  classical
  obtain ⟨f, hf, hfdef⟩ : ∃ f ∈ 𝔐.funs, ∀ p,
      f p = if p ∈ Θ ∧ ∀ i < π₂ p, ⟪π₁ p, i⟫ ∉ Θ then 2 * π₁ p + 1 else 2 * p :=
    ⟨_, RCA₀.fun_mem, fun _ ↦ rfl⟩
  have hodd (a b : 𝔐.N) : 2 * a + 1 ≠ 2 * b := by
    intro h
    rcases lt_or_ge a b with hab | hab
    · exact (two_mul_add_one_lt_two_mul_of_lt hab).ne h
    · exact (lt_of_le_of_lt (mul_le_mul_left hab) (lt_add_one _)).ne' h
  -- Step 3: `f` is one-to-one.
  have hinj : Function.Injective f := fun p q hpq ↦ by
    rw [hfdef, hfdef] at hpq
    split_ifs at hpq with hp hq hq
    · -- both are least witnesses for the same number
      have h₁ : π₁ p = π₁ q := mul_left_cancel₀ two_ne_zero (add_right_cancel hpq)
      have h₂ : π₂ p = π₂ q := by
        rcases lt_trichotomy (π₂ p) (π₂ q) with hlt | heq | hlt
        · exact absurd (by rw [← h₁, pair_unpair]; exact hp.1) (hq.2 _ hlt)
        · exact heq
        · exact absurd (by rw [h₁, pair_unpair]; exact hq.1) (hp.2 _ hlt)
      rw [← pair_unpair p, ← pair_unpair q, h₁, h₂]
    · exact absurd hpq (hodd _ _)
    · exact absurd hpq.symm (hodd _ _)
    · exact mul_left_cancel₀ two_ne_zero hpq
  -- Step 4: `n` has a witness iff `2n + 1` is a value of `f`.
  have key (n : 𝔐.N) : (∃ m, ⟪n, m⟫ ∈ Θ) ↔ ∃ p, f p = 2 * n + 1 := by
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · obtain ⟨m, hm, hmin⟩ := RCA₀.least_number (P := fun m ↦ ⟪n, m⟫ ∈ Θ) hm
      exact ⟨⟪n, m⟫, by rw [hfdef, ite_eq_left (by simpa using ⟨hm, hmin⟩)]; simp⟩
    · rw [hfdef] at hp
      split_ifs at hp with hc
      · obtain rfl : π₁ p = n := mul_left_cancel₀ two_ne_zero (add_right_cancel hp)
        exact ⟨π₂ p, by rw [pair_unpair]; exact hc.1⟩
      · exact absurd hp.symm (hodd _ _)
  -- Step 5: the set is `{n | 2n + 1 ∈ range f}`; the range of `f` is a set by `h`.
  have hset : {x | P x} = {n | 2 * n + 1 ∈ Set.range f} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_range, hPθ, ← hθΘ, key]
  rw [hset]
  have := h f hf hinj
  exact RCA₀.setOf_mem

end Reversal

/-! ## 7. Well-orderings and arithmetical transfinite recursion

Countable orderings are sets of pairs ([Simpson2009], §V.1,
[`Principles.Ordering`](##ReverseMath.Principles.Ordering)): `⟪i, j⟫ ∈ X`
means `i ≤_X j`, and `Model.OrdLT X i j` means `i <_X j`, that is, `i ≤_X j` and `i ≠ j`.
`Model.LO`, `Model.WF` and `Model.WO` are Simpson's `LO(X)` (linear ordering), `WF(X)`
(no infinite descending sequence among the functions of the model) and `WO(X)` (both).
`RCA₀.exists_minimal` turns well-foundedness into minimal elements of the sets of the model
(for linear orderings the two are equivalent, `RCA₀.wf_iff_exists_minimal`), and hence into
transfinite induction for predicates whose defining sets exist: `Δ⁰₁` predicates
in `RCA₀`, arithmetical predicates in `ACA₀`.
-/

section Orderings

open Model

variable {𝔐 : Model} {X Y : Set 𝔐.N}

/-- Transfinite induction along a well-founded `X` for the `Σ⁰₁` predicate `∃ m, ⟪j, m⟫ ∈ Y`,
in `ACA₀`. -/
theorem transfinite_induction_sigma01 [ACA₀ 𝔐] (hX : X ∈ 𝔐.sets) (hwf : WF X) (hY : Y ∈ 𝔐.sets)
    (h : ∀ j, (∀ i, OrdLT X i j → ∃ m, ⟪i, m⟫ ∈ Y) → ∃ m, ⟪j, m⟫ ∈ Y) (j : 𝔐.N) :
    ∃ m, ⟪j, m⟫ ∈ Y :=
  ACA₀.transfinite_induction hX hwf h j

end Orderings

/-! ### Arithmetical transfinite recursion

`ATR₀` ([Simpson2009], §V.2, [`Principles.ATR`](##ReverseMath.Principles.ATR)) is `ACA₀` plus the
existence of the iteration of an arithmetical operator `θ(n, Z)` along any well-ordering `X`.
The hierarchy `Y` has as its column `j`, for `j` in the field of `X`, the set
`{n | θ(n, Yʲ)}`, where
`Yʲ = Model.colsBelow (OrdLT X) Y j` is the part of `Y` made of the columns `i <_X j`. This is
`Model.IsHierarchy Θ X Y`, Simpson's `H_θ(X, Y)`.

The operator is a Lean function `Θ : Set 𝔐.N → 𝔐.N → Prop`. "`Θ` is arithmetical with
parameters" means that one arithmetical formula with a free set variable defines `Θ Z` for every
set `Z` (`Model.UDefinablePred .arith Θ`, [`Model.DefinableFamily`](##ReverseMath.Model.DefinableFamily)).
`rm_definability` proves this for a `fun Z n ↦ …`, treating `t ∈ Z` as a new atomic formula. It
also uses a hypothesis `hΘ : 𝔐.UDefinablePred .arith Θ` like any other definability hypothesis,
including at sets built from other sets, such as `Yʲ`.
-/

section ATR

open Model

variable {𝔐 : Model} {X A E : Set 𝔐.N}

/-- **`ATR₀` for a concrete operator.** For a set `A`, a relation `E` and a well-ordering `X`, a
hierarchy exists whose column `j` contains `A` and the `E`-successors of the earlier columns.
Along `ω` this is the set of numbers reachable from `A` in at most `j` steps of `E`. -/
theorem exists_hierarchy_concrete [ATR₀ 𝔐] (hX : X ∈ 𝔐.sets) (hwo : WO X) (hA : A ∈ 𝔐.sets)
    (hE : E ∈ 𝔐.sets) :
    ∃ Y ∈ 𝔐.sets, IsHierarchy (fun Z n ↦ n ∈ A ∨ ∃ i m, ⟪i, m⟫ ∈ Z ∧ ⟪m, n⟫ ∈ E) X Y :=
  ATR₀.exists_isHierarchy hX hwo

/-- For an arithmetical operator `Θ` given by a hypothesis, the set of columns `j` at which `Y`
satisfies the hierarchy condition is arithmetical. -/
theorem definable_hierarchy_condition [ACA₀ 𝔐] {Θ : Set 𝔐.N → 𝔐.N → Prop}
    (hΘ : 𝔐.UDefinablePred .arith Θ) {Y : Set 𝔐.N}
    (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) :
    𝔐.DefinablePred .arith fun j ↦
      ∀ n, ⟪j, n⟫ ∈ Y ↔ j ∈ field X ∧ Θ (colsBelow (OrdLT X) Y j) n := by
  rm_definability

/-- The hierarchy is unique. Uniqueness already holds in `ACA₀` (`ACA₀.isHierarchy_unique`), by
arithmetical transfinite induction on the columns. -/
theorem hierarchy_unique [ATR₀ 𝔐] (hX : X ∈ 𝔐.sets) (hwo : WO X) (hA : A ∈ 𝔐.sets)
    (hE : E ∈ 𝔐.sets) :
    ∃! Y, Y ∈ 𝔐.sets ∧ IsHierarchy (fun Z n ↦ n ∈ A ∨ ∃ i m, ⟪i, m⟫ ∈ Z ∧ ⟪m, n⟫ ∈ E) X Y :=
  ATR₀.existsUnique_isHierarchy hX hwo

end ATR

/-- `Π¹₁-CA₀` proves `ATR₀` (`Pi11CA₀.atr`): the hierarchy is defined by a `Σ¹₁` formula, and
its existence follows from `Π¹₁` comprehension. -/
theorem pi11CA₀_proves_atr₀ : Pi11CA₀ ⊨ₛ ATR₀ := fun _ _ ↦ inferInstance

/-- The full ω-model satisfies `ATR₀`: for a really well-founded `X`, the hierarchy is built by
well-founded recursion. -/
theorem atr₀_full : ATR₀ Model.full := inferInstance

/-! ## 8. A nonstandard model

Every countermodel above is an ω-model: its numbers are the standard `ℕ` and only the family of
sets varies. Some separations cannot be shown this way. `Con(𝗜𝚺₁)`, the arithmetical sentence
saying that `𝗜𝚺₁` is consistent, is true in `ℕ`, so every ω-model satisfies it
(`consistent_nat` in
[`NonstandardModel.Incompleteness`](##ReverseMath.NonstandardModel.Incompleteness)). Yet
`RCA₀` does not prove it ([Simpson2009], §IX.1). The countermodel must have nonstandard
numbers: by Gödel's second incompleteness theorem there is a model `M` of `𝗜𝚺₁` in which
`Con(𝗜𝚺₁)` fails, and `Model.ofFirstOrder M`, whose sets are the `Δ₁`-definable subsets of `M`,
satisfies `RCA₀` ([`NonstandardModel.Basic`](##ReverseMath.NonstandardModel.Basic)). Approaches
that only know ω-models, as families of sets of natural numbers, cannot state this result.
-/

/-- Every ω-model satisfies `Con(𝗜𝚺₁)`, because its numbers are `ℕ` and the sentence is true
in `ℕ`. -/
theorem omega_models_con_isigma1 (𝓢 : Set (Set ℕ)) : (Model.omega 𝓢).N↓[ℒₒᵣ] ⊧ conISigma1 :=
  consistent_nat 𝗜𝚺₁

/-- `RCA₀` does not prove the consistency of `𝗜𝚺₁`. -/
theorem rca₀_not_proves_con_isigma1 :
    ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ 𝔐.N↓[ℒₒᵣ] ⊧ conISigma1) :=
  not_rca₀_entails_con_isigma1

/-- The countermodel has a nonstandard element: a number that is not the value of any numeral. -/
theorem exists_nonstandard_countermodel :
    ∃ 𝔐 : Model.{0}, RCA₀ 𝔐 ∧ ¬𝔐.N↓[ℒₒᵣ] ⊧ conISigma1 ∧
      ∃ x : 𝔐.N, ∀ n : ℕ, x ≠ ORingStructure.numeral n :=
  exists_nonstandard_rca₀_not_con

/-! ## 9. State your own reversal

A new reversal has three parts, each a few lines in the library.

1. **The principle** as a property of models: `def P (𝔐 : Model) : Prop := …`, with quantifiers
   over sets written `∀ X ∈ 𝔐.sets, …` and over functions `∀ f ∈ 𝔐.funs, …`.
2. **The reversal**: `theorem p_iff_q [RCA₀ 𝔐] : P 𝔐 ↔ Q 𝔐`, where `Q` is the principle it is
   equivalent to (`ACA`, `WKL 𝔐`, …). The direction towards the weaker side uses the toolkit,
   with `rm_definability` for every comprehension and induction step. A hypothesis of the form
   `Set.range f ∈ 𝔐.sets` in context lets the tactic treat `Set.range f` as a set.
3. **The separation**: `¬(RCA₀ ⊨ₛ P)` follows from `¬(RCA₀ ⊨ₛ ACA)` and the reversal. A
   principle that needs `RCA₀` to be stated, such as `RangeAll` (which uses the functions of the
   model), is packaged as `fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, P 𝔐`.

Below, the principle "the range of every function exists" (not only of injections) is
equivalent to `ACA`, and hence not provable in `RCA₀`.
-/

/-- The range of every function of the model is a set. -/
def RangeAll (𝔐 : Model) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop := ∀ f ∈ 𝔐.funs, Set.range f ∈ 𝔐.sets

/-- Over `RCA₀`, the range of every function exists iff arithmetical comprehension holds. -/
theorem rangeAll_iff_aca {𝔐 : Model} [RCA₀ 𝔐] : RangeAll 𝔐 ↔ ACA 𝔐 :=
  ⟨fun h ↦ RCA₀.aca_iff_rangeInj.2 fun f hf _ ↦ h f hf,
    fun h f hf ↦ h (fun x ↦ ∃ m, f m = x) (by rm_definability)⟩

/-- `RCA₀` does not prove that the range of every function exists. -/
theorem rca₀_not_proves_rangeAll : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RangeAll 𝔐) :=
  not_rca₀_entails_of_implies_aca _ fun _ _ ⟨_, h⟩ ↦ rangeAll_iff_aca.1 h

end ReverseMath.Tutorial
