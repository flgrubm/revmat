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
5. Functions, primitive recursion, and reversals: the classical equivalences of Simpson's
   Chapters III and IV, `RCA₀ ⊬ WKL` and `WKL₀ ⊬ ACA`.
6. Well-orderings and arithmetical transfinite recursion: `ATR₀`, with operators `θ(n, Z)`
   written as Lean functions.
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

/-! The converse holds over `RCA₀`: `RCA₀.aca_iff_sigma01CA` (Simpson, Lemma III.1.3), proved
in `Principles/ACA.lean` by induction on arithmetical formulas; see section 5. -/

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

/-! ## 5. Functions, recursion and reversals

In `L₂` a function is a set of pairs. Here a function of `𝔐` is a Lean function
`f : 𝔐.N → 𝔐.N` whose graph `{⟪n, f n⟫ | n}` is a set of `𝔐`, written `f ∈ 𝔐.funs`
(`RCA0/Functions.lean`). Such functions are applied, composed and rewritten as in Lean.
`rm_definability` treats `f x` like a term, at the cost of one quantifier: an atomic formula
mentioning `f` is `Δ⁰₁` rather than bounded. Pairs `⟪x, y⟫` and Foundation's finite sequences
(`Seq s`, `lh s`, `znth s i`, `s ⁀' x`) are handled the same way.
-/

section Functions

variable {𝔐 : Model} [RCA₀ 𝔐] {X : Set 𝔐.N} {f g : 𝔐.N → 𝔐.N}

/-- The fixed points of a function of the model form a set. -/
theorem fixedPoints_mem (hf : f ∈ 𝔐.funs) : {x | f x = x} ∈ 𝔐.sets := RCA₀.setOf_mem

/-- Preimages of sets under functions of the model are sets. -/
theorem preimage_mem (hf : f ∈ 𝔐.funs) (hX : X ∈ 𝔐.sets) : f ⁻¹' X ∈ 𝔐.sets :=
  RCA₀.setOf_mem

/-- Functions of the model are closed under composition. -/
example (hf : f ∈ 𝔐.funs) (hg : g ∈ 𝔐.funs) : g ∘ f ∈ 𝔐.funs := RCA₀.fun_mem

/-- **Primitive recursion** (Simpson, Theorem II.3.4): every model of `RCA₀` has a factorial
function. The recursion step `(n, y) ↦ (n + 1) * y` is a term, so its definability is
automatic. -/
theorem exists_factorial : ∃ f ∈ 𝔐.funs, f 0 = 1 ∧ ∀ n, f (n + 1) = (n + 1) * f n :=
  RCA₀.primrec 1 (g := fun n y ↦ (n + 1) * y)

/-- The values of a function below `l` form a finite sequence, in Foundation's coding. -/
example (hf : f ∈ 𝔐.funs) (l : 𝔐.N) : ∃ s, Seq s ∧ lh s = l ∧ ∀ i < l, znth s i = f i :=
  RCA₀.exists_seq l

end Functions

/-! ### Arithmetical comprehension

In `ACA₀` every arithmetical predicate is `Δ⁰₁` with parameters (`ACA₀.deltaDefinable`), so the
`RCA₀` toolkit extends to arithmetical predicates: `ACA₀.setOf_mem`, `ACA₀.induction`,
`ACA₀.least_number`, `ACA₀.bounding`, with side conditions found by `rm_definability`.
-/

section ACA

variable {𝔐 : Model} [ACA₀ 𝔐] {X : Set 𝔐.N}

/-- In `ACA₀` the projection of a set of pairs is a set. In `RCA₀` it need not be: this is
`Σ⁰₁` comprehension. -/
theorem projection_mem (hX : X ∈ 𝔐.sets) : {e | ∃ s, ⟪e, s⟫ ∈ X} ∈ 𝔐.sets := ACA₀.setOf_mem

/-- The set of `x` above which `X` is unbounded exists in `ACA₀`: it is `Π⁰₂`. -/
example (hX : X ∈ 𝔐.sets) : {x | ∀ y, ∃ z, x + y < z ∧ z ∈ X} ∈ 𝔐.sets := ACA₀.setOf_mem

end ACA

/-! ### Reversals

The principle files prove equivalences over `RCA₀` as `P 𝔐 ↔ Q 𝔐` under `[RCA₀ 𝔐]`:

* `RCA₀.aca_iff_sigma01CA`, `RCA₀.aca_iff_rangeInj` (Simpson, Lemma III.1.3,
  `Principles/ACA.lean`);
* `RCA₀.kl_iff_aca`, König's lemma (Simpson, Theorem III.7.2, `Principles/KL.lean`);
* `RCA₀.wkl_iff_sigma01Sep`, weak König's lemma and `Σ⁰₁` separation (Simpson, Lemma IV.4.4,
  `Principles/SigmaSep.lean`).

They combine like any Lean equivalences. Those files are also the best place to see how a full
reverse-mathematical proof reads in the library: trees are coded with Foundation's sequences,
paths are built with `RCA₀.primrec`, and every comprehension or induction step states its
predicate and lets `rm_definability` check its complexity.
-/

/-- Over `RCA₀`, König's lemma gives `Σ⁰₁` comprehension: two reversals chained. -/
example {𝔐 : Model} [RCA₀ 𝔐] (h : KL 𝔐) : Sigma01CA 𝔐 :=
  RCA₀.aca_iff_sigma01CA.1 (RCA₀.kl_iff_aca.1 h)

/-- `ACA₀` is `RCA₀` plus König's lemma. -/
theorem aca₀_iff_kl (𝔐 : Model) : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, KL 𝔐 :=
  ⟨fun h ↦ ⟨h.toRCA₀, RCA₀.kl_iff_aca.2 h.arith_comprehension⟩,
    fun ⟨_, h⟩ ↦ (aca₀_iff 𝔐).2 ⟨inferInstance, RCA₀.kl_iff_aca.1 h⟩⟩

/-! ### `RCA₀ ⊊ WKL₀ ⊊ ACA₀`

`REC` fails `Σ⁰₁` separation (two computably inseparable c.e. sets), so by Simpson's
Lemma IV.4.4 it is not a model of `WKL₀`. `ACA₀` proves weak König's lemma
(`ACA₀.wkl`, an instance).

`WKL₀` does not prove `ACA₀` either: some ω-model of `WKL₀` omits the halting set. It comes from
the cone-avoidance basis theorem of Jockusch and Soare
(`Model.exists_isPath_not_mem_deltaClosure`): an infinite binary tree computable from a
countable family of sets has a path `P` such that a given set that is not computable from the
family is not computable from the family and `P` either. Adding such paths for every tree, one
at a time, gives the model (`Model.exists_wkl₀_not_mem`). "Computable from" is
`Δ⁰₁`-definability with parameters (`Model.deltaClosure`), so no oracle machines are involved.
-/

/-- `RCA₀` does not prove weak König's lemma. -/
example : ¬(RCA₀ ⊨ₛ WKL₀) := not_rca₀_entails_wkl₀

/-- `ACA₀` proves weak König's lemma. -/
example : ACA₀ ⊨ₛ WKL₀ := fun _ _ ↦ inferInstance

/-- `WKL₀` does not prove arithmetical comprehension. -/
example : ¬(WKL₀ ⊨ₛ ACA) := not_wkl₀_entails_aca

/-- The same statement, unfolded: an ω-model of `WKL₀` without the halting set, which every
ω-model of `ACA` contains. -/
example : ¬(WKL₀ ⊨ₛ ACA) := by
  obtain ⟨𝓢, h𝓢, hK⟩ := Model.exists_wkl₀_not_mem Model.not_computablePred_haltingSet
  exact not_entails_of_model (Model.omega 𝓢) h𝓢 fun h ↦ hK (Model.haltingSet_mem_of_aca h)

/-- Hence `WKL₀` is strictly weaker than `ACA₀`. -/
example : ¬(WKL₀ ⊨ₛ ACA₀) := fun h ↦
  not_wkl₀_entails_aca (h.trans fun _ _ h ↦ h.arith_comprehension)

/-! ## 6. Well-orderings and arithmetical transfinite recursion

Countable orderings are sets of pairs (Simpson, §V.1, `Principles/Ordering.lean`): `⟪i, j⟫ ∈ X`
means `i ≤_X j`, `Model.OrdLT X i j` is `i <_X j` (that is, `i ≤_X j` and `i ≠ j`), and
`Model.LO`, `Model.WF`, `Model.WO` are Simpson's `LO(X)`, `WF(X)`, `WO(X)`. Well-foundedness
speaks of descending sequences among the functions of the model; `RCA₀.exists_minimal` turns it
into minimal elements of the sets of the model, and so into transfinite induction for predicates
whose sets exist: `Δ⁰₁` ones in `RCA₀`, arithmetical ones in `ACA₀`.
-/

section Orderings

open Model

variable {𝔐 : Model} {X Y : Set 𝔐.N}

/-- Transfinite induction for a `Σ⁰₁` predicate, in `ACA₀`. -/
example [ACA₀ 𝔐] (hX : X ∈ 𝔐.sets) (hwf : WF X) (hY : Y ∈ 𝔐.sets)
    (h : ∀ j, (∀ i, OrdLT X i j → ∃ m, ⟪i, m⟫ ∈ Y) → ∃ m, ⟪j, m⟫ ∈ Y) (j : 𝔐.N) :
    ∃ m, ⟪j, m⟫ ∈ Y :=
  ACA₀.transfinite_induction hX hwf h j

end Orderings

/-! ### Arithmetical transfinite recursion

`ATR₀` (Simpson, §V.2, `Principles/ATR.lean`) iterates an arithmetical operator `θ(n, Z)` along a
well-ordering `X`. The hierarchy `Y` has as its column `j`, for `j` in the field of `X`, the set
`{n | θ(n, Yʲ)}`, where `Yʲ = Model.colsBelow X Y j` is the part of `Y` made of the columns
`i <_X j`: this is `Model.IsHierarchy Θ X Y`, Simpson's `H_θ(X, Y)`.

The operator is a Lean function `Θ : Set 𝔐.N → 𝔐.N → Prop`. That it is arithmetical with
parameters means that one arithmetical formula with a set variable defines `Θ Z` for every set
`Z` (`Model.UDefinablePred .arith Θ`, `Model/Uniform.lean`). `rm_definability` proves this from
the `fun Z n ↦ …`, with `t ∈ Z` as a new atomic formula, and uses hypotheses
`hΘ : 𝔐.UDefinablePred .arith Θ` like other definability hypotheses, also at sets built from
other sets, such as `Yʲ`.
-/

section ATR

open Model

variable {𝔐 : Model} {X A E : Set 𝔐.N}

/-- Column `j` contains `A` and the `E`-successors of the earlier columns: along `ω` it is the set
of the numbers reachable from `A` in at most `j` steps of `E`. -/
example [ATR₀ 𝔐] (hX : X ∈ 𝔐.sets) (hwo : WO X) (hA : A ∈ 𝔐.sets) (hE : E ∈ 𝔐.sets) :
    ∃ Y ∈ 𝔐.sets, IsHierarchy (fun Z n ↦ n ∈ A ∨ ∃ i m, ⟪i, m⟫ ∈ Z ∧ ⟪m, n⟫ ∈ E) X Y :=
  ATR₀.exists_isHierarchy hX hwo

/-- Being a hierarchy is arithmetical, column by column, for an arithmetical operator from
context. -/
example [ACA₀ 𝔐] {Θ : Set 𝔐.N → 𝔐.N → Prop} (hΘ : 𝔐.UDefinablePred .arith Θ) {Y : Set 𝔐.N}
    (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) :
    𝔐.DefinablePred .arith fun j ↦ ∀ n, ⟪j, n⟫ ∈ Y ↔ j ∈ field X ∧ Θ (colsBelow X Y j) n := by
  rm_definability

/-- Hierarchies are unique; this holds in `ACA₀` already (`ACA₀.isHierarchy_unique`), by
arithmetical transfinite induction on the columns. -/
example [ATR₀ 𝔐] (hX : X ∈ 𝔐.sets) (hwo : WO X) (hA : A ∈ 𝔐.sets) (hE : E ∈ 𝔐.sets) :
    ∃! Y, Y ∈ 𝔐.sets ∧ IsHierarchy (fun Z n ↦ n ∈ A ∨ ∃ i m, ⟪i, m⟫ ∈ Z ∧ ⟪m, n⟫ ∈ E) X Y :=
  ATR₀.existsUnique_isHierarchy hX hwo

end ATR

/-- `Π¹₁-CA₀` proves `ATR₀` (`Pi11CA₀.atr`): the hierarchy is defined by a `Σ¹₁` formula. -/
example : Pi11CA₀ ⊨ₛ ATR₀ := fun _ _ ↦ inferInstance

/-- The full ω-model satisfies `ATR₀`: there, hierarchies are built by well-founded recursion. -/
example : ATR₀ Model.full := inferInstance

end ReverseMath.Tutorial
