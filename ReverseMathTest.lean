import ReverseMath
import ReverseMath.Examples.Tutorial
import Batteries.Tactic.Lint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests

The test driver of the project (`testDriver` in `lakefile.toml`): `lake test` builds this file,
so a failing `example` fails the run. It checks that the modules respect the layers of the
architecture, and that the user-facing API stays ergonomic:

* the tactic `rm_definability` discharges definability side conditions (`Σ⁰₁`, `Π⁰₁`, `Δ⁰₁`,
  arithmetical, analytical; relations, function terms, finite sequences, operators on sets)
  without help, and reports failures with the offending subformula;
* the toolkits for `RCA₀`, `ACA₀`, well-orderings and `ATR₀` apply with their side conditions
  found automatically;
* the tutorial compiles, and the examples of `README.md` elaborate;
* the headline results of the landing page `ReverseMath` use only Lean's standard axioms
  (`#print axioms`).

The file is not a `module`: as one, the docstring linter would also check the equation lemmas
that Lean generates for definitions.
-/

open ReverseMath FFL FFL.FirstOrder.Arithmetic

section Layering

/-! Each module imports only modules of its own or a lower layer, by top-level folder:
`Syntax` < `Model`, `Meta` < `Theories` < `RCA0` < `Numbers`, `Metric`, `Algebra`, `Principles` <
`OmegaModel`, `NonstandardModel` < `Deduction` < `Theories.Zoo` < `Examples`. -/

open Lean Elab Command

/-- The layer of a module of the library, from its top-level folder. `none` for the root module
`ReverseMath` and for modules outside the library; `some 100` for an unknown folder. -/
def layerOf (m : Name) : Option Nat :=
  if m == `ReverseMath.Theories.Zoo then some 7
  else if m.getRoot != `ReverseMath || m.components.length < 3 then none
  else match (m.components[1]!).toString with
    | "Syntax" => some 0
    | "Model" | "Meta" => some 1
    | "Theories" => some 2
    | "RCA0" => some 3
    | "Numbers" | "Metric" | "Algebra" | "Principles" => some 4
    | "OmegaModel" | "NonstandardModel" => some 5
    | "Deduction" => some 6
    | "Examples" => some 8
    | _ => some 100

#guard layerOf `ReverseMath.Model.Basic == some 1
#guard layerOf `ReverseMath.Theories.Zoo == some 7
#guard layerOf `ReverseMath == none
#guard layerOf `Mathlib.Order.Basic == none

run_cmd do
  let header := (← getEnv).header
  let mut bad : Array String := #[]
  let mut checked : Nat := 0
  for (m, data) in header.moduleNames.zip header.moduleData do
    let some r := layerOf m | continue
    if r == 100 then bad := bad.push s!"{m}: folder without a layer"
    for i in data.imports do
      let some r' := layerOf i.module | continue
      checked := checked + 1
      if r' > r then bad := bad.push s!"{m} imports {i.module}"
  unless bad.isEmpty do
    throwError "layering violated:\n{"\n".intercalate bad.toList}"
  unless checked > 100 do
    throwError "layering check saw only {checked} imports"

end Layering

section Definability

variable (𝔐 : Model) (X Y : Set 𝔐.N) (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) (a : 𝔐.N)

include hX in
example : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ ∃ y, x + y ∈ X ∧ ∀ z < a, z ≠ y := by
  rm_definability

include hX in
example : 𝔐.DefinablePred (𝚷⁰ 1) fun x ↦ ∀ y, x * y ∉ X := by
  rm_definability

include hX in
example : 𝔐.DeltaDefinablePred 1 fun x ↦ ∀ y < x, y ∈ X → y + y ∈ X := by
  rm_definability

include hX hY in
example : 𝔐.DefinableRel (𝚷⁰ 2) fun x z ↦ ∀ y, ∃ w ≤ z, x * y = w ∨ (w ∈ Y ∧ x ∉ X) := by
  rm_definability

include hX in
example : 𝔐.DefinablePred .arith fun x ↦ ∀ y, ∃ z, x * y = z + 1 ∨ z ∈ X := by
  rm_definability

end Definability

section RCA₀

variable {𝔐 : Model} [RCA₀ 𝔐] {X Y : Set 𝔐.N}

/-- `Δ⁰₁` comprehension with the side conditions found automatically. -/
example (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : {x | x ∈ X ∧ x + 1 ∉ Y} ∈ 𝔐.sets :=
  RCA₀.setOf_mem

/-- `Σ⁰₁` induction with the side condition found automatically. -/
example (hX : X ∈ 𝔐.sets) (h0 : ∃ y, 0 + y ∈ X)
    (hs : ∀ x, (∃ y, x + y ∈ X) → ∃ y, x + 1 + y ∈ X) (x : 𝔐.N) : ∃ y, x + y ∈ X :=
  RCA₀.induction (P := fun x ↦ ∃ y, x + y ∈ X) h0 hs x

/-- Bounded `Σ⁰₁` comprehension: the `i < n` satisfying a `Σ⁰₁` formula form a set. -/
example (hX : X ∈ 𝔐.sets) (n : 𝔐.N) : {i | i < n ∧ ∃ j, i + j ∈ X} ∈ 𝔐.sets :=
  RCA₀.bounded_sigma01_comprehension n

/-- Bounded `Π⁰₁` comprehension. -/
example (hX : X ∈ 𝔐.sets) (n : 𝔐.N) : {i | i < n ∧ ∀ j, i + j ∈ X} ∈ 𝔐.sets :=
  RCA₀.bounded_pi01_comprehension n

/-- A bounded `Σ⁰₁` set has a code as a finite set (a number). -/
example (hX : X ∈ 𝔐.sets) (n : 𝔐.N) : ∃ s : 𝔐.N, ∀ i, i ∈ s ↔ i < n ∧ ∃ j, i + j ∈ X :=
  RCA₀.exists_code_of_sigma01 n

/-- Strong induction, `Π⁰₁` induction and the least number principle, side conditions automatic. -/
example (hX : X ∈ 𝔐.sets) (h : ∀ x, (∀ y < x, ∃ z, y + z ∈ X) → ∃ z, x + z ∈ X) (x : 𝔐.N) :
    ∃ z, x + z ∈ X :=
  RCA₀.strong_induction (P := fun x ↦ ∃ z, x + z ∈ X) h x

example (hX : X ∈ 𝔐.sets) (a : 𝔐.N) (ha : ∀ z, a + z ∈ X) :
    ∃ x, (∀ z, x + z ∈ X) ∧ ∀ y < x, ¬∀ z, y + z ∈ X :=
  RCA₀.pi01_least_number (P := fun x ↦ ∀ z, x + z ∈ X) ha

/-- `Σ⁰₁` bounding. -/
example (hX : X ∈ 𝔐.sets) (a : 𝔐.N) (h : ∀ x < a, ∃ y, x + y ∈ X ∨ y = 0) :
    ∃ b, ∀ x < a, ∃ y < b, x + y ∈ X ∨ y = 0 :=
  RCA₀.bounding (R := fun x y ↦ x + y ∈ X ∨ y = 0) h

/-- Boolean closure of the sets, from `Δ⁰₁` comprehension. -/
example (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : (X ∩ Yᶜ) ∪ {3} ∈ 𝔐.sets :=
  RCA₀.union_mem (RCA₀.inter_mem hX (RCA₀.compl_mem hY)) (RCA₀.singleton_mem 3)

/-- The `Σ⁰₁` normal form: a bounded matrix behind one unbounded quantifier. -/
example (hX : X ∈ 𝔐.sets) : ∃ θ : 𝔐.N → 𝔐.N → Prop, 𝔐.DefinableRel (𝚺⁰ 0) θ ∧
    ∀ n, (∃ y, ∀ i < n, i + y ∈ X) ↔ ∃ m, θ n m :=
  RCA₀.sigma01_normalForm₁ (P := fun n ↦ ∃ y, ∀ i < n, i + y ∈ X) (by rm_definability)

/-- Simpson's strict `RCA₀` and the library's `RCA₀` have the same models. -/
example (𝔐 : Model) : RCA₀ 𝔐 ↔ StrictRCA₀ 𝔐 := rca₀_iff_strictRCA₀ 𝔐

/-- `RCA₀*` shares the `Δ⁰₁` closure lemmas of the scheme. -/
example {𝔐 : Model} [RCA₀Star 𝔐] : (∅ : Set 𝔐.N) ∈ 𝔐.sets :=
  Model.DeltaComprehensionScheme.empty_mem RCA₀Star.delta01_comprehension

/-- `RCA₀` is `RCA₀*` with `Σ⁰₁` induction. -/
example (𝔐 : Model) : RCA₀ 𝔐 ↔ RCA₀Star 𝔐 ∧ ISigma0 1 𝔐 := rca₀_iff_rca₀Star 𝔐

end RCA₀

section Functions

variable {𝔐 : Model} [RCA₀ 𝔐] {T : Set 𝔐.N} {f g : 𝔐.N → 𝔐.N}

/-- Functions of the model inside definitions: the range of `f` is `Σ⁰₁`. -/
example (hf : f ∈ 𝔐.funs) : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ ∃ m, f m = x := by
  rm_definability

/-- A set coding a function in Simpson's sense (a set of pairs, total and single-valued) is the
graph of exactly one function of the model. -/
example {F : Set 𝔐.N} (hF : F ∈ 𝔐.sets) (htot : ∀ n, ∃ m, ⟪n, m⟫ ∈ F)
    (huniq : ∀ n m m', ⟪n, m⟫ ∈ F → ⟪n, m'⟫ ∈ F → m = m')
    (hpair : ∀ p ∈ F, ∃ n m, p = ⟪n, m⟫) : ∃! g : 𝔐.N → 𝔐.N, g ∈ 𝔐.funs ∧ Model.graph g = F := by
  obtain ⟨g, hg, hgF⟩ := Model.exists_mem_funs_of_isFunction hF htot huniq hpair
  exact ⟨g, ⟨hg, hgF⟩, fun g' h ↦ Model.graph_injective (h.2.trans hgF.symm)⟩

/-- Compositions of functions of the model are functions of the model. -/
example (hf : f ∈ 𝔐.funs) (hg : g ∈ 𝔐.funs) : (fun x ↦ g (f x) + x * x) ∈ 𝔐.funs :=
  RCA₀.fun_mem

/-- Foundation's finite sequences: the induction predicate behind `RCA₀.exists_seq`. -/
example (hf : Model.DefinableFn (k := 1) fun v ↦ f (v 0)) :
    𝔐.DefinablePred (𝚺⁰ 1) fun l ↦ ∃ s, Seq s ∧ lh s = l ∧ ∀ i < l, znth s i = f i := by
  rm_definability

/-- A tree is closed under initial segments: a `Π⁰₁` condition. -/
example (hT : T ∈ 𝔐.sets) : 𝔐.DefinablePred (𝚷⁰ 1) fun s ↦ ∀ t : 𝔐.N, Seq t → t ⊆ s → t ∈ T := by
  rm_definability

/-- The tree of the reversal `KL → ACA` is `Δ⁰₁` in `f`. -/
example (hf : f ∈ 𝔐.funs) : 𝔐.DeltaDefinablePred 1 fun σ ↦ Seq σ ∧ ∀ i < lh σ,
    (znth σ i = 0 ∧ ∀ j < lh σ, f j ≠ i) ∨ (∃ j < znth σ i, znth σ i = j + 1 ∧ f j = i) := by
  rm_definability

/-- Extendible nodes of a tree: `Π⁰₂`. -/
example (hT : T ∈ 𝔐.sets) :
    𝔐.DefinablePred (𝚷⁰ 2) fun s ↦ ∀ m, ∃ t ∈ T, s ⊆ t ∧ m ≤ lh t := by
  rm_definability

open scoped Classical in
/-- Definition by cases on a `Δ⁰₁` condition. -/
example (l : 𝔐.N) (hT : T ∈ 𝔐.sets) :
    Model.DefinableFn (k := 1) fun v ↦ if ∃ m < l, v 0 + m ∈ T then (1 : 𝔐.N) else 0 := by
  rm_definability

/-- Unary heads that are not functions of the model: pairing, projections, sequence entries. -/
example (s t : 𝔐.N) : 𝔐.DefinablePred (𝚺⁰ 1) fun i ↦ π₁ i = π₂ i ∧ znth s i = znth t i := by
  rm_definability

/-- Least-witness coding, as in `Σ⁰₁-CA → RangeInj` (`Principles/ACA.lean`). -/
example {Θ : Set 𝔐.N} (hΘ : Θ ∈ 𝔐.sets) :
    𝔐.DefinablePred (𝚺⁰ 1) fun p ↦ p ∈ Θ ∧ ∀ i < π₂ p, ⟪π₁ p, i⟫ ∉ Θ := by
  rm_definability

/-- Extending a fixed sequence, as in the path construction of `ACA₀.kl`. -/
example {E : Set 𝔐.N} (hE : E ∈ 𝔐.sets) (s : 𝔐.N) :
    𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ s ⁀' x ∈ E := by
  rm_definability

/-- Hypotheses in context do not rewrite the goal: `_hRf` would unfold `2 * n + 1 ∈ R` into an
unbounded existential. -/
example {R : Set 𝔐.N} (hR : R ∈ 𝔐.sets) (_hRf : ∀ x, x ∈ R ↔ ∃ p, f p = x) :
    {n | 2 * n + 1 ∈ R} ∈ 𝔐.sets :=
  RCA₀.setOf_mem

end Functions

section Dispatch

/-! `rm_definability` reads the formula once, from the outside in. The heartbeat limits below
are about ten times what the goals take; under the earlier Aesop search they took a hundred times
as much. -/

variable {𝔐 : Model} [RCA₀ 𝔐] {X Y T A : Set 𝔐.N} {f : 𝔐.N → 𝔐.N}

set_option maxHeartbeats 5000 in
-- a guard on the cost of `rm_definability` (see above)
/-- The tree of the reversal `KL → ACA`, as a guard on the cost (650 heartbeats; about 108k
before). -/
example (hf : f ∈ 𝔐.funs) : 𝔐.DeltaDefinablePred 1 fun σ ↦ Seq σ ∧ ∀ i < lh σ,
    (znth σ i = 0 ∧ ∀ j < lh σ, f j ≠ i) ∨ (∃ j < znth σ i, znth σ i = j + 1 ∧ f j = i) := by
  rm_definability

set_option maxHeartbeats 2000 in
-- a guard on the cost of `rm_definability` (see above)
/-- Nested bounded quantifiers with function bounds cost the same in `Π` as in `Σ`. -/
example (hf : f ∈ 𝔐.funs) : 𝔐.DeltaDefinablePred 1 fun σ ↦
    ∀ i < lh σ, ∀ j < lh σ, ∀ k < f i, znth σ i ≠ znth σ j + k := by
  rm_definability

set_option maxHeartbeats 5000 in
-- a guard on the cost of `rm_definability` (see above)
/-- Hypotheses in context are only scanned for definability facts, never rewritten. -/
example (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) (hT : T ∈ 𝔐.sets) (hf : f ∈ 𝔐.funs)
    (_h₁ : ∀ x, x ∈ X ↔ ∃ y, f y = x) (_h₂ : X ⊆ Y) (_h₃ : ∀ x ∈ T, f x ∈ Y)
    (_h₄ : Function.Injective f) (_h₅ : ∀ n, ∃ m > n, m ∈ T) :
    𝔐.DeltaDefinablePred 1 fun s ↦ Seq s ∧ ∀ i < lh s, znth s i ∈ X → f i ∈ Y ∨ i ∈ T := by
  rm_definability

/-- A relation from context composed with function terms, as in `exists_pairSet`
(`Principles/SigmaSep.lean`). -/
example {θ : 𝔐.N → 𝔐.N → Prop} (hθ : 𝔐.DefinableRel (𝚺⁰ 0) θ) :
    𝔐.DeltaDefinablePred 1 fun p ↦ θ (π₁ p) (π₂ p) := by
  rm_definability

/-- A relation from context with its variables swapped and repeated. -/
example {θ : 𝔐.N → 𝔐.N → Prop} (hθ : 𝔐.DefinableRel (𝚺⁰ 1) θ) :
    𝔐.DefinableRel (𝚺⁰ 1) fun x y ↦ θ y x ∧ θ x x := by
  rm_definability

/-- A family of hypotheses, quantified over a parameter. -/
example {P : 𝔐.N → 𝔐.N → Prop} (hP : ∀ n, 𝔐.DefinablePred (𝚷⁰ 1) (P n)) (a : 𝔐.N) :
    𝔐.DefinablePred (𝚷⁰ 1) fun x ↦ P a x ∧ P (a + 1) x := by
  rm_definability

/-- `let`, `↔`, `>` and `∘` in the body. -/
example (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : 𝔐.DeltaDefinablePred 1 fun x ↦
    let y := x + 1; (y ∈ X ↔ ((· * 2) ∘ (· + 1)) x ∈ Y) ∧ y > 0 := by
  rm_definability

/-- A symbolic polarity: negation and implication flip it. -/
example {Γ : Polarity} {s : ℕ} {P Q : 𝔐.N → Prop} (hP : 𝔐.DefinablePred (.arithHier Γ.alt s) P)
    (hQ : 𝔐.DefinablePred (.arithHier Γ s) Q) :
    𝔐.DefinablePred (.arithHier Γ s) fun x ↦ ¬P x ∧ (P x → Q x) := by
  rm_definability

/-- An analytical class: the body is arithmetical. -/
example (hX : X ∈ 𝔐.sets) : 𝔐.DefinablePred (𝚷¹ 1) fun x ↦ ∀ y, ∃ z, x + y < z ∧ z ∉ X := by
  rm_definability

/-- Set quantifiers inside `∧` and `∨`: `Σ¹ₛ` and `Π¹ₛ` are closed under them in a model with a set
(`Model.Definable.sigma1_and`, …), here found from `RCA₀ 𝔐`. -/
example (hX : X ∈ 𝔐.sets) : 𝔐.DefinablePred (𝚺¹ 1) fun n ↦
    (∃ Z ∈ 𝔐.sets, n ∈ Z ∧ ∀ k, k ∈ Z → k ∈ X) ∧
      (n ∈ X ∨ ∃ W ∈ 𝔐.sets, ∀ k, k ∉ W ∨ n + k ∈ X) := by
  rm_definability

/-- The dual case, in `Π¹ₛ`, with an implication from a `Σ¹ₛ` hypothesis. -/
example {P : 𝔐.N → Prop} (hP : 𝔐.DefinablePred (𝚺¹ 1) P) (hX : X ∈ 𝔐.sets) :
    𝔐.DefinablePred (𝚷¹ 1) fun n ↦
      (P n → ∀ Z ∈ 𝔐.sets, n ∉ Z ∨ ∃ k, k ∈ Z ∧ k ∈ X) ∧ ∀ W ∈ 𝔐.sets, n ∈ X ∨ n ∉ W := by
  rm_definability

/-- Negation flips `Σ¹ₛ` and `Π¹ₛ`; hypotheses about analytical classes are used as atoms. -/
example {P : 𝔐.N → Prop} (hP : 𝔐.DefinablePred (𝚷¹ 1) P) :
    𝔐.DefinablePred (𝚺¹ 1) fun n ↦ ¬P n ∨ ∃ Z ∈ 𝔐.sets, n ∈ Z := by
  rm_definability

/-- Number quantifiers of the polarity of the class move behind the set quantifier. -/
example (hX : X ∈ 𝔐.sets) : 𝔐.DefinablePred (𝚺¹ 1) fun n ↦
    ∃ a, ∃ b, ∃ Z ∈ 𝔐.sets, a + b ∈ Z ∧ n ∈ X := by
  rm_definability

example (hX : X ∈ 𝔐.sets) : 𝔐.DefinablePred (𝚷¹ 1) fun n ↦
    ∀ a, ∀ Z ∈ 𝔐.sets, a + n ∈ Z → n ∈ X := by
  rm_definability

set_option maxHeartbeats 5000 in
-- a guard on the cost of `rm_definability` (see above)
/-- The cost is linear in the formula: about 90 heartbeats for each conjunct with a set
quantifier. -/
example (hX : X ∈ 𝔐.sets) : 𝔐.DefinablePred (𝚺¹ 1) fun n ↦
    (∃ Z₀ ∈ 𝔐.sets, ∀ k < n + 1, k ∈ Z₀ → k ∈ X) ∧ (∃ Z₁ ∈ 𝔐.sets, ∀ k < n + 1, k ∈ Z₁ → k ∈ X) ∧
    (∃ Z₂ ∈ 𝔐.sets, ∀ k < n + 1, k ∈ Z₂ → k ∈ X) ∧ (∃ Z₃ ∈ 𝔐.sets, ∀ k < n + 1, k ∈ Z₃ → k ∈ X) ∧
    (∃ Z₄ ∈ 𝔐.sets, ∀ k < n + 1, k ∈ Z₄ → k ∈ X) ∧ (∃ Z₅ ∈ 𝔐.sets, ∀ k < n + 1, k ∈ Z₅ → k ∈ X) ∧
    (∃ Z₆ ∈ 𝔐.sets, ∀ k < n + 1, k ∈ Z₆ → k ∈ X) ∧
    (∃ Z₇ ∈ 𝔐.sets, ∀ k < n + 1, k ∈ Z₇ → k ∈ X) := by
  rm_definability

/-- A `Σ¹ₛ` family at the set variable and at a set of the model, with `Z ↦ column Z 1`
substituted (`Model.UDefinable.analHier_comp_set`). -/
example {Θ : Set 𝔐.N → 𝔐.N → Prop} (hΘ : 𝔐.UDefinablePred (𝚺¹ 1) Θ) (hA : A ∈ 𝔐.sets) :
    𝔐.UDefinablePred (𝚺¹ 1) fun Z n ↦ Θ (Model.column Z 1) n ∧ (0 ∈ Z ∨ Θ A (n + 1)) := by
  rm_definability

/-- A `Σ¹ₛ` family at a set of the model is a `Σ¹ₛ` predicate. -/
example {Θ : Set 𝔐.N → 𝔐.N → Prop} (hΘ : 𝔐.UDefinablePred (𝚺¹ 1) Θ) (hA : A ∈ 𝔐.sets) :
    𝔐.DefinablePred (𝚺¹ 1) fun n ↦ Θ A (n + 1) ∧ ∃ Z ∈ 𝔐.sets, n ∈ Z := by
  rm_definability

/-- error: rm_definability failed to prove
  𝔐.DefinablePred (𝚺¹ 1) fun n ↦ ∀ (a : 𝔐.N), ∃ Z ∈ 𝔐.sets, a + n ∈ Z
a number quantifier ∀ in front of a set quantifier is not handled in a 𝚺¹ formula:
only ∃ before ∃ (𝚺¹) and ∀ before ∀ (𝚷¹); the other order needs choice -/
#guard_msgs in
/-- A number quantifier in front of a set quantifier of the other polarity needs choice. -/
example : 𝔐.DefinablePred (𝚺¹ 1) fun n ↦ ∀ a, ∃ Z ∈ 𝔐.sets, a + n ∈ Z := by
  rm_definability

/-- error: rm_definability failed to prove
  𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ ∀ (y : 𝔐.N), x + y ∈ X
an unbounded ∀ is not in 𝚺⁰ 1: it is in 𝚷⁰ 1 -/
#guard_msgs in
/-- A failure names the subformula and the reason. -/
example (hX : X ∈ 𝔐.sets) : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ ∀ y, x + y ∈ X := by
  rm_definability

/-- error: rm_definability failed to prove
  𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ x ∈ X ∧ x ∈ Y
cannot show that the atomic formula
  v 0 ∈ Y
is 𝚺⁰ 1-definable
Tried:
  • Model.Definable.mem: no hypothesis
    Y ∈ 𝔐.sets
  • Model.Definable.mem_fn: no hypothesis
    Y ∈ 𝔐.sets
  • Model.Definable.hfsMem: Model.Definable.hfsMem does not apply to
    𝔐.Definable (𝚺⁰ 1) fun v ↦ v 0 ∈ Y -/
#guard_msgs in
/-- A failing atomic formula lists what was tried: here `Y ∈ 𝔐.sets` is missing. -/
example (hX : X ∈ 𝔐.sets) : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ x ∈ X ∧ x ∈ Y := by
  rm_definability

end Dispatch

section Uniform

/-! Families `Θ : Set 𝔐.N → 𝔐.N → Prop`, defined uniformly by one formula with a set variable
(`ReverseMath/Model/Uniform.lean`), are the formulas `θ(n, X)` of transfinite recursion. -/

variable {𝔐 : Model} [RCA₀ 𝔐] {A : Set 𝔐.N} {f : 𝔐.N → 𝔐.N}

/-- Membership `t ∈ X` in the set variable is the new atom; subformulas without `X` are proved as
before. -/
example (hA : A ∈ 𝔐.sets) (hf : f ∈ 𝔐.funs) :
    𝔐.UDefinablePred (𝚺⁰ 2) fun X n ↦ n ∈ A ∨ ∃ m, ∀ k < f m, ⟪n, k⟫ ∈ X ∧ f k ∉ X := by
  rm_definability

/-- A family from context, at the set variable and at other sets. -/
example {Θ : Set 𝔐.N → 𝔐.N → Prop} (hΘ : 𝔐.UDefinablePred .arith Θ) :
    𝔐.UDefinablePred .arith fun X n ↦ Θ X (n + 1) ∧ Θ {m | ⟪n, m⟫ ∈ X ∧ m < n} n := by
  rm_definability

/-- A family at an arithmetical family of sets is arithmetical (`Definable.comp_family`). -/
example {Θ : Set 𝔐.N → 𝔐.N → Prop} (hΘ : 𝔐.UDefinablePred .arith Θ) (hA : A ∈ 𝔐.sets) :
    𝔐.DefinablePred .arith fun n ↦ Θ {m | ⟪n, m⟫ ∈ A} n := by
  rm_definability

/-- A set quantifier at the head of a `Π¹₁` formula. -/
example {Θ : Set 𝔐.N → 𝔐.N → Prop} (hΘ : 𝔐.UDefinablePred .arith Θ) :
    𝔐.DefinablePred (𝚷¹ 1) fun n ↦ ∀ Z ∈ 𝔐.sets, Θ Z n ∨ n ∈ Z := by
  rm_definability

/-- error: rm_definability failed to prove
  𝔐.DefinablePred (𝚺⁰ 1) fun n ↦ Θ {m | ⟪n, m⟫ ∈ A} n
cannot show that the atomic formula
  Θ {m | ⟪v 0, m⟫ ∈ A} (v 0)
is 𝚺⁰ 1-definable
Tried:
  • hypothesis hΘ: substituting a family of sets gives FormulaClass.arith, not
    𝚺⁰ 1 -/
#guard_msgs in
/-- Substituting a family of sets gives an arithmetical formula, not a level. -/
example {Θ : Set 𝔐.N → 𝔐.N → Prop} (hΘ : 𝔐.UDefinablePred (𝚺⁰ 1) Θ) (hA : A ∈ 𝔐.sets) :
    𝔐.DefinablePred (𝚺⁰ 1) fun n ↦ Θ {m | ⟪n, m⟫ ∈ A} n := by
  rm_definability

end Uniform

section Orderings

open Model

variable {𝔐 : Model} {X Y : Set 𝔐.N}

/-- Arithmetical transfinite induction, with the side condition found by `rm_definability`
through the definitions of `OrdLT` and `field`. -/
example [ACA₀ 𝔐] (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) (hwo : WO X)
    (h : ∀ j ∈ field X, (∀ i, OrdLT X i j → ∃ m, ⟪i, m⟫ ∈ Y) → ∃ m, ⟪j, m⟫ ∈ Y) {j : 𝔐.N}
    (hj : j ∈ field X) : ∃ m, ⟪j, m⟫ ∈ Y :=
  ACA₀.transfinite_induction_field hX hwo h hj

/-- Least elements along a well-ordering, in `RCA₀`. -/
example [RCA₀ 𝔐] (hX : X ∈ 𝔐.sets) (hwo : WO X) (hY : Y ∈ 𝔐.sets) (hYX : Y ⊆ field X)
    {a : 𝔐.N} (ha : a ∈ Y) : ∃ i ∈ Y, ∀ j ∈ Y, ⟪i, j⟫ ∈ X :=
  RCA₀.exists_least hX hwo hY hYX ⟨a, ha⟩

/-- In `RCA₀`, a linear ordering is a well-ordering iff every nonempty subset of its field has a
least element. -/
example [RCA₀ 𝔐] (hX : X ∈ 𝔐.sets) (hlo : LO X) :
    WO X ↔ ∀ Y ∈ 𝔐.sets, Y ⊆ field X → Y.Nonempty → ∃ i ∈ Y, ∀ j ∈ Y, ⟪i, j⟫ ∈ X :=
  RCA₀.wo_iff_exists_least hX hlo

end Orderings

section ATR

open Model

variable {𝔐 : Model} {X A : Set 𝔐.N}

/-- The operator of a hierarchy is a Lean `fun Z n ↦ …`, which `rm_definability` proves uniformly
arithmetical. -/
example [ATR₀ 𝔐] (hX : X ∈ 𝔐.sets) (hwo : WO X) (hA : A ∈ 𝔐.sets) :
    ∃ Y ∈ 𝔐.sets, IsHierarchy (fun Z n ↦ n ∈ A ∨ ∃ m, ⟪m, n⟫ ∈ Z) X Y :=
  ATR₀.exists_isHierarchy hX hwo

/-- Being a hierarchy is arithmetical, uniformly in the hierarchy. -/
example [ACA₀ 𝔐] {Θ : Set 𝔐.N → 𝔐.N → Prop} (hΘ : 𝔐.UDefinablePred .arith Θ)
    (hX : X ∈ 𝔐.sets) : 𝔐.UDefinable .arith (k := 0) fun Z _ ↦ IsHierarchy Θ X Z := by
  rm_definability

/-- The full ω-model satisfies `ATR₀`. -/
example : ATR₀ full := inferInstance

/-- `Π¹₁-CA₀` proves `ATR₀`. -/
example [Pi11CA₀ 𝔐] : ATR₀ 𝔐 := inferInstance

/-- A transfinite recursion with an effective step, in `ACA₀`: a number `n ∈ A` belongs to the
column `j` unless the column with the index `π₁ n` comes before `j` and contains `n`. The predicate
`Ψ` is the complement of the step, and `rm_definability` proves that both are `Σ⁰₁`. -/
example [ACA₀ 𝔐] (hX : X ∈ 𝔐.sets) (hwo : WO X) (hA : A ∈ 𝔐.sets) :
    ∃ Y ∈ 𝔐.sets, IsTransfiniteRec (fun Z _ n ↦ n ∈ A ∧ ⟪π₁ n, n⟫ ∉ Z) X Y :=
  ACA₀.exists_isTransfiniteRec (Ψ := fun Z _ n ↦ n ∉ A ∨ ⟪π₁ n, n⟫ ∈ Z) hX hwo
    fun _ _ _ _ _ _ ↦ by tauto

/-- `ACA₀` proves the scheme `ETR` of effective transfinite recursion. -/
example : ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ETR 𝔐 := Zoo.aca₀_entails_etr

/--
info: 'ReverseMath.ACA₀.etr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.etr

/-- For an effective step along a well-ordering, the set described by the finite approximations is
defined by the recursion. `T` and `S` are finite forms of the step and of its complement. -/
example [ACA₀ 𝔐] {Θ Ψ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop} {T S : 𝔐.N → 𝔐.N → Prop} (hX : X ∈ 𝔐.sets)
    (hwo : WO X) (h : IsEffectiveStep Θ Ψ X) (hT : IsFiniteForm Θ T) (hS : IsFiniteForm Ψ S) :
    IsTransfiniteRec Θ X (approximatedSet X T S) :=
  ACA₀.isTransfiniteRec_approximatedSet hX hwo h hT hS

/--
info: 'ReverseMath.ACA₀.etr_of_approximations' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.etr_of_approximations

/-- A recursion along a well-ordering with the `Π⁰₁` step `¬Ψ` defines a set if the step is
equivalent to a `Σ⁰₁` formula `Θ` for the sets `Z` that this recursion produces. -/
example [ACA₀ 𝔐] {Θ Ψ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hX : X ∈ 𝔐.sets) (hwo : WO X)
    (hΘ : 𝔐.UDefinable (𝚺⁰ 1) (k := 2) fun Z v ↦ Θ Z (v 0) (v 1))
    (hΨ : 𝔐.UDefinable (𝚺⁰ 1) (k := 2) fun Z v ↦ Ψ Z (v 0) (v 1))
    (h : ∀ j ∈ field X, ∀ Z ∈ 𝔐.sets,
      IsTransfiniteRecBelow (fun Z j n ↦ ¬Ψ Z j n) X j Z → ∀ n, Θ Z j n ↔ ¬Ψ Z j n) :
    ∃ Y ∈ 𝔐.sets, IsTransfiniteRec (fun Z j n ↦ ¬Ψ Z j n) X Y :=
  ACA₀.exists_isTransfiniteRec_not hX hwo h

/--
info: 'ReverseMath.ACA₀.exists_isTransfiniteRec_not' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.exists_isTransfiniteRec_not

/-- The fast-growing hierarchy over any function `g` of the model exists in `ACA₀`: `F 0 = g`, and
`F (k + 1) n` is `F k` applied `n` times to `n`. The values in between form the sequence `s`. -/
example [ACA₀ 𝔐] {g : 𝔐.N → 𝔐.N} (hg : g ∈ 𝔐.funs) :
    ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, (fun p ↦ F (π₁ p) (π₂ p)) ∈ 𝔐.funs ∧ F 0 = g ∧
      ∀ k n, ∃ s, Seq s ∧ lh s = n + 1 ∧ znth s 0 = n ∧
        (∀ i < n, znth s (i + 1) = F k (znth s i)) ∧ znth s n = F (k + 1) n :=
  ACA₀.exists_fastGrowing hg

/--
info: 'ReverseMath.ACA₀.exists_fastGrowing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.exists_fastGrowing

/--
info: 'ReverseMath.RCA₀.atr_iff_exists_isTransfiniteRec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.atr_iff_exists_isTransfiniteRec

end ATR

section Choice

open Model

example (k : ℕ) : Sigma1AC₀ k full := inferInstance
example (k : ℕ) : Sigma1DC₀ k full := inferInstance
example {𝔐 : Model} (k : ℕ) [Sigma1DC₀ k 𝔐] : Sigma1AC₀ k 𝔐 := inferInstance
example {𝔐 : Model} (k : ℕ) [Sigma1AC₀ k 𝔐] : Delta1CA 𝔐 k := Sigma1AC₀.delta1CA
example {𝔐 : Model} (k : ℕ) [Sigma1AC₀ (k + 1) 𝔐] : Sigma1AC₀ k 𝔐 :=
  Sigma1AC₀.of_le (Nat.le_succ k)

/-- `Σ¹ₖ₊₁-AC₀` proves `Π¹ₖ` comprehension; `Σ¹₂-AC₀` proves `Π¹₁-CA₀` and `ATR₀`. -/
example {𝔐 : Model} (k : ℕ) [Sigma1AC₀ (k + 1) 𝔐] : 𝔐.ComprehensionScheme (𝚷¹ k) :=
  Sigma1AC₀.pi1_comprehension
example {𝔐 : Model} [Sigma1AC₀ 2 𝔐] : Pi11CA₀ 𝔐 := inferInstance
example {𝔐 : Model} [Sigma1AC₀ 2 𝔐] : ATR₀ 𝔐 := inferInstance

/-- `Π¹₁` and `Σ¹₁` comprehension are equivalent over `RCA₀`. -/
example (𝔐 : Model) [RCA₀ 𝔐] :
    𝔐.ComprehensionScheme (𝚷¹ 1) ↔ 𝔐.ComprehensionScheme (𝚺¹ 1) :=
  RCA₀.comprehension_pi11_iff_sigma11 𝔐
example (𝔐 : Model) [Pi11CA₀ 𝔐] : 𝔐.ComprehensionScheme (𝚺¹ 1) :=
  Pi11CA₀.sigma11_comprehension 𝔐

end Choice

section ARITH

open Model

example : ACA₀ ARITH := inferInstance
example {𝓢 : Set (Set ℕ)} [ACA₀ (omega 𝓢)] : arithSets ℕ ⊆ 𝓢 := arithSets_subset_of_aca₀
example : ¬ATR₀ ARITH := not_atr₀_arith
example {𝓢 : Set (Set ℕ)} [ACA₀ (omega 𝓢)] (h : ATR (omega 𝓢)) : ∃ Y ∈ 𝓢, Y ∉ arithSets ℕ :=
  exists_not_arithSets_of_atr h

/-- `ARITH` fails arithmetical choice, hence every `Σ¹ₖ-AC₀`. -/
example : ¬Sigma1AC ARITH 0 := not_sigma1AC_arith
example (k : ℕ) : ¬Sigma1AC₀ k ARITH := not_sigma1AC₀_arith k

/-- `REC` is the minimum ω-model of `RCA₀`. -/
example {𝓢 : Set (Set ℕ)} [RCA₀ (omega 𝓢)] : recSets ⊆ 𝓢 := recSets_subset_of_rca₀

end ARITH

section Zoo

/-! Implications and separations between the systems. -/

example (k : ℕ) : ¬(ACA₀ ⊨ₛ Sigma1AC₀ k) := not_aca₀_entails_sigma1AC₀ k
example : ¬(RCA₀ ⊨ₛ Z₂) := Zoo.not_rca₀_entails_z₂
example : ¬(WKL₀ ⊨ₛ ATR₀) := Zoo.not_wkl₀_entails_atr₀
example : ¬(ACA₀ ⊨ₛ Pi11CA₀) := Zoo.not_aca₀_entails_pi11CA₀
example : Sigma1AC₀ 2 ⊨ₛ ATR₀ := Zoo.sigma1AC₀_two_entails_atr₀
example : Z₂ ⊨ₛ WKL₀ := Zoo.z₂_entails_atr₀.trans Zoo.atr₀_entails_wkl₀
example : ACA₀ ⊨ₛ Sigma01CA :=
  Entails.mono (show ACA₀ ⊨ₛ ACA from fun _ h ↦ h.arith_comprehension) fun _ _ h P hP ↦
    h P (Model.Definable.arith_of_arithHier hP)
example : ¬(RCA₀ ⊨ₛ ACA₀) :=
  not_entails_of_entails not_rca₀_entails_wkl₀ (fun _ h ↦ h) Zoo.aca₀_entails_wkl₀

end Zoo

/-- `ACA₀` does not prove `ATR₀`: `ARITH` separates them. -/
example : ¬(ACA₀ ⊨ₛ ATR₀) := not_aca₀_entails_atr₀

/-- The headline separation. -/
example : ¬(RCA₀ ⊨ₛ ACA) := not_rca₀_entails_aca

section TreePaths

open FFL.FirstOrder FFL.SecondOrder

/-- For binary trees, "infinite" (unbounded) means "elements of every length". -/
example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {T : Set V} (hT : IsBinaryTree T)
    (h : IsInfinite T) (n : V) : ∃ s ∈ T, lh s = n :=
  hT.isInfinite_iff.1 h n

/-- `WKL` with paths as sets is `WKL` with paths as functions, as in Simpson. -/
example (𝔐 : Model) [RCA₀ 𝔐] : WKL 𝔐 ↔ WKLFun 𝔐 := RCA₀.wkl_iff_wklFun

end TreePaths

section Ramsey

/-! Ramsey-type principles. -/

example (𝔐 : Model) [RCA₀ 𝔐] : RT1 𝔐 3 := RCA₀.rt1_nat 3
example (𝔐 : Model) [RCA₀ 𝔐] (h : BSigma0 2 𝔐) (k : 𝔐.N) : RT1 𝔐 k := BSigma0.rt1 h k
example (𝔐 : Model) [RCA₀ 𝔐] (h : RT2 𝔐 5) : RT1 𝔐 5 ∧ SRT2 𝔐 5 ∧ RT2 𝔐 2 :=
  ⟨h.rt1, h.srt2, h.mono (by exact_mod_cast (by decide : 2 ≤ 5))⟩
example (𝔐 : Model) [RCA₀ 𝔐] (h : CAC 𝔐) : ADS 𝔐 := h.ads
example : RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT1 𝔐 2 := rca₀_entails_rt1 2

/-- Hirst's theorem, and `ADS` with sets or functions. -/
example (𝔐 : Model) [RCA₀ 𝔐] : (∀ k, RT1 𝔐 k) ↔ BSigma0 2 𝔐 := RCA₀.rt1_all_iff_bSigma0_two
example (𝔐 : Model) [RCA₀ 𝔐] : ADS 𝔐 ↔ ADSFun 𝔐 := RCA₀.ads_iff_adsFun

/-- `ACA₀` proves `RT²ₖ` for every `k` of the model, including nonstandard ones. -/
example (𝔐 : Model) [ACA₀ 𝔐] (k : 𝔐.N) : RT2 𝔐 k ∧ SRT2 𝔐 k := ⟨ACA₀.rt2 k, ACA₀.srt2 k⟩
example : ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, RT2 𝔐 k := aca₀_entails_rt2_all

end Ramsey

section Numbers

open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable (𝔐 : Model) [RCA₀ 𝔐] (f : 𝔐.N → 𝔐.N) (a b : 𝔐.N)

/-- `Δ⁰₁` comprehension over a predicate of rationals, side conditions by `rm_definability`. -/
example : {x | qValid x ∧ qLt (qAdd x a) b} ∈ 𝔐.sets := RCA₀.setOf_mem

/-- The Cauchy condition with modulus `2⁻ᵐ` is `Π⁰₁` in `f`. -/
example (hf : f ∈ 𝔐.funs) : 𝔐.DefinablePred (𝚷⁰ 1) fun m ↦ ∀ i j, m ≤ i → m ≤ j →
    qLe (qAbs (qAdd (f i) (qNeg (f j)))) (qInvPow2 m) := by
  rm_definability

/-- The rationals of a model form an ordered field, so Mathlib's tactics apply. -/
example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (q r : QCode V) :
    |q + r| ≤ |q| + |r| := abs_add_le q r
example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (q r : QCode V) :
    (q + r) ^ 2 = q ^ 2 + 2 * q * r + r ^ 2 := by ring
example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (q r s : QCode V) (h₁ : q < r)
    (h₂ : r ≤ s) : q < s := by linarith

end Numbers

section Reals

open ModelReal

variable {𝔐 : Model} [RCA₀ 𝔐]

/-- Real numbers: arithmetic respects `=ℝ`, the order is `Σ⁰₁` and trichotomous, and the
field laws hold up to `=ℝ`. -/
example (x y x' y' : ModelReal 𝔐) (hx : REq x x') (hy : REq y y') :
    REq (x * y + -x) (x' * y' + -x') := (hx.mul hy).add hx.neg
example (x y : ModelReal 𝔐) : (x * y).seq ∈ 𝔐.funs := (x * y).mem_funs
example (x y : ModelReal 𝔐) : x < y ∨ REq x y ∨ y < x := ModelReal.lt_trichotomy x y
example (x y : ModelReal 𝔐) : 𝔐.Definable (𝚺⁰ 1) fun _ : Fin 0 → 𝔐.N ↦ x < y :=
  lt_definable x y
example (x y z : ModelReal 𝔐) : REq (x * (y + z)) (x * y + x * z) := ModelReal.mul_add x y z
example (x : ModelReal 𝔐) (hx : ¬REq x 0) : REq (x * x⁻¹) 1 := ModelReal.mul_inv_cancel hx
example (x : ModelReal 𝔐) : ∃ n : 𝔐.N, x < ofQ (QCode.ofV n) := exists_lt_ofV x

/-- The reals modulo `=ℝ` form an ordered field, so Mathlib's tactics apply. -/
example (a b : RealQuot 𝔐) (h : a < b) : 2 * a < a + b := by linarith
example (a b : RealQuot 𝔐) (ha : 0 < a) (hb : 0 < b) : 0 < a * b + a / b := by positivity
example (a b : RealQuot 𝔐) (ha : a ≠ 0) (hb : b ≠ 0) : a⁻¹ + b⁻¹ = (a + b) / (a * b) := by
  field_simp
  ring
example (q r : QCode 𝔐.N) (h : q < r) : (RealQuot.ofQ q : RealQuot 𝔐) < RealQuot.ofQ r :=
  RealQuot.ofQ_lt_ofQ.2 h

/-- Sequences of reals: monotone convergence and Cauchy completeness are equivalent to `ACA`;
a fast Cauchy sequence converges in `RCA₀`. -/
example : MCT 𝔐 ↔ ACA 𝔐 := RCA₀.mct_iff_aca
example : CauchyComplete 𝔐 ↔ ACA 𝔐 := RCA₀.cauchyComplete_iff_aca
example (x : RealSeq 𝔐) (hx : x.FastCauchy) : x.Converges (RealSeq.fastLim x hx) :=
  RealSeq.converges_fastLim hx
example : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, MCT 𝔐) := Zoo.not_rca₀_entails_mct

/-- Mathlib's `Archimedean` holds in ω-models; every model has the version relative to `𝔐.N`. -/
example (x : RealQuot 𝔐) : ∃ n : 𝔐.N, x < RealQuot.ofV n := RealQuot.exists_lt_ofV x
example (𝓢 : Set (Set ℕ)) [RCA₀ (Model.omega 𝓢)] (x : RealQuot (Model.omega 𝓢)) :
    ∃ n : ℕ, x < n := exists_nat_gt x

end Reals

section Algebra

section RCA

variable {𝔐 : Model} [RCA₀ 𝔐]

/-- The elements of coded structures are Mathlib structures, so Mathlib's tactics apply. -/
example (G : AbGroupCode 𝔐) (a b : G.Elem) : a + b - a = b := by abel
example (R : RingCode 𝔐) (a b : R.Elem) : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by ring
example (K : FieldCode 𝔐) (a : K.Elem) (ha : a ≠ 0) : a * a⁻¹ = 1 := by field_simp
example (K : FieldCode 𝔐) (V : VectorSpaceCode K) (a : K.Elem) (v w : V.Elem) :
    a • (v + w) - a • v = a • w := by module

/-- Sums have any number of the model as their length, and are definable. -/
example (R : RingCode 𝔐) (a : R.Elem) (n : 𝔐.N) : 𝔐.DefinablePred (𝚺⁰ 1)
    fun m ↦ R.sum (fun i ↦ a * R.ofCode i) n = R.ofCode m := by rm_definability

end RCA

/-- Countable algebra in `RCA₀`: every countable abelian group has a divisible closure. -/
example (𝔐 : Model) [RCA₀ 𝔐] (A : AbGroupCode 𝔐) :
    ∃ (D : AbGroupCode 𝔐) (h : A.Elem →+ D.Elem), AbGroupCode.IsDivisibleClosure h :=
  RCA₀.exists_isDivisibleClosure A

/-- Countable algebra in `RCA₀`: every injective group is divisible. -/
example (𝔐 : Model) [RCA₀ 𝔐] (D : AbGroupCode 𝔐) (h : D.IsInjective) : D.IsDivisible :=
  h.isDivisible

/-- Countable algebra equivalent to `ACA`. -/
example (𝔐 : Model) [RCA₀ 𝔐] : VectorSpaceBasis 𝔐 ↔ ACA 𝔐 := RCA₀.vectorSpaceBasis_iff_aca
example (𝔐 : Model) [RCA₀ 𝔐] : RatVectorSpaceBasis 𝔐 ↔ ACA 𝔐 := RCA₀.ratVectorSpaceBasis_iff_aca
example (𝔐 : Model) [RCA₀ 𝔐] : TorsionSubgroup 𝔐 ↔ ACA 𝔐 := RCA₀.torsionSubgroup_iff_aca
example (𝔐 : Model) [RCA₀ 𝔐] : DivisibleInjective 𝔐 ↔ ACA 𝔐 := RCA₀.divisibleInjective_iff_aca
example (𝔐 : Model) [RCA₀ 𝔐] : DivisibleClosureUnique 𝔐 ↔ ACA 𝔐 :=
  RCA₀.divisibleClosureUnique_iff_aca
example (𝔐 : Model) [RCA₀ 𝔐] : StrongDivisibleClosure 𝔐 ↔ ACA 𝔐 :=
  RCA₀.strongDivisibleClosure_iff_aca
example (𝔐 : Model) [RCA₀ 𝔐] : MaximalIdeal 𝔐 ↔ ACA 𝔐 := RCA₀.maximalIdeal_iff_aca
example (𝔐 : Model) [RCA₀ 𝔐] : DomainMaximalIdeal 𝔐 ↔ ACA 𝔐 := RCA₀.domainMaximalIdeal_iff_aca

/-- Countable algebra equivalent to `WKL`. -/
example (𝔐 : Model) [RCA₀ 𝔐] : PrimeIdeal 𝔐 ↔ WKL 𝔐 := RCA₀.primeIdeal_iff_wkl
example (𝔐 : Model) [RCA₀ 𝔐] : RadicalIdeal 𝔐 ↔ WKL 𝔐 := RCA₀.radicalIdeal_iff_wkl
example (𝔐 : Model) [RCA₀ 𝔐] : RealFieldOrderable 𝔐 ↔ WKL 𝔐 := RCA₀.realFieldOrderable_iff_wkl

/-- Countable algebra in `ACA₀`. -/
example (𝔐 : Model) [ACA₀ 𝔐] : VectorSpaceBasis 𝔐 := ACA₀.vectorSpaceBasis
example (𝔐 : Model) [ACA₀ 𝔐] : MaximalIdeal 𝔐 := ACA₀.maximalIdeal
example (𝔐 : Model) [ACA₀ 𝔐] : TorsionSubgroup 𝔐 := ACA₀.torsionSubgroup
example (𝔐 : Model) [ACA₀ 𝔐] : DivisibleInjective 𝔐 := ACA₀.divisibleInjective
example (𝔐 : Model) [ACA₀ 𝔐] : StrongDivisibleClosure 𝔐 := ACA₀.strongDivisibleClosure

/-- Countable algebra in `WKL₀`. -/
example (𝔐 : Model) [WKL₀ 𝔐] : RealFieldOrderable 𝔐 := WKL₀.realFieldOrderable
example (𝔐 : Model) [WKL₀ 𝔐] : PrimeIdeal 𝔐 := WKL₀.primeIdeal

/-- Countable algebra that a subsystem does not prove. -/
example : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, PrimeIdeal 𝔐) := Zoo.not_rca₀_entails_primeIdeal
example : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RealFieldOrderable 𝔐) :=
  Zoo.not_rca₀_entails_realFieldOrderable
example : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, MaximalIdeal 𝔐) := Zoo.not_wkl₀_entails_maximalIdeal
example : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, VectorSpaceBasis 𝔐) :=
  Zoo.not_wkl₀_entails_vectorSpaceBasis
example : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, TorsionSubgroup 𝔐) :=
  Zoo.not_wkl₀_entails_torsionSubgroup
example : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, DivisibleInjective 𝔐) :=
  Zoo.not_wkl₀_entails_divisibleInjective
example : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, DivisibleClosureUnique 𝔐) :=
  Zoo.not_wkl₀_entails_divisibleClosureUnique
example : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, StrongDivisibleClosure 𝔐) :=
  Zoo.not_wkl₀_entails_strongDivisibleClosure

end Algebra

section LowBasis

open Model FFL.FirstOrder FFL.SecondOrder

/-- The low basis theorem, relativized to a set `A`. -/
example (A : Set ℕ) {T : Set ℕ} (hT : (omega {A}).DefinablePred (𝚷⁰ 1) (· ∈ T))
    (hBT : IsBinaryTree T) (hlen : ∀ L : ℕ, ∃ s ∈ T, lh s = L) :
    ∃ P, IsPath T P ∧ Low {A} P :=
  exists_isPath_low A hT hBT hlen

/-- Every infinite computable binary tree has a low path. -/
example {T : Set ℕ} (hT : ComputablePred (· ∈ T)) (hBT : IsBinaryTree T)
    (hinf : IsInfinite T) : ∃ P, IsPath T P ∧ Low {∅} P :=
  exists_isPath_low_of_computablePred hT hBT hinf

/-- Without parameters: a low path, and a `Δ⁰₂` path (Kreisel). -/
example {T : Set ℕ} (hT : ComputablePred (· ∈ T)) (hBT : IsBinaryTree T)
    (hinf : IsInfinite T) : ∃ P, IsPath T P ∧ Low ∅ P :=
  exists_isPath_low_empty_of_computablePred hT hBT hinf
example {T : Set ℕ} (hT : ComputablePred (· ∈ T)) (hBT : IsBinaryTree T)
    (hinf : IsInfinite T) : ∃ P, IsPath T P ∧ (omega ∅).DeltaDefinablePred 2 (· ∈ P) :=
  exists_isPath_deltaDefinable_of_computablePred hT hBT hinf

/-- An ω-model of `WKL₀` of low sets, which therefore fails `ACA₀`. -/
example : ∃ 𝓢 : Set (Set ℕ), WKL₀ (omega 𝓢) ∧ ∀ X ∈ 𝓢, Low ∅ X := exists_wkl₀_low
example : ∃ 𝓢 : Set (Set ℕ), WKL₀ (omega 𝓢) ∧ ¬ACA₀ (omega 𝓢) :=
  ⟨lowSets, wkl₀_lowSets, not_aca₀_lowSets⟩

end LowBasis

/-! The examples of `README.md`, without the comments. -/

section README

variable {𝔐 : Model} [RCA₀ 𝔐] {X Y : Set 𝔐.N}

example (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : {x | x ∈ X ∧ x + 1 ∉ Y} ∈ 𝔐.sets :=
  RCA₀.setOf_mem

example (hX : X ∈ 𝔐.sets) (hne : ∃ a, a ∈ X) : ∃ x ∈ X, ∀ y < x, y ∉ X := by
  obtain ⟨a, ha⟩ := hne
  exact RCA₀.least_number (P := (· ∈ X)) ha

example : ∃ f ∈ 𝔐.funs, f 0 = 1 ∧ ∀ n, f (n + 1) = (n + 1) * f n :=
  RCA₀.primrec 1 (g := fun n y ↦ (n + 1) * y)

example : KL 𝔐 ↔ ACA 𝔐 := RCA₀.kl_iff_aca

example : ¬(RCA₀ ⊨ₛ ACA) := not_rca₀_entails_aca
example : ¬(WKL₀ ⊨ₛ ACA) := not_wkl₀_entails_aca

end README

/-! ## Axioms

Each headline result of the landing page depends only on Lean's standard axioms `propext`,
`Classical.choice` and `Quot.sound`: no `sorryAx`, no project-specific axiom. -/

/--
info: 'ReverseMath.RCA₀.setOf_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.setOf_mem

/--
info: 'ReverseMath.RCA₀.induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.induction

/--
info: 'ReverseMath.RCA₀.primrec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.primrec

/--
info: 'ReverseMath.RCA₀.bounded_sigma01_comprehension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.bounded_sigma01_comprehension

/--
info: 'ReverseMath.QCode.instField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.QCode.instField

/--
info: 'ReverseMath.RealQuot.instField' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RealQuot.instField

/--
info: 'ReverseMath.RCA₀.aca_iff_sigma01CA' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.aca_iff_sigma01CA

/--
info: 'ReverseMath.RCA₀.aca_iff_rangeInj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.aca_iff_rangeInj

/--
info: 'ReverseMath.RCA₀.mct_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.mct_iff_aca

/--
info: 'ReverseMath.RCA₀.cauchyComplete_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.cauchyComplete_iff_aca

/--
info: 'ReverseMath.RCA₀.kl_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.kl_iff_aca

/--
info: 'ReverseMath.ACA₀.wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.wkl

/--
info: 'ReverseMath.RCA₀.wkl_iff_sigma01Sep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.wkl_iff_sigma01Sep

/--
info: 'ReverseMath.RCA₀.wkl_iff_wklFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.wkl_iff_wklFun

/--
info: 'ReverseMath.RCA₀.wf_iff_exists_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.wf_iff_exists_minimal

/--
info: 'ReverseMath.RCA₀.wo_iff_exists_least' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.wo_iff_exists_least

/--
info: 'ReverseMath.ACA₀.transfinite_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.transfinite_induction

/--
info: 'ReverseMath.ACA₀.isHierarchy_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.isHierarchy_unique

/--
info: 'ReverseMath.Pi11CA₀.toATR₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Pi11CA₀.toATR₀

/--
info: 'ReverseMath.RCA₀.comprehension_pi_iff_sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.comprehension_pi_iff_sigma

/--
info: 'ReverseMath.Sigma1DC₀.toSigma1AC₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Sigma1DC₀.toSigma1AC₀

/--
info: 'ReverseMath.Sigma1AC₀.delta1CA' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Sigma1AC₀.delta1CA

/--
info: 'ReverseMath.Sigma1AC₀.pi1_comprehension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Sigma1AC₀.pi1_comprehension

/--
info: 'ReverseMath.Sigma1AC₀.toPi11CA₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Sigma1AC₀.toPi11CA₀

/--
info: 'ReverseMath.Model.recSets_subset_of_rca₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.recSets_subset_of_rca₀

/--
info: 'ReverseMath.Model.arithSets_subset_of_aca₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.arithSets_subset_of_aca₀

/--
info: 'ReverseMath.not_rca₀_entails_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_rca₀_entails_aca

/--
info: 'ReverseMath.not_rca₀_entails_wkl₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_rca₀_entails_wkl₀

/--
info: 'ReverseMath.not_wkl₀_entails_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_wkl₀_entails_aca

/--
info: 'ReverseMath.Model.exists_isPath_low_of_mem_deltaClosure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.exists_isPath_low_of_mem_deltaClosure

/--
info: 'ReverseMath.Model.exists_wkl₀_low' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.exists_wkl₀_low

/--
info: 'ReverseMath.Model.not_aca₀_lowSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.not_aca₀_lowSets

/--
info: 'ReverseMath.not_aca₀_entails_atr₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_aca₀_entails_atr₀

/--
info: 'ReverseMath.not_aca₀_entails_sigma1AC₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_aca₀_entails_sigma1AC₀

/--
info: 'ReverseMath.Model.sigma1AC_full' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.sigma1AC_full

/--
info: 'ReverseMath.Model.sigma1DC_full' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.sigma1DC_full

/--
info: 'ReverseMath.not_rca₀_entails_con_isigma1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_rca₀_entails_con_isigma1

/--
info: 'ReverseMath.not_aca₀_entails_con_peano' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_aca₀_entails_con_peano

/--
info: 'ReverseMath.rca₀_iff_rca₀Star' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.rca₀_iff_rca₀Star

/--
info: 'ReverseMath.RCA₀.rt1_nat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.rt1_nat

/--
info: 'ReverseMath.RCA₀.rt1_all_iff_bSigma0_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.rt1_all_iff_bSigma0_two

/--
info: 'ReverseMath.ACA₀.rt2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.rt2

/--
info: 'ReverseMath.ACA₀.srt2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.srt2

/--
info: 'ReverseMath.RCA₀.ads_iff_adsFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.ads_iff_adsFun

/--
info: 'ReverseMath.rca₀_iff_models_rca₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.rca₀_iff_models_rca₀

/--
info: 'ReverseMath.aca₀_iff_models_aca₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.aca₀_iff_models_aca₀

/--
info: 'ReverseMath.Deduction.rca₀_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Deduction.rca₀_sound

/--
info: 'ReverseMath.Deduction.aca₀_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Deduction.aca₀_sound

/--
info: 'ReverseMath.Deduction.rca₀_not_proves_haltingComprehension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Deduction.rca₀_not_proves_haltingComprehension

/-! ## Comparability of countable well-orderings -/

section Comparability

open Model

variable {𝔐 : Model.{0}}

/-- `ATR₀` proves that any two countable well-orderings are comparable. -/
example [ATR₀ 𝔐] {X Y : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) (hXo : WO X) (hYo : WO Y) :
    (∃ F ∈ 𝔐.sets, IsInitIso X Y F) ∨ ∃ F ∈ 𝔐.sets, IsInitIso Y X F :=
  ATR₀.cwo X hX Y hY hXo hYo

example : ATR₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CWO 𝔐 := Zoo.atr₀_entails_cwo

/--
info: 'ReverseMath.ATR₀.cwo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ATR₀.cwo

/--
info: 'ReverseMath.Zoo.atr₀_entails_cwo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.atr₀_entails_cwo

end Comparability

/-! ### Least upper bounds and the Bolzano–Weierstrass theorem -/

section Analysis

variable {𝔐 : Model} [RCA₀ 𝔐]

example : SeqSup 𝔐 ↔ ACA 𝔐 := RCA₀.seqSup_iff_aca
example : BolzanoWeierstrass 𝔐 ↔ ACA 𝔐 := RCA₀.bolzanoWeierstrass_iff_aca
example (h : BolzanoWeierstrass 𝔐) : MCT 𝔐 := RCA₀.mct_of_bolzanoWeierstrass h
example (h : SeqSup 𝔐) : MCT 𝔐 := RCA₀.mct_of_seqSup h
example : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, SeqSup 𝔐 := aca₀_iff_seqSup 𝔐
example : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, BolzanoWeierstrass 𝔐 := aca₀_iff_bolzanoWeierstrass 𝔐

end Analysis

example : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SeqSup 𝔐) := Zoo.not_rca₀_entails_seqSup
example : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, BolzanoWeierstrass 𝔐) :=
  Zoo.not_rca₀_entails_bolzanoWeierstrass

/--
info: 'ReverseMath.RCA₀.seqSup_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.seqSup_iff_aca

/--
info: 'ReverseMath.RCA₀.bolzanoWeierstrass_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.bolzanoWeierstrass_iff_aca

/--
info: 'ReverseMath.aca₀_iff_seqSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.aca₀_iff_seqSup

/--
info: 'ReverseMath.aca₀_iff_bolzanoWeierstrass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.aca₀_iff_bolzanoWeierstrass

/--
info: 'ReverseMath.Zoo.not_rca₀_entails_seqSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_rca₀_entails_seqSup

/--
info: 'ReverseMath.Zoo.not_rca₀_entails_bolzanoWeierstrass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_rca₀_entails_bolzanoWeierstrass

/--
info: 'ReverseMath.RCA₀.exists_strictMono_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.exists_strictMono_mem

/-! ## Intersections of ω-models -/

/--
info: 'ReverseMath.Model.recSets_eq_sInter_rca₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.recSets_eq_sInter_rca₀

/--
info: 'ReverseMath.Model.recSets_eq_sInter_wkl₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.recSets_eq_sInter_wkl₀

/--
info: 'ReverseMath.Model.arithSets_eq_sInter_aca₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.arithSets_eq_sInter_aca₀

/--
info: 'ReverseMath.Model.not_exists_minimum_wkl₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.not_exists_minimum_wkl₀

section Trees

/-! Bounded König's lemma and the Kleene–Brouwer ordering. -/

variable {𝔐 : Model} {T : Set 𝔐.N}

example [RCA₀ 𝔐] : BoundedKL 𝔐 ↔ WKL 𝔐 := RCA₀.boundedKL_iff_wkl

example : WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, BoundedKL 𝔐 := wkl₀_iff_boundedKL 𝔐

example [RCA₀ 𝔐] (hT : IsTree T) : Model.LO (kleeneBrouwer T) := Model.lo_kleeneBrouwer hT

example [ACA₀ 𝔐] (hTs : T ∈ 𝔐.sets) (hT : IsTree T) :
    Model.WO (kleeneBrouwer T) ↔ ¬∃ f ∈ 𝔐.funs, IsFunPath T f :=
  ACA₀.wo_kleeneBrouwer_iff hTs hT

/--
info: 'ReverseMath.RCA₀.boundedKL_iff_wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.boundedKL_iff_wkl

/--
info: 'ReverseMath.wkl₀_iff_boundedKL' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.wkl₀_iff_boundedKL

/--
info: 'ReverseMath.Model.lo_kleeneBrouwer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.lo_kleeneBrouwer

/--
info: 'ReverseMath.RCA₀.kleeneBrouwer_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.kleeneBrouwer_mem

/--
info: 'ReverseMath.RCA₀.not_wf_kleeneBrouwer_of_isFunPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.not_wf_kleeneBrouwer_of_isFunPath

/--
info: 'ReverseMath.ACA₀.exists_isFunPath_of_not_wf_kleeneBrouwer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.exists_isFunPath_of_not_wf_kleeneBrouwer

/--
info: 'ReverseMath.ACA₀.wo_kleeneBrouwer_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.wo_kleeneBrouwer_iff

end Trees

section HeineBorel

variable {𝔐 : Model} [RCA₀ 𝔐]


/-- The Heine–Borel covering lemma for `[0, 1]` is equivalent to `WKL` over `RCA₀`. -/
example : HeineBorel 𝔐 ↔ WKL 𝔐 := RCA₀.heineBorel_iff_wkl
example : WKL 𝔐 → HeineBorel 𝔐 := RCA₀.heineBorel_of_wkl
example : HeineBorel 𝔐 → WKL 𝔐 := RCA₀.wkl_of_heineBorel
example : WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, HeineBorel 𝔐 := wkl₀_iff_heineBorel 𝔐
example : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, HeineBorel 𝔐) := Zoo.not_rca₀_entails_heineBorel

end HeineBorel

/--
info: 'ReverseMath.RCA₀.heineBorel_of_wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.heineBorel_of_wkl

/--
info: 'ReverseMath.RCA₀.wkl_of_heineBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.wkl_of_heineBorel

/--
info: 'ReverseMath.RCA₀.heineBorel_iff_wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.heineBorel_iff_wkl

/--
info: 'ReverseMath.wkl₀_iff_heineBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.wkl₀_iff_heineBorel

/--
info: 'ReverseMath.Zoo.not_rca₀_entails_heineBorel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_rca₀_entails_heineBorel

section MetricSpaces

variable {𝔐 : Model} [RCA₀ 𝔐]

/-- The distance of two reals, as points of the space `ℝ`, is `|x - y|`. -/
example (x y : ModelReal 𝔐) :
    RealQuot.mk ((MetricCode.Point.ofReal x).dist (MetricCode.Point.ofReal y)) =
      |RealQuot.mk x - RealQuot.mk y| := MetricCode.mk_dist_real _ _

/-- A function maps equal points to equal points. -/
example {X Y : MetricCode 𝔐} (F : ContFun X Y) {x x' : X.Point} (h : x ≈ x') : F x ≈ F x' :=
  F.eval_congr h

/-- `[0, 1]` is compact, provably in `RCA₀`. -/
example : (MetricCode.unitInterval 𝔐).IsCompact := MetricCode.isCompact_unitInterval

/-- The intermediate value theorem holds in every model of `RCA₀`. -/
example : RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, IntermediateValue 𝔐 :=
  fun _ h ↦ ⟨h, RCA₀.intermediateValue⟩

/-- The Baire category theorem holds in every model of `RCA₀`. -/
example : RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, BaireCategory 𝔐 :=
  fun _ h ↦ ⟨h, RCA₀.baireCategory⟩

/-- In every model of `RCA₀`, no sequence lists all reals, or all points of a complete separable
metric space without isolated points. -/
example : RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RealUncountable 𝔐 ∧ PerfectUncountable 𝔐 :=
  fun _ h ↦ ⟨h, RCA₀.realUncountable, RCA₀.perfectUncountable⟩

/-- In every model of `RCA₀`, complete separable metric spaces are paracompact. -/
example : RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Paracompactness 𝔐 :=
  fun _ h ↦ ⟨h, RCA₀.paracompactness _⟩

/-- Urysohn's lemma holds in every model of `RCA₀`. -/
example : RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, UrysohnLemma 𝔐 :=
  fun _ h ↦ ⟨h, RCA₀.urysohnLemma _⟩

/-- In every model of `RCA₀`, a continuous function on a closed set extends up to an error. -/
example : RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ApproximateExtension 𝔐 :=
  fun _ h ↦ ⟨h, RCA₀.approximateExtension _⟩

/-- The Tietze extension theorem holds in every model of `RCA₀`, for functions with values in an
interval and for functions with values in `ℝ`. -/
example : RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, TietzeExtension 𝔐 ∧ RealTietzeExtension 𝔐 :=
  fun _ h ↦ ⟨h, RCA₀.tietzeExtension _, RCA₀.realTietzeExtension _⟩

example : CompactHeineBorel 𝔐 ↔ WKL 𝔐 := RCA₀.compactHeineBorel_iff_wkl
example : WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, CompactHeineBorel 𝔐 := wkl₀_iff_compactHeineBorel 𝔐
example : CompactSeqCompact 𝔐 ↔ ACA 𝔐 := RCA₀.compactSeqCompact_iff_aca
example : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, CompactSeqCompact 𝔐 := aca₀_iff_compactSeqCompact 𝔐
example : OmegaPowWO 𝔐 ↔ ACA 𝔐 := RCA₀.omegaPowWO_iff_aca
example : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, OmegaPowWO 𝔐 := aca₀_iff_omegaPowWO 𝔐
example {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (h : Model.LO X) :
    Model.WeakWO (Model.omegaPow X) ↔ Model.WO X := RCA₀.weakWO_omegaPow_iff hX h
example : Model.WeakWO (Model.omegaPow (leSet : Set 𝔐.N)) := RCA₀.weakWO_omegaPow_leSet
example (h : WeakWOImpWO 𝔐) : ACA 𝔐 := RCA₀.aca_of_weakWOImpWO h
example : MetricCauchyComplete 𝔐 ↔ ACA 𝔐 := RCA₀.metricCauchyComplete_iff_aca
example : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, MetricCauchyComplete 𝔐 := aca₀_iff_metricCauchyComplete 𝔐

/-- The theorems about continuous functions on `[0, 1]` are equivalent to `WKL` over `RCA₀`. -/
example : CompactModulus 𝔐 ↔ WKL 𝔐 := RCA₀.compactModulus_iff_wkl
example : UnitUniformContinuity 𝔐 ↔ WKL 𝔐 := RCA₀.unitUniformContinuity_iff_wkl
example : UnitBoundedness 𝔐 ↔ WKL 𝔐 := RCA₀.unitBoundedness_iff_wkl
example : UnitSupremum 𝔐 ↔ WKL 𝔐 := RCA₀.unitSupremum_iff_wkl
example : UnitSupremumAttained 𝔐 ↔ WKL 𝔐 := RCA₀.unitSupremumAttained_iff_wkl
example : UnitMaximum 𝔐 ↔ WKL 𝔐 := RCA₀.unitMaximum_iff_wkl
example : WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, UnitMaximum 𝔐 := wkl₀_iff_unitMaximum 𝔐

end MetricSpaces

/--
info: 'ReverseMath.MetricCode.ContCode.Defined.exists_hasValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.MetricCode.ContCode.Defined.exists_hasValue

/--
info: 'ReverseMath.RCA₀.intermediateValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.intermediateValue

/--
info: 'ReverseMath.RCA₀.baireCategory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.baireCategory

/--
info: 'ReverseMath.RCA₀.realUncountable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.realUncountable

/--
info: 'ReverseMath.RCA₀.perfectUncountable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.perfectUncountable

/--
info: 'ReverseMath.RCA₀.paracompactness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.paracompactness

/--
info: 'ReverseMath.RCA₀.urysohnLemma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.urysohnLemma

/--
info: 'ReverseMath.RCA₀.approximateExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.approximateExtension

/--
info: 'ReverseMath.RCA₀.tietzeExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.tietzeExtension

/--
info: 'ReverseMath.RCA₀.realTietzeExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.realTietzeExtension

/--
info: 'ReverseMath.RCA₀.compactHeineBorel_iff_wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.compactHeineBorel_iff_wkl

/--
info: 'ReverseMath.RCA₀.exists_uniform_subcover_of_wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.exists_uniform_subcover_of_wkl

/--
info: 'ReverseMath.RCA₀.compactSeqCompact_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.compactSeqCompact_iff_aca

/--
info: 'ReverseMath.RCA₀.omegaPowWO_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.omegaPowWO_iff_aca

/--
info: 'ReverseMath.RCA₀.weakWO_omegaPow_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.weakWO_omegaPow_iff

/--
info: 'ReverseMath.RCA₀.metricCauchyComplete_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.metricCauchyComplete_iff_aca

/--
info: 'ReverseMath.RCA₀.compactModulus_iff_wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.compactModulus_iff_wkl

/--
info: 'ReverseMath.RCA₀.unitUniformContinuity_iff_wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.unitUniformContinuity_iff_wkl

/--
info: 'ReverseMath.RCA₀.unitBoundedness_iff_wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.unitBoundedness_iff_wkl

/--
info: 'ReverseMath.RCA₀.unitSupremum_iff_wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.unitSupremum_iff_wkl

/--
info: 'ReverseMath.RCA₀.unitSupremumAttained_iff_wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.unitSupremumAttained_iff_wkl

/--
info: 'ReverseMath.RCA₀.unitMaximum_iff_wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.unitMaximum_iff_wkl

/--
info: 'ReverseMath.Zoo.not_rca₀_entails_unitMaximum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_rca₀_entails_unitMaximum

/--
info: 'ReverseMath.Zoo.not_wkl₀_entails_compactSeqCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_wkl₀_entails_compactSeqCompact

section RamseyTriples

/-! `RT²₂` implies `CAC` and `ADS`; `RT³₂ ↔ ACA` over `RCA₀`; `ACA₀` proves `RT³`. -/

example (𝔐 : Model) [RCA₀ 𝔐] (h : RT2 𝔐 2) : CAC 𝔐 ∧ ADS 𝔐 := ⟨h.cac, h.ads⟩
example : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 2) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADS 𝔐 := rt2_entails_ads
example (𝔐 : Model) [RCA₀ 𝔐] (h : RT3 𝔐 5) : RT3 𝔐 2 ∧ RT2 𝔐 5 :=
  ⟨h.mono (by exact_mod_cast (by decide : 2 ≤ 5)), h.rt2⟩
example (𝔐 : Model) [RCA₀ 𝔐] (h : RT3 𝔐 2) : RangeInj 𝔐 ∧ ACA 𝔐 :=
  ⟨RCA₀.rangeInj_of_rt3 h, RCA₀.aca_of_rt3 h⟩
example (𝔐 : Model) [RCA₀ 𝔐] : RT3 𝔐 2 ↔ ACA 𝔐 := RCA₀.rt3_iff_aca
example (𝔐 : Model) [ACA₀ 𝔐] (k : 𝔐.N) : RT3 𝔐 k := ACA₀.rt3 k
example : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT3 𝔐 2) ⊨ₛ ACA₀ := rt3_entails_aca₀
example : ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, RT3 𝔐 k := aca₀_entails_rt3_all
example : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT3 𝔐 (2 : ℕ)) := Zoo.not_wkl₀_entails_rt3 le_rfl
example : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT3 𝔐 (2 : ℕ)) := Zoo.not_rca₀_entails_rt3 le_rfl

/--
info: 'ReverseMath.RT2.cac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RT2.cac

/--
info: 'ReverseMath.RT2.ads' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RT2.ads

/--
info: 'ReverseMath.RCA₀.exists_increasing_enum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.exists_increasing_enum

/--
info: 'ReverseMath.RCA₀.rangeInj_of_rt3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.rangeInj_of_rt3

/--
info: 'ReverseMath.RCA₀.aca_of_rt3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.aca_of_rt3

/--
info: 'ReverseMath.ACA₀.rt3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.rt3

/--
info: 'ReverseMath.RCA₀.rt3_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.rt3_iff_aca

/--
info: 'ReverseMath.Zoo.not_wkl₀_entails_rt3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_wkl₀_entails_rt3

/--
info: 'ReverseMath.Zoo.not_rca₀_entails_rt3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_rca₀_entails_rt3

end RamseyTriples

section RamseyExponents

/-! `RTⁿₖ` for `n = 1, 2, 3` is `RT1`, `RT2`, `RT3`; over `RCA₀`, `RTⁿ₂ ↔ ACA` for every standard
`n ≥ 3`; `ACA₀` proves `RTⁿ` for every standard `n`; `WKL₀` and `RCA₀` do not prove `RTⁿₖ` for
`n, k ≥ 2`. -/

example (𝔐 : Model) [RCA₀ 𝔐] (k : 𝔐.N) :
    (RT 𝔐 1 k ↔ RT1 𝔐 k) ∧ (RT 𝔐 2 k ↔ RT2 𝔐 k) ∧ (RT 𝔐 3 k ↔ RT3 𝔐 k) :=
  ⟨RCA₀.rt_one_iff, RCA₀.rt_two_iff, RCA₀.rt_three_iff⟩
example (𝔐 : Model) [RCA₀ 𝔐] : RT 𝔐 4 2 ↔ ACA 𝔐 := RCA₀.rt_iff_aca (by decide)
example (𝔐 : Model) [RCA₀ 𝔐] : (∀ k, RT 𝔐 5 k) ↔ ACA 𝔐 := RCA₀.rt_all_iff_aca (by decide)
example (𝔐 : Model) [ACA₀ 𝔐] (n : ℕ) (k : 𝔐.N) : RT 𝔐 n k := ACA₀.rt n k
example : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT 𝔐 4 2) ⊨ₛ ACA₀ := rt_entails_aca₀ (by decide)
example (n : ℕ) : ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, RT 𝔐 n k := aca₀_entails_rt_all n
example : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT 𝔐 4 (2 : ℕ)) :=
  Zoo.not_wkl₀_entails_rt (by decide) le_rfl
example : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 2) := Zoo.not_rca₀_entails_rt2

/--
info: 'ReverseMath.RCA₀.rt_three_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.rt_three_iff

/--
info: 'ReverseMath.ACA₀.rt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.rt

/--
info: 'ReverseMath.RCA₀.rt_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.rt_iff_aca

/--
info: 'ReverseMath.RCA₀.rt_all_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.rt_all_iff_aca

/--
info: 'ReverseMath.Zoo.not_wkl₀_entails_rt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_wkl₀_entails_rt

/--
info: 'ReverseMath.Zoo.not_rca₀_entails_rt2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_rca₀_entails_rt2

end RamseyExponents

section Higman

/-! Higman's lemma implies arithmetical comprehension over `RCA₀`. -/

/-- The definition of a well quasi-ordering, written out. -/
example (𝔐 : Model) [RCA₀ 𝔐] {Q : Set 𝔐.N} (h : Model.WQO Q) {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hQ : ∀ n, ⟪f n, f n⟫ ∈ Q) : ∃ i j, i < j ∧ ⟪f i, f j⟫ ∈ Q := h.good hf hQ
example (𝔐 : Model) [RCA₀ 𝔐] {X : Set 𝔐.N} (h : Model.WO X) : Model.WQO X := RCA₀.wqo_of_wo h
example (𝔐 : Model) [RCA₀ 𝔐] (h : HigmanLemma 𝔐) : ACA 𝔐 := RCA₀.aca_of_higmanLemma h
example : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, HigmanLemma 𝔐) := Zoo.not_wkl₀_entails_higmanLemma

/--
info: 'ReverseMath.RCA₀.aca_of_higmanLemma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.aca_of_higmanLemma

end Higman

section RamseyAll

/-! Ramsey's theorem `RT` for all exponents of the model, standard or not, is equivalent to `ACA₀′`
over `RCA₀`, so `ACA₀` does not prove it. For a standard exponent `n`, the statement `RTInternal`
used in `RT` is equivalent to `RTⁿₖ`. -/

example (𝔐 : Model) [RCA₀ 𝔐] : RTAll 𝔐 ↔ ACA₀Prime 𝔐 := RCA₀.rtAll_iff_aca₀Prime
example (𝔐 : Model) [RCA₀ 𝔐] (n : ℕ) (k : 𝔐.N) : RTInternal 𝔐 (n : 𝔐.N) k ↔ RT 𝔐 n k :=
  RCA₀.rtInternal_natCast_iff n k
example : ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RTAll 𝔐) := Zoo.not_aca₀_entails_rtAll

/-! Equivalents of `RT` about the iterated powers `ω_n^X` and about arrays `[ℕ]ⁿ⁺¹ → ℕⁿ × X`, and
the generalized Higman lemma, which implies `RT`. -/

example (𝔐 : Model) [RCA₀ 𝔐] : IterOmegaPowWO 𝔐 ↔ RTAll 𝔐 := RCA₀.iterOmegaPowWO_iff_rtAll
example (𝔐 : Model) [RCA₀ 𝔐] : GoodArrays 𝔐 ↔ RTAll 𝔐 := RCA₀.goodArrays_iff_rtAll
example (𝔐 : Model) [RCA₀ 𝔐] (h : GeneralizedHigman 𝔐) : RTAll 𝔐 :=
  RCA₀.rtAll_of_generalizedHigman h
example (𝔐 : Model) [RCA₀ 𝔐] {X : Set 𝔐.N} (h : Model.WO X) : Model.BQO X := RCA₀.bqo_of_wo h
example (𝔐 : Model) [RCA₀ 𝔐] : Model.IsBarrier {s : 𝔐.N | Model.IsIncTuple 2 Set.univ s} :=
  RCA₀.isBarrier_isIncTuple (by simp)
example : ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, GeneralizedHigman 𝔐) :=
  Zoo.not_aca₀_entails_generalizedHigman

/-- The generalized Higman lemma written out: let `≤_Q` be a better quasi-ordering of a set of
numbers, `B` a barrier and `f` a map that gives a finite sequence in `Q` for every `s` in `B`. Then
there are `s` and `t` in `B` with `s ◁ t` (`t` continues `s` after its first entry) and a strictly
increasing map `e` of the places of `f s` to places of `f t`, such that the entry of `f s` at every
place `i` is `≤_Q` the entry of `f t` at the place `e i`. -/
example (𝔐 : Model) [RCA₀ 𝔐] (h : GeneralizedHigman 𝔐) {Q B : Set 𝔐.N} {f : 𝔐.N → 𝔐.N}
    (hQ : Q ∈ 𝔐.sets) (hQb : Model.BQO Q) (hB : B ∈ 𝔐.sets) (hBb : Model.IsBarrier B)
    (hf : f ∈ 𝔐.funs) (hfQ : ∀ s ∈ B, Seq (f s) ∧ ∀ i < lh (f s), znth (f s) i ∈ Model.field Q) :
    ∃ s ∈ B, ∃ t ∈ B, Model.ShiftLT s t ∧
      ∃ e, Model.IsIncTuple (lh (f s)) {j | j < lh (f t)} e ∧
        ∀ i < lh (f s), ⟪znth (f s) i, znth (f t) (znth e i)⟫ ∈ Q := by
  obtain ⟨s, hs, t, ht, hst, hle⟩ := (h Q hQ hQb).good hB hBb hf fun s hs ↦
    RCA₀.mem_field_higman.2 (hfQ s hs)
  exact ⟨s, hs, t, ht, hst, (Model.pair_mem_higman.1 hle).2.2⟩

/--
info: 'ReverseMath.RCA₀.goodArrays_iff_rtAll' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.goodArrays_iff_rtAll

/--
info: 'ReverseMath.Zoo.not_aca₀_entails_generalizedHigman' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_aca₀_entails_generalizedHigman

/-- `RT` written out, as proved in `ACA₀′`: for all numbers `n` and `k` of the model, every coloring
of the increasing sequences of length `n` with `k` colors has an infinite homogeneous set. -/
example (𝔐 : Model) [ACA₀Prime 𝔐] (n k : 𝔐.N) (c : 𝔐.N → 𝔐.N) (hc : c ∈ 𝔐.funs)
    (hk : ∀ s, Model.IsIncTuple n Set.univ s → c s < k) :
    ∃ H ∈ 𝔐.sets, (∀ m, ∃ x ∈ H, m < x) ∧ ∃ a, ∀ s, Model.IsIncTuple n H s → c s = a :=
  ACA₀Prime.rtAll n k c hc hk

/--
info: 'ReverseMath.RCA₀.rtAll_iff_aca₀Prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.rtAll_iff_aca₀Prime

/--
info: 'ReverseMath.RCA₀.rtInternal_natCast_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.rtInternal_natCast_iff

/--
info: 'ReverseMath.Zoo.not_aca₀_entails_rtAll' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_aca₀_entails_rtAll

end RamseyAll

section SlowReals

/-! Reals as Cauchy sequences without a rate: ordered field, completeness, suprema and monotone
convergence in `RCA₀`; a rate `↔ ACA`; finite sets and the intermediate value theorem `↔ BΣ⁰₂`;
Bolzano–Weierstrass, Heine–Borel, uniform continuity, extreme values and boundedness
`↔ COH + BΣ⁰₂`. -/

variable {𝔐 : Model} [RCA₀ 𝔐]

noncomputable example : Field (SlowRealQuot 𝔐) := inferInstance
example : IsStrictOrderedRing (SlowRealQuot 𝔐) := inferInstance
example (x : SlowReal 𝔐) : ∃ n : 𝔐.N, SlowRealQuot.mk x < SlowRealQuot.ofV n :=
  SlowRealQuot.exists_lt_ofV _
example (x : SlowRealSeq 𝔐) (h : x.Cauchy) : ∃ L, x.Converges L := h.exists_converges
example (x : SlowRealSeq 𝔐) (h : x.BoundedAbove) : ∃ s, x.IsSup s := h.exists_isSup
example (x : SlowRealSeq 𝔐) (hb : x.Bounded) (h : x.Increasing ∨ x.Decreasing) :
    ∃ L, x.Converges L := hb.exists_converges_of_monotone h
example : SlowRealRate 𝔐 ↔ ACA 𝔐 := RCA₀.slowRealRate_iff_aca
example : FiniteSlowRealsBounded 𝔐 ↔ BSigma0 2 𝔐 := RCA₀.finiteSlowRealsBounded_iff_bSigma0_two
example : FiniteSlowRealsMax 𝔐 ↔ BSigma0 2 𝔐 := RCA₀.finiteSlowRealsMax_iff_bSigma0_two
example : RatCauchySubsequence 𝔐 ↔ COH 𝔐 ∧ BSigma0 2 𝔐 := RCA₀.ratCauchySubsequence_iff
example : SlowBolzanoWeierstrass 𝔐 ↔ COH 𝔐 ∧ BSigma0 2 𝔐 := RCA₀.slowBolzanoWeierstrass_iff
example (h : RT2 𝔐 2) : SlowBolzanoWeierstrass 𝔐 := h.slowBolzanoWeierstrass
example (h : ¬BSigma0 2 𝔐) : ∃ V ∈ 𝔐.funs, ∃ b, (∀ i, V i < b) ∧
    ∀ v, ∃ i₁, (∀ i, i₁ ≤ i → V i < v) ∨ ∀ i, i₁ ≤ i → v < V i :=
  RCA₀.exists_bounded_of_not_bSigma0_two h
example : SlowIntermediateValue 𝔐 ↔ BSigma0 2 𝔐 := RCA₀.slowIntermediateValue_iff_bSigma0_two
example : SlowHeineBorel 𝔐 ↔ COH 𝔐 ∧ BSigma0 2 𝔐 := RCA₀.slowHeineBorel_iff
example : SlowUniformContinuity 𝔐 ↔ COH 𝔐 ∧ BSigma0 2 𝔐 := RCA₀.slowUniformContinuity_iff
example : SlowExtremeValue 𝔐 ↔ COH 𝔐 ∧ BSigma0 2 𝔐 := RCA₀.slowExtremeValue_iff
example : SlowBoundedness 𝔐 ↔ COH 𝔐 ∧ BSigma0 2 𝔐 := RCA₀.slowBoundedness_iff

/--
info: 'ReverseMath.SlowRealQuot.instIsStrictOrderedRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.SlowRealQuot.instIsStrictOrderedRing

/--
info: 'ReverseMath.SlowRealSeq.Cauchy.exists_converges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.SlowRealSeq.Cauchy.exists_converges

/--
info: 'ReverseMath.SlowRealSeq.BoundedAbove.exists_isSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.SlowRealSeq.BoundedAbove.exists_isSup

/--
info: 'ReverseMath.SlowRealSeq.Bounded.exists_converges_of_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.SlowRealSeq.Bounded.exists_converges_of_monotone

/--
info: 'ReverseMath.RCA₀.slowRealRate_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.slowRealRate_iff_aca

/--
info: 'ReverseMath.RCA₀.finiteSlowRealsBounded_iff_bSigma0_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.finiteSlowRealsBounded_iff_bSigma0_two

/--
info: 'ReverseMath.RCA₀.finiteSlowRealsMax_iff_bSigma0_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.finiteSlowRealsMax_iff_bSigma0_two

/--
info: 'ReverseMath.RCA₀.ratCauchySubsequence_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.ratCauchySubsequence_iff

/--
info: 'ReverseMath.RCA₀.slowBolzanoWeierstrass_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.slowBolzanoWeierstrass_iff

/--
info: 'ReverseMath.RCA₀.exists_bounded_of_not_bSigma0_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.exists_bounded_of_not_bSigma0_two

/--
info: 'ReverseMath.RCA₀.slowIntermediateValue_iff_bSigma0_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.slowIntermediateValue_iff_bSigma0_two

/--
info: 'ReverseMath.RCA₀.slowHeineBorel_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.slowHeineBorel_iff

/--
info: 'ReverseMath.RCA₀.slowUniformContinuity_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.slowUniformContinuity_iff

/--
info: 'ReverseMath.RCA₀.slowExtremeValue_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.slowExtremeValue_iff

/--
info: 'ReverseMath.RCA₀.slowBoundedness_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.slowBoundedness_iff

end SlowReals

section RamseyDecomposition

/-! `ADS → COH`, the decomposition of `RT²₂`, bounding from `SRT²₂`, and `WKL₀ ⊬ RT²₂`. -/

example (𝔐 : Model) [RCA₀ 𝔐] (h : ADS 𝔐) : COH 𝔐 := h.coh
example (𝔐 : Model) [RCA₀ 𝔐] : RT2 𝔐 2 ↔ SRT2 𝔐 2 ∧ COH 𝔐 := RCA₀.rt2_iff_srt2_and_coh
example (𝔐 : Model) [RCA₀ 𝔐] : SRT2 𝔐 2 ↔ D2 𝔐 2 := RCA₀.srt2_iff_d2
example (𝔐 : Model) [RCA₀ 𝔐] (h : D2 𝔐 2) : BSigma0 2 𝔐 := h.bSigma0_two
example : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, D2 𝔐 2) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SRT2 𝔐 2 := d2_entails_srt2
example (𝔐 : Model) [RCA₀ 𝔐] (h : RT2 𝔐 2) : BSigma0 2 𝔐 ∧ ∀ k, RT1 𝔐 k :=
  ⟨h.bSigma0_two, h.srt2.rt1⟩
example : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADS 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, COH 𝔐 := ads_entails_coh
example : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SRT2 𝔐 2) ⊨ₛ fun 𝔐 ↦ RCA₀ 𝔐 ∧ BSigma0 2 𝔐 :=
  srt2_entails_bSigma0_two
example : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, COH 𝔐) := not_wkl₀_entails_coh
example : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 2) := not_wkl₀_entails_rt2

/--
info: 'ReverseMath.ADS.coh' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ADS.coh

/--
info: 'ReverseMath.RCA₀.rt2_iff_srt2_and_coh' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.rt2_iff_srt2_and_coh

/--
info: 'ReverseMath.RCA₀.srt2_iff_d2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.srt2_iff_d2

/--
info: 'ReverseMath.SRT2.bSigma0_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.SRT2.bSigma0_two

/--
info: 'ReverseMath.not_wkl₀_entails_coh' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_wkl₀_entails_coh

/--
info: 'ReverseMath.not_wkl₀_entails_rt2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_wkl₀_entails_rt2

/--
info: 'ReverseMath.RCA₀.vectorSpaceBasis_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.vectorSpaceBasis_iff_aca

/--
info: 'ReverseMath.RCA₀.maximalIdeal_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.maximalIdeal_iff_aca

/--
info: 'ReverseMath.RCA₀.domainMaximalIdeal_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.domainMaximalIdeal_iff_aca

/--
info: 'ReverseMath.RCA₀.radicalIdeal_iff_wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.radicalIdeal_iff_wkl

/--
info: 'ReverseMath.Zoo.not_wkl₀_entails_maximalIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_wkl₀_entails_maximalIdeal

/--
info: 'ReverseMath.Zoo.not_rca₀_entails_realFieldOrderable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_rca₀_entails_realFieldOrderable

/--
info: 'ReverseMath.RCA₀.torsionSubgroup_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.torsionSubgroup_iff_aca

/--
info: 'ReverseMath.RCA₀.exists_isDivisibleClosure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.exists_isDivisibleClosure

/--
info: 'ReverseMath.RCA₀.divisibleInjective_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.divisibleInjective_iff_aca

/--
info: 'ReverseMath.RCA₀.divisibleClosureUnique_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.divisibleClosureUnique_iff_aca

/--
info: 'ReverseMath.AbGroupCode.IsInjective.isDivisible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.AbGroupCode.IsInjective.isDivisible

/--
info: 'ReverseMath.RCA₀.strongDivisibleClosure_iff_aca' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.strongDivisibleClosure_iff_aca

/--
info: 'ReverseMath.RCA₀.realFieldOrderable_iff_wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.realFieldOrderable_iff_wkl

/--
info: 'ReverseMath.RCA₀.primeIdeal_iff_wkl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.primeIdeal_iff_wkl

end RamseyDecomposition

/-! ## The Turing jump in arbitrary models -/

section StableOrdering

/-! The stable and cohesive halves of `ADS` and `CAC` over `RCA₀`. -/

variable {𝔐 : Model} [RCA₀ 𝔐]

/-- The definition of a stable linear ordering, written out. -/
example (X : Set 𝔐.N) : Model.IsStableLO X ↔ ∀ x, ⟪x, x⟫ ∈ X →
    (∃ m, ∀ y, ⟪y, y⟫ ∈ X → m < y → ⟪x, y⟫ ∈ X) ∨ ∃ m, ∀ y, ⟪y, y⟫ ∈ X → m < y → ⟪y, x⟫ ∈ X :=
  Iff.rfl
example : ADS 𝔐 ↔ SADS 𝔐 ∧ CADS 𝔐 := RCA₀.ads_iff_sads_and_cads
example : ADS 𝔐 ↔ CCAC 𝔐 := RCA₀.ads_iff_ccac
example : CAC 𝔐 ↔ SCAC 𝔐 ∧ CCAC 𝔐 := RCA₀.cac_iff_scac_and_ccac
example : CAC 𝔐 ↔ SCAC 𝔐 ∧ ADS 𝔐 := RCA₀.cac_iff_scac_and_ads
example (h : SRT2 𝔐 2) : SCAC 𝔐 ∧ SADS 𝔐 := ⟨h.scac, h.scac.sads⟩
example (h : COH 𝔐) : CADS 𝔐 := h.cads
example {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (h : Model.PO X) :
    ∃ L ∈ 𝔐.sets, Model.LO L ∧ Model.field L = Model.field X ∧ X ⊆ L :=
  RCA₀.exists_linearExtension hX h
example : Model.tennenbaumOrder ∈ Model.recSets := Model.tennenbaumOrder_mem_recSets
example : Model.LO (𝔐 := Model.REC) Model.tennenbaumOrder ∧
    Model.IsStableLO (𝔐 := Model.REC) Model.tennenbaumOrder :=
  ⟨Model.lo_tennenbaumOrder, Model.isStableLO_tennenbaumOrder⟩
example {H : Set ℕ} (hH : REPred (· ∈ H)) (hinf : IsInfinite (V := ℕ) H) :
    ∃ a ∈ H, ∃ b ∈ H, Model.IsSmall (𝔐 := Model.REC) Model.tennenbaumOrder a ∧
      Model.IsLarge (𝔐 := Model.REC) Model.tennenbaumOrder b :=
  Model.exists_isSmall_isLarge hH hinf
example : ¬SADS Model.REC := Model.not_sads_rec
example : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SADS 𝔐) := Zoo.not_rca₀_entails_sads
example : Model.lermanOrder ∈ Model.recSets ∧ Model.LO (𝔐 := Model.REC) Model.lermanOrder :=
  ⟨Model.lermanOrder_mem_recSets, Model.lo_lermanOrder⟩
example {H : Set ℕ} (hH : REPred (· ∈ H)) (hinf : IsInfinite (V := ℕ) H) :
    ¬Model.IsStableLO (𝔐 := Model.REC) (Model.restrict (𝔐 := Model.REC) Model.lermanOrder H) :=
  Model.not_isStableLO_restrict hH hinf
example : ¬CADS Model.REC := Model.not_cads_rec
example : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CADS 𝔐) := Zoo.not_rca₀_entails_cads

/--
info: 'ReverseMath.RCA₀.ads_iff_sads_and_cads' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.ads_iff_sads_and_cads

/--
info: 'ReverseMath.RCA₀.ads_iff_ccac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.ads_iff_ccac

/--
info: 'ReverseMath.RCA₀.cac_iff_scac_and_ads' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.cac_iff_scac_and_ads

/--
info: 'ReverseMath.SRT2.scac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.SRT2.scac

/--
info: 'ReverseMath.SCAC.sads' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.SCAC.sads

/--
info: 'ReverseMath.COH.cads' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.COH.cads

/--
info: 'ReverseMath.RCA₀.exists_linearExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.exists_linearExtension

/--
info: 'ReverseMath.Model.exists_isSmall_isLarge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.exists_isSmall_isLarge

/--
info: 'ReverseMath.Zoo.not_rca₀_entails_sads' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_rca₀_entails_sads

/--
info: 'ReverseMath.Model.not_isStableLO_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.not_isStableLO_restrict

/--
info: 'ReverseMath.Zoo.not_rca₀_entails_cads' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_rca₀_entails_cads

end StableOrdering

section TuringJump

open Model

variable {𝔐 : Model} [RCA₀ 𝔐] {X Y Z : Set 𝔐.N}

/-- `ACA` is equivalent to the existence of jumps. -/
example : ACA 𝔐 ↔ ∀ X ∈ 𝔐.sets, jump X ∈ 𝔐.sets := RCA₀.aca_iff_jump_mem

/-- The jump is strictly above the set. -/
example (hX : X ∈ 𝔐.sets) : TuringLE X (jump X) ∧ ¬TuringLE (jump X) X :=
  ⟨RCA₀.turingLE_jump hX, RCA₀.not_jump_turingLE hX⟩

/-- Every `Σ⁰₁` family of sets has an index, the same for all sets of the model. -/
example : ∃ e, ∀ X ∈ 𝔐.sets, ∀ n, (∃ m, ⟪m, n⟫ ∈ X) ↔ Sigma01Satisfied X e n :=
  RCA₀.exists_index (by rm_definability)

/--
info: 'ReverseMath.RCA₀.aca_iff_jump_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.aca_iff_jump_mem

/--
info: 'ReverseMath.RCA₀.not_jump_turingLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.not_jump_turingLE

/--
info: 'ReverseMath.RCA₀.exists_index_param' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.exists_index_param

end TuringJump

section IteratedJump

open Model

variable {𝔐 : Model} {X Y Z : Set 𝔐.N}

/-- `ATR₀` proves that every set has an `ω`-jump. -/
example [ATR₀ 𝔐] (hX : X ∈ 𝔐.sets) : ∃ Y ∈ 𝔐.sets, IsOmegaJump X Y :=
  ACA₀Plus.exists_isOmegaJump X hX

/-- `ACA₀⁺` in full, over `RCA₀`. -/
example [RCA₀ 𝔐] : ACA₀Plus 𝔐 ↔ ∀ X ∈ 𝔐.sets, ∃ Y ∈ 𝔐.sets,
    column Y 0 = X ∧ ∀ i, column Y (i + 1) = jump (column Y i) := RCA₀.aca₀Plus_iff

/-- Post's theorem. -/
example [RCA₀ 𝔐] (h : (𝔐.withSets {X}).DefinablePred .arith (· ∈ Z)) :
    ∃ q : ℕ, ∀ Y ∈ 𝔐.sets, IsJumpSeq (q : 𝔐.N) X Y → TuringLE Z (column Y q) :=
  RCA₀.exists_turingLE_column_of_arith h

/-- `ACA₀′` and `ACA₀⁺` iterate arithmetical operators, here with the parameter `A`. -/
example [ACA₀Prime 𝔐] {A : Set 𝔐.N} (hA : A ∈ 𝔐.sets) (hX : X ∈ 𝔐.sets) (n : 𝔐.N) :
    ∃ Y ∈ 𝔐.sets, column Y 0 = X ∧
      ∀ i < n, column Y (i + 1) = {m | ∀ k, ⟪k, m⟫ ∈ column Y i ∨ k + i ∈ A} :=
  ACA₀Prime.exists_iterate (Φ := fun Z i m ↦ ∀ k, ⟪k, m⟫ ∈ Z ∨ k + i ∈ A) hX n
example [ACA₀Plus 𝔐] {A : Set 𝔐.N} (hA : A ∈ 𝔐.sets) (hX : X ∈ 𝔐.sets) :
    ∃ Y ∈ 𝔐.sets, column Y 0 = X ∧
      ∀ i, column Y (i + 1) = {m | ∀ k, ⟪k, m⟫ ∈ column Y i ∨ k + i ∈ A} :=
  ACA₀Plus.exists_iterate (Φ := fun Z i m ↦ ∀ k, ⟪k, m⟫ ∈ Z ∨ k + i ∈ A) hX

example : ATR₀ ⊨ₛ ACA₀Plus := Zoo.atr₀_entails_aca₀Plus
example : ¬(ACA₀ ⊨ₛ ACA₀Prime) := not_aca₀_entails_aca₀Prime
example : ¬(ACA₀Prime ⊨ₛ ACA₀Plus) := not_aca₀Prime_entails_aca₀Plus
example : ¬(ACA₀ ⊨ₛ ACA₀Plus) := Zoo.not_aca₀_entails_aca₀Plus
example : ¬(ACA₀Plus ⊨ₛ ATR₀) := not_aca₀Plus_entails_atr₀
example (k : ℕ) : ¬(ACA₀Plus ⊨ₛ Sigma1AC₀ k) := not_aca₀Plus_entails_sigma1AC₀ k
example : ¬(@RCA₀Star ⊨ₛ RCA₀) := not_rca₀Star_entails_rca₀
example : ¬(@RCA₀Star ⊨ₛ ISigma0 1) := not_rca₀Star_entails_iSigma0_one
example : ¬((fun 𝔐 ↦ RCA₀Star 𝔐 ∧ BSigma0 1 𝔐) ⊨ₛ ISigma0 1) :=
  not_rca₀Star_and_bSigma0_one_entails_iSigma0_one
example : ¬(Pi11CA₀ ⊨ₛ Z₂) := not_pi11CA₀_entails_z₂
example : ¬(Pi11CA₀ ⊨ₛ fun 𝔐 ↦ Delta1CA 𝔐 2) := not_pi11CA₀_entails_delta1CA_two
example : ¬(Pi11CA₀ ⊨ₛ Sigma1AC₀ 2) := not_pi11CA₀_entails_sigma1AC₀_two
example : ¬(Sigma1AC₀ 1 ⊨ₛ Sigma1AC₀ 2) := Zoo.not_sigma1AC₀_one_entails_sigma1AC₀_two
example : ¬(Pi11CA₀ ⊨ₛ fun 𝔐 ↦ 𝔐.ComprehensionScheme (𝚺¹ 2)) :=
  not_pi11CA₀_entails_sigma12_comprehension
example : ¬(ATR₀ ⊨ₛ Z₂) := Zoo.not_atr₀_entails_z₂

/--
info: 'ReverseMath.Zoo.atr₀_entails_aca₀Plus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.atr₀_entails_aca₀Plus

/--
info: 'ReverseMath.not_aca₀_entails_aca₀Prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_aca₀_entails_aca₀Prime

/--
info: 'ReverseMath.not_aca₀Prime_entails_aca₀Plus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_aca₀Prime_entails_aca₀Plus

/--
info: 'ReverseMath.not_rca₀Star_entails_rca₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_rca₀Star_entails_rca₀

/--
info: 'ReverseMath.not_pi11CA₀_entails_sigma1AC₀_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_pi11CA₀_entails_sigma1AC₀_two

/--
info: 'ReverseMath.not_pi11CA₀_entails_z₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_pi11CA₀_entails_z₂

/--
info: 'ReverseMath.not_pi11CA₀_entails_sigma12_comprehension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_pi11CA₀_entails_sigma12_comprehension

/--
info: 'ReverseMath.ACA₀Prime.exists_iterate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀Prime.exists_iterate

/--
info: 'ReverseMath.ACA₀Plus.exists_iterate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀Plus.exists_iterate

/--
info: 'ReverseMath.RCA₀.exists_turingLE_column_of_arith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.exists_turingLE_column_of_arith

/--
info: 'ReverseMath.not_aca₀Plus_entails_atr₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_aca₀Plus_entails_atr₀

/--
info: 'ReverseMath.not_aca₀Plus_entails_sigma1AC₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_aca₀Plus_entails_sigma1AC₀

end IteratedJump

section SigmaBounding

/-! The `Σₙ₊₁`-definable elements of a model of `𝗣𝗔` and `RCA₀ ⊬ BΣ⁰₂`. -/

open FFL.FirstOrder

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The `Σₛ₊₁`-definable elements satisfy `𝗜𝚺ₛ`. -/
example (s : ℕ) : (SigmaDefinable (s + 1) M)↓[ℒₒᵣ] ⊧* 𝗜𝚺 s := inferInstance

/-- Absoluteness for formulas that are both `Σₛ₊₁` and `Πₛ₊₁`. -/
example {s n : ℕ} (φ : ArithmeticSemisentence n)
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (s + 1) φ)
    (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (s + 1) φ)
    (v : Fin n → SigmaDefinable (s + 1) M) :
    (SigmaDefinable (s + 1) M) ⊧/v φ ↔ M ⊧/(fun i ↦ (v i : M)) φ :=
  SigmaDefinable.evalb_iff φ hσ hπ v

example : ∃ 𝔐 : Model.{0}, RCA₀ 𝔐 ∧ ¬BSigma0 2 𝔐 := Model.exists_rca₀_not_bSigma0_two
example : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, BSigma0 2 𝔐) := Zoo.not_rca₀_entails_bSigma0_two

/--
info: 'ReverseMath.SigmaDefinable.evalb_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.SigmaDefinable.evalb_iff

/--
info: 'ReverseMath.Zoo.not_rca₀_entails_bSigma0_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_rca₀_entails_bSigma0_two

end SigmaBounding

section AnalyticNormalForm

open Model

variable {𝔐 : Model} [ACA₀ 𝔐]

/-- The `Σ¹₁` normal form, here for the formula `∃ Y, ∀ m, ⟪n, m⟫ ∈ Y ∧ m ∉ X`. -/
example : ∃ A ∈ 𝔐.sets, ∀ X ∈ 𝔐.sets, ∀ n, (∃ Y ∈ 𝔐.sets, ∀ m, ⟪n, m⟫ ∈ Y ∧ m ∉ X) ↔
    ∃ f ∈ 𝔐.funs, IsFunPath (sectionTree A X n) f :=
  ACA₀.exists_sectionTree

/-- A `Σ¹₁` predicate of numbers says that the `n`-th ordering of a sequence of linear orderings is
not a well-ordering. -/
example {P : 𝔐.N → Prop} (hP : 𝔐.DefinablePred (𝚺¹ 1) P) :
    ∃ L ∈ 𝔐.sets, ∀ n, LO (column L n) ∧ (P n ↔ ¬WO (column L n)) :=
  ACA₀.exists_lo_iff_not_wo

/-- No `Σ¹₁` formula defines the well-orderings. -/
example : ¬𝔐.UDefinable (𝚺¹ 1) (k := 0) fun X _ ↦ WO X :=
  fun h ↦ ACA₀.not_sigma11_wo h fun _ _ ↦ Iff.rfl

/-- `ATR₀` has pseudohierarchies, here for the operator `Z ↦ {n | ∀ m, ⟪m, n⟫ ∉ Z}` and without an
additional property (`Φ` is `True`). -/
example {𝔐 : Model} [ATR₀ 𝔐] : ∃ X ∈ 𝔐.sets, ∃ Y ∈ 𝔐.sets, LO X ∧ ¬WO X ∧
    IsHierarchy (fun Z n ↦ ∀ m, ⟪m, n⟫ ∉ Z) X Y ∧ True :=
  ACA₀.exists_pseudohierarchy (by rm_definability) (Φ := fun _ _ ↦ True) (by rm_definability)
    fun _ hX hwo ↦ have ⟨Y, hY, h⟩ := ATR₀.exists_isHierarchy hX hwo; ⟨Y, hY, h, trivial⟩

/--
info: 'ReverseMath.ACA₀.exists_sectionTree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.exists_sectionTree

/--
info: 'ReverseMath.ACA₀.exists_lo_iff_not_wo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.exists_lo_iff_not_wo

/--
info: 'ReverseMath.ACA₀.not_sigma11_wo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.not_sigma11_wo

/--
info: 'ReverseMath.ACA₀.exists_not_wo_of_sigma11' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.exists_not_wo_of_sigma11

/--
info: 'ReverseMath.ACA₀.exists_pseudohierarchy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.exists_pseudohierarchy

end AnalyticNormalForm

section AnalyticSeparation

open Model

variable {𝔐 : Model}

/-- Over `RCA₀`, `ATR` is equivalent to `Σ¹₁` separation, here written out. -/
example [RCA₀ 𝔐] : ATR 𝔐 ↔ ∀ P Q : 𝔐.N → Prop, 𝔐.DefinablePred (𝚺¹ 1) P →
    𝔐.DefinablePred (𝚺¹ 1) Q → (∀ n, P n → ¬Q n) →
      ∃ X ∈ 𝔐.sets, (∀ n, P n → n ∈ X) ∧ ∀ n, Q n → n ∉ X :=
  RCA₀.atr_iff_sigma11Sep

example [RCA₀ 𝔐] : ATR₀ 𝔐 ↔ ATR 𝔐 := RCA₀.atr₀_iff

/-- Transfinite recursion with a step that uses its index `j`: the column `j` contains `j` itself
and the indices below `j` whose column contains `0`. -/
example [ATR₀ 𝔐] {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hwo : WO X) :
    ∃ Y ∈ 𝔐.sets, ∀ j n, ⟪j, n⟫ ∈ Y ↔ j ∈ field X ∧ (n = j ∨ ⟪n, 0⟫ ∈ colsBelow (OrdLT X) Y j) :=
  ATR₀.exists_transfiniteRec (Θ := fun Z j n ↦ n = j ∨ ⟪n, 0⟫ ∈ Z) hX hwo

/-- A sum of well-orderings is a well-ordering. -/
example [RCA₀ 𝔐] {L : Set 𝔐.N} (h : ∀ i, WO (column L i)) : WO (ordSum L) := RCA₀.wo_ordSum h

example : ATR₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Sigma11Sep 𝔐 := Zoo.atr₀_entails_sigma11Sep
example : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Sigma11Sep 𝔐) ⊨ₛ ATR₀ := Zoo.sigma11Sep_entails_atr₀
example : ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Sigma11Sep 𝔐) := Zoo.not_aca₀_entails_sigma11Sep

/--
info: 'ReverseMath.RCA₀.atr_iff_sigma11Sep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.atr_iff_sigma11Sep

/--
info: 'ReverseMath.ATR₀.exists_transfiniteRec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ATR₀.exists_transfiniteRec

/--
info: 'ReverseMath.RCA₀.wo_ordSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.wo_ordSum

/--
info: 'ReverseMath.Zoo.not_aca₀_entails_sigma11Sep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_aca₀_entails_sigma11Sep

end AnalyticSeparation

section AnalyticChoice

open Model

variable {𝔐 : Model}

/-- `ATR₀` proves `Σ¹₁` choice, written out: if for every `n` there is a set `X` with `θ(n, X)`, for
a `Σ¹₁` formula `θ`, then there is a set `Y` whose column `n` satisfies `θ` for every `n`. -/
example [ATR₀ 𝔐] (θ : 𝔐.N → Set 𝔐.N → Prop)
    (hθ : 𝔐.UDefinable (𝚺¹ 1) (k := 1) fun X v ↦ θ (v 0) X)
    (h : ∀ n, ∃ X ∈ 𝔐.sets, θ n X) : ∃ Y ∈ 𝔐.sets, ∀ n, θ n (column Y n) :=
  ATR₀.sigma1_ac (fun X n ↦ θ n X) hθ h

/-- `ATR₀` proves `Δ¹₁` comprehension, because `Σ¹₁` choice implies it: a set of numbers that is
defined both by a `Σ¹₁` and by a `Π¹₁` formula exists. -/
example [ATR₀ 𝔐] : Delta1CA 𝔐 1 := Sigma1AC₀.delta1CA

example : ATR₀ ⊨ₛ Sigma1AC₀ 1 := Zoo.atr₀_entails_sigma1AC₀

/--
info: 'ReverseMath.ATR₀.exists_forall_isFunPath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ATR₀.exists_forall_isFunPath

/--
info: 'ReverseMath.ATR₀.sigma1_ac' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ATR₀.sigma1_ac

end AnalyticChoice

section PerfectKernel

/-! Over `RCA₀`, `Π¹₁` comprehension is equivalent to the existence of the set of the trees with a
path, for every sequence of trees, and to the existence of perfect kernels. -/

variable {𝔐 : Model} [RCA₀ 𝔐]

example {T : Set 𝔐.N} (hT : IsTree T) :
    (∃ f ∈ 𝔐.funs, IsFunPath T f) ↔ ∃ E ∈ 𝔐.sets, ∅ ∈ E ∧ IsPruned T E :=
  RCA₀.exists_isFunPath_iff_exists_isPruned hT
example : TreesWithPath 𝔐 ↔ Pi11CA₀ 𝔐 := RCA₀.treesWithPath_iff_pi11CA₀
example (T : Set 𝔐.N) : IsPerfect (perfectKernel T) := isPerfect_perfectKernel T
example : PerfectKernel 𝔐 ↔ Pi11CA₀ 𝔐 := RCA₀.perfectKernel_iff_pi11CA₀
example : BinaryPerfectKernel 𝔐 ↔ Pi11CA₀ 𝔐 := RCA₀.binaryPerfectKernel_iff_pi11CA₀

/--
info: 'ReverseMath.RCA₀.treesWithPath_iff_pi11CA₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.treesWithPath_iff_pi11CA₀

/--
info: 'ReverseMath.RCA₀.perfectKernel_iff_pi11CA₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.perfectKernel_iff_pi11CA₀

/--
info: 'ReverseMath.RCA₀.binaryPerfectKernel_iff_pi11CA₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.binaryPerfectKernel_iff_pi11CA₀

end PerfectKernel

section BetaModel

/-! Over `ACA₀`, `Π¹₁` comprehension is equivalent to strong `Σ¹₁` dependent choice and to the
existence of coded β-models. `ATR₀` does not prove it. -/

open Model

variable {𝔐 : Model}

/-- Strong `Σ¹₁` dependent choice, written out. -/
example [ACA₀ 𝔐] : Pi11CA₀ 𝔐 ↔ ∀ η : 𝔐.N → Set 𝔐.N → Set 𝔐.N → Prop,
    𝔐.DefinableFamily (𝚺¹ 1) (m := 2) (k := 1) (fun V v ↦ η (v 0) (V 0) (V 1)) →
      ∃ Z ∈ 𝔐.sets, ∀ n, ∀ Y ∈ 𝔐.sets, η n (colsLT Z n) Y → η n (colsLT Z n) (column Z n) :=
  ACA₀.pi11CA₀_iff_strongSigma1DC
example [ACA₀ 𝔐] : Pi11CA₀ 𝔐 ↔
    ∀ X ∈ 𝔐.sets, ∃ Z ∈ 𝔐.sets, X ∈ codedSets Z ∧ IsBetaSubmodel 𝔐 (codedSets Z) :=
  ACA₀.codedBetaModels_iff_pi11CA₀.symm
example [ATR₀ 𝔐] {𝓢 : Set (Set 𝔐.N)} (h : IsBetaSubmodel 𝔐 𝓢) : ATR₀ (𝔐.withSets 𝓢) := h.atr₀
example : IsBetaSubmodel full hyperSets := hyperSets_isBetaSubmodel
example {𝓢 : Set (Set ℕ)} (h : IsBetaSubmodel full 𝓢) [Pi11CA₀ (omega 𝓢)] : hyperSets ⊆ 𝓢 :=
  hyperSets_subset_of_isBetaSubmodel h
example : ¬(ATR₀ ⊨ₛ Pi11CA₀) := not_atr₀_entails_pi11CA₀
example : ¬(Sigma1AC₀ 1 ⊨ₛ Pi11CA₀) := Zoo.not_sigma1AC₀_one_entails_pi11CA₀

/--
info: 'ReverseMath.ACA₀.pi11CA₀_iff_strongSigma1DC' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.pi11CA₀_iff_strongSigma1DC

/--
info: 'ReverseMath.ACA₀.codedBetaModels_iff_pi11CA₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.codedBetaModels_iff_pi11CA₀

/--
info: 'ReverseMath.Model.hyperSets_subset_of_isBetaSubmodel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.hyperSets_subset_of_isBetaSubmodel

/--
info: 'ReverseMath.Model.exists_isBetaSubmodel_atr₀_not_pi11CA₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Model.exists_isBetaSubmodel_atr₀_not_pi11CA₀

/--
info: 'ReverseMath.not_atr₀_entails_pi11CA₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.not_atr₀_entails_pi11CA₀

end BetaModel

section LeastUpperBound

/-! Over `RCA₀`, the least upper bound principle for definable classes of reals is equivalent to
`Z₂`. -/

variable {𝔐 : Model}

/-- The least upper bound principle, written out. -/
example [RCA₀ 𝔐] : Z₂ 𝔐 ↔ ∀ C : Set (ModelReal 𝔐),
    (∃ φ : 𝔐.SFormula 1 0, ∀ x : ModelReal 𝔐, x ∈ C ↔ 𝔐.SRealize φ ![Model.graph x.seq] ![]) →
      C.Nonempty → BddAbove C → ∃ s, IsLUB C s :=
  RCA₀.leastUpperBound_iff_z₂.symm
example : ¬(Pi11CA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, LeastUpperBound 𝔐) :=
  Zoo.not_pi11CA₀_entails_leastUpperBound

/--
info: 'ReverseMath.RCA₀.leastUpperBound_iff_z₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.leastUpperBound_iff_z₂

end LeastUpperBound

section WeakInduction

/-! `RCA₀*` proves that there are infinitely many primes, but not that every infinite set has a
strictly increasing enumeration. -/

variable {𝔐 : Model} [RCA₀Star 𝔐]

example (n : 𝔐.N) : ∃ p, n < p ∧ Prime p := RCA₀Star.exists_prime_gt n
example : {p : 𝔐.N | Prime p} ∈ 𝔐.sets ∧ IsInfinite {p : 𝔐.N | Prime p} :=
  ⟨RCA₀Star.setOf_prime_mem, RCA₀Star.isInfinite_setOf_prime⟩
example : IncreasingEnumeration 𝔐 ↔ ISigma0 1 𝔐 := RCA₀Star.increasingEnumeration_iff_iSigma0_one
example : IncreasingEnumeration 𝔐 ↔ RCA₀ 𝔐 := RCA₀Star.increasingEnumeration_iff_rca₀
example : ¬(@RCA₀Star ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀Star 𝔐, IncreasingEnumeration 𝔐) :=
  Zoo.not_rca₀Star_entails_increasingEnumeration

/--
info: 'ReverseMath.RCA₀Star.exists_prime_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀Star.exists_prime_gt

/--
info: 'ReverseMath.RCA₀Star.increasingEnumeration_iff_rca₀' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀Star.increasingEnumeration_iff_rca₀

end WeakInduction

section ComparabilityReversal

open Model

variable {𝔐 : Model}

/-- Over `RCA₀`, `ATR` is equivalent to the comparability of countable well-orderings, here written
out: of any two, one is isomorphic to an initial segment of the other. -/
example [RCA₀ 𝔐] : ATR 𝔐 ↔ ∀ X ∈ 𝔐.sets, ∀ Y ∈ 𝔐.sets, WO X → WO Y →
    (∃ F ∈ 𝔐.sets, IsInitIso X Y F) ∨ ∃ F ∈ 𝔐.sets, IsInitIso Y X F :=
  RCA₀.atr_iff_cwo

/-- Over `RCA₀`, `ATR` is equivalent to `Σ¹₁` bounding, here written out: if a `Σ¹₁` property `Φ`
holds only for well-orderings, then these are all isomorphic to initial segments of one
well-ordering. -/
example [RCA₀ 𝔐] : ATR 𝔐 ↔ ∀ Φ : Set 𝔐.N → Prop,
    𝔐.UDefinable (𝚺¹ 1) (k := 0) (fun X _ ↦ Φ X) → (∀ X ∈ 𝔐.sets, Φ X → WO X) →
      ∃ Y ∈ 𝔐.sets, WO Y ∧ ∀ X ∈ 𝔐.sets, Φ X → ∃ F ∈ 𝔐.sets, IsInitIso X Y F :=
  RCA₀.atr_iff_sigma11Bounding

/-- Over `RCA₀`, comparability of countable well-orderings implies arithmetical comprehension. -/
example [RCA₀ 𝔐] (h : CWO 𝔐) : ACA 𝔐 := RCA₀.aca_of_cwo h

/-- An embedding of a well-ordering in itself moves no element down. -/
example [RCA₀ 𝔐] {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hwo : WO X) {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (h : IsOrdEmb X X f) (x : 𝔐.N) : ¬OrdLT X (f x) x :=
  RCA₀.not_ordLT_of_isOrdEmb hX hwo hf h x

example : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CWO 𝔐) ⊨ₛ ATR₀ := Zoo.cwo_entails_atr₀
example : ATR₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Sigma11Bounding 𝔐 := Zoo.atr₀_entails_sigma11Bounding
example : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Sigma11Bounding 𝔐) ⊨ₛ ATR₀ := Zoo.sigma11Bounding_entails_atr₀
example : ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CWO 𝔐) := Zoo.not_aca₀_entails_cwo
example : ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Sigma11Bounding 𝔐) :=
  Zoo.not_aca₀_entails_sigma11Bounding

/--
info: 'ReverseMath.RCA₀.atr_iff_cwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.atr_iff_cwo

/--
info: 'ReverseMath.RCA₀.atr_iff_sigma11Bounding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.atr_iff_sigma11Bounding

/--
info: 'ReverseMath.ACA₀.exists_forall_isInitIso_of_cwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.exists_forall_isInitIso_of_cwo

/--
info: 'ReverseMath.ACA₀.exists_wo_not_isOrdEmb_of_sigma11' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.exists_wo_not_isOrdEmb_of_sigma11

/--
info: 'ReverseMath.ACA₀.exists_isOrdEmb_doubleDescent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.ACA₀.exists_isOrdEmb_doubleDescent

/--
info: 'ReverseMath.Zoo.not_aca₀_entails_cwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_aca₀_entails_cwo

end ComparabilityReversal

section Determinacy

open Model

variable {𝔐 : Model}

/-- Over `RCA₀`, `ATR` is equivalent to `Σ⁰₁` determinacy, here written out. Let `W` be a `Σ⁰₁`
property of functions, and let player `0` win the play `f` iff `W` holds for (the graph of) `f`.
Then player `0` has a strategy `S₀` that wins against every strategy `S₁` of player `1`, or player
`1` has a strategy `S₁` that wins against every strategy `S₀` of player `0`. -/
example [RCA₀ 𝔐] : ATR 𝔐 ↔ ∀ W : Set 𝔐.N → Prop,
    𝔐.UDefinable (𝚺⁰ 1) (k := 0) (fun F _ ↦ W F) →
      (∃ S₀ ∈ 𝔐.funs, ∀ S₁ ∈ 𝔐.funs, ∀ f ∈ 𝔐.funs, IsPlay S₀ S₁ f → W (graph f)) ∨
        ∃ S₁ ∈ 𝔐.funs, ∀ S₀ ∈ 𝔐.funs, ∀ f ∈ 𝔐.funs, IsPlay S₀ S₁ f → ¬W (graph f) :=
  RCA₀.atr_iff_sigma01Det

/-- Over `RCA₀`, `ATR` is equivalent to `Δ⁰₁` determinacy, the determinacy of the games in which
every play is decided after finitely many moves. -/
example [RCA₀ 𝔐] : ATR 𝔐 ↔ Delta01Det 𝔐 := RCA₀.atr_iff_delta01Det

/-- In a model of `RCA₀`, a strategy for player `0` and one for player `1` have exactly one play. -/
example [RCA₀ 𝔐] {S₀ S₁ : 𝔐.N → 𝔐.N} (h₀ : S₀ ∈ 𝔐.funs) (h₁ : S₁ ∈ 𝔐.funs) :
    ∃! f, f ∈ 𝔐.funs ∧ IsPlay S₀ S₁ f := RCA₀.existsUnique_isPlay h₀ h₁

example : ATR₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Sigma01Det 𝔐 := Zoo.atr₀_entails_sigma01Det
example : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Delta01Det 𝔐) ⊨ₛ ATR₀ := Zoo.delta01Det_entails_atr₀
example : ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Delta01Det 𝔐) := Zoo.not_aca₀_entails_delta01Det

/--
info: 'ReverseMath.RCA₀.atr_iff_sigma01Det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.atr_iff_sigma01Det

/--
info: 'ReverseMath.RCA₀.atr_iff_delta01Det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.atr_iff_delta01Det

/--
info: 'ReverseMath.RCA₀.existsUnique_isPlay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.existsUnique_isPlay

/--
info: 'ReverseMath.RCA₀.exists_separation_of_delta01Det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.RCA₀.exists_separation_of_delta01Det

/--
info: 'ReverseMath.Zoo.not_aca₀_entails_delta01Det' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReverseMath.Zoo.not_aca₀_entails_delta01Det

end Determinacy

section SetVariables

variable {𝔐 : Model} [RCA₀ 𝔐] {X : Set 𝔐.N}

/-- Alternating set quantifiers with an arithmetical matrix: `Σ¹₂`. -/
example (hX : X ∈ 𝔐.sets) : 𝔐.DefinablePred (𝚺¹ 2) fun n ↦
    ∃ Y ∈ 𝔐.sets, ∀ Z ∈ 𝔐.sets, (n ∈ Y ∨ n ∉ Z) ∧ ∃ k, k ∈ X ∧ k ∈ Z := by
  rm_definability

/-- The dual alternation, `Π¹₂`. -/
example (hX : X ∈ 𝔐.sets) : 𝔐.DefinablePred (𝚷¹ 2) fun n ↦
    ∀ Y ∈ 𝔐.sets, ∃ Z ∈ 𝔐.sets, n ∈ Y → ∀ k, k ∈ X → k ∈ Z := by
  rm_definability

/-- Three alternating quantifiers, `Σ¹₃`. -/
example : 𝔐.DefinablePred (𝚺¹ 3) fun n ↦
    ∃ Y ∈ 𝔐.sets, ∀ Z ∈ 𝔐.sets, ∃ W ∈ 𝔐.sets, n ∈ Y ∧ (n ∈ Z → n ∈ W) := by
  rm_definability

/-- A family in one set variable whose formula quantifies over sets. -/
example : 𝔐.UDefinablePred (𝚺¹ 2) fun X n ↦
    ∃ Y ∈ 𝔐.sets, ∀ Z ∈ 𝔐.sets, (n ∈ X ∨ n ∈ Y) ∧ (n ∈ Z ∨ n ∉ X) := by
  rm_definability

/-- A family in two set variables with set quantifiers. -/
example : 𝔐.DefinableFamily (𝚺¹ 1) (m := 2) (k := 1) fun V v ↦
    (∃ Y ∈ 𝔐.sets, v 0 ∈ Y ∧ v 0 ∈ V 0) ∨ ∃ Z ∈ 𝔐.sets, v 0 ∈ V 1 ∧ v 0 ∉ Z := by
  rm_definability

/-- Arithmetical families in two set variables. -/
example {Θ : Set 𝔐.N → Set 𝔐.N → 𝔐.N → Prop} (hΘ : 𝔐.DefinableFamily .arith (m := 2) (k := 1)
    fun V v ↦ Θ (V 0) (V 1) (v 0)) :
    𝔐.DefinableFamily .arith (m := 2) (k := 1) fun V v ↦ Θ (V 1) (V 0) (v 0 + 1) := by
  rm_definability

/-- A hypothesis about a family in two set variables, used with one set variable of the goal
repeated and a set of the model. -/
example {Θ : Set 𝔐.N → Set 𝔐.N → 𝔐.N → Prop} (hΘ : 𝔐.DefinableFamily (𝚺¹ 1) (m := 2) (k := 1)
    fun V v ↦ Θ (V 0) (V 1) (v 0)) (hX : X ∈ 𝔐.sets) :
    𝔐.UDefinablePred (𝚺¹ 1) fun Z n ↦ Θ Z Z n ∧ Θ X Z n := by
  rm_definability

end SetVariables

/-! Every theorem and lemma of the library has a docstring. (`lake lint` checks definitions.) -/
#lint only docBlameThm in ReverseMath
