module

public import ReverseMath.Deduction.Soundness

/-!
# Axiom systems of second-order arithmetic as sets of sentences

`RCA₀`, `ACA₀`, … as sets of sentences of the language `L₂` of second-order arithmetic, the way
textbooks present them, so that they can be used with Foundation's proof calculus. The library
states them semantically elsewhere ([`Theories.Basic`](##ReverseMath.Theories.Basic)), for models
with parameters. This file gives the *deep* version: the universal closures of the instances of
the schemes, as sentences of Foundation's `SecondOrder.Sentence ℒₒᵣ`.

## Main definitions

* `allNum`, `allSet`, `closure`: universal closures, with `eval_allNum`, `eval_allSet`.
* `indBody`, `compBody`, `deltaBody`: the bodies of the induction axiom of `φ(z)`, of the
  comprehension axiom `∃ X ∀ z (z ∈ X ↔ φ(z))` and of `Δ` comprehension.
* `inductionAxioms c`, `comprehensionAxioms c`, `deltaComprehensionAxioms s`: the closed
  instances for the formulas of a class.
* `rca₀`: `𝗣𝗔⁻`, closures of `Σ⁰₁` induction and of `Δ⁰₁` comprehension.
* `aca₀`: `rca₀` and the closures of arithmetical comprehension.

## Implementation notes

Library formulas carry set and number parameters (free variables ranging over the model).
A sentence has none, so an instance of a scheme is a formula `φ` with `M` bound set variables
and `K` bound number variables (de Bruijn indices; the variable of the scheme is the number
variable `#0`), and the axiom is its closure `closure M K (body φ)`: `∀² … ∀² ∀¹ … ∀¹ body`.

Foundation's `𝗔𝗖𝗔₀` (`TheoryRestrictedComprehension.ArithmeticalComprehensionAxiom`) does not
have this form: its theory is `𝗭₂`, the set induction axiom and `𝗣𝗔⁻`, and arithmetical
comprehension is in the logic. It is related to `ACA₀` in
[`Deduction.Calculus`](##ReverseMath.Deduction.Calculus).

## See also

* [`Deduction.Faithful`](##ReverseMath.Deduction.Faithful): the deep systems have the same models
  as the semantic ones.
* [`Deduction.Calculus`](##ReverseMath.Deduction.Calculus): the proof calculus for these axioms.
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Deduction

variable {Ξ ξ : Type*} {N n : ℕ}

/-! ## Universal closure -/

/-- Universal closure over the `K` bound number variables of a formula. -/
def allNum : (K : ℕ) → SecondOrder.Semiformula ℒₒᵣ Ξ ξ N K → SecondOrder.Semiformula ℒₒᵣ Ξ ξ N 0
  | 0, φ => φ
  | K + 1, φ => allNum K (∀¹ φ)

/-- Universal closure over the `M` bound set variables of a formula. -/
def allSet : (M : ℕ) → SecondOrder.Semiformula ℒₒᵣ Ξ ξ M n → SecondOrder.Semiformula ℒₒᵣ Ξ ξ 0 n
  | 0, φ => φ
  | M + 1, φ => allSet M (∀² φ)

/-- The universal closure of a formula with `M` bound set and `K` bound number variables, as a
sentence. -/
def closure (M K : ℕ) (φ : SecondOrder.Semiformula ℒₒᵣ Empty Empty M K) :
    SecondOrder.Sentence ℒₒᵣ :=
  allSet M (allNum K φ)

variable {A : Type*} [ORingStructure A] {𝓢 : Set (Set A)}
  {F : Ξ → Set A} {f : ξ → A}

/-- Semantics of the closure over number variables. -/
lemma eval_allNum {K : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N K) (E : Fin N → Set A)
    (e : Fin 0 → A) :
    (allNum K φ).Eval 𝓢 F f E e ↔ ∀ w : Fin K → A, φ.Eval 𝓢 F f E w := by
  induction K with
  | zero =>
    simp only [allNum]
    exact ⟨fun h w ↦ by rwa [Subsingleton.elim w e], fun h ↦ h e⟩
  | succ K ih =>
    rw [allNum, ih, Fin.forall_fin_succ_pi]
    simp only [SecondOrder.Semiformula.eval_fal₀]
    exact forall_comm

/-- Semantics of the closure over set variables: all sets of the structure.

Proof: induction on the number `K` of set variables, peeling off one universal set quantifier at
a time. -/
lemma eval_allSet {K : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ K n) (E : Fin 0 → Set A)
    (e : Fin n → A) :
    (allSet K φ).Eval 𝓢 F f E e ↔
      ∀ E' : Fin K → Set A, (∀ i, E' i ∈ 𝓢) → φ.Eval 𝓢 F f E' e := by
  induction K generalizing E with
  | zero =>
    simp only [allSet]
    exact ⟨fun h E' _ ↦ by rwa [Subsingleton.elim E' E], fun h ↦ h E (fun i ↦ i.elim0)⟩
  | succ K ih =>
    rw [allSet, ih]
    simp only [SecondOrder.Semiformula.eval_fal₁]
    refine ⟨fun h E' hE' ↦ ?_, fun h E' hE' X hX ↦ h (X :> E') ?_⟩
    · have := h (Fin.tail E') (fun i ↦ hE' i.succ) (E' 0) (hE' 0)
      have e : (E' 0 :> Fin.tail E') = E' := Fin.cons_self_tail E'
      rwa [e] at this
    · intro i
      cases i using Fin.cases
      · simpa using hX
      · simpa using hE' _

/-! ## Scheme bodies -/

/-- The term `0`. -/
abbrev zeroTerm : Semiterm ℒₒᵣ ξ n := Semiterm.Operator.Zero.zero.operator ![]

/-- The term `t + 1`. -/
abbrev succTerm (t : Semiterm ℒₒᵣ ξ n) : Semiterm ℒₒᵣ ξ n :=
  Semiterm.Operator.Add.add.operator ![t, Semiterm.Operator.One.one.operator ![]]

/-- Substituting the term `t` for the first of `K + 1` bound number variables. -/
def instHead {K : ℕ} (t : Semiterm ℒₒᵣ ξ K) (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (K + 1)) :
    SecondOrder.Semiformula ℒₒᵣ Ξ ξ N K :=
  FirstOrder.Rew.subst (t :> fun i ↦ #i) ▹ φ

/-- Replacing the first of `K + 1` bound number variables by its successor. -/
def instSucc {K : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (K + 1)) :
    SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (K + 1) :=
  FirstOrder.Rew.subst (succTerm #0 :> fun i ↦ #i.succ) ▹ φ

/-- Semantics of `instHead`. -/
private lemma eval_instHead {K : ℕ} (t : Semiterm ℒₒᵣ ξ K)
    (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (K + 1)) (E : Fin N → Set A) (e : Fin K → A) :
    (instHead t φ).Eval 𝓢 F f E e ↔ φ.Eval 𝓢 F f E (t.val e f :> e) := by
  unfold instHead
  rw [eval_rew]
  have h₁ : (Semiterm.val e f ∘ ⇑(FirstOrder.Rew.subst (t :> fun i ↦ #i)) ∘ Semiterm.fvar :
      ξ → A) = f := by
    funext x; simp
  have h₂ : (Semiterm.val e f ∘ ⇑(FirstOrder.Rew.subst (t :> fun i ↦ #i)) ∘ Semiterm.bvar :
      Fin (K + 1) → A) = t.val e f :> e := by
    funext i; cases i using Fin.cases <;> simp
  rw [h₁, h₂]

/-- Semantics of `instSucc`. -/
private lemma eval_instSucc {K : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (K + 1))
    (E : Fin N → Set A) (z : A) (e : Fin K → A) :
    (instSucc φ).Eval 𝓢 F f E (z :> e) ↔ φ.Eval 𝓢 F f E ((z + 1) :> e) := by
  unfold instSucc
  rw [eval_rew]
  have h₁ : (Semiterm.val (z :> e) f ∘ ⇑(FirstOrder.Rew.subst (succTerm #0 :> fun i ↦ #i.succ)) ∘
      Semiterm.fvar : ξ → A) = f := by
    funext x; simp
  have h₂ : (Semiterm.val (z :> e) f ∘ ⇑(FirstOrder.Rew.subst (succTerm #0 :> fun i ↦ #i.succ)) ∘
      Semiterm.bvar : Fin (K + 1) → A) = (z + 1) :> e := by
    funext i; cases i using Fin.cases <;> simp
  rw [h₁, h₂]

/-- The induction axiom for `φ(z)` (with parameters `φ`'s remaining bound variables). -/
def indBody {K : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (K + 1)) :
    SecondOrder.Semiformula ℒₒᵣ Ξ ξ N K :=
  (instHead zeroTerm φ ⋏ (∀¹ (φ 🡒 instSucc φ))) 🡒 (∀¹ φ)

/-- The comprehension axiom for `φ(z)`: `∃ X ∀ z (z ∈ X ↔ φ(z))`. -/
def compBody {K : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (K + 1)) :
    SecondOrder.Semiformula ℒₒᵣ Ξ ξ N K :=
  ∃² ∀¹ (SecondOrder.Semiformula.bvar 0 #0 🡘 φ.bmap Fin.succ)

/-- The `Δ`-comprehension axiom for `φ₁(z)`, `φ₂(z)`:
`∀ z (φ₁(z) ↔ φ₂(z)) → ∃ X ∀ z (z ∈ X ↔ φ₁(z))`. -/
def deltaBody {K : ℕ} (φ₁ φ₂ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (K + 1)) :
    SecondOrder.Semiformula ℒₒᵣ Ξ ξ N K :=
  (∀¹ (φ₁ 🡘 φ₂)) 🡒 compBody φ₁

/-- Semantics of the induction axiom body. -/
lemma eval_indBody {K : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (K + 1)) (E : Fin N → Set A)
    (e : Fin K → A) :
    (indBody φ).Eval 𝓢 F f E e ↔
      (φ.Eval 𝓢 F f E (0 :> e) ∧ ∀ z, φ.Eval 𝓢 F f E (z :> e) → φ.Eval 𝓢 F f E ((z + 1) :> e)) →
        ∀ z, φ.Eval 𝓢 F f E (z :> e) := by
  simp [indBody, eval_instHead, eval_instSucc]

/-- Semantics of the comprehension axiom body. -/
lemma eval_compBody {K : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (K + 1)) (E : Fin N → Set A)
    (e : Fin K → A) :
    (compBody φ).Eval 𝓢 F f E e ↔
      ∃ X ∈ 𝓢, ∀ z, z ∈ X ↔ φ.Eval 𝓢 F f E (z :> e) := by
  simp [compBody, eval_bmap, Function.comp_def]

/-- Semantics of the `Δ`-comprehension axiom body. -/
lemma eval_deltaBody {K : ℕ} (φ₁ φ₂ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (K + 1))
    (E : Fin N → Set A) (e : Fin K → A) :
    (deltaBody φ₁ φ₂).Eval 𝓢 F f E e ↔
      (∀ z, φ₁.Eval 𝓢 F f E (z :> e) ↔ φ₂.Eval 𝓢 F f E (z :> e)) →
        ∃ X ∈ 𝓢, ∀ z, z ∈ X ↔ φ₁.Eval 𝓢 F f E (z :> e) := by
  simp [deltaBody, eval_compBody]

end Deduction

/-! ## The axiom sets -/

namespace Deduction

/-- Induction axioms for the formulas of class `c`: the universal closures (over all set and
number parameters) of the induction axioms of `c`-formulas. -/
def inductionAxioms (c : FormulaClass) : SecondOrder.Theory ℒₒᵣ :=
  {σ | ∃ (M K : ℕ) (φ : SecondOrder.Semiformula ℒₒᵣ Empty Empty M (K + 1)),
    c.Mem φ ∧ σ = closure M K (indBody φ)}

/-- Comprehension axioms for the formulas of class `c`. -/
def comprehensionAxioms (c : FormulaClass) : SecondOrder.Theory ℒₒᵣ :=
  {σ | ∃ (M K : ℕ) (φ : SecondOrder.Semiformula ℒₒᵣ Empty Empty M (K + 1)),
    c.Mem φ ∧ σ = closure M K (compBody φ)}

/-- `Δ⁰ₛ` comprehension axioms. -/
def deltaComprehensionAxioms (s : ℕ) : SecondOrder.Theory ℒₒᵣ :=
  {σ | ∃ (M K : ℕ) (φ₁ φ₂ : SecondOrder.Semiformula ℒₒᵣ Empty Empty M (K + 1)),
    (𝚺⁰ s).Mem φ₁ ∧ (𝚷⁰ s).Mem φ₂ ∧ σ = closure M K (deltaBody φ₁ φ₂)}

/-- `RCA₀` as a set of `L₂` sentences: `𝗣𝗔⁻`, the closures of `Σ⁰₁` induction and of `Δ⁰₁`
comprehension. -/
def rca₀ : SecondOrder.Theory ℒₒᵣ :=
  ((𝗣𝗔⁻ : FirstOrder.Theory ℒₒᵣ) : SecondOrder.Theory ℒₒᵣ) ∪ inductionAxioms (𝚺⁰ 1) ∪
    deltaComprehensionAxioms 1

/-- `ACA₀` as a set of `L₂` sentences: `RCA₀` and the closures of arithmetical comprehension. -/
def aca₀ : SecondOrder.Theory ℒₒᵣ := rca₀ ∪ comprehensionAxioms .arith

end Deduction

end ReverseMath
