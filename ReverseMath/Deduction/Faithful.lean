module

public import ReverseMath.Deduction.Axioms
public import ReverseMath.Model.FirstOrder
public import Foundation.SecondOrder.Arithmetic.ACA0

/-!
# Faithfulness of the deep axiom systems

The deep axiom systems `rca₀` and `aca₀` ([`Deduction.Axioms`](##ReverseMath.Deduction.Axioms))
have the same models as the semantically stated [`RCA₀`](##ReverseMath.RCA₀) and
[`ACA₀`](##ReverseMath.ACA₀). So proofs from the sentences and arguments about models of the
classes agree.

## Main results

* `RCA₀.iff_models_rca₀`: `RCA₀ 𝔐 ↔ 𝔐.toStruc ⊧* rca₀`.
* `ACA₀.iff_models_aca₀`: `ACA₀ 𝔐 ↔ 𝔐.toStruc ⊧* aca₀`.

## Implementation notes

Sentence to formula with parameters: plugging the sets and numbers of `𝔐` into a formula with
bound parameters gives a formula with parameters of the same class (`Model.definable_eval`,
using the substitution lemma `eval_app`).

Formula with parameters to sentence: truth of a formula depends only on finitely many free
variables (`exists_support`). Given lists containing them, `abstract` replaces the listed free set
and number variables by bound ones, with the same class (`Mem_abstract`), and `eval_abstract`
evaluates the result at the listed parameters. Two formulas (for `Δ` comprehension) are
abstracted with the concatenated lists (`Model.exists_closed₂`).

## See also

* [`Model.Substitution`](##ReverseMath.Model.Substitution): the substitution lemma used
  here.
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Deduction

/-! ## Free variables and abstraction -/

section support

variable {L : Language} {Ξ ξ : Type*} {A : Type*} [FirstOrder.Tarski.Structure L A]

open Classical in
/-- Truth of a formula depends only on finitely many free variables.

Proof: induction on the formula. An atom depends on the free variables of its terms (and, for a
set atom, on its free set variable); a connective on the union of the supports of its parts; a
quantifier on the support of its body. -/
lemma exists_support {N n : ℕ} (φ : SecondOrder.Semiformula L Ξ ξ N n) :
    ∃ (S : Finset Ξ) (T : Finset ξ), ∀ (𝓢 : Set (Set A)) (F F' : Ξ → Set A) (f f' : ξ → A)
      (E : Fin N → Set A) (e : Fin n → A), (∀ X ∈ S, F X = F' X) → (∀ a ∈ T, f a = f' a) →
        (φ.Eval 𝓢 F f E e ↔ φ.Eval 𝓢 F' f' E e) := by
  induction φ using SecondOrder.Semiformula.rec' with
  | hRel r v | hNrel r v =>
    refine ⟨∅, Finset.univ.biUnion fun i ↦ (v i).freeVariables, fun 𝓢 F F' f f' E e _ hT ↦ ?_⟩
    have : ∀ i, (v i).val e f = (v i).val e f' := fun i ↦
      Semiterm.val_eq_of_funEqOn _ fun x hx ↦ hT x (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩)
    simp [this, Function.comp_def]
  | hBvar X t | hNbvar X t =>
    refine ⟨∅, t.freeVariables, fun 𝓢 F F' f f' E e _ hT ↦ ?_⟩
    have : t.val e f = t.val e f' := Semiterm.val_eq_of_funEqOn _ hT
    simp [this]
  | hFvar X t | hNfvar X t =>
    refine ⟨{X}, t.freeVariables, fun 𝓢 F F' f f' E e hS hT ↦ ?_⟩
    have : t.val e f = t.val e f' := Semiterm.val_eq_of_funEqOn _ hT
    simp [this, hS X (by simp)]
  | hVerum | hFalsum => exact ⟨∅, ∅, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
  | hAnd φ ψ ihφ ihψ | hOr φ ψ ihφ ihψ =>
    obtain ⟨S₁, T₁, h₁⟩ := ihφ
    obtain ⟨S₂, T₂, h₂⟩ := ihψ
    refine ⟨S₁ ∪ S₂, T₁ ∪ T₂, fun 𝓢 F F' f f' E e hS hT ↦ ?_⟩
    have h1 := h₁ 𝓢 F F' f f' E e (fun X hX ↦ hS X (by simp [hX])) (fun a ha ↦ hT a (by simp [ha]))
    have h2 := h₂ 𝓢 F F' f f' E e (fun X hX ↦ hS X (by simp [hX])) (fun a ha ↦ hT a (by simp [ha]))
    simp [h1, h2]
  | hAll₁ φ ih =>
    obtain ⟨S, T, h⟩ := ih
    exact ⟨S, T, fun 𝓢 F F' f f' E e hS hT ↦ by
      simp only [SecondOrder.Semiformula.eval_fal₀]
      exact forall_congr' fun x ↦ h 𝓢 F F' f f' E (x :> e) hS hT⟩
  | hExs₁ φ ih =>
    obtain ⟨S, T, h⟩ := ih
    exact ⟨S, T, fun 𝓢 F F' f f' E e hS hT ↦ by
      simp only [SecondOrder.Semiformula.eval_exs₀]
      exact exists_congr fun x ↦ h 𝓢 F F' f f' E (x :> e) hS hT⟩
  | hAll₂ φ ih =>
    obtain ⟨S, T, h⟩ := ih
    exact ⟨S, T, fun 𝓢 F F' f f' E e hS hT ↦ by
      simp only [SecondOrder.Semiformula.eval_fal₁]
      exact forall_congr' fun X ↦ imp_congr_right fun _ ↦ h 𝓢 F F' f f' (X :> E) e hS hT⟩
  | hExs₂ φ ih =>
    obtain ⟨S, T, h⟩ := ih
    exact ⟨S, T, fun 𝓢 F F' f f' E e hS hT ↦ by
      simp only [SecondOrder.Semiformula.eval_exs₁]
      exact exists_congr fun X ↦ and_congr_right fun _ ↦ h 𝓢 F F' f f' (X :> E) e hS hT⟩

end support

section abstract

variable {Ξ ξ : Type*}

/-- Replaces the free set variables listed in `ls` by bound set variables (and the others by
the false formula). -/
def absSets [DecidableEq Ξ] (ls : List Ξ) : SecondOrder.Rew ℒₒᵣ Ξ 0 Empty ls.length ξ where
  bv := fun i ↦ i.elim0
  fv := fun X ↦ if h : X ∈ ls then
    SecondOrder.Semiformula.bvar ⟨ls.idxOf X, List.idxOf_lt_length_of_mem h⟩ #0 else ⊥

/-- Replaces the free number variables listed in `lf` by bound number variables, after the
first bound variable (and the others by `0`). -/
def absNums [DecidableEq ξ] (lf : List ξ) : FirstOrder.Rew ℒₒᵣ ξ 1 Empty (lf.length + 1) :=
  FirstOrder.Rew.bind (fun _ ↦ #0)
    (fun a ↦ if h : a ∈ lf then #(Fin.succ ⟨lf.idxOf a, List.idxOf_lt_length_of_mem h⟩)
      else zeroTerm)

/-- The sentence-like abstraction of a formula with parameters `ls` and `lf`. -/
def abstract [DecidableEq Ξ] [DecidableEq ξ] (ls : List Ξ) (lf : List ξ)
    (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ 0 1) :
    SecondOrder.Semiformula ℒₒᵣ Empty Empty ls.length (lf.length + 1) :=
  absNums lf ▹ (absSets ls).app φ

/-- `absSets` substitutes bounded formulas. -/
private lemma simpleRew_absSets [DecidableEq Ξ] (ls : List Ξ) :
    SimpleRew (absSets (ξ := ξ) ls) := by
  refine ⟨fun X ↦ X.elim0, fun X ↦ ?_⟩
  by_cases h : X ∈ ls
  · simpa [absSets, h] using IsBounded.bvar _ _
  · simpa [absSets, h] using IsBounded.falsum

/-- Abstraction preserves the formula classes without set quantifiers. -/
lemma Mem_abstract [DecidableEq Ξ] [DecidableEq ξ] {c : FormulaClass}
    (hc : c.NotAnalHier) (ls : List Ξ) (lf : List ξ)
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ 0 1} (h : c.Mem φ) : c.Mem (abstract ls lf φ) :=
  (FormulaClass.Mem.app hc (simpleRew_absSets ls) h).rew _

/-- The abstraction evaluated at the listed parameters is the original formula, with
all other parameters replaced by defaults. -/
lemma eval_abstract {A : Type*} [ORingStructure A] [DecidableEq Ξ] [DecidableEq ξ]
    {𝓢 : Set (Set A)} (ls : List Ξ) (lf : List ξ) (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ 0 1)
    (F : Ξ → Set A) (f : ξ → A) (z : A) :
    (abstract ls lf φ).Eval 𝓢 Empty.elim Empty.elim (fun i ↦ F (ls.get i))
        (z :> fun j ↦ f (lf.get j)) ↔
      φ.Eval 𝓢 (fun X ↦ if X ∈ ls then F X else ∅) (fun a ↦ if a ∈ lf then f a else 0)
        ![] ![z] := by
  unfold abstract
  rw [eval_rew, eval_app]
  have h₁ : (Semiterm.val (z :> fun j ↦ f (lf.get j)) Empty.elim ∘ ⇑(absNums lf) ∘ Semiterm.fvar :
      ξ → A) = fun a ↦ if a ∈ lf then f a else 0 := by
    funext a
    by_cases h : a ∈ lf <;> simp [absNums, h]
  have h₂ : (Semiterm.val (z :> fun j ↦ f (lf.get j)) Empty.elim ∘ ⇑(absNums lf) ∘ Semiterm.bvar :
      Fin 1 → A) = ![z] := by
    funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; simp [absNums]
  rw [h₁, h₂]
  refine iff_of_eq (congrArg₂ (fun (A' : Ξ → Set A) (B : Fin 0 → Set A) ↦
    φ.Eval 𝓢 A' (fun a ↦ if a ∈ lf then f a else 0) B ![z]) ?_ (Subsingleton.elim _ _)) |>.symm
  funext X; ext x
  by_cases h : X ∈ ls <;> simp [absSets, h]

end abstract

end Deduction

/-! ## From sentences to formulas with parameters, and back -/

namespace Model

open Deduction

variable {𝔐 : Model.{0}}

/-- Set induction holds in `𝔐`: the sentence `Theory.induction` of Foundation's `𝗭₂` is true in
`𝔐` iff every set of `𝔐` containing `0` and closed under successor is everything.

Proof: unfold the semantics of the axiom and split on whether the set is everything. -/
lemma models_induction : 𝔐.Models Theory.induction ↔
    ∀ X ∈ 𝔐.sets, 0 ∈ X → (∀ x, x ∈ X → x + 1 ∈ X) → ∀ x, x ∈ X := by
  unfold Model.Models
  rw [SecondOrder.models_def]
  unfold Theory.induction
  change (∀ X ∈ 𝔐.sets, _) ↔ _
  simp only [SecondOrder.Semiformula.EvalAux, Nat.succ_eq_add_one, Nat.reduceAdd,
    Fin.Fin1.eq_one, Fin.isValue, SecondOrder.Semiformula.EvalAux_neg, Matrix.cons_val,
    Semiterm.val_operator, Matrix.comp₀, Semiformula.neg_bvar, Semiterm.val_bvar,
    Matrix.cons_val_fin_one, Matrix.comp₂, not_and, not_forall, not_or, not_not]
  refine forall₂_congr fun X _ ↦ ?_
  change (((0 : 𝔐.N) ∈ X → ∃ x ∈ X, x + 1 ∉ X) ∨ ∀ x : 𝔐.N, x ∈ X) ↔ _
  constructor
  · rintro (h | h) h0 hs
    · obtain ⟨x, hx, hx'⟩ := h h0
      exact absurd (hs x hx) hx'
    · exact h
  · intro h
    by_cases hall : ∀ x : 𝔐.N, x ∈ X
    · exact Or.inr hall
    · refine Or.inl fun h0 ↦ ?_
      by_contra hne
      exact hall (h h0 fun x hx ↦ by_contra fun hc ↦ hne ⟨x, hx, hc⟩)

/-- A sentence `closure M K φ` holds in `𝔐` iff `φ` holds for all sets and numbers of `𝔐`. -/
lemma models_closure {M K : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Empty Empty M K) :
    𝔐.Models (closure M K φ) ↔ ∀ E : Fin M → Set 𝔐.N, (∀ i, E i ∈ 𝔐.sets) →
      ∀ w : Fin K → 𝔐.N, φ.Eval 𝔐.sets Empty.elim Empty.elim E w := by
  unfold Model.Models closure
  rw [SecondOrder.models_def]
  change (allSet M (allNum K φ)).Eval 𝔐.sets Empty.elim Empty.elim ![] ![] ↔ _
  rw [eval_allSet]
  refine forall_congr' fun E ↦ imp_congr_right fun _ ↦ ?_
  rw [eval_allNum]

/-- Formulas with bound parameters, with the sets plugged in, define predicates in `𝔐`.

Proof: plug the sets `E i` into the formula by a simple rewriting (`eval_app`), which keeps the
class `c`. -/
lemma definable_eval {c : FormulaClass} (hc : c.NotAnalHier) {M K : ℕ}
    {φ : SecondOrder.Semiformula ℒₒᵣ Empty Empty M K} (hφ : c.Mem φ) (E : Fin M → 𝔐.sets) :
    𝔐.Definable c fun w : Fin K → 𝔐.N ↦
      φ.Eval 𝔐.sets Empty.elim Empty.elim (fun i ↦ (E i : Set 𝔐.N)) w := by
  let Ω : SecondOrder.Rew ℒₒᵣ Empty M 𝔐.sets 0 Empty :=
    { bv := fun i ↦ SecondOrder.Semiformula.fvar (E i) #0
      fv := fun X ↦ X.elim }
  have hΩ : SimpleRew Ω := ⟨fun X ↦ .fvar _ _, fun X ↦ X.elim⟩
  refine ⟨FirstOrder.Rew.emb ▹ Ω.app φ, (FormulaClass.Mem.app hc hΩ hφ).rew _, fun w ↦ ?_⟩
  unfold Model.Realize
  rw [eval_rew, eval_app]
  have h₁ : (Semiterm.val w id ∘ ⇑(FirstOrder.Rew.emb (L := ℒₒᵣ) (o := Empty) (n := K)) ∘
      Semiterm.fvar : Empty → 𝔐.N) = Empty.elim := Subsingleton.elim _ _
  have h₂ : (Semiterm.val w id ∘ ⇑(FirstOrder.Rew.emb (L := ℒₒᵣ) (o := Empty) (n := K)) ∘
      Semiterm.bvar : Fin K → 𝔐.N) = w := by
    funext i; simp
  rw [h₁, h₂]
  congr! 3

/-- Two definitions with parameters of one predicate are abstracted, with the same parameter
lists, to two formulas with bound parameters, evaluated at the parameters.

Proof: take the finite supports of the two defining formulas (`exists_support`), abstract both
with the concatenated lists of their free variables (`abstract`), and evaluate at those parameters
(`eval_abstract`). -/
lemma exists_closed₂ {c₁ c₂ : FormulaClass} (hc₁ : c₁.NotAnalHier)
    (hc₂ : c₂.NotAnalHier) {P : 𝔐.N → Prop} (h₁ : 𝔐.DefinablePred c₁ P)
    (h₂ : 𝔐.DefinablePred c₂ P) :
    ∃ (M K : ℕ) (ψ₁ ψ₂ : SecondOrder.Semiformula ℒₒᵣ Empty Empty M (K + 1))
      (E : Fin M → 𝔐.sets) (w : Fin K → 𝔐.N), c₁.Mem ψ₁ ∧ c₂.Mem ψ₂ ∧ ∀ z,
        (P z ↔ ψ₁.Eval 𝔐.sets Empty.elim Empty.elim (fun i ↦ (E i : Set 𝔐.N)) (z :> w)) ∧
        (P z ↔ ψ₂.Eval 𝔐.sets Empty.elim Empty.elim (fun i ↦ (E i : Set 𝔐.N)) (z :> w)) := by
  classical
  obtain ⟨φ₁, hφ₁, e₁⟩ := h₁
  obtain ⟨φ₂, hφ₂, e₂⟩ := h₂
  obtain ⟨S₁, T₁, s₁⟩ := exists_support (A := 𝔐.N) φ₁
  obtain ⟨S₂, T₂, s₂⟩ := exists_support (A := 𝔐.N) φ₂
  let ls : List 𝔐.sets := S₁.toList ++ S₂.toList
  let lf : List 𝔐.N := T₁.toList ++ T₂.toList
  have key : ∀ (φ : 𝔐.Formula 1) (S : Finset 𝔐.sets) (T : Finset 𝔐.N),
      (∀ (𝓢 : Set (Set 𝔐.N)) (F F' : 𝔐.sets → Set 𝔐.N) (f f' : 𝔐.N → 𝔐.N)
        (E : Fin 0 → Set 𝔐.N) (e : Fin 1 → 𝔐.N),
        (∀ X ∈ S, F X = F' X) → (∀ a ∈ T, f a = f' a) →
          (φ.Eval 𝓢 F f E e ↔ φ.Eval 𝓢 F' f' E e)) → S ⊆ ls.toFinset → T ⊆ lf.toFinset →
      ∀ z, ((abstract ls lf φ).Eval 𝔐.sets Empty.elim Empty.elim (fun i ↦ ((ls.get i : 𝔐.sets) :
        Set 𝔐.N)) (z :> fun j ↦ lf.get j) ↔ 𝔐.Realize φ ![z]) := by
    intro φ S T hs hS hT z
    refine (eval_abstract (𝓢 := 𝔐.sets) ls lf φ Subtype.val id z).trans ?_
    refine (hs _ _ _ _ _ _ _ ?_ ?_)
    · intro X hX
      have := hS hX
      simp at this
      simp [this]
    · intro a ha
      have := hT ha
      simp at this
      simp [this]
  refine ⟨ls.length, lf.length, abstract ls lf φ₁, abstract ls lf φ₂, fun i ↦ ls.get i,
    fun j ↦ lf.get j, Mem_abstract hc₁ ls lf hφ₁, Mem_abstract hc₂ ls lf hφ₂, fun z ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · rw [key φ₁ S₁ T₁ s₁ (fun X hX ↦ by simp [ls, hX]) (fun a ha ↦ by simp [lf, ha]) z, ← e₁]
    simp
  · rw [key φ₂ S₂ T₂ s₂ (fun X hX ↦ by simp [ls, hX]) (fun a ha ↦ by simp [lf, ha]) z, ← e₂]
    simp

/-- `φ(z)` evaluated at fixed sets and parameters defines a predicate. -/
private lemma definablePred_eval {c : FormulaClass} (hc : c.NotAnalHier) {M K : ℕ}
    {φ : SecondOrder.Semiformula ℒₒᵣ Empty Empty M (K + 1)} (hφ : c.Mem φ)
    (E : Fin M → Set 𝔐.N) (hE : ∀ i, E i ∈ 𝔐.sets) (w : Fin K → 𝔐.N) :
    𝔐.DefinablePred c fun z ↦ φ.Eval 𝔐.sets Empty.elim Empty.elim E (z :> w) := by
  refine (definable_eval hc hφ (fun i ↦ ⟨E i, hE i⟩)).comp (t := fun i v ↦ (v 0 :> w) i) ?_
  intro i
  cases i using Fin.cases
  · exact TermFn.var 0
  · exact TermFn.const _

end Model

open Deduction

/-- Every model of `RCA₀` satisfies the sentences of `rca₀`.

Proof: the basic axioms hold. An instance of `Σ⁰₁` induction or `Δ⁰₁` comprehension, with the sets
and numbers of `𝔐` plugged in (`definablePred_eval`), is an instance of the scheme in `𝔐`. -/
theorem RCA₀.models_rca₀ (𝔐 : Model.{0}) [h : RCA₀ 𝔐] : 𝔐.toStruc ⊧* rca₀ := by
  have hc₁ := FormulaClass.notAnalHier_arithHier 𝚺 1
  have hc₂ := FormulaClass.notAnalHier_arithHier 𝚷 1
  rw [Semantics.modelsSet_iff]
  intro σ hσ
  rcases hσ with (hσ | hσ) | hσ
  · exact (Semantics.modelsSet_iff.1 ((Model.models_toSecondOrder 𝔐 _).2 h.basic)) hσ
  · obtain ⟨M, K, φ, hφ, rfl⟩ := hσ
    refine (Model.models_closure (𝔐 := 𝔐) _).2 fun E hE w ↦ ?_
    rw [eval_indBody]
    rintro ⟨h0, hs⟩
    exact h.sigma01_induction _ (Model.definablePred_eval hc₁ hφ E hE w) h0 hs
  · obtain ⟨M, K, φ₁, φ₂, h₁, h₂, rfl⟩ := hσ
    refine (Model.models_closure (𝔐 := 𝔐) _).2 fun E hE w ↦ ?_
    rw [eval_deltaBody]
    intro hiff
    have hP₁ := Model.definablePred_eval hc₁ h₁ E hE w
    have hP₂ := (Model.definablePred_eval hc₂ h₂ E hE w).of_iff fun v ↦ (hiff _).symm
    exact ⟨_, h.delta01_comprehension _ hP₁ hP₂, fun z ↦ Iff.rfl⟩

/-- A structure satisfying the sentences of `rca₀` is a model of `RCA₀`.

Proof: the scheme instance for a formula with parameters is abstracted to a sentence of `rca₀`
(`exists_closed₂`), which holds by assumption. -/
theorem RCA₀.of_models_rca₀ (𝔐 : Model.{0}) (h : 𝔐.toStruc ⊧* rca₀) : RCA₀ 𝔐 := by
  have hc₁ := FormulaClass.notAnalHier_arithHier 𝚺 1
  have hc₂ := FormulaClass.notAnalHier_arithHier 𝚷 1
  refine ⟨?_, fun P hP h0 hs ↦ ?_, fun P hP₁ hP₂ ↦ ?_⟩
  · exact (Model.models_toSecondOrder 𝔐 _).1 (Semantics.modelsSet_iff.2 fun σ hσ ↦
      Semantics.modelsSet_iff.1 h (Or.inl (Or.inl hσ)))
  · obtain ⟨M, K, ψ, _, E, w, hψ, _, e⟩ := Model.exists_closed₂ hc₁ hc₁ hP hP
    have := (Model.models_closure _).1 (Semantics.modelsSet_iff.1 h
      (Or.inl (Or.inr ⟨M, K, ψ, hψ, rfl⟩))) (fun i ↦ (E i : Set 𝔐.N)) (fun i ↦ (E i).2) w
    rw [eval_indBody] at this
    refine fun z ↦ (e z).1.2 (this ⟨(e 0).1.1 h0, fun z hz ↦ ?_⟩ z)
    exact (e (z + 1)).1.1 (hs z ((e z).1.2 hz))
  · obtain ⟨M, K, ψ₁, ψ₂, E, w, hψ₁, hψ₂, e⟩ := Model.exists_closed₂ hc₁ hc₂ hP₁ hP₂
    have := (Model.models_closure _).1 (Semantics.modelsSet_iff.1 h
      (Or.inr ⟨M, K, ψ₁, ψ₂, hψ₁, hψ₂, rfl⟩)) (fun i ↦ (E i : Set 𝔐.N)) (fun i ↦ (E i).2) w
    rw [eval_deltaBody] at this
    obtain ⟨X, hX, hXz⟩ := this fun z ↦ ((e z).1.symm.trans (e z).2)
    convert hX using 1
    ext z
    exact ((e z).1.trans (hXz z).symm)

/-- Faithfulness of the deep axiomatization of `RCA₀`: the models of `RCA₀` are exactly the
structures satisfying the sentences of `rca₀`. -/
theorem RCA₀.iff_models_rca₀ (𝔐 : Model.{0}) : RCA₀ 𝔐 ↔ 𝔐.toStruc ⊧* rca₀ :=
  ⟨fun _ ↦ RCA₀.models_rca₀ 𝔐, RCA₀.of_models_rca₀ 𝔐⟩

/-- Every model of `ACA₀` satisfies the sentences of `aca₀`. -/
theorem ACA₀.models_aca₀ (𝔐 : Model.{0}) [h : ACA₀ 𝔐] : 𝔐.toStruc ⊧* aca₀ := by
  have hc := FormulaClass.notAnalHier_arith
  rw [Semantics.modelsSet_iff]
  intro σ hσ
  rcases hσ with hσ | hσ
  · exact Semantics.modelsSet_iff.1 (RCA₀.models_rca₀ 𝔐) hσ
  · obtain ⟨M, K, φ, hφ, rfl⟩ := hσ
    refine (Model.models_closure (𝔐 := 𝔐) _).2 fun E hE w ↦ ?_
    rw [eval_compBody]
    exact ⟨_, h.arith_comprehension _ (Model.definablePred_eval hc hφ E hE w), fun z ↦ Iff.rfl⟩

/-- Faithfulness of the deep axiomatization of `ACA₀`. -/
theorem ACA₀.iff_models_aca₀ (𝔐 : Model.{0}) : ACA₀ 𝔐 ↔ 𝔐.toStruc ⊧* aca₀ := by
  refine ⟨fun _ ↦ ACA₀.models_aca₀ 𝔐, fun h ↦ ?_⟩
  have hc := FormulaClass.notAnalHier_arith
  refine (aca₀_iff 𝔐).2 ⟨RCA₀.of_models_rca₀ 𝔐 (Semantics.modelsSet_iff.2 fun σ hσ ↦
    Semantics.modelsSet_iff.1 h (Or.inl hσ)), fun P hP ↦ ?_⟩
  obtain ⟨M, K, ψ, _, E, w, hψ, _, e⟩ := Model.exists_closed₂ hc hc hP hP
  have := (Model.models_closure _).1 (Semantics.modelsSet_iff.1 h
    (Or.inr ⟨M, K, ψ, hψ, rfl⟩)) (fun i ↦ (E i : Set 𝔐.N)) (fun i ↦ (E i).2) w
  rw [eval_compBody] at this
  obtain ⟨X, hX, hXz⟩ := this
  convert hX using 1
  ext z
  exact ((e z).1.trans (hXz z).symm)

end ReverseMath
