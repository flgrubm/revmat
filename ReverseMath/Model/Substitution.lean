module

public import ReverseMath.Syntax.Hierarchy

/-!
# Semantics of rewriting and substitution

How the rewritings of `L₂` formulas act on their truth in Henkin semantics (the second-order
quantifiers range over a given collection `𝓢` of sets): substituting terms for number variables,
renaming bound set variables, and substituting formulas for set variables. The substitution
lemma is behind soundness and behind the translation between sentences and formulas with
parameters.

## Main results

* `eval_rew`: `ω ▹ φ` evaluates as `φ` at the values of the terms that `ω` substitutes for the
  number variables.
* `eval_bmap`: renaming bound set variables evaluates by precomposition.
* `eval_subst_one`: substituting a term for the only number variable.
* `eval_app`: the substitution lemma for set variables.

## Implementation notes

Foundation's first-order rewritings `ω : FirstOrder.Rew L ξ₁ n₁ ξ₂ n₂` act on the number
variables (bound and free) of second-order formulas, `ω ▹ φ`. Foundation's second-order
rewritings `Ω : SecondOrder.Rew L Ξ₁ N₁ Ξ₂ N₂ ξ` substitute, for each set variable, a formula in
one number variable. `Ω.app φ` evaluates as `φ` in the structure whose sets are those defined by
the substituted formulas (`eval_app`).

## See also

* [`Syntax.Rewriting`](##ReverseMath.Syntax.Rewriting): these rewritings preserve the formula
  classes.
* [`Deduction.Soundness`](##ReverseMath.Deduction.Soundness): uses the substitution lemma.
* [`Deduction.Faithful`](##ReverseMath.Deduction.Faithful): uses it to translate between
  sentences with bound parameters and formulas with parameters.
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder

variable {L : Language} {Ξ ξ ξ₁ ξ₂ : Type*} {M : Type*} [FirstOrder.Tarski.Structure L M]

/-! ## Renaming and single substitution -/

/-- Evaluating `ω ▹ φ` is evaluating `φ` at the values of the terms that `ω` substitutes for
its number variables. -/
lemma eval_rew {𝓢 : Set (Set M)} {F : Ξ → Set M} {N n₁ n₂ : ℕ} {E : Fin N → Set M}
    {e₂ : Fin n₂ → M} {f₂ : ξ₂ → M} (ω : FirstOrder.Rew L ξ₁ n₁ ξ₂ n₂)
    (φ : SecondOrder.Semiformula L Ξ ξ₁ N n₁) :
    SecondOrder.Semiformula.Eval 𝓢 F f₂ E e₂ (ω ▹ φ) ↔
      SecondOrder.Semiformula.Eval 𝓢 F (Semiterm.val e₂ f₂ ∘ ω ∘ Semiterm.fvar) E
        (Semiterm.val e₂ f₂ ∘ ω ∘ Semiterm.bvar) φ := by
  match φ with
  | .rel r v =>
    simp only [SecondOrder.Semiformula.rew_rel_eq_comp, SecondOrder.Semiformula.eval_rel]
    apply iff_of_eq; congr; funext i
    simp [Semiterm.val_rew]
  | .nrel r v =>
    simp only [SecondOrder.Semiformula.rew_nrel, SecondOrder.Semiformula.eval_nrel]
    apply iff_of_eq; congr; funext i
    simp [Semiterm.val_rew]
  | .bvar X t =>
    rw [SecondOrder.Semiformula.rew_bvar]
    simp [Semiterm.val_rew]
  | .nbvar X t =>
    rw [SecondOrder.Semiformula.rew_nbvar]
    simp [Semiterm.val_rew]
  | .fvar X t =>
    rw [SecondOrder.Semiformula.rew_fvar]
    simp [Semiterm.val_rew]
  | .nfvar X t =>
    rw [SecondOrder.Semiformula.rew_nfvar]
    simp [Semiterm.val_rew]
  | ⊤ | ⊥ => simp
  | φ ⋏ ψ | φ ⋎ ψ => simp [eval_rew ω φ, eval_rew ω ψ]
  | ∀¹ φ =>
    simpa [Function.comp_def, eval_rew ω.q φ] using
      iff_of_eq <| forall_congr fun x ↦ by congr; funext i; cases i using Fin.cases <;> simp
  | ∃¹ φ =>
    simpa [Function.comp_def, eval_rew ω.q φ] using
      exists_congr fun x ↦ iff_of_eq <| by congr; funext i; cases i using Fin.cases <;> simp
  | ∀² φ | ∃² φ => simp [eval_rew ω φ]

/-- Renaming bound set variables evaluates by precomposition. -/
lemma eval_bmap {𝓢 : Set (Set M)} {F : Ξ → Set M}
    {f : ξ → M} {N N' n : ℕ} (g : Fin N → Fin N')
    (φ : SecondOrder.Semiformula L Ξ ξ N n) (E : Fin N' → Set M) (e : Fin n → M) :
    (φ.bmap g).Eval 𝓢 F f E e ↔ φ.Eval 𝓢 F f (E ∘ g) e := by
  have hq {N N' : ℕ} (g : Fin N → Fin N') (E : Fin N' → Set M) (X : Set M) :
      (X :> E) ∘ Fin.retrusion g = X :> (E ∘ g) := by
    funext i; cases i using Fin.cases <;> simp
  induction φ using SecondOrder.Semiformula.rec' generalizing N' <;> simp [*]

/-- Substituting a term for the only number variable. -/
lemma eval_subst_one {𝓢 : Set (Set M)} {F : Ξ → Set M} {f : ξ → M} {N n : ℕ} {E : Fin N → Set M}
    {e : Fin n → M} (ψ : SecondOrder.Semiformula L Ξ ξ N 1) (t : Semiterm L ξ n) :
    (ψ/[t]).Eval 𝓢 F f E e ↔ ψ.Eval 𝓢 F f E ![t.val e f] := by
  have h := eval_rew (𝓢 := 𝓢) (F := F) (E := E) (e₂ := e) (f₂ := f) (Rew.subst ![t]) ψ
  have h₁ : (Semiterm.val e f ∘ Rew.subst ![t] ∘ Semiterm.fvar : ξ → M) = f := by
    funext x; simp
  have h₂ : (Semiterm.val e f ∘ Rew.subst ![t] ∘ Semiterm.bvar : Fin 1 → M) = ![t.val e f] := by
    funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; simp
  rw [h₁, h₂] at h
  exact h

/-! ## The substitution lemma -/

section app

variable {Ξ₁ Ξ₂ : Type*} {𝓢 : Set (Set M)}

private lemma q_sem {N₁ N₂ : ℕ} (Ω : SecondOrder.Rew L Ξ₁ N₁ Ξ₂ N₂ ξ) (F : Ξ₂ → Set M)
    (f : ξ → M) (E : Fin N₂ → Set M) (X : Set M) :
    (fun Y ↦ {x | (Ω.q.fv Y).Eval 𝓢 F f (X :> E) ![x]}) =
        (fun Y ↦ {x | (Ω.fv Y).Eval 𝓢 F f E ![x]}) ∧
      (fun Y ↦ {x | (Ω.q.bv Y).Eval 𝓢 F f (X :> E) ![x]}) =
        (X :> fun Y ↦ {x | (Ω.bv Y).Eval 𝓢 F f E ![x]}) := by
  refine ⟨?_, ?_⟩
  · funext Y; ext x; simp [eval_bmap, Function.comp_def]
  · funext Y; cases Y using Fin.cases
    · ext x; simp
    · ext x; simp [eval_bmap, Function.comp_def]

/-- The substitution lemma: a formula with substituted set variables holds iff the original
formula holds with the set variables interpreted by the sets that the substituted formulas
define. -/
lemma eval_app {N₁ N₂ n : ℕ} (Ω : SecondOrder.Rew L Ξ₁ N₁ Ξ₂ N₂ ξ)
    (φ : SecondOrder.Semiformula L Ξ₁ ξ N₁ n) (F : Ξ₂ → Set M) (f : ξ → M)
    (E : Fin N₂ → Set M) (e : Fin n → M) :
    (Ω.app φ).Eval 𝓢 F f E e ↔
      φ.Eval 𝓢 (fun X ↦ {x | (Ω.fv X).Eval 𝓢 F f E ![x]}) f
        (fun X ↦ {x | (Ω.bv X).Eval 𝓢 F f E ![x]}) e := by
  induction φ using SecondOrder.Semiformula.rec' generalizing N₂ E with
  | hRel => simp
  | hNrel => simp
  | hBvar X t => simp [eval_subst_one]
  | hNbvar X t => simp [eval_subst_one]
  | hFvar X t => simp [eval_subst_one]
  | hNfvar X t => simp [eval_subst_one]
  | hVerum => simp
  | hFalsum => simp
  | hAnd _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | hOr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | hAll₁ _ ih => simp [ih]
  | hExs₁ _ ih => simp [ih]
  | hAll₂ φ ih =>
    simp only [SecondOrder.Rew.app_all₁, SecondOrder.Semiformula.eval_fal₁, ih]
    refine forall_congr' fun X ↦ imp_congr_right fun _ ↦ ?_
    rw [(q_sem Ω F f E X).1, (q_sem Ω F f E X).2]
  | hExs₂ φ ih =>
    simp only [SecondOrder.Rew.app_exs₁, SecondOrder.Semiformula.eval_exs₁, ih]
    refine exists_congr fun X ↦ and_congr_right fun _ ↦ ?_
    rw [(q_sem Ω F f E X).1, (q_sem Ω F f E X).2]

end app

end ReverseMath
