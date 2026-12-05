module

public import ReverseMath.Model.Definable

/-!
# Semantics of second-order substitution

Substituting formulas for set variables, evaluated in Henkin semantics: the result evaluates as
the original formula in the structure whose sets are the sets defined by the substituted
formulas. This is the substitution lemma behind soundness and behind the translation between
sentences and formulas with parameters.

## Main results

* `SecondOrder.Semiformula.eval_bmap`: renaming bound set variables.
* `eval_app`: the substitution lemma.
* `SimpleRew`, `FormulaClass.Mem.app`: rewritings whose substituted formulas are bounded
  preserve the formula classes without set quantifiers (bounded, `Σ⁰ₛ`, `Π⁰ₛ`, arithmetical).

## Implementation notes

Foundation's second-order rewritings `Rew L Ξ₁ N₁ Ξ₂ N₂ ξ` are substitutions of formulas in one
number variable for set variables. `Rew.app` evaluates as the original formula in the structure
whose sets are those defined by the substituted formulas (`eval_app`).

## See also

* [`Deduction.Soundness`](##ReverseMath.Deduction.Soundness): uses the substitution lemma.
* [`Deduction.Faithful`](##ReverseMath.Deduction.Faithful): uses it to translate between
  sentences with bound parameters and formulas with parameters.
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder

variable {L : Language} {Ξ ξ : Type*} {M : Type*} [FirstOrder.Tarski.Structure L M]

/-! ## Renaming and single substitution -/

/-- Renaming bound set variables evaluates by precomposition. -/
lemma _root_.FFL.SecondOrder.Semiformula.eval_bmap {𝓢 : Set (Set M)} {F : Ξ → Set M}
    {f : ξ → M} {N N' n : ℕ} (g : Fin N → Fin N')
    (φ : SecondOrder.Semiformula L Ξ ξ N n) (E : Fin N' → Set M) (e : Fin n → M) :
    (φ.bmap g).Eval 𝓢 F f E e ↔ φ.Eval 𝓢 F f (E ∘ g) e := by
  induction φ using SecondOrder.Semiformula.rec' generalizing N' E with
  | hRel => simp
  | hNrel => simp
  | hBvar => simp
  | hNbvar => simp
  | hFvar => simp
  | hNfvar => simp
  | hVerum => simp
  | hFalsum => simp
  | hAnd _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | hOr _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | hAll₁ _ ih => simp [ih]
  | hExs₁ _ ih => simp [ih]
  | hAll₂ φ ih =>
    simp only [SecondOrder.Semiformula.bmap_all₁, SecondOrder.Semiformula.eval_fal₁, ih]
    refine forall_congr' fun X ↦ imp_congr_right fun _ ↦ ?_
    have : ((X :> E) ∘ Fin.retrusion g) = X :> (E ∘ g) := by
      funext i; cases i using Fin.cases <;> simp [Fin.retrusion]
    rw [this]
  | hExs₂ φ ih =>
    simp only [SecondOrder.Semiformula.bmap_exs₁, SecondOrder.Semiformula.eval_exs₁, ih]
    refine exists_congr fun X ↦ and_congr_right fun _ ↦ ?_
    have : ((X :> E) ∘ Fin.retrusion g) = X :> (E ∘ g) := by
      funext i; cases i using Fin.cases <;> simp [Fin.retrusion]
    rw [this]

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
  · funext Y; ext x; simp [SecondOrder.Semiformula.eval_bmap, Function.comp_def]
  · funext Y; cases Y using Fin.cases
    · ext x; simp
    · ext x; simp [SecondOrder.Semiformula.eval_bmap, Function.comp_def]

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

/-! ## Substitution preserves formula classes -/

section classes

variable {Ξ₁ Ξ₂ : Type*}

/-- A rewriting of set variables is *simple* if it substitutes bounded formulas. -/
def SimpleRew {N₁ N₂ : ℕ} (Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ) : Prop :=
  (∀ X, IsBounded (Ω.bv X)) ∧ ∀ X, IsBounded (Ω.fv X)

/-- `Rew.app` commutes with bounded universal quantification. -/
lemma app_ball_lt {N₁ N₂ n : ℕ} (Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ) (t : Semiterm ℒₒᵣ ξ (n + 1))
    (φ : SecondOrder.Semiformula ℒₒᵣ Ξ₁ ξ N₁ (n + 1)) :
    Ω.app (∀¹[ltFormula #0 t] φ) = ∀¹[ltFormula #0 t] (Ω.app φ) := by
  simp [FirstOrder.ball, ltFormula]

/-- `Rew.app` commutes with bounded existential quantification. -/
lemma app_bexs_lt {N₁ N₂ n : ℕ} (Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ) (t : Semiterm ℒₒᵣ ξ (n + 1))
    (φ : SecondOrder.Semiformula ℒₒᵣ Ξ₁ ξ N₁ (n + 1)) :
    Ω.app (∃¹[ltFormula #0 t] φ) = ∃¹[ltFormula #0 t] (Ω.app φ) := by
  simp [FirstOrder.bexs, ltFormula]

/-- A simple rewriting preserves bounded formulas. -/
lemma IsBounded.app {N₁ N₂ n : ℕ} {Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ} (hΩ : SimpleRew Ω)
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ₁ ξ N₁ n} (h : IsBounded φ) : IsBounded (Ω.app φ) := by
  induction h with
  | verum => simpa using IsBounded.verum
  | falsum => simpa using IsBounded.falsum
  | rel R v => simpa using IsBounded.rel R v
  | nrel R v => simpa using IsBounded.nrel R v
  | bvar X t => exact (hΩ.1 X).rew _
  | nbvar X t => exact ((hΩ.1 X).rew _).neg
  | fvar X t => exact (hΩ.2 X).rew _
  | nfvar X t => exact ((hΩ.2 X).rew _).neg
  | and _ _ ih₁ ih₂ => simpa using IsBounded.and ih₁ ih₂
  | or _ _ ih₁ ih₂ => simpa using IsBounded.or ih₁ ih₂
  | ball ht _ ih => rw [app_ball_lt]; exact .ball ht ih
  | bexs ht _ ih => rw [app_bexs_lt]; exact .bexs ht ih

/-- A simple rewriting preserves the levels of the arithmetical hierarchy. -/
lemma IsArithHier.app {Γ : Polarity} {s N₁ N₂ n : ℕ}
    {Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ} (hΩ : SimpleRew Ω)
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ₁ ξ N₁ n} (h : IsArithHier Γ s φ) :
    IsArithHier Γ s (Ω.app φ) := by
  induction h with
  | bounded Γ s h => exact .bounded Γ s (h.app hΩ)
  | and _ _ ih₁ ih₂ => simpa using IsArithHier.and ih₁ ih₂
  | or _ _ ih₁ ih₂ => simpa using IsArithHier.or ih₁ ih₂
  | ball ht _ ih => rw [app_ball_lt]; exact .ball ht ih
  | bexs ht _ ih => rw [app_bexs_lt]; exact .bexs ht ih
  | exs _ ih => simpa using IsArithHier.exs ih
  | all _ ih => simpa using IsArithHier.all ih
  | sigma _ ih => simpa using IsArithHier.sigma ih
  | pi _ ih => simpa using IsArithHier.pi ih
  | dummy_sigma _ ih => simpa using IsArithHier.dummy_sigma ih
  | dummy_pi _ ih => simpa using IsArithHier.dummy_pi ih

open SecondOrder.Semiformula in
/-- A simple rewriting preserves arithmetical formulas. -/
lemma IsArith.app {N₁ N₂ n : ℕ} {Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ} (hΩ : SimpleRew Ω)
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ₁ ξ N₁ n} (h : IsArith φ) : IsArith (Ω.app φ) := by
  induction h with
  | rel R v => simp
  | nrel R v => simp
  | bvar => exact ((hΩ.1 _).isArith.rew _)
  | nbvar =>
    rename_i X t
    simpa [← LogicalConnective.HomClass.map_neg] using
      (hΩ.1 X).neg.isArith.rew (FirstOrder.Rew.subst ![t])
  | fvar => exact ((hΩ.2 _).isArith.rew _)
  | nfvar =>
    rename_i X t
    simpa [← LogicalConnective.HomClass.map_neg] using
      (hΩ.2 X).neg.isArith.rew (FirstOrder.Rew.subst ![t])
  | verum => simp
  | falsum => simp
  | and _ _ _ _ ih₁ ih₂ => simpa using IsSecondOrderQuantifierFree.and _ _ ih₁ ih₂
  | or _ _ _ _ ih₁ ih₂ => simpa using IsSecondOrderQuantifierFree.or _ _ ih₁ ih₂
  | all₁ _ _ ih => simpa using IsSecondOrderQuantifierFree.all₁ _ ih
  | exs₁ _ _ ih => simpa using IsSecondOrderQuantifierFree.exs₁ _ ih

/-- A simple rewriting preserves every formula class without set quantifiers. -/
lemma FormulaClass.Mem.app {c : FormulaClass} (hc : ∀ Γ s, c ≠ .analHier Γ s) {N₁ N₂ n : ℕ}
    {Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ} (hΩ : SimpleRew Ω)
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ₁ ξ N₁ n} (h : c.Mem φ) : c.Mem (Ω.app φ) := by
  cases c with
  | arithHier Γ s => exact IsArithHier.app hΩ h
  | arith => exact IsArith.app hΩ h
  | analHier Γ s => exact absurd rfl (hc Γ s)
  | all => trivial

end classes

end ReverseMath
