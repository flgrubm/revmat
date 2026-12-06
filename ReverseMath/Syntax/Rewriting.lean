module

public import ReverseMath.Syntax.Hierarchy

/-!
# Rewriting preserves the formula classes

The syntactic classes `IsBounded`, `IsArithHier`, `IsArith` and `IsAnalHier` of
[`Syntax.Hierarchy`](##ReverseMath.Syntax.Hierarchy) are closed under the rewritings that the
library uses on formulas of the language `L₂` of second-order arithmetic.

## Main results

* `IsBounded.rew`, `IsArithHier.rew`, `IsArith.rew`, `IsAnalHier.rew`: substituting terms for the
  number variables (Foundation's first-order rewritings `ω : Rew`, acting as `ω ▹ φ`).
* `IsBounded.bmap`, `IsArithHier.bmap`, `IsArith.bmap`, `IsAnalHier.bmap`: renaming the bound set
  variables.
* `IsBounded.app`, `IsArithHier.app`, `IsArith.app`, `IsAnalHier.app`: substituting formulas for
  the set variables (Foundation's second-order rewritings `Ω : SecondOrder.Rew`, `Ω.app φ`).
  The class is preserved when the substituted formulas are bounded (`SimpleRew`, for the
  arithmetical classes) or arithmetical (`ArithRew`, for `IsArith` and `IsAnalHier`).

## Implementation notes

`ω ▹ φ` replaces the free and bound number variables of `φ` by terms; each quantifier `∀¹`, `∃¹`
lifts `ω` to `ω.q`, which fixes the new bound variable. Bound set variables are numbered by
`Fin N` (the bound variable `#0` is the innermost quantifier, as in de Bruijn indices), and
`bmap g φ` renames them along `g : Fin N → Fin K`.

The semantics of these rewritings is in [`Model.Substitution`](##ReverseMath.Model.Substitution).

## See also

* [`Syntax.FormulaClass`](##ReverseMath.Syntax.FormulaClass): the same statements for the classes
  `𝚺⁰ s`, `𝚷⁰ s`, `𝚺¹ s`, `𝚷¹ s`, `arith` and `all` at once.
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder

variable {Ξ ξ ξ₁ ξ₂ : Type*}

/-! ## Rewriting the number variables -/

/-- Rewriting the number variables of an atomic formula `t < u`. -/
private lemma rew_ltFormula {N n₁ n₂ : ℕ} (ω : FirstOrder.Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
    (t u : Semiterm ℒₒᵣ ξ₁ n₁) :
    ω ▹ (ltFormula t u : SecondOrder.Semiformula ℒₒᵣ Ξ ξ₁ N n₁) = ltFormula (ω t) (ω u) := by
  rw [SecondOrder.Semiformula.rew_rel_eq_comp]
  congr 1
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

private lemma rew_ball_lt {N n₁ n₂ : ℕ} (ω : FirstOrder.Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
    (t : Semiterm ℒₒᵣ ξ₁ (n₁ + 1)) (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ₁ N (n₁ + 1)) :
    ω ▹ (∀¹[ltFormula #0 t] φ) = ∀¹[ltFormula #0 (ω.q t)] (ω.q ▹ φ) := by
  rw [Rewriting.smul_ball, rew_ltFormula, FirstOrder.Rew.q_bvar_zero]

private lemma rew_bexs_lt {N n₁ n₂ : ℕ} (ω : FirstOrder.Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
    (t : Semiterm ℒₒᵣ ξ₁ (n₁ + 1)) (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ₁ N (n₁ + 1)) :
    ω ▹ (∃¹[ltFormula #0 t] φ) = ∃¹[ltFormula #0 (ω.q t)] (ω.q ▹ φ) := by
  rw [Rewriting.smul_bexs, rew_ltFormula, FirstOrder.Rew.q_bvar_zero]

/-- Rewriting number variables preserves bounded formulas. -/
lemma IsBounded.rew {N n₁ n₂ : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ₁ N n₁}
    (h : IsBounded φ) (ω : FirstOrder.Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂) : IsBounded (ω ▹ φ) := by
  induction h generalizing n₂ with
  | verum => rw [LogicalConnective.HomClass.map_top]; exact .verum
  | falsum => rw [LogicalConnective.HomClass.map_bot]; exact .falsum
  | rel R v => rw [SecondOrder.Semiformula.rew_rel_eq_comp]; exact .rel R _
  | nrel R v => rw [SecondOrder.Semiformula.rew_nrel]; exact .nrel R _
  | bvar X t => rw [SecondOrder.Semiformula.rew_bvar]; exact .bvar X _
  | nbvar X t => rw [SecondOrder.Semiformula.rew_nbvar]; exact .nbvar X _
  | fvar X t => rw [SecondOrder.Semiformula.rew_fvar]; exact .fvar X _
  | nfvar X t => rw [SecondOrder.Semiformula.rew_nfvar]; exact .nfvar X _
  | and _ _ ih₁ ih₂ => rw [LogicalConnective.HomClass.map_and]; exact .and (ih₁ ω) (ih₂ ω)
  | or _ _ ih₁ ih₂ => rw [LogicalConnective.HomClass.map_or]; exact .or (ih₁ ω) (ih₂ ω)
  | ball ht _ ih =>
    rw [rew_ball_lt]; exact .ball ((FirstOrder.Rew.q_positive_iff ω).mpr ht) (ih ω.q)
  | bexs ht _ ih =>
    rw [rew_bexs_lt]; exact .bexs ((FirstOrder.Rew.q_positive_iff ω).mpr ht) (ih ω.q)

/-- Rewriting number variables preserves the levels of the arithmetical hierarchy. -/
lemma IsArithHier.rew {Γ : Polarity} {s N n₁ n₂ : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ₁ N n₁}
    (h : IsArithHier Γ s φ) (ω : FirstOrder.Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂) :
    IsArithHier Γ s (ω ▹ φ) := by
  induction h generalizing n₂ with
  | bounded Γ s h => exact .bounded Γ s (h.rew ω)
  | and _ _ ih₁ ih₂ => rw [LogicalConnective.HomClass.map_and]; exact .and (ih₁ ω) (ih₂ ω)
  | or _ _ ih₁ ih₂ => rw [LogicalConnective.HomClass.map_or]; exact .or (ih₁ ω) (ih₂ ω)
  | ball ht _ ih =>
    rw [rew_ball_lt]; exact .ball ((FirstOrder.Rew.q_positive_iff ω).mpr ht) (ih ω.q)
  | bexs ht _ ih =>
    rw [rew_bexs_lt]; exact .bexs ((FirstOrder.Rew.q_positive_iff ω).mpr ht) (ih ω.q)
  | exs _ ih => rw [Rewriting.app_exs]; exact .exs (ih ω.q)
  | all _ ih => rw [Rewriting.app_all]; exact .all (ih ω.q)
  | sigma _ ih => rw [Rewriting.app_exs]; exact .sigma (ih ω.q)
  | pi _ ih => rw [Rewriting.app_all]; exact .pi (ih ω.q)
  | dummy_sigma _ ih => rw [Rewriting.app_all]; exact .dummy_sigma (ih ω.q)
  | dummy_pi _ ih => rw [Rewriting.app_exs]; exact .dummy_pi (ih ω.q)

/-- Rewriting number variables preserves arithmetical formulas. -/
lemma IsArith.rew {N n₁ n₂ : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ₁ N n₁}
    (h : IsArith φ) (ω : FirstOrder.Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂) : IsArith (ω ▹ φ) := by
  induction h generalizing n₂ with
  | rel R v => rw [SecondOrder.Semiformula.rew_rel_eq_comp]; exact .rel R _
  | nrel R v => rw [SecondOrder.Semiformula.rew_nrel]; exact .nrel R _
  | bvar => rw [SecondOrder.Semiformula.rew_bvar]; exact .bvar
  | nbvar => rw [SecondOrder.Semiformula.rew_nbvar]; exact .nbvar
  | fvar => rw [SecondOrder.Semiformula.rew_fvar]; exact .fvar
  | nfvar => rw [SecondOrder.Semiformula.rew_nfvar]; exact .nfvar
  | verum => rw [LogicalConnective.HomClass.map_top]; exact .verum
  | falsum => rw [LogicalConnective.HomClass.map_bot]; exact .falsum
  | and _ _ _ _ ih₁ ih₂ =>
    rw [LogicalConnective.HomClass.map_and]; exact .and _ _ (ih₁ ω) (ih₂ ω)
  | or _ _ _ _ ih₁ ih₂ =>
    rw [LogicalConnective.HomClass.map_or]; exact .or _ _ (ih₁ ω) (ih₂ ω)
  | all₁ _ _ ih => rw [Rewriting.app_all]; exact .all₁ _ (ih ω.q)
  | exs₁ _ _ ih => rw [Rewriting.app_exs]; exact .exs₁ _ (ih ω.q)

/-- Rewriting number variables preserves the levels of the analytical hierarchy. -/
lemma IsAnalHier.rew {Γ : Polarity} {s N n₁ n₂ : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ₁ N n₁}
    (h : IsAnalHier Γ s φ) (ω : FirstOrder.Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂) :
    IsAnalHier Γ s (ω ▹ φ) := by
  induction h with
  | arith Γ s h => exact .arith Γ s (h.rew ω)
  | exs _ ih => rw [SecondOrder.Semiformula.rew_exs₁]; exact .exs (ih ω)
  | all _ ih => rw [SecondOrder.Semiformula.rew_all₁]; exact .all (ih ω)
  | sigma _ ih => rw [SecondOrder.Semiformula.rew_exs₁]; exact .sigma (ih ω)
  | pi _ ih => rw [SecondOrder.Semiformula.rew_all₁]; exact .pi (ih ω)
  | lift Γ Γ' _ ih => exact .lift Γ Γ' (ih ω)

/-! ## Renaming the bound set variables -/

section BMap

variable {N K n : ℕ} {g : Fin N → Fin K}

/-- Renaming bound set variables preserves bounded formulas. -/
lemma IsBounded.bmap {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (h : IsBounded φ) :
    IsBounded (SecondOrder.Semiformula.bmap g φ) := by
  induction h with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel R v => exact .rel R v
  | nrel R v => exact .nrel R v
  | bvar X t => exact .bvar _ t
  | nbvar X t => exact .nbvar _ t
  | fvar X t => exact .fvar X t
  | nfvar X t => exact .nfvar X t
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | ball ht _ ih => exact .ball ht ih
  | bexs ht _ ih => exact .bexs ht ih

/-- Renaming bound set variables preserves the levels of the arithmetical hierarchy. -/
lemma IsArithHier.bmap {Γ : Polarity} {s : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : IsArithHier Γ s φ) : IsArithHier Γ s (SecondOrder.Semiformula.bmap g φ) := by
  induction h with
  | bounded Γ s h => exact .bounded Γ s h.bmap
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | ball ht _ ih => exact .ball ht ih
  | bexs ht _ ih => exact .bexs ht ih
  | exs _ ih => exact .exs ih
  | all _ ih => exact .all ih
  | sigma _ ih => exact .sigma ih
  | pi _ ih => exact .pi ih
  | dummy_sigma _ ih => exact .dummy_sigma ih
  | dummy_pi _ ih => exact .dummy_pi ih

/-- Renaming bound set variables preserves arithmetical formulas. -/
lemma IsArith.bmap {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (h : IsArith φ) :
    IsArith (SecondOrder.Semiformula.bmap g φ) := by
  induction h with
  | rel R v => exact .rel R v
  | nrel R v => exact .nrel R v
  | bvar => exact .bvar
  | nbvar => exact .nbvar
  | fvar => exact .fvar
  | nfvar => exact .nfvar
  | verum => exact .verum
  | falsum => exact .falsum
  | and _ _ _ _ ih₁ ih₂ => exact .and _ _ ih₁ ih₂
  | or _ _ _ _ ih₁ ih₂ => exact .or _ _ ih₁ ih₂
  | all₁ _ _ ih => exact .all₁ _ ih
  | exs₁ _ _ ih => exact .exs₁ _ ih

/-- Renaming bound set variables preserves the levels of the analytical hierarchy. -/
lemma IsAnalHier.bmap {Γ : Polarity} {s : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : IsAnalHier Γ s φ) : IsAnalHier Γ s (SecondOrder.Semiformula.bmap g φ) := by
  induction h generalizing K with
  | arith Γ s h => exact .arith Γ s h.bmap
  | exs _ ih => exact .exs ih
  | all _ ih => exact .all ih
  | sigma _ ih => exact .sigma ih
  | pi _ ih => exact .pi ih
  | lift Γ Γ' _ ih => exact .lift Γ Γ' ih

end BMap

/-! ## Substituting formulas for the set variables -/

section App

variable {Ξ₁ Ξ₂ : Type*}

/-- A rewriting of set variables is *simple* if it substitutes bounded formulas. -/
def SimpleRew {N₁ N₂ : ℕ} (Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ) : Prop :=
  (∀ X, IsBounded (Ω.bv X)) ∧ ∀ X, IsBounded (Ω.fv X)

/-- A rewriting of set variables is *arithmetical* if it substitutes arithmetical formulas. -/
def ArithRew {N₁ N₂ : ℕ} (Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ) : Prop :=
  (∀ X, IsArith (Ω.bv X)) ∧ ∀ X, IsArith (Ω.fv X)

/-- A simple rewriting is arithmetical. -/
lemma SimpleRew.arithRew {N₁ N₂ : ℕ} {Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ}
    (h : SimpleRew Ω) : ArithRew Ω :=
  ⟨fun X ↦ (h.1 X).isArith, fun X ↦ (h.2 X).isArith⟩

/-- An arithmetical rewriting stays arithmetical under a quantifier. -/
lemma ArithRew.q {N₁ N₂ : ℕ} {Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ} (h : ArithRew Ω) :
    ArithRew Ω.q := by
  refine ⟨fun X ↦ ?_, fun X ↦ ?_⟩
  · cases X using Fin.cases
    · simp
    · simpa using (h.1 _).bmap
  · simpa using (h.2 X).bmap

/-- `Rew.app` commutes with bounded universal quantification. -/
private lemma app_ball_lt {N₁ N₂ n : ℕ} (Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ)
    (t : Semiterm ℒₒᵣ ξ (n + 1)) (φ : SecondOrder.Semiformula ℒₒᵣ Ξ₁ ξ N₁ (n + 1)) :
    Ω.app (∀¹[ltFormula #0 t] φ) = ∀¹[ltFormula #0 t] (Ω.app φ) := by
  simp [FirstOrder.ball, ltFormula]

/-- `Rew.app` commutes with bounded existential quantification. -/
private lemma app_bexs_lt {N₁ N₂ n : ℕ} (Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ)
    (t : Semiterm ℒₒᵣ ξ (n + 1)) (φ : SecondOrder.Semiformula ℒₒᵣ Ξ₁ ξ N₁ (n + 1)) :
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
/-- An arithmetical rewriting preserves arithmetical formulas. -/
lemma IsArith.app {N₁ N₂ n : ℕ} {Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ} (hΩ : ArithRew Ω)
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ₁ ξ N₁ n} (h : IsArith φ) : IsArith (Ω.app φ) := by
  induction h with
  | rel R v => simp
  | nrel R v => simp
  | bvar => exact (hΩ.1 _).rew _
  | nbvar =>
    rename_i X t
    simpa [← LogicalConnective.HomClass.map_neg] using
      (hΩ.1 X).neg.rew (FirstOrder.Rew.subst ![t])
  | fvar => exact (hΩ.2 _).rew _
  | nfvar =>
    rename_i X t
    simpa [← LogicalConnective.HomClass.map_neg] using
      (hΩ.2 X).neg.rew (FirstOrder.Rew.subst ![t])
  | verum => simp
  | falsum => simp
  | and _ _ _ _ ih₁ ih₂ => simpa using IsSecondOrderQuantifierFree.and _ _ ih₁ ih₂
  | or _ _ _ _ ih₁ ih₂ => simpa using IsSecondOrderQuantifierFree.or _ _ ih₁ ih₂
  | all₁ _ _ ih => simpa using IsSecondOrderQuantifierFree.all₁ _ ih
  | exs₁ _ _ ih => simpa using IsSecondOrderQuantifierFree.exs₁ _ ih

/-- An arithmetical rewriting preserves the levels of the analytical hierarchy. -/
lemma IsAnalHier.app {Γ : Polarity} {s N₁ N₂ n : ℕ}
    {Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ} (hΩ : ArithRew Ω)
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ₁ ξ N₁ n} (h : IsAnalHier Γ s φ) :
    IsAnalHier Γ s (Ω.app φ) := by
  induction h generalizing N₂ with
  | arith Γ s h => exact .arith Γ s (h.app hΩ)
  | exs _ ih => simpa using IsAnalHier.exs (ih hΩ.q)
  | all _ ih => simpa using IsAnalHier.all (ih hΩ.q)
  | sigma _ ih => simpa using IsAnalHier.sigma (ih hΩ.q)
  | pi _ ih => simpa using IsAnalHier.pi (ih hΩ.q)
  | lift Γ Γ' _ ih => exact .lift Γ Γ' (ih hΩ)

end App

end ReverseMath
