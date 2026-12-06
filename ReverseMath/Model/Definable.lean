module

public import ReverseMath.Model.Basic
public import ReverseMath.Meta.Rules

/-!
# Definability with parameters

`𝔐.Definable c P` says that the predicate `P : (Fin k → 𝔐) → Prop` is defined in the model `𝔐`
by a formula of the class `c` (e.g. `𝚺⁰ 1`) with parameters from `𝔐`. This is the side
condition of every comprehension and induction scheme, so this file also provides the closure
lemmas behind the tactic [`rm_definability`](##ReverseMath.Meta.Definability), which proves
such side conditions compositionally:

```
example (X : Set 𝔐) (hX : X ∈ 𝔐.sets) (a : 𝔐) :
    𝔐.DefinablePred (𝚺⁰ 1) (fun x ↦ ∃ y, x + y ∈ X ∧ ∀ z < a, z ≠ y) := by
  rm_definability
```

## Main definitions

* `FormulaClass`: the classes of formulas ([Simpson2009], §I.2), with notation `𝚺⁰ s`, `𝚷⁰ s`,
  `𝚺¹ s`, `𝚷¹ s`; `FormulaClass.arith` (all arithmetical formulas) and `FormulaClass.all`.
* `Model.Definable`, `Model.DefinablePred`, `Model.DefinableRel`, and `Model.DeltaDefinable`
  (`Δ⁰ₛ`: both `Σ⁰ₛ`- and `Π⁰ₛ`-definable).

The closure lemmas cover the arithmetical classes: atomic formulas, connectives, number
quantifiers (bounded at every level, unbounded at the matching level), and substitution of
term functions. For the analytical classes only atomic formulas and the inclusion of the
arithmetical formulas are provided here; the set quantifiers are in
[`Model.Uniform`](##ReverseMath.Model.Uniform) (`Definable.all_sets`, `exs_sets`) and the closure
under connectives in [`Principles.Choice`](##ReverseMath.Principles.Choice).

## Main results

* `Model.Definable.and`, `or`, `not`, `imp`, `iff`: connectives, with the class dualities
  (`not_sigma`, `not_pi`, `imp_sigma`, …).
* `Model.Definable.ball`, `bexs`, `exs`, `all`: bounded and unbounded number quantifiers.
* `Model.Definable.comp`: substitution of term functions.
* `Definability.exs_comm`, `Definability.all_comm`: a number quantifier commutes with a quantifier
  over a collection of sets (used by `rm_definability` for `Σ¹ₛ`, `Π¹ₛ`).

## See also

* [`Model.DefinableFn`](##ReverseMath.Model.DefinableFn): definable functions.
* [`Model.Uniform`](##ReverseMath.Model.Uniform): definability of families of predicates
  indexed by a set.
* [`Syntax.Hierarchy`](##ReverseMath.Syntax.Hierarchy): the formula classes themselves.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- Classes of `L₂` formulas, used to restrict comprehension and induction schemes. -/
inductive FormulaClass where
  /-- `Σ⁰ₛ` (`Γ = 𝚺`) or `Π⁰ₛ` (`Γ = 𝚷`). -/
  | arithHier (Γ : Polarity) (s : ℕ)
  /-- All arithmetical formulas (no set quantifiers). -/
  | arith
  /-- `Σ¹ₛ` (`Γ = 𝚺`) or `Π¹ₛ` (`Γ = 𝚷`). -/
  | analHier (Γ : Polarity) (s : ℕ)
  /-- All formulas. -/
  | all

namespace FormulaClass

/-- Membership of a formula in a class. -/
def Mem {Ξ ξ : Type*} {N n : ℕ} : FormulaClass → SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n → Prop
  | arithHier Γ s, φ => IsArithHier Γ s φ
  | arith, φ => IsArith φ
  | analHier Γ s, φ => IsAnalHier Γ s φ
  | all, _ => True

@[inherit_doc] notation "𝚺⁰ " s:max => FormulaClass.arithHier 𝚺 s
@[inherit_doc] notation "𝚷⁰ " s:max => FormulaClass.arithHier 𝚷 s
@[inherit_doc] notation "𝚺¹ " s:max => FormulaClass.analHier 𝚺 s
@[inherit_doc] notation "𝚷¹ " s:max => FormulaClass.analHier 𝚷 s

end FormulaClass

/-! ### Rewriting the number variables of `L₂` formulas

Foundation's first-order rewritings `ω : FirstOrder.Rew L ξ₁ n₁ ξ₂ n₂` act on the number
variables (bound and free) of second-order formulas, `ω ▹ φ`. This section computes the
semantics of `ω ▹ φ` and shows that rewriting preserves every formula class; it is what the
substitution lemma `Model.Definable.comp` needs. -/

section Rewriting

variable {Ξ ξ₁ ξ₂ : Type*}

/-- Evaluating `ω ▹ φ` is evaluating `φ` at the values of the terms that `ω` substitutes for
its number variables. -/
lemma eval_rew {L : Language} {M : Type*} [FirstOrder.Tarski.Structure L M]
    {𝓢 : Set (Set M)} {F : Ξ → Set M} {N n₁ n₂ : ℕ} {E : Fin N → Set M} {e₂ : Fin n₂ → M}
    {f₂ : ξ₂ → M} (ω : FirstOrder.Rew L ξ₁ n₁ ξ₂ n₂) (φ : SecondOrder.Semiformula L Ξ ξ₁ N n₁) :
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

/-- Rewriting the number variables of an atomic formula `t < u`. -/
lemma rew_ltFormula {N n₁ n₂ : ℕ} (ω : FirstOrder.Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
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

/-- Rewriting number variables preserves every formula class. -/
lemma FormulaClass.Mem.rew {c : FormulaClass} {N n₁ n₂ : ℕ}
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ₁ N n₁} (h : c.Mem φ)
    (ω : FirstOrder.Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂) : c.Mem (ω ▹ φ) := by
  cases c with
  | arithHier Γ s => exact IsArithHier.rew h ω
  | arith => exact IsArith.rew h ω
  | analHier Γ s => exact IsAnalHier.rew h ω
  | all => trivial

end Rewriting

/-! ### Auxiliary facts about the formula classes -/

section Classes

variable {Ξ ξ : Type*} {N n : ℕ}

/-- Bounded formulas belong to every class. -/
lemma FormulaClass.mem_of_isBounded {c : FormulaClass}
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (h : IsBounded φ) : c.Mem φ := by
  cases c with
  | arithHier Γ s => exact .bounded Γ s h
  | arith => exact h.isArith
  | analHier Γ s => exact .arith Γ s h.isArith
  | all => trivial

/-- `Σ⁰₀`/`Π⁰₀` formulas are bounded. -/
lemma isBounded_of_isArithHier_zero {Γ : Polarity}
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (h : IsArithHier Γ 0 φ) : IsBounded φ := by
  generalize hs : (0 : ℕ) = s at h
  induction h with
  | bounded _ _ h => exact h
  | and _ _ ih₁ ih₂ => exact .and (ih₁ hs) (ih₂ hs)
  | or _ _ ih₁ ih₂ => exact .or (ih₁ hs) (ih₂ hs)
  | ball ht _ ih => exact .ball ht (ih hs)
  | bexs ht _ ih => exact .bexs ht (ih hs)
  | exs | all | sigma | pi | dummy_sigma | dummy_pi => simp at hs

/-- Arithmetical formulas are closed under negation. -/
lemma IsArith.neg {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (h : IsArith φ) :
    IsArith (∼φ) := by
  induction h with
  | rel R v => exact .nrel R v
  | nrel R v => exact .rel R v
  | bvar => exact .nbvar
  | nbvar => exact .bvar
  | fvar => exact .nfvar
  | nfvar => exact .fvar
  | verum => exact .falsum
  | falsum => exact .verum
  | and _ _ _ _ ih₁ ih₂ => exact .or _ _ ih₁ ih₂
  | or _ _ _ _ ih₁ ih₂ => exact .and _ _ ih₁ ih₂
  | all₁ _ _ ih => exact .exs₁ _ ih
  | exs₁ _ _ ih => exact .all₁ _ ih

end Classes

namespace Model

variable (𝔐 : Model.{u})

/-- `P` is defined in `𝔐` by a formula of class `c` with parameters from `𝔐`. -/
def Definable (c : FormulaClass) {k : ℕ} (P : (Fin k → 𝔐.N) → Prop) : Prop :=
  ∃ φ : 𝔐.Formula k, c.Mem φ ∧ ∀ v, P v ↔ 𝔐.Realize φ v

/-- A unary predicate on the numbers of `𝔐` is definable. -/
abbrev DefinablePred (c : FormulaClass) (P : 𝔐.N → Prop) : Prop :=
  𝔐.Definable c (k := 1) fun v ↦ P (v 0)

/-- A binary relation on the numbers of `𝔐` is definable. -/
abbrev DefinableRel (c : FormulaClass) (R : 𝔐.N → 𝔐.N → Prop) : Prop :=
  𝔐.Definable c (k := 2) fun v ↦ R (v 0) (v 1)

/-- `Δ⁰ₛ`-definability: definable both by a `Σ⁰ₛ` and by a `Π⁰ₛ` formula with parameters. -/
def DeltaDefinable (s : ℕ) {k : ℕ} (P : (Fin k → 𝔐.N) → Prop) : Prop :=
  𝔐.Definable (𝚺⁰ s) P ∧ 𝔐.Definable (𝚷⁰ s) P

/-- A unary predicate is `Δ⁰ₛ`-definable. -/
abbrev DeltaDefinablePred (s : ℕ) (P : 𝔐.N → Prop) : Prop :=
  𝔐.DeltaDefinable s (k := 1) fun v ↦ P (v 0)

variable {𝔐}

/-- Realizing a formula after substituting terms for its number variables. -/
lemma realize_subst {m k : ℕ} (φ : 𝔐.Formula m) (u : Fin m → 𝔐.Term k) (v : Fin k → 𝔐.N) :
    𝔐.Realize (FirstOrder.Rew.subst u ▹ φ) v ↔ 𝔐.Realize φ fun i ↦ termVal (u i) v := by
  unfold Realize
  rw [eval_rew]
  have h₁ : (Semiterm.val v id ∘ FirstOrder.Rew.subst u ∘ Semiterm.fvar : 𝔐.N → 𝔐.N) = id := by
    funext x; simp
  have h₂ : (Semiterm.val v id ∘ FirstOrder.Rew.subst u ∘ Semiterm.bvar) =
      fun i ↦ termVal (u i) v := by
    funext i; simp
  rw [h₁, h₂]

namespace Definable

variable {c : FormulaClass} {Γ Γ' : Polarity} {s s' k : ℕ} {P Q : (Fin k → 𝔐.N) → Prop}
  {P' : 𝔐.N → (Fin k → 𝔐.N) → Prop} {f g : (Fin k → 𝔐.N) → 𝔐.N}

/-- Definability depends only on the extension of the predicate. -/
lemma of_iff (h : 𝔐.Definable c P) (e : ∀ v, P v ↔ Q v) : 𝔐.Definable c Q := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, hφ, fun v ↦ (e v).symm.trans (hP v)⟩

/-! ### Inclusions between classes -/

/-- A `Γ⁰ₛ` definable predicate is `Γ'⁰ₛ₊₁` definable, for either polarity `Γ'`. -/
lemma arithHier_succ (h : 𝔐.Definable (.arithHier Γ s) P) :
    𝔐.Definable (.arithHier Γ' (s + 1)) P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, IsArithHier.succ hφ, hP⟩

/-- `arithHier_succ` with the level `s` and the hypothesis at `s - 1`, the form `rm_definability`
uses (numeric literals do not match `s + 1`). -/
lemma arithHier_of_pred (hs : 0 < s) (h : 𝔐.Definable (.arithHier Γ (s - 1)) P) :
    𝔐.Definable (.arithHier Γ' s) P := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  exact arithHier_succ (by simpa using h)

/-- Definability in `Γ⁰ₛ` implies definability in `Γ⁰ₛ'` for `s ≤ s'`. -/
lemma arithHier_mono (h : 𝔐.Definable (.arithHier Γ s) P) (hs : s ≤ s') :
    𝔐.Definable (.arithHier Γ s') P := by
  rcases hs.lt_or_eq with hs | rfl
  · obtain ⟨φ, hφ, hP⟩ := h
    exact ⟨φ, IsArithHier.mono hφ hs, hP⟩
  · exact h

/-- `Σ⁰₀ = Π⁰₀`: the bounded formulas. -/
lemma arithHier_zero (h : 𝔐.Definable (.arithHier Γ 0) P) :
    𝔐.Definable (.arithHier Γ' s) P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, .bounded Γ' s (isBounded_of_isArithHier_zero hφ), hP⟩

/-- Every `Σ⁰ₛ` or `Π⁰ₛ` definable predicate is arithmetically definable. -/
lemma arith_of_arithHier (h : 𝔐.Definable (.arithHier Γ s) P) : 𝔐.Definable .arith P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, IsArithHier.isArith hφ, hP⟩

/-- Every arithmetically definable predicate is `Σ¹ₛ` and `Π¹ₛ` definable. -/
lemma analHier_of_arith (h : 𝔐.Definable .arith P) : 𝔐.Definable (.analHier Γ s) P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, .arith Γ s hφ, hP⟩

/-- Every definable predicate is definable in the class of all formulas. -/
lemma all_of (h : 𝔐.Definable c P) : 𝔐.Definable .all P := by
  obtain ⟨φ, -, hP⟩ := h
  exact ⟨φ, trivial, hP⟩

/-! ### Atomic formulas (in every class) -/

/-- The constant predicate `True` is definable in every class. -/
lemma const_true : 𝔐.Definable c fun _ : Fin k → 𝔐.N ↦ True := by
  exact ⟨⊤, FormulaClass.mem_of_isBounded .verum, fun v ↦ by simp⟩

/-- The constant predicate `False` is definable in every class. -/
lemma const_false : 𝔐.Definable c fun _ : Fin k → 𝔐.N ↦ False := by
  exact ⟨⊥, FormulaClass.mem_of_isBounded .falsum, fun v ↦ by simp⟩

/-- A proposition not depending on the variables is defined by `⊤` or by `⊥`. -/
lemma const (p : Prop) : 𝔐.Definable c fun _ : Fin k → 𝔐.N ↦ p := by
  by_cases hp : p
  · exact const_true.of_iff fun _ ↦ (iff_true_intro hp).symm
  · exact const_false.of_iff fun _ ↦ (iff_false_intro hp).symm

/-- Equality of term functions is definable in every class. -/
lemma eq (hf : TermFn f) (hg : TermFn g) : 𝔐.Definable c fun v ↦ f v = g v := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  exact ⟨.rel Language.ORing.Rel.eq ![t, u], FormulaClass.mem_of_isBounded (.rel _ _),
    fun v ↦ by simp only [realize_eq, ht, hu]⟩

/-- Inequality of term functions is definable in every class. -/
lemma ne (hf : TermFn f) (hg : TermFn g) : 𝔐.Definable c fun v ↦ f v ≠ g v := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  exact ⟨∼(.rel Language.ORing.Rel.eq ![t, u]), FormulaClass.mem_of_isBounded (.nrel _ _),
    fun v ↦ by simp only [realize_neg, realize_eq, ht, hu, ne_eq]⟩

/-- `<` between term functions is definable in every class. -/
lemma lt (hf : TermFn f) (hg : TermFn g) : 𝔐.Definable c fun v ↦ f v < g v := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  exact ⟨ltFormula t u, FormulaClass.mem_of_isBounded (.rel _ _),
    fun v ↦ by simp only [realize_lt, ht, hu]⟩

/-- `¬ f < g` for term functions is definable in every class. -/
lemma not_lt (hf : TermFn f) (hg : TermFn g) : 𝔐.Definable c fun v ↦ ¬f v < g v := by
  obtain ⟨t, ht⟩ := hf
  obtain ⟨u, hu⟩ := hg
  exact ⟨∼ltFormula t u, FormulaClass.mem_of_isBounded (.nrel _ _),
    fun v ↦ by simp only [realize_neg, realize_lt, ht, hu]⟩

/-- `≤` is read as `< · + 1`, which is correct in models of `PA⁻`. -/
lemma le [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hf : TermFn f) (hg : TermFn g) :
    𝔐.Definable c fun v ↦ f v ≤ g v := by
  exact (lt hf (hg.add .one)).of_iff fun v ↦ FFL.FirstOrder.Arithmetic.le_iff_lt_succ.symm

/-- Membership of a term function in a set of the model is definable in every class. -/
lemma mem {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hf : TermFn f) :
    𝔐.Definable c fun v ↦ f v ∈ X := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨.fvar ⟨X, hX⟩ t, FormulaClass.mem_of_isBounded (.fvar _ _),
    fun v ↦ by simp only [realize_mem, ht]⟩

/-- Non-membership of a term function in a set of the model is definable in every class. -/
lemma not_mem {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hf : TermFn f) :
    𝔐.Definable c fun v ↦ f v ∉ X := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨.nfvar ⟨X, hX⟩ t, FormulaClass.mem_of_isBounded (.nfvar _ _),
    fun v ↦ by simp only [realize_nmem, ht]⟩

/-! ### Connectives -/

/-- `Σ⁰ₛ` (resp. `Π⁰ₛ`) definability is closed under conjunction. -/
lemma and (hP : 𝔐.Definable (.arithHier Γ s) P) (hQ : 𝔐.Definable (.arithHier Γ s) Q) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ P v ∧ Q v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, hQ⟩ := hQ
  exact ⟨φ ⋏ ψ, IsArithHier.and hφ hψ, fun v ↦ by simp only [realize_and, hP, hQ]⟩

/-- `Σ⁰ₛ` (resp. `Π⁰ₛ`) definability is closed under disjunction. -/
lemma or (hP : 𝔐.Definable (.arithHier Γ s) P) (hQ : 𝔐.Definable (.arithHier Γ s) Q) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ P v ∨ Q v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, hQ⟩ := hQ
  exact ⟨φ ⋎ ψ, IsArithHier.or hφ hψ, fun v ↦ by simp only [realize_or, hP, hQ]⟩

/-- Negation turns `Γ⁰ₛ` definability into `Γ.alt⁰ₛ` definability (`Γ.alt` is the dual
polarity). -/
lemma not (hP : 𝔐.Definable (.arithHier Γ s) P) :
    𝔐.Definable (.arithHier Γ.alt s) fun v ↦ ¬P v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  exact ⟨∼φ, IsArithHier.neg hφ, fun v ↦ by simp only [realize_neg, hP]⟩

/-- The negation of a `Π⁰ₛ` definable predicate is `Σ⁰ₛ` definable. -/
lemma not_sigma (hP : 𝔐.Definable (𝚷⁰ s) P) : 𝔐.Definable (𝚺⁰ s) fun v ↦ ¬P v := by
  exact not hP

/-- The negation of a `Σ⁰ₛ` definable predicate is `Π⁰ₛ` definable. -/
lemma not_pi (hP : 𝔐.Definable (𝚺⁰ s) P) : 𝔐.Definable (𝚷⁰ s) fun v ↦ ¬P v := by
  exact not hP

/-- `Γ⁰ₛ` definability is closed under implication whose hypothesis is `Γ.alt⁰ₛ` definable. -/
lemma imp (hP : 𝔐.Definable (.arithHier Γ.alt s) P) (hQ : 𝔐.Definable (.arithHier Γ s) Q) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ P v → Q v := by
  have hP' := not hP
  rw [Polarity.alt_alt] at hP'
  exact (or hP' hQ).of_iff fun v ↦ imp_iff_not_or.symm

/-- If `P` is `Π⁰ₛ` and `Q` is `Σ⁰ₛ` definable, then `P → Q` is `Σ⁰ₛ` definable. -/
lemma imp_sigma (hP : 𝔐.Definable (𝚷⁰ s) P) (hQ : 𝔐.Definable (𝚺⁰ s) Q) :
    𝔐.Definable (𝚺⁰ s) fun v ↦ P v → Q v := by
  exact imp (Γ := 𝚺) hP hQ

/-- If `P` is `Σ⁰ₛ` and `Q` is `Π⁰ₛ` definable, then `P → Q` is `Π⁰ₛ` definable. -/
lemma imp_pi (hP : 𝔐.Definable (𝚺⁰ s) P) (hQ : 𝔐.Definable (𝚷⁰ s) Q) :
    𝔐.Definable (𝚷⁰ s) fun v ↦ P v → Q v := by
  exact imp (Γ := 𝚷) hP hQ

/-- Negation, with the polarity of the hypothesis written `Γ.alt` and that of the result `Γ`. -/
lemma not_of_alt (hP : 𝔐.Definable (.arithHier Γ.alt s) P) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ¬P v := by
  simpa only [Polarity.alt_alt] using not hP

/-- An implication from a `Γ⁰ₛ` to a `Γ.alt⁰ₛ` definable predicate is `Γ.alt⁰ₛ` definable. -/
lemma imp_alt (hP : 𝔐.Definable (.arithHier Γ s) P) (hQ : 𝔐.Definable (.arithHier Γ.alt s) Q) :
    𝔐.Definable (.arithHier Γ.alt s) fun v ↦ P v → Q v := by
  exact imp (by rwa [Polarity.alt_alt]) hQ

/-- `↔` of two predicates that are both `Σ⁰ₛ` and `Π⁰ₛ` definable is `Γ⁰ₛ` definable. -/
lemma iff (hP : 𝔐.Definable (.arithHier Γ s) P) (hP' : 𝔐.Definable (.arithHier Γ.alt s) P)
    (hQ : 𝔐.Definable (.arithHier Γ s) Q) (hQ' : 𝔐.Definable (.arithHier Γ.alt s) Q) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ P v ↔ Q v := by
  exact (or (and hP hQ) (and (not_of_alt hP') (not_of_alt hQ'))).of_iff fun v ↦ by tauto

/-- `Σ⁰₀` (bounded) definability is closed under `↔`. -/
lemma iff_zero (hP : 𝔐.Definable (.arithHier Γ 0) P) (hQ : 𝔐.Definable (.arithHier Γ 0) Q) :
    𝔐.Definable (.arithHier Γ' 0) fun v ↦ P v ↔ Q v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, hQ⟩ := hQ
  have hφ := isBounded_of_isArithHier_zero hφ
  have hψ := isBounded_of_isArithHier_zero hψ
  refine ⟨(φ ⋏ ψ) ⋎ (∼φ ⋏ ∼ψ), .bounded Γ' 0 (.or (.and hφ hψ) (.and hφ.neg hψ.neg)),
    fun v ↦ ?_⟩
  simp only [realize_or, realize_and, realize_neg, hP, hQ]
  tauto

/-- Arithmetical definability is closed under conjunction. -/
lemma arith_and (hP : 𝔐.Definable .arith P) (hQ : 𝔐.Definable .arith Q) :
    𝔐.Definable .arith fun v ↦ P v ∧ Q v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, hQ⟩ := hQ
  exact ⟨φ ⋏ ψ, SecondOrder.Semiformula.IsSecondOrderQuantifierFree.and _ _ hφ hψ,
    fun v ↦ by simp only [realize_and, hP, hQ]⟩

/-- Arithmetical definability is closed under disjunction. -/
lemma arith_or (hP : 𝔐.Definable .arith P) (hQ : 𝔐.Definable .arith Q) :
    𝔐.Definable .arith fun v ↦ P v ∨ Q v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, hQ⟩ := hQ
  exact ⟨φ ⋎ ψ, SecondOrder.Semiformula.IsSecondOrderQuantifierFree.or _ _ hφ hψ,
    fun v ↦ by simp only [realize_or, hP, hQ]⟩

/-- Arithmetical definability is closed under negation. -/
lemma arith_not (hP : 𝔐.Definable .arith P) : 𝔐.Definable .arith fun v ↦ ¬P v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  exact ⟨∼φ, hφ.neg, fun v ↦ by simp only [realize_neg, hP]⟩

/-- Arithmetical definability is closed under implication. -/
lemma arith_imp (hP : 𝔐.Definable .arith P) (hQ : 𝔐.Definable .arith Q) :
    𝔐.Definable .arith fun v ↦ P v → Q v := by
  exact (arith_or (arith_not hP) hQ).of_iff fun v ↦ imp_iff_not_or.symm

/-- Arithmetical definability is closed under `↔`. -/
lemma arith_iff (hP : 𝔐.Definable .arith P) (hQ : 𝔐.Definable .arith Q) :
    𝔐.Definable .arith fun v ↦ P v ↔ Q v := by
  exact (arith_or (arith_and hP hQ) (arith_and (arith_not hP) (arith_not hQ))).of_iff
    fun v ↦ by tauto

/-! ### Number quantifiers -/

/-- `Γ⁰ₛ` definability is closed under bounded universal quantification `∀x < f`. -/
lemma ball (hf : TermFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∀ x < f v, P' x v := by
  obtain ⟨t, ht, hft⟩ := hf.exists_positive
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∀¹[ltFormula #0 t] φ, IsArithHier.ball ht hφ, fun v ↦ ?_⟩
  rw [realize_ball]
  refine forall_congr' fun x ↦ ?_
  rw [← hft x v, ← hP]
  simp

/-- `Γ⁰ₛ` definability is closed under bounded existential quantification `∃x < f`. -/
lemma bexs (hf : TermFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∃ x < f v, P' x v := by
  obtain ⟨t, ht, hft⟩ := hf.exists_positive
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∃¹[ltFormula #0 t] φ, IsArithHier.bexs ht hφ, fun v ↦ ?_⟩
  rw [realize_bexs]
  refine exists_congr fun x ↦ ?_
  rw [← hft x v, ← hP]
  simp

/-- `Γ⁰ₛ` definability is closed under `∀x ≤ f`, in models of `PA⁻`. -/
lemma ball_le [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hf : TermFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∀ x ≤ f v, P' x v := by
  exact (ball (hf.add .one) hP).of_iff fun v ↦ by
    simp only [FFL.FirstOrder.Arithmetic.le_iff_lt_succ]

/-- `Γ⁰ₛ` definability is closed under `∃x ≤ f`, in models of `PA⁻`. -/
lemma bexs_le [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hf : TermFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∃ x ≤ f v, P' x v := by
  exact (bexs (hf.add .one) hP).of_iff fun v ↦ by
    simp only [FFL.FirstOrder.Arithmetic.le_iff_lt_succ]

/-- For `s > 0`, `Σ⁰ₛ` definability is closed under unbounded existential quantification. -/
lemma exs (hs : 0 < s) (hP : 𝔐.Definable (𝚺⁰ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (𝚺⁰ s) fun v ↦ ∃ x, P' x v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∃¹ φ, IsArithHier.exs hφ, fun v ↦ ?_⟩
  rw [realize_exs]
  refine exists_congr fun x ↦ ?_
  rw [← hP]
  simp

/-- For `s > 0`, `Π⁰ₛ` definability is closed under unbounded universal quantification. -/
lemma all (hs : 0 < s) (hP : 𝔐.Definable (𝚷⁰ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (𝚷⁰ s) fun v ↦ ∀ x, P' x v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∀¹ φ, IsArithHier.all hφ, fun v ↦ ?_⟩
  rw [realize_all]
  refine forall_congr' fun x ↦ ?_
  rw [← hP]
  simp

/-- For `s > 0`, existential quantification of a `Π⁰ₛ₋₁` definable predicate is `Σ⁰ₛ`
definable. -/
lemma exs_of_pi (hs : 0 < s)
    (hP : 𝔐.Definable (𝚷⁰ (s - 1)) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (𝚺⁰ s) fun v ↦ ∃ x, P' x v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∃¹ φ, IsArithHier.sigma hφ, fun v ↦ ?_⟩
  rw [realize_exs]
  refine exists_congr fun x ↦ ?_
  rw [← hP]
  simp

/-- For `s > 0`, universal quantification of a `Σ⁰ₛ₋₁` definable predicate is `Π⁰ₛ`
definable. -/
lemma all_of_sigma (hs : 0 < s)
    (hP : 𝔐.Definable (𝚺⁰ (s - 1)) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (𝚷⁰ s) fun v ↦ ∀ x, P' x v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∀¹ φ, IsArithHier.pi hφ, fun v ↦ ?_⟩
  rw [realize_all]
  refine forall_congr' fun x ↦ ?_
  rw [← hP]
  simp

/-- Arithmetical definability is closed under existential number quantification. -/
lemma arith_exs (hP : 𝔐.Definable .arith fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable .arith fun v ↦ ∃ x, P' x v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∃¹ φ, SecondOrder.Semiformula.IsSecondOrderQuantifierFree.exs₁ _ hφ, fun v ↦ ?_⟩
  rw [realize_exs]
  refine exists_congr fun x ↦ ?_
  rw [← hP]
  simp

/-- Arithmetical definability is closed under universal number quantification. -/
lemma arith_all (hP : 𝔐.Definable .arith fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable .arith fun v ↦ ∀ x, P' x v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∀¹ φ, SecondOrder.Semiformula.IsSecondOrderQuantifierFree.all₁ _ hφ, fun v ↦ ?_⟩
  rw [realize_all]
  refine forall_congr' fun x ↦ ?_
  rw [← hP]
  simp

/-! ### Substitution -/

/-- Definability is preserved by substituting term functions for the variables. -/
lemma comp {m : ℕ} {R : (Fin m → 𝔐.N) → Prop} (hR : 𝔐.Definable c R)
    {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N} (ht : ∀ i, TermFn (t i)) :
    𝔐.Definable c fun v ↦ R fun i ↦ t i v := by
  obtain ⟨φ, hφ, hR⟩ := hR
  choose u hu using ht
  refine ⟨FirstOrder.Rew.subst u ▹ φ, FormulaClass.Mem.rew hφ _, fun v ↦ ?_⟩
  rw [realize_subst, ← hR]
  simp only [hu]

/-- Renaming the variables of a definition: `R` read at `v ∘ e` instead of `v`. -/
lemma comp_var {m : ℕ} {R : (Fin m → 𝔐.N) → Prop} (hR : 𝔐.Definable c R) (e : Fin m → Fin k) :
    𝔐.Definable c fun v ↦ R fun i ↦ v (e i) :=
  hR.comp fun i ↦ .var (e i)

end Definable

namespace DeltaDefinable

variable {s k : ℕ} {P : (Fin k → 𝔐.N) → Prop}

/-- Bounded definitions give `Δ⁰ₛ` definitions at every level. -/
lemma of_zero {Γ : Polarity} (h : 𝔐.Definable (.arithHier Γ 0) P) : 𝔐.DeltaDefinable s P :=
  ⟨Definable.arithHier_zero h, Definable.arithHier_zero h⟩

end DeltaDefinable

end Model

/-! ### Support for `rm_definability`

The atomic formulas over term functions are rules of `rm_definability`; its other steps use the
closure lemmas above directly. The two lemmas below prove the hypotheses `∀ i, TermFn (t i)` of
`Definable.comp` when `t` is a vector literal `![t₀, …, tₘ]`, as the tactic builds it when it
substitutes terms into a hypothesis `𝔐.DefinableRel c θ`. -/

attribute [rm_definability]
  Model.Definable.eq Model.Definable.ne Model.Definable.lt Model.Definable.le Model.Definable.mem

namespace Definability

/-- A property holds of every entry of `Matrix.vecCons a f` if it holds of `a` and of every
entry of `f`. -/
theorem forall_vecCons {α : Type u} {p : α → Prop} {n : ℕ} {a : α} {f : Fin n → α} (ha : p a)
    (hf : ∀ i, p (f i)) : ∀ i, p (Matrix.vecCons a f i) :=
  fun i ↦ Fin.cases (motive := fun i ↦ p (Matrix.vecCons a f i)) ha hf i

/-- Every entry of the empty vector has every property. -/
theorem forall_vecEmpty {α : Type u} {p : α → Prop} : ∀ i, p (Matrix.vecEmpty i : α) :=
  fun i ↦ i.elim0

/-- An existential number quantifier commutes with an existential quantifier over a collection
`S`. -/
theorem exs_comm {α β : Type*} (S : Set β) (P : α → β → Prop) :
    (∃ x, ∃ Y ∈ S, P x Y) ↔ ∃ Y ∈ S, ∃ x, P x Y :=
  ⟨fun ⟨x, Y, hY, h⟩ ↦ ⟨Y, hY, x, h⟩, fun ⟨Y, hY, x, h⟩ ↦ ⟨x, Y, hY, h⟩⟩

/-- A universal number quantifier commutes with a universal quantifier over a collection `S`. -/
theorem all_comm {α β : Type*} (S : Set β) (P : α → β → Prop) :
    (∀ x, ∀ Y ∈ S, P x Y) ↔ ∀ Y ∈ S, ∀ x, P x Y :=
  ⟨fun h Y hY x ↦ h x Y hY, fun h x Y hY ↦ h Y hY x⟩

end Definability

end ReverseMath
