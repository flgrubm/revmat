import ReverseMath.Model.Basic
import ReverseMath.Meta.RuleSet

/-!
# Definability with parameters

`𝔐.Definable c P` says that the predicate `P : (Fin k → 𝔐) → Prop` is defined in the model `𝔐`
by a formula of the class `c` (e.g. `𝚺⁰ 1`) with parameters from `𝔐`. This is the side
condition of every comprehension and induction scheme, so this file also provides closure
lemmas and the tactic `rm_definability`, which proves such side conditions compositionally:

```
example (X : Set 𝔐) (hX : X ∈ 𝔐.sets) (a : 𝔐) :
    𝔐.DefinablePred (𝚺⁰ 1) (fun x ↦ ∃ y, x + y ∈ X ∧ ∀ z < a, z ≠ y) := by
  rm_definability
```

## Main definitions

* `FormulaClass` with notation `𝚺⁰ s`, `𝚷⁰ s`, `𝚺¹ s`, `𝚷¹ s`; `FormulaClass.arith` (all
  arithmetical formulas) and `FormulaClass.all`.
* `Model.Definable`, `Model.DefinablePred`, `Model.DefinableRel`, and `Model.DeltaDefinable`
  (`Δ⁰ₛ`: both `Σ⁰ₛ`- and `Π⁰ₛ`-definable).
* The tactic `rm_definability`.

The closure lemmas cover the arithmetical classes: atomic formulas, connectives, number
quantifiers (bounded at every level, unbounded at the matching level), and substitution of
term functions. For the analytical classes only atomic formulas and the inclusion of the
arithmetical formulas are provided.
-/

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

namespace Definable

variable {c : FormulaClass} {Γ Γ' : Polarity} {s s' k : ℕ} {P Q : (Fin k → 𝔐.N) → Prop}
  {P' : 𝔐.N → (Fin k → 𝔐.N) → Prop} {f g : (Fin k → 𝔐.N) → 𝔐.N}

lemma of_iff (h : 𝔐.Definable c P) (e : ∀ v, P v ↔ Q v) : 𝔐.Definable c Q := by
  sorry

/-! ### Inclusions between classes -/

lemma arithHier_succ (h : 𝔐.Definable (.arithHier Γ s) P) :
    𝔐.Definable (.arithHier Γ' (s + 1)) P := by
  sorry

/-- `arithHier_succ` in the form `rm_definability` uses (literals do not match `s + 1`). -/
lemma arithHier_of_pred (hs : 0 < s) (h : 𝔐.Definable (.arithHier Γ (s - 1)) P) :
    𝔐.Definable (.arithHier Γ' s) P := by
  sorry

lemma arithHier_mono (h : 𝔐.Definable (.arithHier Γ s) P) (hs : s ≤ s') :
    𝔐.Definable (.arithHier Γ s') P := by
  sorry

/-- `Σ⁰₀ = Π⁰₀`: the bounded formulas. -/
lemma arithHier_zero (h : 𝔐.Definable (.arithHier Γ 0) P) :
    𝔐.Definable (.arithHier Γ' s) P := by
  sorry

lemma arith_of_arithHier (h : 𝔐.Definable (.arithHier Γ s) P) : 𝔐.Definable .arith P := by
  sorry

lemma analHier_of_arith (h : 𝔐.Definable .arith P) : 𝔐.Definable (.analHier Γ s) P := by
  sorry

lemma all_of (h : 𝔐.Definable c P) : 𝔐.Definable .all P := by
  sorry

/-! ### Atomic formulas (in every class) -/

lemma const_true : 𝔐.Definable c fun _ : Fin k → 𝔐.N ↦ True := by
  sorry

lemma const_false : 𝔐.Definable c fun _ : Fin k → 𝔐.N ↦ False := by
  sorry

lemma eq (hf : TermFn f) (hg : TermFn g) : 𝔐.Definable c fun v ↦ f v = g v := by
  sorry

lemma ne (hf : TermFn f) (hg : TermFn g) : 𝔐.Definable c fun v ↦ f v ≠ g v := by
  sorry

lemma lt (hf : TermFn f) (hg : TermFn g) : 𝔐.Definable c fun v ↦ f v < g v := by
  sorry

lemma not_lt (hf : TermFn f) (hg : TermFn g) : 𝔐.Definable c fun v ↦ ¬f v < g v := by
  sorry

/-- `≤` is read as `< · + 1`, which is correct in models of `PA⁻`. -/
lemma le [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hf : TermFn f) (hg : TermFn g) :
    𝔐.Definable c fun v ↦ f v ≤ g v := by
  sorry

lemma mem {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hf : TermFn f) :
    𝔐.Definable c fun v ↦ f v ∈ X := by
  sorry

lemma not_mem {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hf : TermFn f) :
    𝔐.Definable c fun v ↦ f v ∉ X := by
  sorry

/-! ### Connectives -/

lemma and (hP : 𝔐.Definable (.arithHier Γ s) P) (hQ : 𝔐.Definable (.arithHier Γ s) Q) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ P v ∧ Q v := by
  sorry

lemma or (hP : 𝔐.Definable (.arithHier Γ s) P) (hQ : 𝔐.Definable (.arithHier Γ s) Q) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ P v ∨ Q v := by
  sorry

lemma not (hP : 𝔐.Definable (.arithHier Γ s) P) :
    𝔐.Definable (.arithHier Γ.alt s) fun v ↦ ¬P v := by
  sorry

lemma not_sigma (hP : 𝔐.Definable (𝚷⁰ s) P) : 𝔐.Definable (𝚺⁰ s) fun v ↦ ¬P v := by
  sorry

lemma not_pi (hP : 𝔐.Definable (𝚺⁰ s) P) : 𝔐.Definable (𝚷⁰ s) fun v ↦ ¬P v := by
  sorry

lemma imp (hP : 𝔐.Definable (.arithHier Γ.alt s) P) (hQ : 𝔐.Definable (.arithHier Γ s) Q) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ P v → Q v := by
  sorry

lemma imp_sigma (hP : 𝔐.Definable (𝚷⁰ s) P) (hQ : 𝔐.Definable (𝚺⁰ s) Q) :
    𝔐.Definable (𝚺⁰ s) fun v ↦ P v → Q v := by
  sorry

lemma imp_pi (hP : 𝔐.Definable (𝚺⁰ s) P) (hQ : 𝔐.Definable (𝚷⁰ s) Q) :
    𝔐.Definable (𝚷⁰ s) fun v ↦ P v → Q v := by
  sorry

/-- Bounded formulas are closed under `↔`. -/
lemma iff_zero (hP : 𝔐.Definable (.arithHier Γ 0) P) (hQ : 𝔐.Definable (.arithHier Γ 0) Q) :
    𝔐.Definable (.arithHier Γ' 0) fun v ↦ P v ↔ Q v := by
  sorry

lemma arith_and (hP : 𝔐.Definable .arith P) (hQ : 𝔐.Definable .arith Q) :
    𝔐.Definable .arith fun v ↦ P v ∧ Q v := by
  sorry

lemma arith_or (hP : 𝔐.Definable .arith P) (hQ : 𝔐.Definable .arith Q) :
    𝔐.Definable .arith fun v ↦ P v ∨ Q v := by
  sorry

lemma arith_not (hP : 𝔐.Definable .arith P) : 𝔐.Definable .arith fun v ↦ ¬P v := by
  sorry

lemma arith_imp (hP : 𝔐.Definable .arith P) (hQ : 𝔐.Definable .arith Q) :
    𝔐.Definable .arith fun v ↦ P v → Q v := by
  sorry

lemma arith_iff (hP : 𝔐.Definable .arith P) (hQ : 𝔐.Definable .arith Q) :
    𝔐.Definable .arith fun v ↦ P v ↔ Q v := by
  sorry

/-! ### Number quantifiers -/

lemma ball (hf : TermFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∀ x < f v, P' x v := by
  sorry

lemma bexs (hf : TermFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∃ x < f v, P' x v := by
  sorry

lemma ball_le [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hf : TermFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∀ x ≤ f v, P' x v := by
  sorry

lemma bexs_le [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hf : TermFn f)
    (hP : 𝔐.Definable (.arithHier Γ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (.arithHier Γ s) fun v ↦ ∃ x ≤ f v, P' x v := by
  sorry

lemma exs (hs : 0 < s) (hP : 𝔐.Definable (𝚺⁰ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (𝚺⁰ s) fun v ↦ ∃ x, P' x v := by
  sorry

lemma all (hs : 0 < s) (hP : 𝔐.Definable (𝚷⁰ s) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (𝚷⁰ s) fun v ↦ ∀ x, P' x v := by
  sorry

lemma exs_of_pi (hs : 0 < s)
    (hP : 𝔐.Definable (𝚷⁰ (s - 1)) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (𝚺⁰ s) fun v ↦ ∃ x, P' x v := by
  sorry

lemma all_of_sigma (hs : 0 < s)
    (hP : 𝔐.Definable (𝚺⁰ (s - 1)) fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable (𝚷⁰ s) fun v ↦ ∀ x, P' x v := by
  sorry

lemma arith_exs (hP : 𝔐.Definable .arith fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable .arith fun v ↦ ∃ x, P' x v := by
  sorry

lemma arith_all (hP : 𝔐.Definable .arith fun w ↦ P' (w 0) fun i ↦ w i.succ) :
    𝔐.Definable .arith fun v ↦ ∀ x, P' x v := by
  sorry

/-! ### Substitution -/

/-- Definability is preserved by substituting term functions for the variables. -/
lemma comp {m : ℕ} {R : (Fin m → 𝔐.N) → Prop} (hR : 𝔐.Definable c R)
    {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N} (ht : ∀ i, TermFn (t i)) :
    𝔐.Definable c fun v ↦ R fun i ↦ t i v := by
  sorry

end Definable

namespace DeltaDefinable

variable {s k : ℕ} {P : (Fin k → 𝔐.N) → Prop}

/-- Bounded definitions give `Δ⁰ₛ` definitions at every level. -/
lemma of_zero {Γ : Polarity} (h : 𝔐.Definable (.arithHier Γ 0) P) : 𝔐.DeltaDefinable s P :=
  ⟨Definable.arithHier_zero h, Definable.arithHier_zero h⟩

end DeltaDefinable

end Model

/-! ### The `rm_definability` tactic -/

attribute [aesop norm unfold (rule_sets := [RMDefinability])]
  Model.DefinablePred Model.DefinableRel Model.DeltaDefinablePred Model.DeltaDefinable

attribute [aesop safe apply (rule_sets := [RMDefinability])]
  Model.TermFn.const Model.TermFn.var Model.TermFn.add Model.TermFn.mul
  Model.Definable.const_true Model.Definable.const_false
  Model.Definable.eq Model.Definable.ne Model.Definable.lt Model.Definable.not_lt
  Model.Definable.le Model.Definable.mem Model.Definable.not_mem
  Model.Definable.and Model.Definable.or Model.Definable.not_sigma Model.Definable.not_pi
  Model.Definable.imp_sigma Model.Definable.imp_pi
  Model.Definable.arith_and Model.Definable.arith_or Model.Definable.arith_not
  Model.Definable.arith_imp Model.Definable.arith_iff
  Model.Definable.ball Model.Definable.bexs Model.Definable.ball_le Model.Definable.bexs_le
  Model.Definable.arith_exs Model.Definable.arith_all

attribute [aesop unsafe 70% apply (rule_sets := [RMDefinability])]
  Model.Definable.exs Model.Definable.all Model.Definable.exs_of_pi Model.Definable.all_of_sigma
  Model.Definable.arith_of_arithHier Model.Definable.analHier_of_arith Model.Definable.all_of

attribute [aesop unsafe 30% apply (rule_sets := [RMDefinability])]
  Model.Definable.arithHier_of_pred Model.Definable.arithHier_zero Model.Definable.iff_zero
  Model.DeltaDefinable.of_zero

/-- Proves definability side conditions `𝔐.Definable c P`, `𝔐.DefinablePred c P`, … by
decomposing `P` along its logical structure. Fails if it cannot close the goal. -/
macro "rm_definability" : tactic =>
  `(tactic| aesop (config := { terminal := true }) (rule_sets := [RMDefinability]))

/-- Like `rm_definability`, but prints the proof it found. -/
macro "rm_definability?" : tactic =>
  `(tactic| aesop? (config := { terminal := true }) (rule_sets := [RMDefinability]))

end ReverseMath
