module

public import ReverseMath.Model.Substitution
public import ReverseMath.Model.DefinableFn

/-!
# Changing the sets of a model

`𝔐.withSets 𝓐` is the model with the numbers of `𝔐` and with `𝓐` as its sets. The parameters of a
definition come from the model, so the choice of `𝓐` says which set parameters a definition may use:

* definable over `𝔐.withSets ∅`: defined without set parameters (number parameters are allowed);
* definable over `𝔐.withSets {X}`: defined with `X` as the only set parameter. For `Σ⁰₁` and `Δ⁰₁`
  definitions this is "`Σ⁰₁` in `X`" and "`Δ⁰₁` in `X`".

## Main definitions

* `Model.withSets`: the model with the same numbers and other sets.

## Main results

* `IsArith.eval_congr`: the truth of an arithmetical formula does not depend on the sets of the
  model, only on the sets that the formula mentions.
* `IsArith.exists_list_eval_congr`: the truth of an arithmetical formula depends on only finitely
  many of its set parameters.
* `Model.exists_udefinable_of_withSets_singleton`: a relation defined with `X` as the only set
  parameter is the case `Z = X` of a family of relations, defined for all sets `Z` by one formula
  without set parameters.
* `Model.DefinableFamily.mono_sets`: a relation defined with set parameters in `𝓐` is defined with
  set parameters in any larger family `𝓑`.

## See also

* [`Model.Definable`](##ReverseMath.Model.Definable): definability and uniform definability.
* [`Principles.UniversalFormula`](##ReverseMath.Principles.UniversalFormula): the universal `Σ⁰₁`
  formula, for families defined without set parameters.
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- The truth of an arithmetical formula does not depend on the sets `𝓢` over which set quantifiers
range, because the formula has no set quantifiers. -/
lemma IsArith.eval_congr {M Ξ ξ : Type*} [ORingStructure M] {N n : ℕ}
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (hφ : IsArith φ) (𝓢 𝓢' : Set (Set M))
    (F : Ξ → Set M) (f : ξ → M) (E : Fin N → Set M) (e : Fin n → M) :
    φ.Eval 𝓢 F f E e ↔ φ.Eval 𝓢' F f E e := by
  induction hφ <;> simp [*]

/-- An arithmetical formula `φ` mentions only finitely many set parameters. The elements of `Ξ` are
names for the parameters, and `F` assigns a set to each name. There is a finite list `L` of names
such that the truth of `φ` stays the same if `F` is replaced by any `F'` that agrees with `F` on
`L`. -/
lemma IsArith.exists_list_eval_congr {M Ξ ξ : Type*} [ORingStructure M] {N n : ℕ}
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (hφ : IsArith φ) (𝓢 : Set (Set M)) (F : Ξ → Set M) :
    ∃ L : List Ξ, ∀ F' : Ξ → Set M, (∀ X ∈ L, F' X = F X) → ∀ (f : ξ → M) (E : Fin N → Set M)
      (e : Fin n → M), φ.Eval 𝓢 F' f E e ↔ φ.Eval 𝓢 F f E e := by
  induction hφ with
  | @fvar _ X t => exact ⟨[X], fun F' h f E e ↦ by simp [h X]⟩
  | @nfvar _ X t => exact ⟨[X], fun F' h f E e ↦ by simp [h X]⟩
  | and _ _ _ _ ih₁ ih₂ | or _ _ _ _ ih₁ ih₂ =>
    obtain ⟨L₁, h₁⟩ := ih₁
    obtain ⟨L₂, h₂⟩ := ih₂
    refine ⟨L₁ ++ L₂, fun F' h f E e ↦ ?_⟩
    simp [h₁ F' (fun X hX ↦ h X (by simp [hX])), h₂ F' (fun X hX ↦ h X (by simp [hX]))]
  | all₁ _ _ ih | exs₁ _ _ ih =>
    obtain ⟨L, h⟩ := ih
    exact ⟨L, fun F' hF f E e ↦ by simp [h F' hF]⟩
  | _ => exact ⟨[], fun F' h f E e ↦ by simp⟩

namespace Model

/-- The model with the numbers of `𝔐` and the sets `𝓐`. -/
abbrev withSets (𝔐 : Model.{u}) (𝓐 : Set (Set 𝔐.N)) : Model.{u} := ⟨𝔐.N, 𝓐⟩

variable {𝔐 : Model.{u}} {k : ℕ}

/-- Changing the sets keeps the first-order part, so `𝗜𝚺₁` still holds. -/
instance [h : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (𝓐 : Set (Set 𝔐.N)) : (𝔐.withSets 𝓐).N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := h

/-- A relation defined with `X` as the only set parameter is the case `Z = X` of a family `Θ Z`
defined without set parameters.

Proof: replace the parameter `X` in the formula by a set variable. -/
lemma exists_udefinable_of_withSets_singleton {Γ : Polarity} {s : ℕ} {X : Set 𝔐.N}
    {P : (Fin k → 𝔐.N) → Prop} (h : (𝔐.withSets {X}).Definable (.arithHier Γ s) P) :
    ∃ Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop, (𝔐.withSets ∅).UDefinable (.arithHier Γ s) Θ ∧
      ∀ v, P v ↔ Θ X v := by
  obtain ⟨φ, hφ, hP⟩ := h
  -- `Ω` replaces the set parameter by the set variable `0`
  let Ω : SecondOrder.Rew ℒₒᵣ (𝔐.withSets {X}).sets 0 (𝔐.withSets ∅).sets 1 𝔐.N :=
    ⟨Fin.elim0, fun _ ↦ .bvar 0 #0⟩
  have hΩ : IsArithHier Γ s (Ω.app φ) :=
    IsArithHier.app ⟨fun i ↦ i.elim0, fun _ ↦ .bvar _ _⟩ hφ
  refine ⟨fun Z v ↦ (𝔐.withSets ∅).SRealize (Ω.app φ) ![Z] v,
    ⟨Ω.app φ, hΩ, fun V v ↦ ?_⟩, fun v ↦ (hP v).trans ?_⟩
  · rw [show V = ![V 0] from funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl]
    rfl
  · refine Iff.trans ?_ ((hΩ.isArith.eval_congr ∅ {X} _ _ _ _).trans (eval_app ..)).symm
    refine iff_of_eq (congrArg₂ (fun F E ↦ SecondOrder.Semiformula.Eval {X} F id E v φ)
      (funext fun ⟨Y, hY⟩ ↦ ?_) (Subsingleton.elim _ _))
    ext x
    simp [Ω, show Y = X from hY]

/-- A relation that is defined with set parameters in `𝓐` is also defined with set parameters in any
larger family `𝓑`: an arithmetical formula has no set quantifiers, so it has the same meaning in
both models. -/
lemma DefinableFamily.mono_sets {𝓐 𝓑 : Set (Set 𝔐.N)} (h𝓐𝓑 : 𝓐 ⊆ 𝓑) {m : ℕ} {Γ : Polarity} {s : ℕ}
    {P : (Fin m → Set 𝔐.N) → (Fin k → 𝔐.N) → Prop}
    (h : (𝔐.withSets 𝓐).DefinableFamily (.arithHier Γ s) P) :
    (𝔐.withSets 𝓑).DefinableFamily (.arithHier Γ s) P := by
  obtain ⟨φ, hφ, hP⟩ := h
  -- `Ω` reads each set parameter as an element of `𝓑`
  let Ω : SecondOrder.Rew ℒₒᵣ (𝔐.withSets 𝓐).sets m (𝔐.withSets 𝓑).sets m 𝔐.N :=
    ⟨fun i ↦ .bvar i #0, fun X ↦ .fvar ⟨X.1, h𝓐𝓑 X.2⟩ #0⟩
  have hΩ : IsArithHier Γ s (Ω.app φ) :=
    IsArithHier.app ⟨fun _ ↦ .bvar _ _, fun _ ↦ .fvar _ _⟩ hφ
  refine ⟨Ω.app φ, hΩ, fun V v ↦ (hP V v).trans ?_⟩
  refine Iff.trans ?_ ((hΩ.isArith.eval_congr 𝓑 𝓐 _ _ _ _).trans (eval_app ..)).symm
  refine iff_of_eq (congrArg₂ (fun F E ↦ SecondOrder.Semiformula.Eval 𝓐 F id E v φ) ?_ ?_)
  · funext X; ext x; simp [Ω]
  · funext i; ext x; simp [Ω]

end Model

end ReverseMath
