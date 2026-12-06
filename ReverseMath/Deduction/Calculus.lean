module

public import ReverseMath.Deduction.Faithful
public import ReverseMath.RCA0.Basic
public import Foundation.SecondOrder.Arithmetic.ACA0

/-!
# Soundness for the deep axiom systems

The deep axiom systems ([`Deduction.Axioms`](##ReverseMath.Deduction.Axioms)) with a proof
calculus whose comprehension is limited to bounded formulas, and soundness corollaries: what
`𝗥𝗖𝗔₀` and `ACA₀` prove holds in every model of `RCA₀`, respectively `ACA₀`. They follow from the
soundness theorem ([`Deduction.Soundness`](##ReverseMath.Deduction.Soundness)) and from
faithfulness ([`Deduction.Faithful`](##ReverseMath.Deduction.Faithful)).

## Main definitions

* `Deduction.rca₀Calculus` (notation `𝗥𝗖𝗔₀`), `Deduction.aca₀Calculus`: the deep axioms with a
  logic whose comprehension is limited to bounded formulas.

## Main results

* `Deduction.rca₀_sound`: `𝗥𝗖𝗔₀ ⊢ σ → ∀ 𝔐, RCA₀ 𝔐 → 𝔐.Models σ`; likewise
  `Deduction.aca₀_sound`.
* `Deduction.aca₀_iff_z₂`: `ACA₀ 𝔐 ↔ 𝔐.toStruc ⊧* 𝗭₂ ∧ 𝔐.ComprehensionScheme .arith`, so that
  Foundation's `𝗔𝗖𝗔₀` has the models of `ACA₀`, and `Deduction.aca₀_foundation_sound`.
* `Deduction.provable_of_mem`: axioms are provable.

## Implementation notes

The calculus must not have comprehension for more than the models have: Foundation's
`Theory.Proof` (comprehension for all formulas, in the logic) is only sound for models of full
second-order arithmetic. Bounded comprehension holds in every model of `RCA₀` and is enough
to instantiate set quantifiers by sets (`x ∈ X` is bounded).

## See also

* [`Deduction.NonDerivability`](##ReverseMath.Deduction.NonDerivability): a sentence that
  `𝗥𝗖𝗔₀` does not prove.
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Deduction

/-! ## The calculi -/

/-- `RCA₀` as a theory with restricted comprehension: the deep axioms `rca₀`, and a logic whose
comprehension is limited to bounded formulas (with parameters). -/
def rca₀Calculus : TheoryRestrictedComprehension ℒₒᵣ where
  theory := rca₀
  comprehension ψ := (𝚺⁰ 0).Mem ψ

@[inherit_doc] scoped notation "𝗥𝗖𝗔₀" => rca₀Calculus

/-- `ACA₀` as a theory with restricted comprehension: the deep axioms `aca₀`, and a logic whose
comprehension is limited to bounded formulas (with parameters). -/
def aca₀Calculus : TheoryRestrictedComprehension ℒₒᵣ where
  theory := aca₀
  comprehension ψ := (𝚺⁰ 0).Mem ψ

end Deduction

/-! ## Induction and bounded comprehension in models -/

namespace Model

variable (𝔐 : Model.{0})

/-- Set induction holds in `𝔐`. -/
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

end Model

namespace RCA₀

variable (𝔐 : Model.{0}) [RCA₀ 𝔐]

/-- In a model of `RCA₀`, comprehension holds for bounded formulas with parameters. -/
lemma comprehension_bounded : 𝔐.ComprehensionScheme (𝚺⁰ 0) :=
  fun _ hP ↦ setOf_mem (Model.Definable.arithHier_zero hP) (Model.Definable.arithHier_zero hP)

end RCA₀

namespace Deduction

/-! ## Soundness -/

/-- Soundness of the calculus with the deep axioms of `RCA₀`: what it proves holds in every
model of `RCA₀`. -/
theorem rca₀_sound {σ : SecondOrder.Sentence ℒₒᵣ} (h : 𝗥𝗖𝗔₀ ⊢ σ) (𝔐 : Model.{0}) [RCA₀ 𝔐] :
    𝔐.Models σ :=
  sound_proof h ⟨∅, RCA₀.empty_mem⟩
    (Model.henkinComprehension (c := 𝚺⁰ 0) (fun _ _ ↦ by simp) (RCA₀.comprehension_bounded 𝔐))
    (RCA₀.models_rca₀ 𝔐)

/-- Soundness of the calculus with the deep axioms of `ACA₀`. -/
theorem aca₀_sound {σ : SecondOrder.Sentence ℒₒᵣ} (h : aca₀Calculus ⊢ σ) (𝔐 : Model.{0})
    [ACA₀ 𝔐] : 𝔐.Models σ :=
  sound_proof h ⟨∅, RCA₀.empty_mem⟩
    (Model.henkinComprehension (c := 𝚺⁰ 0) (fun _ _ ↦ by simp) (RCA₀.comprehension_bounded 𝔐))
    (ACA₀.models_aca₀ 𝔐)

/-- Foundation's `𝗔𝗖𝗔₀` has the same models as the library's `ACA₀`: `𝗭₂` (`𝗣𝗔⁻` and the
set induction axiom) together with arithmetical comprehension. -/
theorem aca₀_iff_z₂ (𝔐 : Model.{0}) :
    ACA₀ 𝔐 ↔ 𝔐.toStruc ⊧* 𝗭₂ ∧ 𝔐.ComprehensionScheme .arith := by
  constructor
  · intro h
    refine ⟨?_, h.arith_comprehension⟩
    rw [Semantics.modelsSet_iff]
    intro σ hσ
    rcases Set.mem_insert_iff.1 hσ with rfl | hσ
    · refine (Model.models_induction 𝔐).2 fun X hX h0 hs x ↦ ?_
      exact h.sigma01_induction (fun z ↦ z ∈ X) (Model.Definable.mem hX (.var 0)) h0 hs x
    · exact Semantics.modelsSet_iff.1 ((Model.models_toSecondOrder 𝔐 _).2 h.basic) hσ
  · rintro ⟨hZ, hcomp⟩
    have hsets : ∀ P : 𝔐.N → Prop, 𝔐.DefinablePred (𝚺⁰ 1) P → {x | P x} ∈ 𝔐.sets :=
      fun P hP ↦ hcomp P (Model.Definable.arith_of_arithHier hP)
    refine (aca₀_iff 𝔐).2 ⟨⟨?_, fun P hP h0 hs ↦ ?_, fun P hP _ ↦ hsets P hP⟩, hcomp⟩
    · exact (Model.models_toSecondOrder 𝔐 _).1 (Semantics.modelsSet_iff.2 fun σ hσ ↦
        Semantics.modelsSet_iff.1 hZ (Set.mem_insert_of_mem _ hσ))
    · exact (Model.models_induction 𝔐).1 (Semantics.modelsSet_iff.1 hZ (Set.mem_insert _ _))
        _ (hsets P hP) h0 hs

/-- Soundness of Foundation's `𝗔𝗖𝗔₀` (axioms `𝗭₂`, arithmetical comprehension in the logic) for
the models of `ACA₀`. -/
theorem aca₀_foundation_sound {σ : SecondOrder.Sentence ℒₒᵣ}
    (h : TheoryRestrictedComprehension.ArithmeticalComprehensionAxiom ⊢ σ) (𝔐 : Model.{0})
    [ACA₀ 𝔐] : 𝔐.Models σ :=
  sound_proof h ⟨∅, RCA₀.empty_mem⟩
    (Model.henkinComprehension (c := .arith) (fun _ _ ↦ by simp) ACA₀.arith_comprehension)
    ((aca₀_iff_z₂ 𝔐).1 inferInstance).1

/-- An axiom of the theory is provable in the calculus. -/
lemma provable_of_mem {T : TheoryRestrictedComprehension ℒₒᵣ} {σ : SecondOrder.Sentence ℒₒᵣ}
    (h : σ ∈ T.theory) : T ⊢ σ := by
  refine ⟨⟨⦃σ⦄, by simpa using h, ?_⟩⟩
  have e : (⦃σ⦄ + ∼⦃σ⦄ : Multiset (SecondOrder.Sentence ℒₒᵣ)).map
      (SecondOrder.Rew.emb.app.comp FirstOrder.Rewriting.emb) =
      (⦃(SecondOrder.Rew.emb.app.comp FirstOrder.Rewriting.emb) σ,
        ∼(SecondOrder.Rew.emb.app.comp FirstOrder.Rewriting.emb) σ⦄ :
          SecondOrder.LK.Sequent ℒₒᵣ) := by
    simp [Multiset.map_add, Multiset.tilde_def]
  change {d : SecondOrder.LK.Derivation _ // d.RestrictedComprehension T.comprehension}
  rw [e]
  exact ⟨.identity, .identity⟩

end Deduction

end ReverseMath
