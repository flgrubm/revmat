module

public import ReverseMath.Deduction.Calculus
public import ReverseMath.OmegaModel.Computable

/-!
# A concrete non-derivability result

`𝗥𝗖𝗔₀` does not prove `Σ⁰₁` comprehension for the halting set, while `ACA₀` does. The sentence
`haltingComprehension` says that there is a set `X` such that `n ∈ X ↔ θ(n)` for every `n`,
where `θ` is Foundation's `Σ₁` formula defining the halting set (`Model.haltingSet`). The
countermodel is `Model.REC`, whose sets are the computable sets.

## Main results

* `Deduction.haltingComprehension`, `haltingComprehension_mem`: the sentence, an instance of
  `Σ⁰₁` comprehension.
* `Deduction.rca₀_not_proves_haltingComprehension`: `¬(𝗥𝗖𝗔₀ ⊢ haltingComprehension)`.
* `Deduction.aca₀_proves_haltingComprehension`, `exists_aca₀_axiom_not_provable_rca₀`.

## Implementation notes

Completeness of the second-order calculus for Henkin semantics (the Henkin construction) is not
formalized. Soundness gives "countermodel implies non-derivability", as here; the converse
("non-derivable implies a countermodel") would make `⊨ₛ` ([`Entails`](##ReverseMath.Entails))
coincide with provability.

## See also

* [`OmegaModel.Computable`](##ReverseMath.OmegaModel.Computable): `REC`, the countermodel.
* [`Deduction.Calculus`](##ReverseMath.Deduction.Calculus): soundness for `𝗥𝗖𝗔₀`.
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Deduction

/-! ## The halting set comprehension sentence -/

/-- Foundation's `Σ₁` definition of the halting set (`Model.haltingSet`), as a formula of `L₂`
with one number variable. -/
noncomputable def haltingFormula : SecondOrder.Semiformula ℒₒᵣ Empty Empty 0 1 :=
  (codeOfREPred (· ∈ Model.haltingSet)).toSecondOrder Empty 0

/-- `Σ⁰₁` comprehension for the halting set, as a sentence: there is a set `X` such that for
every `n`, `n ∈ X` iff `n` is in the halting set (the `Σ₁` formula `haltingFormula`). -/
noncomputable def haltingComprehension : SecondOrder.Sentence ℒₒᵣ :=
  closure 0 0 (compBody haltingFormula)

/-- `haltingFormula` is `Σ⁰₁`. -/
lemma isArithHier_haltingFormula : IsArithHier 𝚺 1 haltingFormula := by
  refine Model.isArithHier_toSecondOrder (Γ := 𝚺) (s := 1) ?_
  simp [codeOfREPred, codeOfPartrec']

/-- The halting comprehension sentence is an instance of `Σ⁰₁` comprehension. -/
lemma haltingComprehension_mem : haltingComprehension ∈ comprehensionAxioms (𝚺⁰ 1) :=
  ⟨0, 0, haltingFormula, isArithHier_haltingFormula, rfl⟩

/-- `haltingFormula` defines the halting set. -/
lemma eval_haltingFormula (𝓢 : Set (Set ℕ)) (E : Fin 0 → Set ℕ) (z : ℕ) :
    haltingFormula.Eval 𝓢 Empty.elim Empty.elim E (z :> ![]) ↔ z ∈ Model.haltingSet := by
  unfold haltingFormula
  rw [eval_toSecondOrder]
  exact codeOfREPred_spec Model.rePred_haltingSet

/-- An ω-model satisfies the halting comprehension sentence iff it contains the halting set. -/
lemma models_haltingComprehension_iff (𝓢 : Set (Set ℕ)) :
    (Model.omega 𝓢).Models haltingComprehension ↔ Model.haltingSet ∈ 𝓢 := by
  unfold haltingComprehension
  rw [Model.models_closure]
  constructor
  · intro h
    obtain ⟨X, hX, hXz⟩ := (eval_compBody _ _ _).1 (h ![] (fun i ↦ i.elim0) ![])
    convert hX using 1
    ext z
    exact (eval_haltingFormula 𝓢 ![] z).symm.trans (hXz z).symm
  · intro h E _ w
    rw [Subsingleton.elim E ![], Subsingleton.elim w ![], eval_compBody]
    exact ⟨_, h, fun z ↦ (eval_haltingFormula 𝓢 ![] z).symm⟩

/-! ## Non-derivability from `𝗥𝗖𝗔₀` -/

/-- `RCA₀` does not prove `Σ⁰₁` comprehension for the halting set: `REC` is a countermodel. -/
theorem rca₀_not_proves_haltingComprehension : ¬(𝗥𝗖𝗔₀ ⊢ haltingComprehension) := fun h ↦
  Model.haltingSet_not_mem_recSets
    ((models_haltingComprehension_iff Model.recSets).1 (rca₀_sound h Model.REC))

/-- The halting comprehension sentence is an axiom of `aca₀`. -/
lemma haltingComprehension_mem_aca₀ : haltingComprehension ∈ aca₀ :=
  Or.inr ⟨0, 0, haltingFormula, isArithHier_haltingFormula.isArith, rfl⟩

/-- `ACA₀` proves the halting comprehension sentence (it is one of its axioms), which `RCA₀`
does not: `RCA₀ ⊬ ACA₀`, at the level of the deep calculus. -/
theorem aca₀_proves_haltingComprehension : aca₀Calculus ⊢ haltingComprehension :=
  provable_of_mem haltingComprehension_mem_aca₀

/-- Some axiom of `ACA₀` is not provable in `RCA₀`. -/
theorem exists_aca₀_axiom_not_provable_rca₀ :
    ∃ σ ∈ aca₀Calculus.theory, ¬(𝗥𝗖𝗔₀ ⊢ σ) :=
  ⟨haltingComprehension, haltingComprehension_mem_aca₀, rca₀_not_proves_haltingComprehension⟩

end Deduction

end ReverseMath
