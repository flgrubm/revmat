module

public import ReverseMath.OmegaModel.DeltaClosure

/-!
# Formulas about a generic set

Shared infrastructure of the basis theorems
([`OmegaModel.ConeAvoidance`](##ReverseMath.OmegaModel.ConeAvoidance),
[`OmegaModel.UniversalSigma`](##ReverseMath.OmegaModel.UniversalSigma),
[`OmegaModel.LowBasis`](##ReverseMath.OmegaModel.LowBasis)): formulas with parameters from a family
`𝓐` and one new set variable `G` for the set `P` under construction, and the two steps every
forcing argument needs.

## Main definitions

* `Model.GFormula 𝓐`: formulas with parameters from `𝓐`, a new set variable and one number
  variable.
* `Model.GEval φ P n`: the truth of `φ` at `n` when the new set variable is `P`.

## Main results

* `Model.exists_gFormula_of_realize`: a formula over `𝓐` and `P` is a `GFormula 𝓐` read at `P`
  (transfer).
* `Model.GEval.exists_truncated`: truth of a `Σ⁰₁` formula depends only on a finite initial part
  of `P` and of the parameters (compactness, the use principle).

## Implementation notes

Both steps work on `EvalPN`
([`OmegaModel.DeltaClosure`](##ReverseMath.OmegaModel.DeltaClosure)), the evaluation with
separate readings of positive and negative set atoms.
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

/-- Formulas with parameters from `𝓐`, a new set variable `none` (for the path being built) and
one number variable. -/
abbrev GFormula (𝓐 : Set (Set ℕ)) := SecondOrder.Semiformula ℒₒᵣ (Option 𝓐) ℕ 0 1

/-- The truth of `φ` at `n` when the new set variable is `P`. -/
def GEval {𝓐 : Set (Set ℕ)} (φ : GFormula 𝓐) (P : Set ℕ) (n : ℕ) : Prop :=
  EvalPN (fun X x ↦ x ∈ X.elim P Subtype.val) (fun X x ↦ x ∉ X.elim P Subtype.val) id φ ![n]

/-- **Transfer.** A formula over `𝓐` and `P` (parameters from `insert P 𝓐`) is read at `P` as a
formula over `𝓐` and a new set variable, at the same level of the arithmetical hierarchy. -/
lemma exists_gFormula_of_realize {𝓐 : Set (Set ℕ)} {P : Set ℕ}
    {χ : (omega (insert P 𝓐)).Formula 1} (hχ : IsArithHier 𝚺 1 χ) :
    ∃ χ' : GFormula 𝓐, IsArithHier 𝚺 1 χ' ∧
      ∀ n, GEval χ' P n ↔ (omega (insert P 𝓐)).Realize χ ![n] := by
  classical
  let g : ↥(insert P 𝓐) → Option 𝓐 := fun X ↦ if h : X.1 ∈ 𝓐 then some ⟨X.1, h⟩ else none
  have hg (X : ↥(insert P 𝓐)) : (g X).elim P Subtype.val = X.1 := by
    by_cases h : X.1 ∈ 𝓐
    · simp [g, h]
    · simp only [g, h, dite_false, Option.elim_none]
      exact ((Set.mem_insert_iff.1 X.2).resolve_right h).symm
  refine ⟨mapSets g χ, hχ.mapSets, fun n ↦ ?_⟩
  simp only [GEval, evalPN_mapSets, hg]
  exact (realize_iff_evalPN hχ.isArith _).symm

/-- **Compactness.** If a `Σ⁰₁` formula holds with the new set variable read as `P`, it holds
when `P` and the parameters are cut off at some finite bound `m`.

Proof: `P` and each parameter is the increasing union of its cuts below `m`; apply compactness for
increasing unions (`EvalPN.exists_of_iUnion`). -/
lemma GEval.exists_truncated {𝓐 : Set (Set ℕ)} {φ : GFormula 𝓐} (hφ : IsArithHier 𝚺 1 φ)
    {P : Set ℕ} {n : ℕ} (h : GEval φ P n) :
    ∃ m, EvalPN (fun X x ↦ X.elim (x < m ∧ x ∈ P) fun Y ↦ x < m ∧ x ∈ Y.1)
      (fun X x ↦ X.elim (x < m ∧ x ∉ P) fun Y ↦ x < m ∧ x ∉ Y.1) id φ ![n] :=
  EvalPN.exists_of_iUnion
    (Pm := fun m X x ↦ X.elim (x < m ∧ x ∈ P) fun Y ↦ x < m ∧ x ∈ Y.1)
    (Nm := fun m X x ↦ X.elim (x < m ∧ x ∉ P) fun Y ↦ x < m ∧ x ∉ Y.1)
    (fun m m' hmm X x hx ↦ by cases X with
      | none => exact ⟨hx.1.trans_le hmm, hx.2⟩
      | some Y => exact ⟨hx.1.trans_le hmm, hx.2⟩)
    (fun m m' hmm X x hx ↦ by cases X with
      | none => exact ⟨hx.1.trans_le hmm, hx.2⟩
      | some Y => exact ⟨hx.1.trans_le hmm, hx.2⟩)
    (fun X x hx ↦ by cases X with
      | none => exact ⟨x + 1, Nat.lt_succ_self x, hx⟩
      | some Y => exact ⟨x + 1, Nat.lt_succ_self x, by simpa using hx⟩)
    (fun X x hx ↦ by cases X with
      | none => exact ⟨x + 1, Nat.lt_succ_self x, hx⟩
      | some Y => exact ⟨x + 1, Nat.lt_succ_self x, by simpa using hx⟩)
    hφ (.inr ⟨rfl, rfl⟩) h

end Model

end ReverseMath
