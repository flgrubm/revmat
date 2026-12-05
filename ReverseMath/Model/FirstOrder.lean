module

public import ReverseMath.RCA0.Basic
public import Foundation.FirstOrder.Arithmetic.Schemata
public import Foundation.FirstOrder.Arithmetic.Definability
public import Foundation.FirstOrder.Arithmetic.HFS

/-!
# The first-order part

Foundation's first-order arithmetic embeds into `L₂` (`FirstOrder.Semiformula.toSecondOrder`).
The embedding preserves truth and the arithmetical hierarchy. This lets Foundation's library on
first-order arithmetic (pairing, sequences, exponentiation, …) be used inside models of `RCA₀`.

## Main results

* `Model.realize_toSecondOrder`: the embedding preserves truth.
* `Model.isArithHier_toSecondOrder`: the embedding preserves the arithmetical hierarchy.
* `Model.Definable.of_firstOrder`: a predicate that Foundation shows definable in the
  first-order part (for instance with its `definability` tactic, for all the functions of its
  `𝗜𝚺₁` library) is definable in the model at the same level. This is how Foundation's coding
  machinery feeds comprehension and induction.
* `RCA₀.models_ISigma1`: the first-order part of a model of `RCA₀` is a model of `𝗜𝚺₁`, so all
  of Foundation's `𝗜𝚺₁` library is available in `𝔐.N`.

## See also

* [`Model.Definable`](##ReverseMath.Model.Definable): definability with parameters.
* [`RCA0.Basic`](##ReverseMath.RCA0.Basic): the toolkit for proofs in `RCA₀`.
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {Ξ ξ : Type*} {N : ℕ}

/-! ### The embedding on constructors -/

section toSecondOrder

variable {L : Language} {n : ℕ}

private lemma toSecondOrder_all (φ : FirstOrder.Semiformula L ξ (n + 1)) :
    (∀¹ φ).toSecondOrder Ξ N = ∀¹ φ.toSecondOrder Ξ N := rfl

private lemma toSecondOrder_exs (φ : FirstOrder.Semiformula L ξ (n + 1)) :
    (∃¹ φ).toSecondOrder Ξ N = ∃¹ φ.toSecondOrder Ξ N := rfl

/-- The `<` operator of `ℬ[<, ℒₒᵣ]` is mapped to `ltFormula`. -/
private lemma toSecondOrder_lt (t u : Semiterm ℒₒᵣ ξ n) :
    (Semiformula.Operator.LT.lt.operator ![t, u] :
      FirstOrder.Semiformula ℒₒᵣ ξ n).toSecondOrder Ξ N = ltFormula t u := by
  rw [Semiformula.Operator.lt_def]; rfl

/-- The only bounding operator of `ℬ[<, ℒₒᵣ]` is `<`. -/
private lemma eq_lt_of_mem {R : Semiformula.Operator ℒₒᵣ 2} (hR : R ∈ ℬ[<, ℒₒᵣ]) :
    R = Semiformula.Operator.LT.lt := hR

private lemma toSecondOrder_ball {φ : FirstOrder.Semiformula ℒₒᵣ ξ (n + 1)}
    {t : Semiterm ℒₒᵣ ξ (n + 1)} :
    (∀¹[Semiformula.Operator.LT.lt.operator ![#0, t]] φ).toSecondOrder Ξ N =
      ∀¹[ltFormula #0 t] φ.toSecondOrder Ξ N := by
  simp only [FirstOrder.ball, toSecondOrder_all, LogicalConnective.HomClass.map_imply,
    toSecondOrder_lt]

private lemma toSecondOrder_bexs {φ : FirstOrder.Semiformula ℒₒᵣ ξ (n + 1)}
    {t : Semiterm ℒₒᵣ ξ (n + 1)} :
    (∃¹[Semiformula.Operator.LT.lt.operator ![#0, t]] φ).toSecondOrder Ξ N =
      ∃¹[ltFormula #0 t] φ.toSecondOrder Ξ N := by
  simp only [FirstOrder.bexs, toSecondOrder_exs, LogicalConnective.HomClass.map_and,
    toSecondOrder_lt]

/-- The embedding preserves truth, for an arbitrary structure and arbitrary valuations. -/
lemma eval_toSecondOrder {M : Type*} [FirstOrder.Tarski.Structure L M] (𝓢 : Set (Set M))
    (F : Ξ → Set M) (f : ξ → M) (E : Fin N → Set M) (e : Fin n → M)
    (φ : FirstOrder.Semiformula L ξ n) :
    (φ.toSecondOrder Ξ N).Eval 𝓢 F f E e ↔ FirstOrder.Semiformula.Eval e f φ := by
  induction φ using FirstOrder.Semiformula.rec' with
  | hverum => simp
  | hfalsum => simp
  | hrel R v => rfl
  | hnrel R v => rfl
  | hand φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hor φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hall φ ih => simp [toSecondOrder_all, ih]
  | hexs φ ih => simp [toSecondOrder_exs, ih]

end toSecondOrder

namespace Model

variable {𝔐 : Model.{u}}

/-- The embedding of first-order formulas preserves truth. -/
@[simp] lemma realize_toSecondOrder {k : ℕ} (φ : FirstOrder.Semiformula ℒₒᵣ 𝔐.N k)
    (v : Fin k → 𝔐.N) :
    𝔐.Realize (φ.toSecondOrder 𝔐.sets 0) v ↔ FirstOrder.Semiformula.Eval v id φ :=
  eval_toSecondOrder _ _ _ _ _ _

/-- The embedding maps formulas of `ℬ[<, ℒₒᵣ].Closure` to bounded formulas. -/
lemma isBounded_toSecondOrder {n : ℕ} {φ : FirstOrder.Semiformula ℒₒᵣ ξ n}
    (h : ℬ[<, ℒₒᵣ].Closure φ) : IsBounded (φ.toSecondOrder Ξ N) := by
  induction h with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel R v => exact .rel R v
  | nrel R v => exact .nrel R v
  | and _ _ ihφ ihψ => exact .and ihφ ihψ
  | or _ _ ihφ ihψ => exact .or ihφ ihψ
  | ball hR ht _ ih =>
    rw [eq_lt_of_mem hR, toSecondOrder_ball]; exact .ball ht ih
  | bexs hR ht _ ih =>
    rw [eq_lt_of_mem hR, toSecondOrder_bexs]; exact .bexs ht ih

/-- The embedding of first-order formulas preserves the arithmetical hierarchy. -/
lemma isArithHier_toSecondOrder {Γ : Polarity} {s n : ℕ} {φ : FirstOrder.Semiformula ℒₒᵣ ξ n}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ) : IsArithHier Γ s (φ.toSecondOrder Ξ N) := by
  induction h with
  | bounded _ _ _ h => exact .bounded _ _ (isBounded_toSecondOrder h)
  | and _ _ ihφ ihψ => exact .and ihφ ihψ
  | or _ _ ihφ ihψ => exact .or ihφ ihψ
  | ball hR ht _ ih =>
    rw [eq_lt_of_mem hR, toSecondOrder_ball]; exact .ball ht ih
  | bexs hR ht _ ih =>
    rw [eq_lt_of_mem hR, toSecondOrder_bexs]; exact .bexs ht ih
  | exs _ ih => exact .exs ih
  | all _ ih => exact .all ih
  | sigma _ ih => exact .sigma ih
  | pi _ ih => exact .pi ih
  | dummy_sigma _ ih => exact .dummy_sigma ih
  | dummy_pi _ ih => exact .dummy_pi ih

/-- A predicate on the first-order part that Foundation shows `𝚺ᴬ_[s]`/`𝚷ᴬ_[s]`-definable with
parameters is definable in `𝔐` at the same level. -/
lemma Definable.of_firstOrder {Γ : Polarity} {s k : ℕ} {P : (Fin k → 𝔐.N) → Prop}
    (h : Bounding.HierarchySymbol.Definable
      (V := 𝔐.N) (⟨(Γ : SigmaPiDelta), s⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) P) :
    𝔐.Definable (.arithHier Γ s) P := by
  obtain ⟨φ, hφ⟩ := h.definable
  exact ⟨φ.val.toSecondOrder 𝔐.sets 0, isArithHier_toSecondOrder φ.polarity_prop,
    fun v ↦ by rw [realize_toSecondOrder]; exact (hφ.df v).symm⟩

end Model

/-- The first-order part of a model of `RCA₀` satisfies `𝗜𝚺₁`. -/
instance RCA₀.models_ISigma1 (𝔐 : Model.{u}) [RCA₀ 𝔐] : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := by
  simp only [ISigma, InductionOnPrenexHierarchy, Semantics.ModelsSet.union_iff, InductionScheme]
  refine ⟨RCA₀.basic, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  suffices ∀ f : ℕ → 𝔐.N, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
      ∀ x, φ.Eval ![x] f by
    simpa [FirstOrder.models_iff, Semiformula.eval_univCl, succInd,
      Matrix.constant_eq_singleton, Semiformula.eval_substs]
  intro f hzero hsucc
  refine RCA₀.sigma01_induction (fun x ↦ φ.Eval ![x] f) ?_ hzero hsucc
  refine ⟨(Rew.rewriteMap f ▹ φ).toSecondOrder 𝔐.sets 0,
    Model.isArithHier_toSecondOrder (hφ.hierarchy.rew _), fun v ↦ ?_⟩
  rw [Model.realize_toSecondOrder, Semiformula.eval_rewriteMap, Matrix.fun_eq_vec_one v]
  rfl

end ReverseMath
