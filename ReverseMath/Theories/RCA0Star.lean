module

public import ReverseMath.Theories.Collection
public import ReverseMath.Model.FirstOrder
public import ReverseMath.Meta.Definability

/-!
# `RCA₀*`

The system `RCA₀*` ([Simpson2009], §X.4): the basic axioms, bounded (`Σ⁰₀`) induction, totality of
exponentiation, and `Δ⁰₁` comprehension. It is `RCA₀` with `Σ⁰₁` induction replaced by `Σ⁰₀`
induction and exponentiation; the second-order counterpart of Foundation's `𝗜𝚺₀ + exp`. Models
of `RCA₀*` are the setting of the "finitistic" reverse mathematics of [SimpsonSmith1986]
(`WKL₀*` and the like).

## Main results

* `RCA₀Star`: the class of models.
* `RCA₀Star.Base.models_ISigma0`: the first-order part of a model of `RCA₀*` satisfies `𝗜𝚺₀`.
* `RCA₀.toRCA₀Star`, `rca₀_iff_rca₀Star`: `RCA₀` proves exponentiation, so `RCA₀ → RCA₀*`;
  conversely `RCA₀* + IΣ⁰₁` is `RCA₀`.
* `RCA₀Star.induction`, `strong_induction`, `least_number`: bounded induction toolkit.
* `RCA₀Star.setOf_mem`, `exists_set`, and the closure of `𝔐.sets` under Boolean operations:
  the `Δ⁰₁` comprehension toolkit.

## Implementation notes

Totality of exponentiation is stated with Foundation's `Exponential x y`, the formula
`y = 2ˣ` of `ℒₒᵣ` from its bounded-arithmetic library
([`Exponential.Exp`](##Foundation.FirstOrder.Arithmetic.Exponential.Exp)). It is `Σ⁰₀` (a bounded
formula of Gödel-β type: `y = 2ˣ` iff there are
sequences `X, Y ≤ y⁴` coded in `y⁴` that witness the doubling), and over `𝗜𝚺₀` it has the
properties of the graph of `2ˣ` (functionality, `Exponential x y → Exponential (x + 1) (2y)`, …).
So the axiom `∀ x ∃ y, Exponential x y` says exactly what `∀ x ∃ y (y = 2ˣ)` says in
[Simpson2009], without a choice of coding, and the whole of Foundation's library on `Exponential`
applies in a model of `RCA₀*` through the instance `RCA₀Star.Base.models_ISigma0`. The function
`Exp.exp` of Foundation is available only over `𝗜𝚺₁` (its totality is proved there) and so is not
used in the definition.

That `RCA₀*` does not prove `IΣ⁰₁` or `BΣ⁰₁` needs nonstandard models and is not shown here.

## See also

* [`Theories.Basic`](##ReverseMath.Theories.Basic): `RCA₀` and the other subsystems.
* [`RCA0.Basic`](##ReverseMath.RCA0.Basic): the corresponding toolkit for `RCA₀`.

## References

* [Simpson2009]
* [SimpsonSmith1986]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ### The system -/

/-- The part of `RCA₀*` needed to state totality of exponentiation: the basic axioms and `Σ⁰₀`
induction. Foundation's `Exponential` is defined over `𝗜𝚺₀`, which this class provides
(`RCA₀Star.Base.models_ISigma0`), so the exponentiation axiom of `RCA₀Star` can be stated
only after it. -/
class RCA₀Star.Base (𝔐 : Model.{u}) : Prop where
  /-- The first-order part satisfies the basic axioms `𝗣𝗔⁻`. -/
  basic : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻
  /-- `Σ⁰₀` (bounded) induction. -/
  sigma00_induction : 𝔐.InductionScheme (𝚺⁰ 0)

/-- The first-order part of a model of `RCA₀Star.Base` satisfies the basic axioms `𝗣𝗔⁻`. -/
instance (𝔐 : Model.{u}) [RCA₀Star.Base 𝔐] : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := RCA₀Star.Base.basic

/-- The first-order part of a model of `RCA₀Star.Base` satisfies `𝗜𝚺₀`. -/
instance RCA₀Star.Base.models_ISigma0 (𝔐 : Model.{u}) [RCA₀Star.Base 𝔐] :
    𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := by
  simp only [ISigma, InductionOnPrenexHierarchy, Semantics.ModelsSet.union_iff, InductionScheme]
  refine ⟨RCA₀Star.Base.basic, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  suffices ∀ f : ℕ → 𝔐.N, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
      ∀ x, φ.Eval ![x] f by
    simpa [FirstOrder.models_iff, Semiformula.eval_univCl, succInd,
      Matrix.constant_eq_singleton, Semiformula.eval_substs]
  intro f hzero hsucc
  refine RCA₀Star.Base.sigma00_induction (fun x ↦ φ.Eval ![x] f) ?_ hzero hsucc
  refine ⟨(Rew.rewriteMap f ▹ φ).toSecondOrder 𝔐.sets 0,
    Model.isArithHier_toSecondOrder (hφ.hierarchy.rew _), fun v ↦ ?_⟩
  rw [Model.realize_toSecondOrder, Semiformula.eval_rewriteMap, Matrix.fun_eq_vec_one v]
  rfl

/-- `𝔐` is a model of `RCA₀*` ([Simpson2009], §X.4): basic axioms, `Σ⁰₀` induction, totality of
exponentiation (`Exponential x y` is Foundation's bounded formula for `y = 2ˣ`), and `Δ⁰₁`
comprehension. -/
class RCA₀Star (𝔐 : Model.{u}) : Prop extends RCA₀Star.Base 𝔐 where
  /-- Totality of exponentiation: `∀ x, ∃ y, y = 2ˣ`. -/
  exp_total : ∀ x : 𝔐.N, ∃ y, Exponential x y
  /-- `Δ⁰₁` comprehension. -/
  delta01_comprehension : 𝔐.DeltaComprehensionScheme 1

/-- `RCA₀` proves totality of exponentiation (Foundation's `Exponential.range_exists` in the
`𝗜𝚺₁` part), hence `RCA₀*`. -/
instance RCA₀.toRCA₀Star (𝔐 : Model.{u}) [RCA₀ 𝔐] : RCA₀Star 𝔐 where
  basic := RCA₀.basic
  sigma00_induction P hP := RCA₀.sigma01_induction P hP.arithHier_zero
  exp_total := Exponential.range_exists
  delta01_comprehension := RCA₀.delta01_comprehension

/-- `RCA₀` is `RCA₀*` together with `Σ⁰₁` induction. -/
theorem rca₀_iff_rca₀Star (𝔐 : Model.{u}) : RCA₀ 𝔐 ↔ RCA₀Star 𝔐 ∧ ISigma0 1 𝔐 :=
  ⟨fun _ ↦ ⟨inferInstance, iSigma0_one 𝔐⟩, fun ⟨h, hI⟩ ↦
    { basic := h.basic, sigma01_induction := hI,
      delta01_comprehension := h.delta01_comprehension }⟩

/-- `RCA₀ ⊨ RCA₀*`. -/
theorem rca₀_entails_rca₀Star : RCA₀ ⊨ₛ @RCA₀Star := fun _ _ ↦ RCA₀.toRCA₀Star _

/-! ### Toolkit -/

namespace RCA₀Star

variable {𝔐 : Model.{u}} [RCA₀Star 𝔐]

/-- Totality and functionality of `Exponential`: `2ˣ` exists and is unique. -/
theorem exponential_existsUnique (x : 𝔐.N) : ∃! y, Exponential x y :=
  let ⟨y, hy⟩ := RCA₀Star.exp_total x
  ⟨y, hy, fun _ h ↦ Exponential.uniq h hy⟩

/-- `Σ⁰₀` (bounded) induction. -/
theorem induction {P : 𝔐.N → Prop} (zero : P 0) (succ : ∀ x, P x → P (x + 1)) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚺⁰ 0) P := by rm_definability) : P x :=
  RCA₀Star.Base.sigma00_induction P hP zero succ x

/-- Bounded induction is `IΣ⁰₀`, a principle in the sense of
[`Theories.Induction`](##ReverseMath.Theories.Induction). -/
theorem iSigma0_zero : ISigma0 0 𝔐 := RCA₀Star.Base.sigma00_induction

/-- Strong (course-of-values) bounded induction. -/
theorem strong_induction {P : 𝔐.N → Prop} (ind : ∀ x, (∀ y < x, P y) → P x) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚺⁰ 0) P := by rm_definability) : P x := by
  have hQ : 𝔐.DefinablePred (𝚺⁰ 0) fun x ↦ ∀ y < x, P y :=
    Model.Definable.ball (P' := fun y v ↦ P y) (f := fun v ↦ v 0) (Model.TermFn.var 0)
      (hP.comp_var fun _ ↦ 0)
  have : ∀ x, ∀ y < x, P y := by
    intro x
    refine induction (P := fun x ↦ ∀ y < x, P y) (by simp) ?_ x hQ
    intro x hx y hy
    rcases (lt_succ_iff_le.mp hy).lt_or_eq with h | rfl
    · exact hx y h
    · exact ind y hx
  exact ind x (this x)

/-- The bounded least number principle (`LΣ⁰₀`, from `iSigma0_iff_lSigma0`). -/
theorem least_number {P : 𝔐.N → Prop} {a : 𝔐.N} (ha : P a)
    (hP : 𝔐.DefinablePred (𝚺⁰ 0) P := by rm_definability) : ∃ x, P x ∧ ∀ y < x, ¬P y :=
  iSigma0_iff_lSigma0.1 iSigma0_zero P hP ⟨a, ha⟩

/-- `Δ⁰₁` comprehension: a set defined both by a `Σ⁰₁` and by a `Π⁰₁` formula with parameters is
in the model. -/
theorem setOf_mem {P : 𝔐.N → Prop} (hσ : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability)
    (hπ : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : {x | P x} ∈ 𝔐.sets :=
  RCA₀Star.delta01_comprehension P hσ hπ

/-- `Δ⁰₁` comprehension, as an existence statement. -/
theorem exists_set {P : 𝔐.N → Prop} (hσ : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability)
    (hπ : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) :
    ∃ X ∈ 𝔐.sets, ∀ x, x ∈ X ↔ P x :=
  ⟨{x | P x}, setOf_mem hσ hπ, fun _ ↦ Iff.rfl⟩

/-- The empty set exists (`Δ⁰₁` comprehension). -/
lemma empty_mem : (∅ : Set 𝔐.N) ∈ 𝔐.sets := by
  have : (∅ : Set 𝔐.N) = {_x | False} := by ext; simp
  rw [this]; exact setOf_mem

/-- The set of all numbers exists (`Δ⁰₁` comprehension). -/
lemma univ_mem : (Set.univ : Set 𝔐.N) ∈ 𝔐.sets := by
  have : (Set.univ : Set 𝔐.N) = {_x | True} := by ext; simp
  rw [this]; exact setOf_mem

variable {X Y : Set 𝔐.N}

/-- Sets are closed under complement (`Δ⁰₁` comprehension). -/
lemma compl_mem (hX : X ∈ 𝔐.sets) : Xᶜ ∈ 𝔐.sets := by
  have : Xᶜ = {x | x ∉ X} := rfl
  rw [this]; exact setOf_mem

/-- Sets are closed under intersection (`Δ⁰₁` comprehension). -/
lemma inter_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X ∩ Y ∈ 𝔐.sets := by
  have : X ∩ Y = {x | x ∈ X ∧ x ∈ Y} := rfl
  rw [this]; exact setOf_mem

/-- Sets are closed under union (`Δ⁰₁` comprehension). -/
lemma union_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X ∪ Y ∈ 𝔐.sets := by
  have : X ∪ Y = {x | x ∈ X ∨ x ∈ Y} := rfl
  rw [this]; exact setOf_mem

/-- Sets are closed under difference (`Δ⁰₁` comprehension). -/
lemma diff_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X \ Y ∈ 𝔐.sets := by
  have : X \ Y = {x | x ∈ X ∧ x ∉ Y} := rfl
  rw [this]; exact setOf_mem

/-- The initial segment `{x | x < a}` is a set (`Δ⁰₁` comprehension). -/
lemma Iio_mem (a : 𝔐.N) : Set.Iio a ∈ 𝔐.sets := by
  have : Set.Iio a = {x | x < a} := rfl
  rw [this]; exact setOf_mem

/-- The singleton `{a}` is a set (`Δ⁰₁` comprehension). -/
lemma singleton_mem (a : 𝔐.N) : ({a} : Set 𝔐.N) ∈ 𝔐.sets := by
  have : ({a} : Set 𝔐.N) = {x | x = a} := rfl
  rw [this]; exact setOf_mem

end RCA₀Star

end ReverseMath
