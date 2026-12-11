module

public import ReverseMath.Model.Column
public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.UniversalFormula
public import ReverseMath.RCA0.NormalForm

/-!
# Turing reducibility and the Turing jump

Over [`RCA₀`](##ReverseMath.RCA₀), arithmetical comprehension ([`ACA`](##ReverseMath.ACA)) is
equivalent to the statement that every set has a Turing jump ([Simpson2009], Exercise VIII.1.12).

A set is *`Σ⁰₁` in `X`* if it is defined by a `Σ⁰₁` formula with `X` as the only set parameter. The
*Turing jump* `X′` collects all these sets in one: it is a set of pairs, and the sets that are `Σ⁰₁`
in `X` are its columns `{n | ⟪e, n⟫ ∈ X′}`. This file defines `X′` and Turing reducibility `≤_T` in
an arbitrary model of `RCA₀` and proves their basic properties. "The jump of `X` exists" means that
`X′` is a set of the model.

* **`ACA` proves that jumps exist.** Membership in `X′` is `Σ⁰₁`, hence arithmetical.
* **The existence of jumps proves `ACA`** (the *reversal*). By [Simpson2009], Lemma III.1.3, `Σ⁰₁`
  comprehension suffices. A `Σ⁰₁` predicate `P`, with any set parameters, is a projection
  `P n ↔ ∃ w, ⟪n, w⟫ ∈ A` of one set `A` of the model
  ([`RCA₀.exists_set_proj`](##ReverseMath.RCA₀.exists_set_proj)). So `{n | P n}` is a column of
  `A′`, and it is a set of the model because `A′` is one.

## Main definitions

* `Model.TuringLE Y X`: `Y` is Turing reducible to `X`, written `Y ≤_T X`, that is, `Δ⁰₁` in `X`.
* `Model.jump X`: the Turing jump `X′`, the set of pairs `⟪e, n⟫` such that the universal `Σ⁰₁`
  formula ([`Model.Sigma01Satisfied`](##ReverseMath.Model.Sigma01Satisfied)) holds at `X, e, n`.

## Main results

* `RCA₀.turingLE_iff`: `Y ≤_T X` iff `Y` and its complement have indices relative to `X`
  ([Simpson2009], Definition VII.1.4).
* `RCA₀.turingLE_jump`, `RCA₀.not_jump_turingLE`: `X ≤_T X′` and `X′ ≰_T X`
  ([DzhafarovMummert2022], Theorem 2.5.4).
* `RCA₀.turingLE_trans`, `RCA₀.jump_turingLE_jump`: `≤_T` is transitive, and `Y ≤_T X` implies
  `Y′ ≤_T X′`.
* `RCA₀.aca_iff_jump_mem`: `ACA` holds iff the jump of every set of the model is a set of the model.

## Implementation notes

* **Number parameters.** A definition in `X` may use number parameters. In an ω-model this makes no
  difference. In a nonstandard model it is needed for the agreement with the definition by indices,
  because indices range over all numbers of the model.
* **Sets outside the model.** `TuringLE` and `jump` are defined for all sets `X` of numbers, but the
  theorems need `X` to be a set of the model, because `RCA₀` provides initial segments and `Σ⁰₁`
  bounding only for such `X`.
* **Other definitions of the jump.** Simpson's jump ([Simpson2009], Definition VIII.1.9) consists of
  pairs `(m, e)` and uses a universal `Π⁰₁` formula. The jump of [Hirschfeldt2014] and
  [DzhafarovMummert2022] uses the `Σ⁰₁` form, as here, but is a diagonal set, in the notation of
  this file `{e | ⟪e, e⟫ ∈ X′}`. With pairs, every set that is `Σ⁰₁` in `X` is a column of the jump.

## See also

* [`Principles.UniversalFormula`](##ReverseMath.Principles.UniversalFormula): the universal formula.

## References

* [DzhafarovMummert2022]
* [Hirschfeldt2014]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Model

/-! ## Definitions -/

/-- **Turing reducibility** in the model `𝔐`: `Y ≤_T X` iff `Y` is `Δ⁰₁` in `X`, that is, defined
both by a `Σ⁰₁` and by a `Π⁰₁` formula with `X` as the only set parameter and any number parameters.
The definition is meant for sets `X` of a model of `RCA₀`. -/
def TuringLE {𝔐 : Model.{u}} (Y X : Set 𝔐.N) : Prop :=
  (𝔐.withSets {X}).DeltaDefinablePred 1 (· ∈ Y)

/-- Turing reducibility is reflexive: `X ≤_T X`. -/
@[refl] lemma TuringLE.refl {𝔐 : Model.{u}} (X : Set 𝔐.N) : TuringLE X X := by
  have hX : X ∈ (𝔐.withSets {X}).sets := rfl
  exact ⟨.mem_fn hX (by simp) (.var 0), .mem_fn hX (by simp) (.var 0)⟩

section Definitions

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X : Set 𝔐.N} {e n : 𝔐.N}

/-- The **Turing jump** `X′` of `X`: the set of pairs `⟪e, n⟫` such that the universal `Σ⁰₁` formula
with index `e` holds at `X` and `n`. Its columns `{n | ⟪e, n⟫ ∈ X′}` are the sets that are `Σ⁰₁` in
`X`. The set `X′` may fail to be a set of the model. -/
def jump (X : Set 𝔐.N) : Set 𝔐.N := {p | Sigma01Satisfied X (π₁ p) (π₂ p)}

/-- `⟪e, n⟫ ∈ X′` iff the universal formula holds at `X, e, n`. -/
@[simp] lemma pair_mem_jump : ⟪e, n⟫ ∈ jump X ↔ Sigma01Satisfied X e n := by simp [jump]

/-- For a set `X` of the model, membership in `X′` is `Σ⁰₁`. -/
lemma jump_definable (hX : X ∈ 𝔐.sets) : 𝔐.DefinablePred (𝚺⁰ 1) (· ∈ jump X) := by
  have := sigma01Satisfied_definable hX
  simp only [jump, Set.mem_ofPred_eq]
  rm_definability

/-- Membership in `Z′` is arithmetical in `Z`, uniformly: one formula works for all `Z`. -/
lemma jump_udefinable : 𝔐.UDefinablePred .arith fun Z p ↦ p ∈ jump Z := by
  have := sigma01Satisfied_definableFamily (𝔐 := 𝔐)
  simp only [jump, Set.mem_ofPred_eq]
  rm_definability

/-- Every column `{n | ⟪e, n⟫ ∈ X}` of `X` is Turing reducible to `X`. -/
lemma column_turingLE (X : Set 𝔐.N) (e : 𝔐.N) : TuringLE (column X e) X := by
  have hX : X ∈ (𝔐.withSets {X}).sets := rfl
  have hf : DefinableFn (𝔐 := 𝔐.withSets {X}) (k := 1) fun v ↦ (⟪e, v 0⟫ : 𝔐.N) :=
    (DefinableFn.const (𝔐 := 𝔐.withSets {X}) e).pair (.var 0)
  exact ⟨(Definable.mem_fn hX (by simp) hf).of_iff fun _ ↦ Iff.rfl,
    (Definable.mem_fn hX (by simp) hf).of_iff fun _ ↦ Iff.rfl⟩

/-- If the function `f` is definable with `X` as the only set parameter, then "the universal formula
with index `e` holds at `X` and `f n`" is a `Σ⁰₁` predicate of `n` in `X`. -/
private lemma sigma01Satisfied_comp_definable (e : 𝔐.N) {f : 𝔐.N → 𝔐.N}
    (hf : DefinableFn (𝔐 := 𝔐.withSets {X}) (k := 1) fun v ↦ f (v 0)) :
    (𝔐.withSets {X}).DefinablePred (𝚺⁰ 1) fun n ↦ Sigma01Satisfied X e (f n) :=
  Definable.compFn (𝔐 := 𝔐.withSets {X}) (t := ![fun _ ↦ e, fun v ↦ f (v 0)]) one_pos
    (sigma01Satisfied_definable (𝔐 := 𝔐.withSets {X}) rfl)
    (Fin.forall_fin_two.2 ⟨.const _, hf⟩)

end Definitions

end Model

/-! ## Basic facts -/

namespace RCA₀

open Model

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X Y Z : Set 𝔐.N}

/-- **Turing reducibility by indices** ([Simpson2009], Definition VII.1.4): `Y ≤_T X` iff, relative
to `X`, the set `Y` has an index `e₁` and its complement has an index `e₀`. -/
theorem turingLE_iff (hX : X ∈ 𝔐.sets) : TuringLE Y X ↔ ∃ e₀ e₁, ∀ n,
    (n ∈ Y ↔ Sigma01Satisfied X e₁ n) ∧ (n ∉ Y ↔ Sigma01Satisfied X e₀ n) := by
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨e₁, h₁⟩ := exists_index_of_definable hX h
    obtain ⟨e₀, h₀⟩ := exists_index_of_definable hX (P := (· ∉ Y)) (Definable.not_sigma h')
    exact ⟨e₀, e₁, fun n ↦ ⟨h₁ n, h₀ n⟩⟩
  · rintro ⟨e₀, e₁, h⟩
    have hs (e) := sigma01Satisfied_comp_definable (X := X) e (f := id) (.var 0)
    exact ⟨(hs e₁).of_iff fun v ↦ (h (v 0)).1.symm,
      (Definable.not_pi (hs e₀)).of_iff fun v ↦ not_iff_comm.1 (h (v 0)).2⟩

/-- Every set that is Turing reducible to a set of the model is a set of the model. -/
lemma mem_of_turingLE (hX : X ∈ 𝔐.sets) (h : TuringLE Y X) : Y ∈ 𝔐.sets := by
  obtain ⟨e₀, e₁, h⟩ := (turingLE_iff hX).1 h
  have hs := sigma01Satisfied_definable hX
  have h₁ : 𝔐.DefinablePred (𝚺⁰ 1) fun n ↦ Sigma01Satisfied X e₁ n := by rm_definability
  have h₀ : 𝔐.DefinablePred (𝚺⁰ 1) fun n ↦ Sigma01Satisfied X e₀ n := by rm_definability
  exact RCA₀.setOf_mem (P := (· ∈ Y)) (h₁.of_iff fun v ↦ (h (v 0)).1.symm)
    ((Definable.not_pi h₀).of_iff fun v ↦ not_iff_comm.1 (h (v 0)).2)

/-- Every set `Y` that is `Σ⁰₁` in `X` is a column of `X′`: if `e` is an index of a `Σ⁰₁` definition
of `Y` from `X`, then `Y = {n | ⟪e, n⟫ ∈ X′}`. -/
lemma exists_eq_column_jump (hX : X ∈ 𝔐.sets)
    (h : (𝔐.withSets {X}).DefinablePred (𝚺⁰ 1) (· ∈ Y)) : ∃ e, Y = column (jump X) e := by
  obtain ⟨e, he⟩ := exists_index_of_definable hX h
  exact ⟨e, by ext n; simp [he n]⟩

/-- Every set that is `Σ⁰₁` in `X` is Turing reducible to `X′`, because it is a column of `X′`. -/
theorem turingLE_jump_of_sigma01 (hX : X ∈ 𝔐.sets)
    (h : (𝔐.withSets {X}).DefinablePred (𝚺⁰ 1) (· ∈ Y)) : TuringLE Y (jump X) := by
  obtain ⟨e, rfl⟩ := exists_eq_column_jump hX h
  exact column_turingLE (jump X) e

/-- `X ≤_T X′` ([DzhafarovMummert2022], Theorem 2.5.4). -/
theorem turingLE_jump (hX : X ∈ 𝔐.sets) : TuringLE X (jump X) :=
  turingLE_jump_of_sigma01 hX (TuringLE.refl X).1

/-- **The jump is strictly above `X`**: `X′ ≰_T X` ([DzhafarovMummert2022], Theorem 2.5.4).

Proof by diagonalization: if `X′ ≤_T X`, then the predicate `⟪n, n⟫ ∉ X′` of `n` is `Σ⁰₁` in `X`, so
it has an index `e`. This means that `⟪e, n⟫ ∈ X′` iff `⟪n, n⟫ ∉ X′`, for all `n`. For `n = e` this
is a contradiction. -/
theorem not_jump_turingLE (hX : X ∈ 𝔐.sets) : ¬TuringLE (jump X) X := by
  intro h
  obtain ⟨e₀, _, h⟩ := (turingLE_iff hX).1 h
  obtain ⟨e, he⟩ := exists_index_of_definable hX (P := fun n ↦ Sigma01Satisfied X e₀ ⟪n, n⟫)
    (sigma01Satisfied_comp_definable e₀
      ((DefinableFn.var (𝔐 := 𝔐.withSets {X}) 0).pair (.var 0)))
  have hdiag := (h ⟪e, e⟫).2
  rw [he, pair_mem_jump] at hdiag
  tauto

/-- If `Y ≤_T X`, every predicate that is `Σ⁰₁` in `Y` is `Σ⁰₁` in `X`.

Proof: let `e` be an index of the predicate. The universal formula with index `e` says that some
initial segment `a` of `Y` makes a coded formula true, so it mentions `Y` only in the condition "`a`
is an initial segment of `Y`". This condition is `Σ⁰₁` in `X`, because `Y` is `Δ⁰₁` in `X`. -/
theorem sigma01_of_turingLE (hY : Y ∈ 𝔐.sets) (h : TuringLE Y X) {P : 𝔐.N → Prop}
    (hP : (𝔐.withSets {Y}).DefinablePred (𝚺⁰ 1) P) :
    (𝔐.withSets {X}).DefinablePred (𝚺⁰ 1) P := by
  obtain ⟨e, he⟩ := exists_index_of_definable hY hP
  clear hY
  have hσ : (𝔐.withSets {X}).DefinablePred (𝚺⁰ 1) (· ∈ Y) := h.1
  have hπ : (𝔐.withSets {X}).DefinablePred (𝚷⁰ 1) (· ∈ Y) := h.2
  have := prenexSatisfied_definable (𝔐 := 𝔐.withSets {X})
  have := adjoin_definableFn (𝔐 := 𝔐.withSets {X})
  have hsat : (𝔐.withSets {X}).DefinablePred (𝚺⁰ 1) fun n ↦
      ∃ a : 𝔐.N, (IsBinarySeq a ∧ AgreesWith a Y) ∧ PrenexSatisfied 𝚺 1 (n ∷ a ∷ π₂ e) (π₁ e) := by
    unfold IsBinarySeq AgreesWith
    rm_definability
  exact hsat.of_iff fun v ↦ (he (v 0)).symm

/-- Turing reducibility is transitive. -/
theorem turingLE_trans (hX : X ∈ 𝔐.sets) (h : TuringLE Z Y) (h' : TuringLE Y X) : TuringLE Z X :=
  have hY := mem_of_turingLE hX h'
  ⟨sigma01_of_turingLE hY h' h.1,
    (Definable.not_pi (sigma01_of_turingLE (P := (· ∉ Z)) hY h' (Definable.not_sigma h.2))).of_iff
      fun _ ↦ not_not⟩

/-- The jump is monotone: `Y ≤_T X` implies `Y′ ≤_T X′`. -/
theorem jump_turingLE_jump (hX : X ∈ 𝔐.sets) (h : TuringLE Y X) : TuringLE (jump Y) (jump X) :=
  turingLE_jump_of_sigma01 hX <| sigma01_of_turingLE (mem_of_turingLE hX h) h
    (jump_definable (𝔐 := 𝔐.withSets {Y}) rfl)

end RCA₀

/-! ## `ACA` and jumps -/

/-- **`ACA` is equivalent to the existence of jumps** over `RCA₀` ([Simpson2009], Exercise
VIII.1.12; [DzhafarovMummert2022], Corollary 5.6.3).

Proof: `ACA` gives the jump, because the jump is arithmetical. Conversely, `Σ⁰₁` comprehension
suffices for `ACA`. A `Σ⁰₁` predicate is a projection of a set `A` of the model, so the set that it
defines is a column of `A′`. -/
theorem RCA₀.aca_iff_jump_mem {𝔐 : Model.{u}} [RCA₀ 𝔐] :
    ACA 𝔐 ↔ ∀ X ∈ 𝔐.sets, Model.jump X ∈ 𝔐.sets := by
  refine ⟨fun h X hX ↦ h _ (Model.jump_definable hX).arith_of_arithHier, fun h ↦ ?_⟩
  rw [RCA₀.aca_iff_sigma01CA]
  intro P hP
  obtain ⟨A, hA, hPA⟩ := RCA₀.exists_set_proj hP
  obtain ⟨e, he⟩ := RCA₀.exists_index (𝔐 := 𝔐) (Θ := fun X n ↦ ∃ w, ⟪n, w⟫ ∈ X) (by
    rm_definability)
  have hJ := h A hA
  have hcol : {x | P x} = {x | ⟪e, x⟫ ∈ Model.jump A} := by
    ext x
    simp [hPA, he A hA]
  rw [hcol]
  exact RCA₀.setOf_mem

end ReverseMath
