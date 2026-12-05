import ReverseMath.Theories.Basic

/-!
# Working in `RCA₀`

The basic toolkit for proofs inside an arbitrary model `𝔐` of `RCA₀` (Simpson, §II.1–II.3).
Definability side conditions are `autoParam`s discharged by `rm_definability`, so a typical
use is

```
example [RCA₀ 𝔐] (X Y : Set 𝔐) (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) :
    {x | x ∈ X ∧ x + 1 ∉ Y} ∈ 𝔐.sets :=
  RCA₀.setOf_mem
```

## Main results

* `RCA₀.induction`, `RCA₀.pi01_induction`, `RCA₀.strong_induction`: induction principles.
* `RCA₀.least_number`: the `Σ⁰₁` (in fact `Π⁰₁`) least number principle.
* `RCA₀.bounding`: `Σ⁰₁` bounding (collection), `BΣ⁰₁`.
* `RCA₀.setOf_mem`, `RCA₀.exists_set`: `Δ⁰₁` comprehension in usable form.
* Closure of `𝔐.sets` under the Boolean operations, initial segments, and `join`.
-/

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### Induction -/

/-- `Σ⁰₁` induction. -/
theorem induction {P : 𝔐.N → Prop} (zero : P 0) (succ : ∀ x, P x → P (x + 1)) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability) : P x :=
  RCA₀.sigma01_induction P hP zero succ x

/-- `Π⁰₁` induction (Simpson, Lemma II.3.4 style: from `Σ⁰₁` induction by induction downwards). -/
theorem pi01_induction {P : 𝔐.N → Prop} (zero : P 0) (succ : ∀ x, P x → P (x + 1)) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : P x := by
  sorry

/-- Strong (course-of-values) `Σ⁰₁` induction. -/
theorem strong_induction {P : 𝔐.N → Prop} (ind : ∀ x, (∀ y < x, P y) → P x) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability) : P x := by
  sorry

/-- Strong (course-of-values) `Π⁰₁` induction. -/
theorem pi01_strong_induction {P : 𝔐.N → Prop} (ind : ∀ x, (∀ y < x, P y) → P x) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : P x := by
  sorry

/-- The `Σ⁰₁` least number principle. -/
theorem least_number {P : 𝔐.N → Prop} {a : 𝔐.N} (ha : P a)
    (hP : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability) : ∃ x, P x ∧ ∀ y < x, ¬P y := by
  sorry

/-- The `Π⁰₁` least number principle. -/
theorem pi01_least_number {P : 𝔐.N → Prop} {a : 𝔐.N} (ha : P a)
    (hP : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : ∃ x, P x ∧ ∀ y < x, ¬P y := by
  sorry

/-- `Σ⁰₁` bounding (collection): a `Σ⁰₁` relation that is total on `[0, a)` has its witnesses
bounded. -/
theorem bounding {R : 𝔐.N → 𝔐.N → Prop} {a : 𝔐.N} (h : ∀ x < a, ∃ y, R x y)
    (hR : 𝔐.DefinableRel (𝚺⁰ 1) R := by rm_definability) : ∃ b, ∀ x < a, ∃ y < b, R x y := by
  sorry

/-! ### Comprehension -/

/-- `Δ⁰₁` comprehension: a set defined both by a `Σ⁰₁` and by a `Π⁰₁` formula with parameters is
in the model. -/
theorem setOf_mem {P : 𝔐.N → Prop} (hσ : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability)
    (hπ : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : {x | P x} ∈ 𝔐.sets :=
  RCA₀.delta01_comprehension P hσ hπ

/-- `Δ⁰₁` comprehension, as an existence statement. -/
theorem exists_set {P : 𝔐.N → Prop} (hσ : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability)
    (hπ : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) :
    ∃ X ∈ 𝔐.sets, ∀ x, x ∈ X ↔ P x :=
  ⟨{x | P x}, setOf_mem hσ hπ, fun _ ↦ Iff.rfl⟩

lemma empty_mem : (∅ : Set 𝔐.N) ∈ 𝔐.sets := by
  sorry

lemma univ_mem : (Set.univ : Set 𝔐.N) ∈ 𝔐.sets := by
  sorry

variable {X Y : Set 𝔐.N}

lemma compl_mem (hX : X ∈ 𝔐.sets) : Xᶜ ∈ 𝔐.sets := by
  sorry

lemma inter_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X ∩ Y ∈ 𝔐.sets := by
  sorry

lemma union_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X ∪ Y ∈ 𝔐.sets := by
  sorry

lemma diff_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X \ Y ∈ 𝔐.sets := by
  sorry

lemma Iio_mem (a : 𝔐.N) : Set.Iio a ∈ 𝔐.sets := by
  sorry

lemma singleton_mem (a : 𝔐.N) : ({a} : Set 𝔐.N) ∈ 𝔐.sets := by
  sorry

/-- The join `X ⊕ Y = {2x | x ∈ X} ∪ {2y + 1 | y ∈ Y}`. -/
def join (X Y : Set 𝔐.N) : Set 𝔐.N :=
  {z | (∃ x ∈ X, z = x + x) ∨ (∃ y ∈ Y, z = y + y + 1)}

lemma join_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : join X Y ∈ 𝔐.sets := by
  sorry

end RCA₀

end ReverseMath
