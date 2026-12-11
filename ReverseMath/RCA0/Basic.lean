module

public import ReverseMath.Theories.Induction

/-!
# Working in `RCA₀`

The basic toolkit for proofs inside an arbitrary model `𝔐` of `RCA₀`
([Simpson2009], §II.1–II.3): induction and least number principles, bounding, and `Δ⁰₁`
comprehension in a form that can be applied directly. Definability side conditions are
`autoParam`s discharged by [`rm_definability`](##ReverseMath.Meta.Definability), so a typical use
is

```
example [RCA₀ 𝔐] (X Y : Set 𝔐) (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) :
    {x | x ∈ X ∧ x + 1 ∉ Y} ∈ 𝔐.sets :=
  RCA₀.setOf_mem
```

## Main results

* `RCA₀.induction`, `RCA₀.pi01_induction`, `RCA₀.strong_induction`,
  `RCA₀.pi01_strong_induction`: induction principles.
* `RCA₀.least_number`, `RCA₀.pi01_least_number`: the `Σ⁰₁` and `Π⁰₁` least number principles.
* `RCA₀.bounding`: `Σ⁰₁` bounding (collection), `BΣ⁰₁`.
* `RCA₀.setOf_mem`, `RCA₀.exists_set`: `Δ⁰₁` comprehension in usable form;
  `RCA₀.comprehension_bounded`: comprehension for bounded formulas.
* `RCA₀.empty_mem`, `compl_mem`, `inter_mem`, `union_mem`, `Iio_mem`, `join_mem`: closure of
  `𝔐.sets` under the Boolean operations, initial segments, and `join`.

## See also

* [`Theories.Basic`](##ReverseMath.Theories.Basic): the definition of `RCA₀`.
* [`RCA0.Functions`](##ReverseMath.RCA0.Functions): functions coded by sets.
* [`Theories.Induction`](##ReverseMath.Theories.Induction): induction and bounding for other
  levels.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### Induction

Every principle is the scheme-level result of
[`Theories.Induction`](##ReverseMath.Theories.Induction) at level `1`, with the side condition
found by `rm_definability`. -/

/-- `Σ⁰₁` induction. -/
theorem induction {P : 𝔐.N → Prop} (zero : P 0) (succ : ∀ x, P x → P (x + 1)) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability) : P x :=
  RCA₀.sigma01_induction P hP zero succ x

/-- `Π⁰₁` induction ([Simpson2009], Corollary II.3.10), from `Σ⁰₁` induction by
`iSigma0_iff_iPi0`. -/
theorem pi01_induction {P : 𝔐.N → Prop} (zero : P 0) (succ : ∀ x, P x → P (x + 1)) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : P x :=
  iSigma0_iff_iPi0.1 (iSigma0_one 𝔐) P hP zero succ x

/-- Strong (course-of-values) `Σ⁰₁` induction. -/
theorem strong_induction {P : 𝔐.N → Prop} (ind : ∀ x, (∀ y < x, P y) → P x) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability) : P x :=
  Model.InductionScheme.strong (Γ := 𝚺) (n := 1) RCA₀.sigma01_induction hP ind x

/-- Strong (course-of-values) `Π⁰₁` induction. -/
theorem pi01_strong_induction {P : 𝔐.N → Prop} (ind : ∀ x, (∀ y < x, P y) → P x) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : P x :=
  Model.InductionScheme.strong (Γ := 𝚷) (n := 1) (iSigma0_iff_iPi0.1 (iSigma0_one 𝔐)) hP ind x

/-- The `Σ⁰₁` least number principle. -/
theorem least_number {P : 𝔐.N → Prop} {a : 𝔐.N} (ha : P a)
    (hP : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability) : ∃ x, P x ∧ ∀ y < x, ¬P y :=
  iSigma0_iff_lSigma0.1 (iSigma0_one 𝔐) P hP ⟨a, ha⟩

/-- The `Π⁰₁` least number principle. -/
theorem pi01_least_number {P : 𝔐.N → Prop} {a : 𝔐.N} (ha : P a)
    (hP : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : ∃ x, P x ∧ ∀ y < x, ¬P y :=
  iSigma0_iff_lPi0.1 (iSigma0_one 𝔐) P hP ⟨a, ha⟩

/-- `Σ⁰₁` bounding (collection): a `Σ⁰₁` relation that is total on `[0, a)` has its witnesses
bounded. -/
theorem bounding {R : 𝔐.N → 𝔐.N → Prop} {a : 𝔐.N} (h : ∀ x < a, ∃ y, R x y)
    (hR : 𝔐.DefinableRel (𝚺⁰ 1) R := by rm_definability) : ∃ b, ∀ x < a, ∃ y < b, R x y :=
  bSigma0_one 𝔐 R hR a h

/-! ### Comprehension

`Δ⁰₁` comprehension and its consequences are the lemmas of
[`Model.DeltaComprehensionScheme`](##ReverseMath.Model.DeltaComprehensionScheme) for the scheme
of `RCA₀`. -/

/-- `Δ⁰₁` comprehension: a set defined both by a `Σ⁰₁` and by a `Π⁰₁` formula with parameters is
in the model. -/
theorem setOf_mem {P : 𝔐.N → Prop} (hσ : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability)
    (hπ : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : {x | P x} ∈ 𝔐.sets :=
  RCA₀.delta01_comprehension.setOf_mem hσ hπ

/-- `Δ⁰₁` comprehension, as an existence statement. -/
theorem exists_set {P : 𝔐.N → Prop} (hσ : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability)
    (hπ : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) :
    ∃ X ∈ 𝔐.sets, ∀ x, x ∈ X ↔ P x :=
  RCA₀.delta01_comprehension.exists_set hσ hπ

/-- Comprehension holds for bounded formulas (`Σ⁰₀`) with parameters. -/
lemma comprehension_bounded : 𝔐.ComprehensionScheme (𝚺⁰ 0) :=
  fun _ hP ↦ setOf_mem (Model.Definable.arithHier_zero hP) (Model.Definable.arithHier_zero hP)

/-- `∅` is a set of the model. -/
lemma empty_mem : (∅ : Set 𝔐.N) ∈ 𝔐.sets := RCA₀.delta01_comprehension.empty_mem

/-- The universe `ℕ` of the model is a set of the model. -/
lemma univ_mem : (Set.univ : Set 𝔐.N) ∈ 𝔐.sets := RCA₀.delta01_comprehension.univ_mem

variable {X Y : Set 𝔐.N}

/-- Sets of the model are closed under complement. -/
lemma compl_mem (hX : X ∈ 𝔐.sets) : Xᶜ ∈ 𝔐.sets := RCA₀.delta01_comprehension.compl_mem hX

/-- Sets of the model are closed under intersection. -/
lemma inter_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X ∩ Y ∈ 𝔐.sets :=
  RCA₀.delta01_comprehension.inter_mem hX hY

/-- Sets of the model are closed under union. -/
lemma union_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X ∪ Y ∈ 𝔐.sets :=
  RCA₀.delta01_comprehension.union_mem hX hY

/-- Sets of the model are closed under difference. -/
lemma diff_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X \ Y ∈ 𝔐.sets :=
  RCA₀.delta01_comprehension.diff_mem hX hY

/-- Every initial segment `{x | x < a}` is a set of the model. -/
lemma Iio_mem (a : 𝔐.N) : Set.Iio a ∈ 𝔐.sets := RCA₀.delta01_comprehension.Iio_mem a

/-- Every singleton `{a}` is a set of the model. -/
lemma singleton_mem (a : 𝔐.N) : ({a} : Set 𝔐.N) ∈ 𝔐.sets :=
  RCA₀.delta01_comprehension.singleton_mem a

/-- The join `X ⊕ Y = {2x | x ∈ X} ∪ {2y + 1 | y ∈ Y}`. -/
def join (X Y : Set 𝔐.N) : Set 𝔐.N :=
  {z | (∃ x ∈ X, z = x + x) ∨ (∃ y ∈ Y, z = y + y + 1)}

/-- `2x ∈ X ⊕ Y` iff `x ∈ X`: the even part of the join is `X`. -/
@[simp] lemma double_mem_join {x : 𝔐.N} : x + x ∈ join X Y ↔ x ∈ X := by
  refine ⟨?_, fun h ↦ .inl ⟨x, h, rfl⟩⟩
  rintro (⟨y, hy, h⟩ | ⟨y, -, h⟩)
  · rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact absurd h (add_lt_add hxy hxy).ne
    · exact hy
    · exact absurd h (add_lt_add hxy hxy).ne'
  · rcases le_or_gt x y with hxy | hxy
    · exact absurd h (lt_succ_iff_le.2 (add_le_add hxy hxy)).ne
    · have : y + y + 1 < x + x := calc
        y + y + 1 < y + y + 1 + 1 := lt_add_one _
        _ = (y + 1) + (y + 1) := by rw [add_add_add_comm, add_assoc (y + y)]
        _ ≤ x + x := add_le_add (succ_le_iff_lt.2 hxy) (succ_le_iff_lt.2 hxy)
      exact absurd h this.ne'

/-- `2y + 1 ∈ X ⊕ Y` iff `y ∈ Y`: the odd part of the join is `Y`. -/
@[simp] lemma double_add_one_mem_join {y : 𝔐.N} : y + y + 1 ∈ join X Y ↔ y ∈ Y := by
  refine ⟨?_, fun h ↦ .inr ⟨y, h, rfl⟩⟩
  rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
  · have : x + x ∈ join (∅ : Set 𝔐.N) Set.univ := .inr ⟨y, trivial, h.symm⟩
    simp at this
  · have h := add_right_cancel h
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact absurd h (add_lt_add hxy hxy).ne'
    · exact hx
    · exact absurd h (add_lt_add hxy hxy).ne

/-- Sets of the model are closed under the join `X ⊕ Y`. -/
lemma join_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : join X Y ∈ 𝔐.sets := by
  have : join X Y = {z | (∃ x < z + 1, x ∈ X ∧ z = x + x) ∨
      (∃ y < z + 1, y ∈ Y ∧ z = y + y + 1)} := by
    ext z
    simp only [join, Set.mem_ofPred_eq]
    refine or_congr ?_ ?_
    · refine ⟨fun ⟨x, hx, e⟩ ↦ ⟨x, ?_, hx, e⟩, fun ⟨x, _, hx, e⟩ ↦ ⟨x, hx, e⟩⟩
      exact lt_succ_iff_le.mpr (e ▸ le_self_add)
    · refine ⟨fun ⟨x, hx, e⟩ ↦ ⟨x, ?_, hx, e⟩, fun ⟨x, _, hx, e⟩ ↦ ⟨x, hx, e⟩⟩
      exact lt_of_le_of_lt (e ▸ (le_self_add.trans le_self_add)) (lt_add_one _)
  rw [this]; exact setOf_mem

end RCA₀

end ReverseMath
