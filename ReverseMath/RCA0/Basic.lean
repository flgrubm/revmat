module

public import ReverseMath.Theories.Basic
public import ReverseMath.Model.FirstOrder
public import ReverseMath.Meta.Definability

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

* `RCA₀.induction`, `RCA₀.pi01_induction`, `RCA₀.strong_induction`: induction principles.
* `RCA₀.least_number`, `RCA₀.pi01_least_number`: the `Σ⁰₁` and `Π⁰₁` least number principles.
* `RCA₀.bounding`: `Σ⁰₁` bounding (collection), `BΣ⁰₁`.
* `RCA₀.setOf_mem`, `RCA₀.exists_set`: `Δ⁰₁` comprehension in usable form.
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

/-! ### Induction -/

/-- `Σ⁰₁` induction. -/
theorem induction {P : 𝔐.N → Prop} (zero : P 0) (succ : ∀ x, P x → P (x + 1)) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability) : P x :=
  RCA₀.sigma01_induction P hP zero succ x

/-- `Π⁰₁` induction ([Simpson2009], §II.3: from `Σ⁰₁` induction by
induction downwards). -/
theorem pi01_induction {P : 𝔐.N → Prop} (zero : P 0) (succ : ∀ x, P x → P (x + 1)) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : P x := by
  by_contra hx
  have hQ : 𝔐.DefinablePred (𝚺⁰ 1) fun y ↦ ∃ z, z + y = x ∧ ¬P z := by
    have h0 : 𝔐.Definable (𝚷⁰ 1) fun w : Fin 2 → 𝔐.N ↦ P (w 0) := hP.comp_var fun _ ↦ 0
    exact Model.Definable.exs (by norm_num) (Model.Definable.and
      (Model.Definable.eq (Model.TermFn.add (Model.TermFn.var 0) (Model.TermFn.var 1))
        (Model.TermFn.const x))
      (Model.Definable.not_sigma h0))
  have key : ∀ y, ∃ z, z + y = x ∧ ¬P z := by
    intro y
    refine induction (P := fun y ↦ ∃ z, z + y = x ∧ ¬P z) ⟨x, by simp, hx⟩ ?_ y hQ
    rintro y ⟨z, hz, hnz⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · exact absurd zero hnz
    · obtain ⟨w, rfl⟩ := eq_succ_of_pos
        (pos_iff_ne_zero.mpr hz0)
      exact ⟨w, (by rw [← hz, add_assoc, add_comm 1 y]), fun hw ↦ hnz (succ w hw)⟩
  obtain ⟨z, hz, hnz⟩ := key x
  have : z = 0 := by simpa using hz
  exact hnz (this ▸ zero)

/-- Strong (course-of-values) `Σ⁰₁` induction. -/
theorem strong_induction {P : 𝔐.N → Prop} (ind : ∀ x, (∀ y < x, P y) → P x) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability) : P x := by
  have hQ : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ ∀ y < x, P y :=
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

/-- Strong (course-of-values) `Π⁰₁` induction. -/
theorem pi01_strong_induction {P : 𝔐.N → Prop} (ind : ∀ x, (∀ y < x, P y) → P x) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : P x := by
  have hQ : 𝔐.DefinablePred (𝚷⁰ 1) fun x ↦ ∀ y < x, P y :=
    Model.Definable.ball (P' := fun y v ↦ P y) (f := fun v ↦ v 0) (Model.TermFn.var 0)
      (hP.comp_var fun _ ↦ 0)
  have : ∀ x, ∀ y < x, P y := by
    intro x
    refine pi01_induction (P := fun x ↦ ∀ y < x, P y) (by simp) ?_ x hQ
    intro x hx y hy
    rcases (lt_succ_iff_le.mp hy).lt_or_eq with h | rfl
    · exact hx y h
    · exact ind y hx
  exact ind x (this x)

/-- The `Σ⁰₁` least number principle. -/
theorem least_number {P : 𝔐.N → Prop} {a : 𝔐.N} (ha : P a)
    (hP : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability) : ∃ x, P x ∧ ∀ y < x, ¬P y := by
  by_contra h
  push Not at h
  have := pi01_strong_induction (P := fun x ↦ ¬P x) (fun x hx hPx ↦ by
    obtain ⟨y, hy, hPy⟩ := h x hPx
    exact hx y hy hPy) a (Model.Definable.not_pi hP)
  exact this ha

/-- The `Π⁰₁` least number principle. -/
theorem pi01_least_number {P : 𝔐.N → Prop} {a : 𝔐.N} (ha : P a)
    (hP : 𝔐.DefinablePred (𝚷⁰ 1) P := by rm_definability) : ∃ x, P x ∧ ∀ y < x, ¬P y := by
  by_contra h
  push Not at h
  have := strong_induction (P := fun x ↦ ¬P x) (fun x hx hPx ↦ by
    obtain ⟨y, hy, hPy⟩ := h x hPx
    exact hx y hy hPy) a (Model.Definable.not_sigma hP)
  exact this ha

/-- `Σ⁰₁` bounding (collection): a `Σ⁰₁` relation that is total on `[0, a)` has its witnesses
bounded. -/
theorem bounding {R : 𝔐.N → 𝔐.N → Prop} {a : 𝔐.N} (h : ∀ x < a, ∃ y, R x y)
    (hR : 𝔐.DefinableRel (𝚺⁰ 1) R := by rm_definability) : ∃ b, ∀ x < a, ∃ y < b, R x y := by
  have h1 : 𝔐.Definable (𝚺⁰ 1) fun w : Fin 4 → 𝔐.N ↦ R (w 1) (w 0) := hR.comp_var ![1, 0]
  have h2 : 𝔐.Definable (𝚺⁰ 1) fun w : Fin 3 → 𝔐.N ↦ ∃ y < w 1, R (w 0) y :=
    Model.Definable.bexs (P' := fun y w ↦ R (w 0) y) (f := fun w ↦ w 1)
      (Model.TermFn.var 1) h1
  have h3 : 𝔐.Definable (𝚺⁰ 1) fun w : Fin 2 → 𝔐.N ↦ ∀ x < w 1, ∃ y < w 0, R x y :=
    Model.Definable.ball (P' := fun x w ↦ ∃ y < w 0, R x y) (f := fun w ↦ w 1)
      (Model.TermFn.var 1) h2
  have h4 : 𝔐.Definable (𝚺⁰ 1) fun w : Fin 1 → 𝔐.N ↦
      ∃ b, ∀ x < w 0, ∃ y < b, R x y :=
    Model.Definable.exs (P' := fun b w ↦ ∀ x < w 0, ∃ y < b, R x y) (by norm_num) h3
  have hQ : 𝔐.DefinablePred (𝚺⁰ 1) fun c ↦ c ≤ a → ∃ b, ∀ x < c, ∃ y < b, R x y :=
    Model.Definable.imp_sigma (P := fun w : Fin 1 → 𝔐.N ↦ w 0 ≤ a)
      (Model.Definable.le (Model.TermFn.var 0) (Model.TermFn.const a)) h4
  have key : ∀ c, c ≤ a → ∃ b, ∀ x < c, ∃ y < b, R x y := by
    intro c
    refine induction (P := fun c ↦ c ≤ a → ∃ b, ∀ x < c, ∃ y < b, R x y) ?_ ?_ c hQ
    · exact fun _ ↦ ⟨0, fun x hx ↦ absurd hx (by simp)⟩
    · intro c ih hc
      have hca : c < a := lt_of_lt_of_le (lt_add_one c) (by simpa using hc)
      obtain ⟨b, hb⟩ := ih (le_of_lt hca)
      obtain ⟨y, hy⟩ := h c hca
      refine ⟨b + (y + 1), fun x hx ↦ ?_⟩
      rcases (lt_succ_iff_le.mp hx).lt_or_eq with hx' | rfl
      · obtain ⟨z, hz, hRz⟩ := hb x hx'
        exact ⟨z, lt_of_lt_of_le hz (le_self_add), hRz⟩
      · exact ⟨y, lt_of_lt_of_le (lt_add_one y) (le_add_self), hy⟩
  exact key a le_rfl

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

/-- `∅` is a set of the model. -/
lemma empty_mem : (∅ : Set 𝔐.N) ∈ 𝔐.sets := by
  have : (∅ : Set 𝔐.N) = {_x | False} := by ext; simp
  rw [this]; exact setOf_mem

/-- The universe `ℕ` of the model is a set of the model. -/
lemma univ_mem : (Set.univ : Set 𝔐.N) ∈ 𝔐.sets := by
  have : (Set.univ : Set 𝔐.N) = {_x | True} := by ext; simp
  rw [this]; exact setOf_mem

variable {X Y : Set 𝔐.N}

/-- Sets of the model are closed under complement. -/
lemma compl_mem (hX : X ∈ 𝔐.sets) : Xᶜ ∈ 𝔐.sets := by
  have : Xᶜ = {x | x ∉ X} := rfl
  rw [this]; exact setOf_mem

/-- Sets of the model are closed under intersection. -/
lemma inter_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X ∩ Y ∈ 𝔐.sets := by
  have : X ∩ Y = {x | x ∈ X ∧ x ∈ Y} := rfl
  rw [this]; exact setOf_mem

/-- Sets of the model are closed under union. -/
lemma union_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X ∪ Y ∈ 𝔐.sets := by
  have : X ∪ Y = {x | x ∈ X ∨ x ∈ Y} := rfl
  rw [this]; exact setOf_mem

/-- Sets of the model are closed under difference. -/
lemma diff_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : X \ Y ∈ 𝔐.sets := by
  have : X \ Y = {x | x ∈ X ∧ x ∉ Y} := rfl
  rw [this]; exact setOf_mem

/-- Every initial segment `{x | x < a}` is a set of the model. -/
lemma Iio_mem (a : 𝔐.N) : Set.Iio a ∈ 𝔐.sets := by
  have : Set.Iio a = {x | x < a} := rfl
  rw [this]; exact setOf_mem

/-- Every singleton `{a}` is a set of the model. -/
lemma singleton_mem (a : 𝔐.N) : ({a} : Set 𝔐.N) ∈ 𝔐.sets := by
  have : ({a} : Set 𝔐.N) = {x | x = a} := rfl
  rw [this]; exact setOf_mem

/-- The join `X ⊕ Y = {2x | x ∈ X} ∪ {2y + 1 | y ∈ Y}`. -/
def join (X Y : Set 𝔐.N) : Set 𝔐.N :=
  {z | (∃ x ∈ X, z = x + x) ∨ (∃ y ∈ Y, z = y + y + 1)}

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
