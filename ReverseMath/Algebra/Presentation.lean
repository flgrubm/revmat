module

public import ReverseMath.Algebra.VectorSpace
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Ring.Equiv
import ReverseMath.RCA0.NormalForm

/-!
# Presentations of algebraic structures

Many theorems of countable algebra are equivalent to a set existence axiom. To show that such a
theorem implies the axiom (a *reversal*), one applies it to a group, ring, field or vector space
that is built for this purpose. The theorem speaks only about structures coded in the model: sets of
numbers with operations on them ([`Algebra.Group`](##ReverseMath.Algebra.Group)). In Lean it is much
easier to define the structure as a type `A`, for example as a quotient. This file turns such a type
into a coded structure in a model of [`RCA₀`](##ReverseMath.RCA₀).

This needs names for the elements. A *presentation* of `A` names every element by one or more
numbers, such that equality is *decidable* in the model: the pairs of numbers that name the same
element form a set of the model. For example, let the pair `⟪m, n⟫` name the integer `m - n`. Then
`⟪3, 0⟫` and `⟪4, 1⟫` both name `3`, and `⟪m, n⟫` and `⟪m', n'⟫` name the same integer iff
`m + n' = n + m'`.

A coded structure has exactly one number for each element, so one of the names must be chosen. The
*code* of an element is its least name; in the example, `3` has the code `⟪3, 0⟫`. The codes form a
set of the model, because the model can decide whether a smaller number names the same element. If
the operations of `A` are definable on codes, they make this set a coded structure, and its elements
correspond to the elements of `A`.

Deciding equality is the crux of a construction. A typical reversal has to construct the range of an
injective function `f`, which need not exist in a model of `RCA₀`
([`Principles.ACA`](##ReverseMath.Principles.ACA)). The abelian group with generators `x₀, x₁, …`
and relations `x_k = 0` for `k` in the range of `f` is of no use: to decide whether `x_k = 0` is to
decide whether `k` is in the range. The relations `(m + 1) x_k = 0` for `k = f m` avoid the problem:
whether `z x_k = 0` for an integer `z ≠ 0` depends only on the finitely many `m < |z|`
([`Principles.Torsion`](##ReverseMath.Principles.Torsion)).

## Main definitions

* `Presentation 𝔐 A`: a presentation of the type `A` in the model `𝔐`.
* `Presentation.code P a`: the code of `a`, its least name.
* `Presentation.map`, `Presentation.quotient`: presentations of images and quotients.
* `Presentation.subtype`: a presentation of a nonempty `Σ⁰₁` subset.
* `Presentation.HasRingOps P`: the operations of the ring `A` are definable on codes.
* `Presentation.toGroup`, `Presentation.toRing`, `Presentation.toField`,
  `Presentation.toVectorSpace`: the coded structures.

## Main results

* `Presentation.definableFn_code_of_val`: to show that an operation is definable on codes, it is
  enough to compute some name of the result, not the least one.
* `Presentation.groupEquiv`, `Presentation.ringEquiv`, `Presentation.fieldEquiv`,
  `Presentation.vectorSpaceEquiv`: the coded structure is isomorphic to `A`.
* `Presentation.HasRingOps.exists_ringCode`: a ring whose operations are definable on codes is
  isomorphic to a coded ring. The reversals for rings use this form.

## Implementation notes

* A presentation in this sense is a naming of the elements by numbers, not a description of a group
  by generators and relations.
* [Simpson2009] also chooses least representatives, for example for the quotient space in the proof
  of Theorem III.4.3.

## See also

* [`Algebra.Rational`](##ReverseMath.Algebra.Rational): presentations of the integers and the
  rational numbers.
* [`Algebra.FiniteSupport`](##ReverseMath.Algebra.FiniteSupport): a presentation of the free module
  on countably many generators. Its quotients are the structures given by generators and relations.
* [`Algebra.Localization`](##ReverseMath.Algebra.Localization): presentations of rings of fractions.

## References

* [Simpson2009], §III.4
-/

@[expose] public section

universe u v

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

/-- A *presentation* of the type `A` in the model `𝔐`: every number names an element of `A`, every
element has at least one name, and the model can decide whether two numbers name the same element.
-/
structure Presentation (𝔐 : Model.{u}) (A : Type v) [RCA₀ 𝔐] where
  /-- The element named by a number. -/
  val : 𝔐.N → A
  /-- Every element has a name. -/
  surjective : Function.Surjective val
  /-- The pairs of numbers that name the same element form a set of the model. -/
  eq_mem : {p | val (π₁ p) = val (π₂ p)} ∈ 𝔐.sets

namespace Presentation

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {A : Type v} (P : Presentation 𝔐 A) {k : ℕ}

/-- It is decidable whether two definable names name the same element. -/
@[rm_definability] lemma _root_.ReverseMath.Model.Definable.val_eq {P : Presentation 𝔐 A}
    {c : FormulaClass} (hc : c.ContainsDelta01) {f g : (Fin k → 𝔐.N) → 𝔐.N}
    (hf : Model.DefinableFn f) (hg : Model.DefinableFn g) :
    𝔐.Definable c fun v ↦ P.val (f v) = P.val (g v) :=
  (Model.Definable.mem_fn P.eq_mem hc (hf.pair hg)).of_iff fun v ↦ by simp

/-- Every element has a least name. -/
lemma exists_code (a : A) : ∃ x, P.val x = a ∧ ∀ y < x, P.val y ≠ a := by
  obtain ⟨x, rfl⟩ := P.surjective a
  exact RCA₀.least_number (P := fun y ↦ P.val y = P.val x) (a := x) rfl

/-- The *code* of an element: its least name. -/
noncomputable def code (a : A) : 𝔐.N := (P.exists_code a).choose

/-- The code of `a` names `a`. -/
@[simp] lemma val_code (a : A) : P.val (P.code a) = a := (P.exists_code a).choose_spec.1

/-- The code of an element is at most any of its names. -/
lemma code_val_le (x : 𝔐.N) : P.code (P.val x) ≤ x :=
  not_lt.1 fun h ↦ (P.exists_code (P.val x)).choose_spec.2 x h rfl

/-- Different elements have different codes. -/
lemma code_injective : Function.Injective P.code := fun a b h ↦ by
  rw [← P.val_code a, h, P.val_code]

/-- The code of an element is definable from any of its names `x`: it is the least `y` that names
the same element as `x`. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_val {P : Presentation 𝔐 A}
    {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : Model.DefinableFn f) :
    Model.DefinableFn fun v ↦ P.code (P.val (f v)) := by
  have h : Model.DefinableFn (k := 1) fun v ↦ P.code (P.val (v 0)) := by
    have h' : 𝔐.Definable (𝚺⁰ 1) fun w : Fin 2 → 𝔐.N ↦ P.val (w 0) = P.val (w 1) ∧
        ∀ y < w 0, P.val y ≠ P.val (w 1) := by rm_definability
    refine h'.of_iff fun w ↦ ⟨fun ⟨h, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
    · change w 0 = P.code (P.val (w 1))
      refine le_antisymm (not_lt.1 fun hlt ↦ hmin _ hlt (P.val_code _)) ?_
      rw [← h]
      exact P.code_val_le _
    · change w 0 = P.code (P.val (w 1)) at h
      rw [h]
      exact ⟨P.val_code _, (P.exists_code _).choose_spec.2⟩
  exact h.comp₁ (g := fun x ↦ P.code (P.val x)) hf

/-- The codes of a family `f` of elements are definable if "`x` names `f v`" is a `Σ⁰₁` condition on
`x` and `v`: search for a name of `f v`, then take the least name of the same element. -/
lemma definableFn_code {f : (Fin k → 𝔐.N) → A}
    (h : 𝔐.Definable (𝚺⁰ 1) fun w : Fin (k + 1) → 𝔐.N ↦ P.val (w 0) = f fun i ↦ w i.succ) :
    Model.DefinableFn fun v ↦ P.code (f v) := by
  have h₁ : 𝔐.Definable (𝚺⁰ 1) fun w : Fin (k + 1) → 𝔐.N ↦
      ∃ x, P.val x = f (fun i ↦ w i.succ) ∧ w 0 = P.code (P.val x) := by
    refine .exs one_pos (.and ?_ (by rm_definability))
    exact h.comp_var (0 :> fun i ↦ i.succ.succ)
  refine h₁.of_iff fun w ↦ ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun h ↦ ⟨_, P.val_code _, ?_⟩⟩
  · change w 0 = P.code (f _)
    rw [← hx]; exact h
  · rw [P.val_code]; exact h

/-- The codes of a family `f` of elements are definable if some definable function `t` gives a name
`t v` of every `f v`. The name need not be the least one. For example, the sum of the integers named
by `⟪a, b⟫` and `⟪c, d⟫` has the name `⟪a + c, b + d⟫`, so addition is definable on the codes of
integers. -/
lemma definableFn_code_of_val {f : (Fin k → 𝔐.N) → A} {t : (Fin k → 𝔐.N) → 𝔐.N}
    (ht : Model.DefinableFn t) (h : ∀ v, P.val (t v) = f v) :
    Model.DefinableFn fun v ↦ P.code (f v) := by
  simp only [← h]
  exact ht.code_val

/-- The presentation of the image of a surjective map `π : A → B`: a name of `a` is now a name of
`π a`. It must be decidable whether two names name elements with the same image. -/
def map {B : Type*} (π : A → B) (hπ : Function.Surjective π)
    (h : {p | π (P.val (π₁ p)) = π (P.val (π₂ p))} ∈ 𝔐.sets) : Presentation 𝔐 B where
  val x := π (P.val x)
  surjective := hπ.comp P.surjective
  eq_mem := h

/-- The presentation of a quotient group, given by a surjective homomorphism `π : A → B`: a name of
`a` is now a name of `π a`. It must be decidable which numbers name elements of the kernel of `π`.
This is enough, because `π a = π b` iff `a - b` is in the kernel. -/
def quotient {B : Type*} [AddGroup A] [AddGroup B] (π : A →+ B) (hπ : Function.Surjective π)
    (hsub : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) - P.val (v 1)))
    (hker : {x | π (P.val x) = 0} ∈ 𝔐.sets) : Presentation 𝔐 B :=
  P.map π hπ <| by
    have h (p : 𝔐.N) : π (P.val (π₁ p)) = π (P.val (π₂ p)) ↔
        P.code (P.val (π₁ p) - P.val (π₂ p)) ∈ {x | π (P.val x) = 0} := by
      rw [Set.mem_ofPred_eq, val_code, map_sub, sub_eq_zero]
    simp only [h]
    have := hsub.comp₂ (g := fun x y ↦ P.code (P.val x - P.val y))
      (f₁ := fun v : Fin 1 → 𝔐.N ↦ π₁ (v 0)) (f₂ := fun v ↦ π₂ (v 0)) (by rm_definability)
      (by rm_definability)
    exact RCA₀.setOf_mem (Model.Definable.mem_fn hker one_pos this)
      (Model.Definable.mem_fn hker one_pos this)

/-- If a family of elements of `A` has definable codes, so has the family of their images in the
presentation `Presentation.map`. -/
lemma definableFn_code_map {B : Type*} {π : A → B} {hπ : Function.Surjective π}
    {h : {p | π (P.val (π₁ p)) = π (P.val (π₂ p))} ∈ 𝔐.sets} {f : (Fin k → 𝔐.N) → A}
    (hf : Model.DefinableFn fun v ↦ P.code (f v)) :
    Model.DefinableFn fun v ↦ (P.map π hπ h).code (π (f v)) :=
  (P.map π hπ h).definableFn_code_of_val hf fun _ ↦ congrArg π (P.val_code _)

/-! ### Coded structures from presentations -/

/-- The coded group of an abelian group `A` with a presentation, if addition and inverse are
definable on codes. The carrier is the set of the codes of the elements of `A`, the numbers that are
the least name of the element they name. -/
noncomputable def toGroup [AddCommGroup A]
    (hadd : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) + P.val (v 1)))
    (hneg : Model.DefinableFn (k := 1) fun v ↦ P.code (-P.val (v 0))) : AbGroupCode 𝔐 where
  carrier := {x | P.code (P.val x) = x}
  add x y := P.code (P.val x + P.val y)
  neg x := P.code (-P.val x)
  zero := P.code 0
  carrier_mem := RCA₀.setOf_mem
  add_mem_funs := RCA₀.fun_mem (hadd.comp₂ (g := fun x y ↦ P.code (P.val x + P.val y))
    (f₁ := fun v : Fin 1 → 𝔐.N ↦ π₁ (v 0)) (f₂ := fun v ↦ π₂ (v 0)) (by rm_definability)
    (by rm_definability))
  neg_mem_funs := RCA₀.fun_mem hneg
  add_mem a _ b _ := by simp
  neg_mem a _ := by simp
  zero_mem := by simp
  add_assoc a _ b _ c _ := by simp [add_assoc]
  add_comm a _ b _ := by rw [add_comm]
  zero_add a ha := by simpa using ha
  neg_add_cancel a _ := by simp

/-- The coded ring of a commutative ring `A` with a presentation, if the operations are definable on
codes. -/
noncomputable def toRing [CommRing A] [Nontrivial A]
    (hadd : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) + P.val (v 1)))
    (hneg : Model.DefinableFn (k := 1) fun v ↦ P.code (-P.val (v 0)))
    (hmul : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) * P.val (v 1))) :
    RingCode 𝔐 where
  toAbGroupCode := P.toGroup hadd hneg
  mul x y := P.code (P.val x * P.val y)
  one := P.code 1
  mul_mem_funs := RCA₀.fun_mem (hmul.comp₂ (g := fun x y ↦ P.code (P.val x * P.val y))
    (f₁ := fun v : Fin 1 → 𝔐.N ↦ π₁ (v 0)) (f₂ := fun v ↦ π₂ (v 0)) (by rm_definability)
    (by rm_definability))
  mul_mem a _ b _ := by simp [toGroup]
  one_mem := by simp [toGroup]
  mul_assoc a _ b _ c _ := by simp [mul_assoc]
  mul_comm a _ b _ := by rw [mul_comm]
  one_mul a ha := by rw [P.val_code, one_mul]; exact ha
  mul_add a _ b _ c _ := by simp [toGroup, mul_add]
  zero_ne_one h := zero_ne_one (P.code_injective h)

/-- The coded field of a field `A` with a presentation, if addition, negation and multiplication are
definable on codes. Nothing is needed about `a⁻¹`: the axioms of a coded field only say that it
exists. -/
noncomputable def toField [Field A]
    (hadd : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) + P.val (v 1)))
    (hneg : Model.DefinableFn (k := 1) fun v ↦ P.code (-P.val (v 0)))
    (hmul : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) * P.val (v 1))) :
    FieldCode 𝔐 where
  toRingCode := P.toRing hadd hneg hmul
  exists_inv a ha h0 := by
    have h : P.val a ≠ 0 := fun h ↦ h0 (by rw [← show P.code (P.val a) = a from ha, h]; rfl)
    exact ⟨P.code (P.val a)⁻¹, by simp [toRing, toGroup], by simp [toRing, h]⟩

/-- The coded vector space of a vector space `A` with a presentation, if the operations are
definable on codes. The scalars are the elements of a coded field `K`. -/
noncomputable def toVectorSpace {K : FieldCode 𝔐} [AddCommGroup A] [Module K.Elem A]
    (hadd : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) + P.val (v 1)))
    (hneg : Model.DefinableFn (k := 1) fun v ↦ P.code (-P.val (v 0)))
    (hsmul : Model.DefinableFn (k := 2) fun v ↦ P.code (K.ofCode (v 0) • P.val (v 1))) :
    VectorSpaceCode K where
  toAbGroupCode := P.toGroup hadd hneg
  smul a x := P.code (K.ofCode a • P.val x)
  smul_mem_funs := RCA₀.fun_mem (hsmul.comp₂ (g := fun a x ↦ P.code (K.ofCode a • P.val x))
    (f₁ := fun v : Fin 1 → 𝔐.N ↦ π₁ (v 0)) (f₂ := fun v ↦ π₂ (v 0)) (by rm_definability)
    (by rm_definability))
  smul_mem a _ v _ := by simp [toGroup]
  one_smul v hv := by
    rw [AbGroupCode.ofCode_of_mem K.one_mem]
    exact (congrArg P.code (one_smul K.Elem (P.val v))).trans hv
  mul_smul a ha b hb v _ := by
    rw [AbGroupCode.ofCode_of_mem ha, AbGroupCode.ofCode_of_mem hb, P.val_code, ← mul_smul,
      AbGroupCode.ofCode_of_mem (K.mul_mem a ha b hb)]
    rfl
  smul_add a _ v _ w _ := by simp [toGroup, smul_add]
  add_smul a ha b hb v _ := by
    simp only [toGroup, P.val_code]
    rw [AbGroupCode.ofCode_of_mem ha, AbGroupCode.ofCode_of_mem hb, ← add_smul,
      AbGroupCode.ofCode_of_mem (K.add_mem a ha b hb)]
    rfl

variable {P}

/-- The coded group is isomorphic to `A`: a code corresponds to the element it names. -/
noncomputable def groupEquiv [AddCommGroup A]
    (hadd : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) + P.val (v 1)))
    (hneg : Model.DefinableFn (k := 1) fun v ↦ P.code (-P.val (v 0))) :
    (P.toGroup hadd hneg).Elem ≃+ A where
  toFun a := P.val a.code
  invFun a := (P.toGroup hadd hneg).elem (P.code a) (congrArg P.code (P.val_code a))
  left_inv a := AbGroupCode.Elem.ext a.code_mem
  right_inv a := P.val_code a
  map_add' _ _ := P.val_code _

/-- The coded ring is isomorphic to `A`: a code corresponds to the element it names. -/
noncomputable def ringEquiv [CommRing A] [Nontrivial A]
    (hadd : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) + P.val (v 1)))
    (hneg : Model.DefinableFn (k := 1) fun v ↦ P.code (-P.val (v 0)))
    (hmul : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) * P.val (v 1))) :
    (P.toRing hadd hneg hmul).Elem ≃+* A where
  __ := groupEquiv hadd hneg
  map_mul' _ _ := P.val_code _

/-- The coded field is isomorphic to `A`: a code corresponds to the element it names. -/
noncomputable def fieldEquiv [Field A]
    (hadd : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) + P.val (v 1)))
    (hneg : Model.DefinableFn (k := 1) fun v ↦ P.code (-P.val (v 0)))
    (hmul : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) * P.val (v 1))) :
    (P.toField hadd hneg hmul).Elem ≃+* A := ringEquiv hadd hneg hmul

/-- The coded vector space is isomorphic to `A`: a code corresponds to the vector it names. -/
noncomputable def vectorSpaceEquiv {K : FieldCode 𝔐} [AddCommGroup A] [Module K.Elem A]
    (hadd : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) + P.val (v 1)))
    (hneg : Model.DefinableFn (k := 1) fun v ↦ P.code (-P.val (v 0)))
    (hsmul : Model.DefinableFn (k := 2) fun v ↦ P.code (K.ofCode (v 0) • P.val (v 1))) :
    (P.toVectorSpace hadd hneg hsmul).Elem ≃ₗ[K.Elem] A where
  __ := groupEquiv hadd hneg
  map_smul' a v := (P.val_code _).trans (by rw [AbGroupCode.ofCode_code]; rfl)

/-! ### Subsets -/

section Subset

/-- A nonempty subset `{a | p a}` of `A` has a presentation if "`x` names an element of the subset"
is a `Σ⁰₁` condition. The model need not be able to decide this condition. But some function `e` of
the model enumerates the numbers `x` that satisfy it, and in the new presentation, `z` names the
element that `e z` names in `P`. -/
lemma exists_subtype (P : Presentation 𝔐 A) {p : A → Prop} (h : ∃ a, p a)
    (hp : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ p (P.val x)) :
    ∃ Q : Presentation 𝔐 {a // p a},
      Model.DefinableFn (k := 1) fun v ↦ P.code (Q.val (v 0)).1 := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨e, he, hrange⟩ := RCA₀.exists_range_eq_of_sigma01 (Q := fun x ↦ p (P.val x))
    ⟨P.code a, by simpa using ha⟩ hp
  refine ⟨{ val z := ⟨P.val (e z), (hrange _).2 ⟨z, rfl⟩⟩, surjective := ?_, eq_mem := ?_ }, ?_⟩
  · rintro ⟨b, hb⟩
    obtain ⟨z, hz⟩ := (hrange (P.code b)).1 (by simpa using hb)
    exact ⟨z, Subtype.ext (by simp [hz])⟩
  · simp only [Subtype.mk.injEq]
    exact RCA₀.setOf_mem
  · rm_definability

/-- A presentation of the nonempty `Σ⁰₁` subset `{a | p a}` of `A` (`exists_subtype`). Its names are
not those of `P`. The lemmas `definableFn_code_val_subtype` and `definableFn_code_subtype` relate
the two. -/
noncomputable def subtype (P : Presentation 𝔐 A) {p : A → Prop} (h : ∃ a, p a)
    (hp : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ p (P.val x)) : Presentation 𝔐 {a // p a} :=
  (P.exists_subtype h hp).choose

variable {p : A → Prop} {h : ∃ a, p a} {hp : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ p (P.val x)}

/-- The code in `A` of an element of the subset is definable from any of its names in the subset. -/
lemma definableFn_code_val_subtype {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : Model.DefinableFn f) :
    Model.DefinableFn fun v ↦ P.code ((P.subtype h hp).val (f v)).1 :=
  (P.exists_subtype h hp).choose_spec.comp₁ (g := fun x ↦ P.code ((P.subtype h hp).val x).1) hf

/-- If a family of elements of the subset has definable codes in `A`, it has definable codes in the
subset. -/
lemma definableFn_code_subtype {f : (Fin k → 𝔐.N) → {a // p a}}
    (hf : Model.DefinableFn fun v ↦ P.code (f v).1) :
    Model.DefinableFn fun v ↦ (P.subtype h hp).code (f v) := by
  refine definableFn_code _ ((Model.Definable.eq_fn one_pos
    (definableFn_code_val_subtype (h := h) (hp := hp) (.var (k := k + 1) 0))
    (hf.comp_var Fin.succ)).of_iff fun w ↦ ?_)
  exact P.code_injective.eq_iff.trans Subtype.ext_iff.symm

end Subset

/-! ### Rings -/

/-- The operations of the ring `A` are definable on the codes of the presentation `P`. This is what
`Presentation.toRing` needs to turn `A` into a coded ring. -/
structure HasRingOps (P : Presentation 𝔐 A) [CommRing A] : Prop where
  /-- Addition is definable. -/
  add : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) + P.val (v 1))
  /-- Negation is definable. -/
  neg : Model.DefinableFn (k := 1) fun v ↦ P.code (-P.val (v 0))
  /-- Multiplication is definable. -/
  mul : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) * P.val (v 1))

namespace HasRingOps

variable [CommRing A] (hP : P.HasRingOps) {f g : (Fin k → 𝔐.N) → A}
include hP

/-- Sums of definable families of elements are definable. -/
lemma code_add (hf : Model.DefinableFn fun v ↦ P.code (f v))
    (hg : Model.DefinableFn fun v ↦ P.code (g v)) :
    Model.DefinableFn fun v ↦ P.code (f v + g v) := by
  simpa using hP.add.comp₂ (g := fun x y ↦ P.code (P.val x + P.val y)) hf hg

/-- Negatives of definable families of elements are definable. -/
lemma code_neg (hf : Model.DefinableFn fun v ↦ P.code (f v)) :
    Model.DefinableFn fun v ↦ P.code (-f v) := by
  simpa using hP.neg.comp₁ (g := fun x ↦ P.code (-P.val x)) hf

/-- Products of definable families of elements are definable. -/
lemma code_mul (hf : Model.DefinableFn fun v ↦ P.code (f v))
    (hg : Model.DefinableFn fun v ↦ P.code (g v)) :
    Model.DefinableFn fun v ↦ P.code (f v * g v) := by
  simpa using hP.mul.comp₂ (g := fun x y ↦ P.code (P.val x * P.val y)) hf hg

/-- The operations of a quotient ring, given by a surjective homomorphism `π : A → B`, are definable
if those of `A` are. -/
lemma map {B : Type*} [CommRing B] {π : A →+* B} {hπ : Function.Surjective π}
    {h : {p | π (P.val (π₁ p)) = π (P.val (π₂ p))} ∈ 𝔐.sets} :
    (P.map π hπ h).HasRingOps where
  add := by
    have := P.definableFn_code_map (hπ := hπ) (h := h) hP.add
    simp only [map_add] at this
    exact this
  neg := by
    have := P.definableFn_code_map (hπ := hπ) (h := h) hP.neg
    simp only [map_neg] at this
    exact this
  mul := by
    have := P.definableFn_code_map (hπ := hπ) (h := h) hP.mul
    simp only [map_mul] at this
    exact this

end HasRingOps

/-- A nontrivial ring `A` whose operations are definable on codes is isomorphic to a coded ring,
with the same codes. -/
lemma HasRingOps.exists_ringCode [CommRing A] [Nontrivial A] (hP : P.HasRingOps) :
    ∃ (R : RingCode 𝔐) (e : A ≃+* R.Elem), ∀ a, (e a).code = P.code a :=
  ⟨P.toRing hP.add hP.neg hP.mul, (ringEquiv hP.add hP.neg hP.mul).symm, fun _ ↦ rfl⟩

end Presentation

end ReverseMath
