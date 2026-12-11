module

public import ReverseMath.Algebra.Presentation
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Prod
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Homomorphisms, subgroups, quotients and products of countable groups

A model of [`RCA₀`](##ReverseMath.RCA₀) has only numbers and sets of numbers, so a countable abelian
group in it is coded: its elements are given by numbers, their *codes*, which form a set of the
model, and its operations are functions of the model
([`Algebra.Group`](##ReverseMath.Algebra.Group)). This file says when a homomorphism or a subgroup
belongs to the model, and constructs subgroups, quotients and products as coded groups. Theorems
about several groups and the homomorphisms between them need this, for example the uniqueness of
divisible closures ([`Principles.DivisibleClosure`](##ReverseMath.Principles.DivisibleClosure)).

A homomorphism `φ : G → H` in Lean is any homomorphism between the elements of `G` and those of `H`.
The model need not have all of them. For example, in the model whose sets are the computable sets of
natural numbers, only the computable homomorphisms count. So a statement about the homomorphisms of
the model is restricted to those `φ` for which the function that takes the code of `a` to the code
of `φ a` is a function of the model. In the same way, a subgroup belongs to the model only if the
codes of its elements form a set of the model.

## Main definitions

* `AbGroupCode.IsCodedHom φ`: the homomorphism `φ` is in the model.
* `AbGroupCode.codeSet K`: the set of the codes of the elements of the subgroup `K`. The subgroup is
  in the model iff this is a set of the model.
* `AbGroupCode.prod G H`: the product `G × H`.
* `AbGroupCode.prodEquiv G H`: the elements of the product are the pairs of elements.

## Main results

* `AbGroupCode.exists_subgroup`: a subgroup that is a set of the model is a coded group.
* `AbGroupCode.exists_quotient`: the quotient by such a subgroup is a coded group.

## Implementation notes

* An element of the quotient is a class of elements of `G`, and its code is the least number that
  represents the class ([`Algebra.Presentation`](##ReverseMath.Algebra.Presentation)). This works
  because the subgroup is a set of the model, so the model can decide whether two numbers represent
  the same class.

## References

* [Simpson2009], §III.6
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {G H : AbGroupCode 𝔐} {k : ℕ}

namespace AbGroupCode

/-- Some element has the property `P` iff some number `x` is such that `G.ofCode x` has it. This
turns a quantifier over elements into one over numbers. -/
lemma exists_elem {P : G.Elem → Prop} : (∃ a, P a) ↔ ∃ x, P (G.ofCode x) :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨a.code, by simpa using ha⟩, fun ⟨_, hx⟩ ↦ ⟨_, hx⟩⟩

/-! ### Homomorphisms -/

/-- The homomorphism `φ : G → H` is in the model: the function that takes the code of `a` to the
code of `φ a` is a function of the model. -/
def IsCodedHom (φ : G.Elem →+ H.Elem) : Prop := (fun x ↦ (φ (G.ofCode x)).code) ∈ 𝔐.funs

/-- A homomorphism is in the model if its action on codes is definable. -/
lemma IsCodedHom.of_definable {φ : G.Elem →+ H.Elem}
    (h : Model.DefinableFn (k := 1) fun v ↦ (φ (G.ofCode (v 0))).code := by rm_definability) :
    IsCodedHom φ := RCA₀.fun_mem h

/-- If a family of elements is definable, so is the family of their values under a homomorphism of
the model. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_hom {φ : G.Elem →+ H.Elem}
    {f : (Fin k → 𝔐.N) → G.Elem} (hφ : IsCodedHom φ) (hf : Model.DefinableFn fun v ↦ (f v).code) :
    Model.DefinableFn fun v ↦ (φ (f v)).code := by
  simpa using (Model.DefinableFn.of_mem_funs hφ).comp₁
    (g := fun x ↦ (φ (G.ofCode x)).code) hf

/-- A homomorphism of the model commutes with multiples: `φ (n a) = n (φ a)` for every number `n` of
the model, also a nonstandard one. -/
lemma IsCodedHom.map_nmul {φ : G.Elem →+ H.Elem} (hφ : IsCodedHom φ) (n : 𝔐.N) (a : G.Elem) :
    φ (G.nmul n a) = H.nmul n (φ a) :=
  map_sum φ n

/-! ### Subgroups -/

/-- The set of the codes of the elements of a subgroup. "The subgroup `K` is a set of the model"
means that `codeSet K` is one. -/
def codeSet (K : AddSubgroup G.Elem) : Set 𝔐.N := {x | ∃ a ∈ K, a.code = x}

/-- The code of `a` is in `codeSet K` iff `a ∈ K`. -/
@[simp] lemma code_mem_codeSet {K : AddSubgroup G.Elem} {a : G.Elem} :
    a.code ∈ codeSet K ↔ a ∈ K :=
  ⟨fun ⟨_, hb, h⟩ ↦ Elem.ext h ▸ hb, fun h ↦ ⟨a, h, rfl⟩⟩

/-- Membership in a subgroup that is a set of the model is decidable. `rm_definability` uses this
rule only where the namespace `AbGroupCode` is open. -/
@[scoped rm_definability] lemma _root_.ReverseMath.Model.Definable.mem_subgroup {c : FormulaClass}
    {K : AddSubgroup G.Elem} {f : (Fin k → 𝔐.N) → G.Elem} (hK : codeSet K ∈ 𝔐.sets)
    (hc : c.ContainsDelta01) (hf : Model.DefinableFn fun v ↦ (f v).code) :
    𝔐.Definable c fun v ↦ f v ∈ K :=
  (Model.Definable.mem_fn hK hc hf).of_iff fun _ ↦ code_mem_codeSet

/-- A subgroup is a set of the model if membership in it is decidable. -/
lemma codeSet_mem {K : AddSubgroup G.Elem}
    (hσ : 𝔐.DefinablePred (𝚺⁰ 1) (fun x ↦ G.ofCode x ∈ K) := by rm_definability)
    (hπ : 𝔐.DefinablePred (𝚷⁰ 1) (fun x ↦ G.ofCode x ∈ K) := by rm_definability) :
    codeSet K ∈ 𝔐.sets := by
  have := G.carrier_mem
  have h : codeSet K = {x | x ∈ G.carrier ∧ G.ofCode x ∈ K} := by
    ext x
    refine ⟨?_, fun ⟨hx, h⟩ ↦ ⟨_, h, code_ofCode_of_mem hx⟩⟩
    rintro ⟨a, ha, rfl⟩
    exact ⟨a.code_mem, by simpa using ha⟩
  rw [h]
  exact RCA₀.setOf_mem

/-- If a subgroup is a set of the model, it contains the multiples `n a` of its elements `a`, for
every number `n` of the model. -/
lemma nmul_mem {K : AddSubgroup G.Elem} (hK : codeSet K ∈ 𝔐.sets) {a : G.Elem} (ha : a ∈ K)
    (n : 𝔐.N) : G.nmul n a ∈ K :=
  RCA₀.induction (P := fun n ↦ G.nmul n a ∈ K) (by simp)
    (fun n ih ↦ by rw [succ_nmul]; exact K.add_mem ih ha) n

/-- A subgroup `K` of `G` that is a set of the model, as a coded group `S` with the inclusion
`ι : S → G`. The elements of `S` have the same codes as in `G`. -/
lemma exists_subgroup {K : AddSubgroup G.Elem} (hK : codeSet K ∈ 𝔐.sets) :
    ∃ (S : AbGroupCode 𝔐) (ι : S.Elem →+ G.Elem), (∀ a, (ι a).code = a.code) ∧
      ∀ a, (∃ s, ι s = a) ↔ a ∈ K := by
  let S : AbGroupCode 𝔐 :=
    { carrier := codeSet K
      add := G.add
      neg := G.neg
      zero := G.zero
      carrier_mem := hK
      add_mem_funs := G.add_mem_funs
      neg_mem_funs := G.neg_mem_funs
      add_mem := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact ⟨a + b, K.add_mem ha hb, rfl⟩
      neg_mem := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨-a, K.neg_mem ha, rfl⟩
      zero_mem := ⟨0, K.zero_mem, rfl⟩
      add_assoc := by
        rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ _ ⟨c, -, rfl⟩
        exact congrArg Elem.code (_root_.add_assoc a b c)
      add_comm := by
        rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
        exact congrArg Elem.code (_root_.add_comm a b)
      zero_add := by
        rintro _ ⟨a, -, rfl⟩
        exact congrArg Elem.code (_root_.zero_add a)
      neg_add_cancel := by
        rintro _ ⟨a, -, rfl⟩
        exact congrArg Elem.code (_root_.neg_add_cancel a) }
  have hS (s : S.Elem) : s.code ∈ G.carrier := by
    obtain ⟨a, -, h⟩ := s.code_mem
    exact h ▸ a.code_mem
  refine ⟨S, { toFun := fun s ↦ G.elem s.code (hS s), map_zero' := rfl, map_add' := fun _ _ ↦ rfl },
    fun _ ↦ rfl, fun a ↦ ⟨?_, fun ha ↦ ⟨S.elem a.code ⟨a, ha, rfl⟩, rfl⟩⟩⟩
  rintro ⟨s, rfl⟩
  exact code_mem_codeSet.1 s.code_mem

/-! ### Quotients -/

/-- The presentation of a coded group in which every element is named by its code. Numbers that are
not codes of elements name `0`. -/
noncomputable def pres (G : AbGroupCode 𝔐) : Presentation 𝔐 G.Elem where
  val := G.ofCode
  surjective a := ⟨a.code, ofCode_code a⟩
  eq_mem := RCA₀.setOf_mem

/-- The quotient of `G` by a subgroup `K` that is a set of the model, as a coded group `Q` with the
projection `π : G → Q`. The code of an element `q` of `Q` also gives an element of `G` in the class
`q`, namely `G.ofCode q.code`. (If `q.code` is not the code of an element of `G`, this is `0`, and
`q = 0`.) -/
lemma exists_quotient {K : AddSubgroup G.Elem} (hK : codeSet K ∈ 𝔐.sets) :
    ∃ (Q : AbGroupCode 𝔐) (π : G.Elem →+ Q.Elem), IsCodedHom π ∧
      (∀ q, π (G.ofCode q.code) = q) ∧ ∀ a, π a = 0 ↔ a ∈ K := by
  let p := QuotientAddGroup.mk' K
  have hp : Function.Surjective p := QuotientAddGroup.mk'_surjective K
  have hval (x : 𝔐.N) : G.pres.val x = G.ofCode x := rfl
  have hker (a : G.Elem) : p a = 0 ↔ a ∈ K := QuotientAddGroup.eq_zero_iff a
  have hcode {a : G.Elem} : p (G.pres.val a.code) = p a := by rw [hval, ofCode_code]
  let P : Presentation 𝔐 (G.Elem ⧸ K) := G.pres.map p hp <| by
    have h (x : 𝔐.N) : p (G.pres.val (π₁ x)) = p (G.pres.val (π₂ x)) ↔
        G.ofCode (π₁ x) - G.ofCode (π₂ x) ∈ K := by
      rw [hval, hval, ← hker, map_sub, sub_eq_zero]
    simp only [h]
    exact RCA₀.setOf_mem
  -- if a family of elements of `G` is definable, so is the family of their classes
  have hdef {n : ℕ} {f : (Fin n → 𝔐.N) → G.Elem} (hf : Model.DefinableFn fun v ↦ (f v).code) :
      Model.DefinableFn fun v ↦ P.code (p (f v)) :=
    P.definableFn_code_of_val hf fun _ ↦ hcode
  have hadd : Model.DefinableFn (k := 2) fun v ↦ P.code (P.val (v 0) + P.val (v 1)) :=
    hdef (f := fun v ↦ G.ofCode (v 0) + G.ofCode (v 1)) (by rm_definability)
  have hneg : Model.DefinableFn (k := 1) fun v ↦ P.code (-P.val (v 0)) :=
    hdef (f := fun v ↦ -G.ofCode (v 0)) (by rm_definability)
  let e : (P.toGroup hadd hneg).Elem ≃+ _ := Presentation.groupEquiv hadd hneg
  refine ⟨P.toGroup hadd hneg, e.symm.toAddMonoidHom.comp p,
    .of_definable (hdef (f := fun v ↦ G.ofCode (v 0)) (by rm_definability)), fun q ↦ ?_,
    fun a ↦ ?_⟩
  · exact e.symm_apply_eq.2 rfl
  · rw [← hker]
    exact map_eq_zero_iff e.symm e.symm.injective

/-! ### Products -/

/-- The product of two coded groups: the pair `⟪x, y⟫` codes the pair of the elements with codes `x`
and `y`. -/
noncomputable def prod (G H : AbGroupCode 𝔐) : AbGroupCode 𝔐 where
  carrier := {p | π₁ p ∈ G.carrier ∧ π₂ p ∈ H.carrier}
  add p q := ⟪G.add (π₁ p) (π₁ q), H.add (π₂ p) (π₂ q)⟫
  neg p := ⟪G.neg (π₁ p), H.neg (π₂ p)⟫
  zero := ⟪G.zero, H.zero⟫
  carrier_mem := by
    have := G.carrier_mem
    have := H.carrier_mem
    exact RCA₀.setOf_mem
  add_mem_funs := RCA₀.fun_mem
  neg_mem_funs := RCA₀.fun_mem
  add_mem a ha b hb := by simp [G.add_mem _ ha.1 _ hb.1, H.add_mem _ ha.2 _ hb.2]
  neg_mem a ha := by simp [G.neg_mem _ ha.1, H.neg_mem _ ha.2]
  zero_mem := by simp [G.zero_mem, H.zero_mem]
  add_assoc a ha b hb c hc := by
    simp [G.add_assoc _ ha.1 _ hb.1 _ hc.1, H.add_assoc _ ha.2 _ hb.2 _ hc.2]
  add_comm a ha b hb := by rw [G.add_comm _ ha.1 _ hb.1, H.add_comm _ ha.2 _ hb.2]
  zero_add a ha := by simp [G.zero_add _ ha.1, H.zero_add _ ha.2]
  neg_add_cancel a ha := by simp [G.neg_add_cancel _ ha.1, H.neg_add_cancel _ ha.2]

/-- The elements of the product are the pairs of elements. -/
noncomputable def prodEquiv (G H : AbGroupCode 𝔐) : (G.prod H).Elem ≃+ G.Elem × H.Elem where
  toFun p := (G.elem (π₁ p.code) p.code_mem.1, H.elem (π₂ p.code) p.code_mem.2)
  invFun p := (G.prod H).elem ⟪p.1.code, p.2.code⟫ (by
    change π₁ _ ∈ _ ∧ π₂ _ ∈ _
    simp [p.1.code_mem, p.2.code_mem])
  left_inv p := Elem.ext (by simp)
  right_inv p := Prod.ext (Elem.ext (by simp)) (Elem.ext (by simp))
  map_add' p q := Prod.ext (Elem.ext (pi₁_pair _ _)) (Elem.ext (pi₂_pair _ _))

/-- The code of the first component of a definable pair is definable. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_prodEquiv_fst
    {f : (Fin k → 𝔐.N) → (G.prod H).Elem} (hf : Model.DefinableFn fun v ↦ (f v).code) :
    Model.DefinableFn fun v ↦ (prodEquiv G H (f v)).1.code := .pi₁ hf

/-- The code of the second component of a definable pair is definable. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_prodEquiv_snd
    {f : (Fin k → 𝔐.N) → (G.prod H).Elem} (hf : Model.DefinableFn fun v ↦ (f v).code) :
    Model.DefinableFn fun v ↦ (prodEquiv G H (f v)).2.code := .pi₂ hf

/-- The code of the pair of two definable elements is definable. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_prodEquiv_symm
    {f : (Fin k → 𝔐.N) → G.Elem} {g : (Fin k → 𝔐.N) → H.Elem}
    (hf : Model.DefinableFn fun v ↦ (f v).code) (hg : Model.DefinableFn fun v ↦ (g v).code) :
    Model.DefinableFn fun v ↦ ((prodEquiv G H).symm (f v, g v)).code := .pair hf hg

/-- Multiples in the product are computed in each component. -/
lemma prodEquiv_nmul (n : 𝔐.N) (p : (G.prod H).Elem) :
    prodEquiv G H ((G.prod H).nmul n p) =
      (G.nmul n (prodEquiv G H p).1, H.nmul n (prodEquiv G H p).2) := by
  refine RCA₀.induction (P := fun n ↦ prodEquiv G H ((G.prod H).nmul n p) =
    (G.nmul n (prodEquiv G H p).1, H.nmul n (prodEquiv G H p).2)) (by simp; rfl)
    (fun n ih ↦ ?_) n ?_
  · rw [succ_nmul, map_add, ih, succ_nmul, succ_nmul]
    rfl
  · simp only [Prod.ext_iff]
    rm_definability

end AbGroupCode

end ReverseMath
