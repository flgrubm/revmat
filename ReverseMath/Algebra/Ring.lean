module

public import ReverseMath.Algebra.Group
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Prime
import Mathlib.Algebra.Ring.Basic

/-!
# Countable commutative rings and fields

Codes of countable commutative rings ([Simpson2009], Definition III.5.1) and countable fields
([Simpson2009], Definition II.9.1) in a model of [`RCA₀`](##ReverseMath.RCA₀). They extend the codes
of abelian groups ([`Algebra.Group`](##ReverseMath.Algebra.Group)) by a multiplication. The type
`R.Elem` of the elements of a coded ring is a commutative ring in the sense of Mathlib, and for a
coded field it is a field, so tactics such as `ring` and `field_simp` apply.

## Main definitions

* `RingCode 𝔐`: a countable commutative ring with `0 ≠ 1`.
* `FieldCode 𝔐`: a countable field.
* `RingCode.entry R s i`: the `i`-th entry of the finite sequence `s` as an element of `R`.
* `RingCode.IsCoded I`: the ideal `I` is a set of the model.
* `FieldCode.FormallyReal`: `-1` is not a sum of squares ([Simpson2009], Definition IV.4.1).
* `FieldCode.Orderable`: some relation of the model makes the field an ordered field
  ([Simpson2009], Definition IV.4.2).

## Implementation notes

* Ideals, prime ideals and maximal ideals of `R` are Mathlib's notions for the type `R.Elem`; that
  an ideal is a set of the model is stated separately, by `RingCode.IsCoded`. Mathlib calls an ideal
  `M` maximal if `1 ∉ M` and no larger ideal omits `1`, where the larger ideals need not be sets of
  the model. This agrees with [Simpson2009], Definition III.5.3, which speaks only about elements:
  `1 ∉ M`, and every `r ∉ M` has some `s` with `r s - 1 ∈ M`.
* Sums of squares are sums in the sense of the model (`AbGroupCode.sum`), and their length may be
  nonstandard. So `FieldCode.FormallyReal` is not Mathlib's `IsFormallyReal`, which is about sums of
  standard length.

## References

* [Simpson2009], §§II.9, III.5, IV.4
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

/-- A countable commutative ring in the model `𝔐` ([Simpson2009], Definition III.5.1): a countable
abelian group with a multiplication and an element `1 ≠ 0` that satisfy the axioms of commutative
rings on the carrier. -/
structure RingCode (𝔐 : Model.{u}) [RCA₀ 𝔐] extends AbGroupCode 𝔐 where
  /-- Multiplication. -/
  mul : 𝔐.N → 𝔐.N → 𝔐.N
  /-- The unit. -/
  one : 𝔐.N
  /-- Multiplication is a function of the model. -/
  mul_mem_funs : (fun p ↦ mul (π₁ p) (π₂ p)) ∈ 𝔐.funs
  /-- The carrier is closed under `·`. -/
  mul_mem : ∀ a ∈ carrier, ∀ b ∈ carrier, mul a b ∈ carrier
  /-- `1` is in the carrier. -/
  one_mem : one ∈ carrier
  /-- `(a b) c = a (b c)`. -/
  mul_assoc : ∀ a ∈ carrier, ∀ b ∈ carrier, ∀ c ∈ carrier, mul (mul a b) c = mul a (mul b c)
  /-- `a b = b a`. -/
  mul_comm : ∀ a ∈ carrier, ∀ b ∈ carrier, mul a b = mul b a
  /-- `1 a = a`. -/
  one_mul : ∀ a ∈ carrier, mul one a = a
  /-- `a (b + c) = a b + a c`. -/
  mul_add : ∀ a ∈ carrier, ∀ b ∈ carrier, ∀ c ∈ carrier,
    mul a (add b c) = add (mul a b) (mul a c)
  /-- `0 ≠ 1`. -/
  zero_ne_one : zero ≠ one

/-- A countable field in the model `𝔐` ([Simpson2009], Definition II.9.1): a countable commutative
ring in which every nonzero element has an inverse. -/
structure FieldCode (𝔐 : Model.{u}) [RCA₀ 𝔐] extends RingCode 𝔐 where
  /-- Nonzero elements are invertible. -/
  exists_inv : ∀ a ∈ carrier, a ≠ zero → ∃ b ∈ carrier, mul a b = one

namespace RingCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- The elements of the ring `R`, as a type (`AbGroupCode.Elem`). -/
abbrev Elem (R : RingCode 𝔐) : Type u := R.toAbGroupCode.Elem

variable {R : RingCode 𝔐}

noncomputable instance : One R.Elem := ⟨R.elem R.one R.one_mem⟩
noncomputable instance : Mul R.Elem := ⟨fun a b ↦ R.elem (R.mul a.code b.code)
  (R.mul_mem _ a.code_mem _ b.code_mem)⟩

/-- The code of `1`. -/
lemma code_one : (1 : R.Elem).code = R.one := rfl
/-- The code of `a b`. -/
lemma code_mul (a b : R.Elem) : (a * b).code = R.mul a.code b.code := rfl

private lemma elem_mul_comm (a b : R.Elem) : a * b = b * a :=
  AbGroupCode.Elem.ext (R.mul_comm _ a.code_mem _ b.code_mem)

private lemma elem_mul_add (a b c : R.Elem) : a * (b + c) = a * b + a * c :=
  AbGroupCode.Elem.ext (R.mul_add _ a.code_mem _ b.code_mem _ c.code_mem)

private lemma elem_mul_zero (a : R.Elem) : a * 0 = 0 := by
  have h := elem_mul_add a 0 0
  rw [_root_.add_zero] at h
  simpa using h

private lemma elem_one_mul (a : R.Elem) : 1 * a = a :=
  AbGroupCode.Elem.ext (R.one_mul _ a.code_mem)

/-- The elements of a coded ring form a commutative ring. -/
noncomputable instance instCommRing : CommRing R.Elem where
  __ := AbGroupCode.instAddCommGroup
  mul_assoc a b c := AbGroupCode.Elem.ext (R.mul_assoc _ a.code_mem _ b.code_mem _ c.code_mem)
  mul_comm := by exact elem_mul_comm
  one_mul := by exact elem_one_mul
  mul_one a := by rw [elem_mul_comm, elem_one_mul]
  left_distrib := by exact elem_mul_add
  right_distrib a b c := by
    rw [elem_mul_comm, elem_mul_add, elem_mul_comm c a, elem_mul_comm c b]
  zero_mul a := by rw [elem_mul_comm, elem_mul_zero]
  mul_zero := by exact elem_mul_zero

/-- A coded ring has `0 ≠ 1`. -/
instance : Nontrivial R.Elem := ⟨0, 1, fun h ↦ R.zero_ne_one (congrArg AbGroupCode.Elem.code h)⟩

/-- The ideal `I` is a set of the model: the codes of its elements form one. Ideals of `R` are
Mathlib's and may contain `1`, which [Simpson2009], Definition III.5.2 excludes; prime and maximal
ideals do not contain it. -/
def IsCoded (I : Ideal R.Elem) : Prop := {x | ∃ a ∈ I, a.code = x} ∈ 𝔐.sets

end RingCode

section Definability

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {R : RingCode 𝔐} {k : ℕ}

namespace Model

/-- The multiplication of a ring code is definable. -/
@[rm_definability] lemma DefinableFn.ringMul {f g : (Fin k → 𝔐.N) → 𝔐.N} (hf : DefinableFn f)
    (hg : DefinableFn g) : DefinableFn fun v ↦ R.mul (f v) (g v) :=
  (DefinableFn.of_pair_mem_funs R.mul_mem_funs).comp₂ (g := R.mul) hf hg

/-- The code of `a b` is definable from those of `a` and `b`. -/
@[rm_definability] lemma DefinableFn.code_mul {f g : (Fin k → 𝔐.N) → R.Elem}
    (hf : DefinableFn fun v ↦ (f v).code) (hg : DefinableFn fun v ↦ (g v).code) :
    DefinableFn fun v ↦ (f v * g v).code := ringMul hf hg

/-- Membership in an ideal that is a set of the model is `Δ⁰₁`, so it may occur in every class of
formulas that contains the `Δ⁰₁` ones. -/
lemma Definable.mem_ideal {I : Ideal R.Elem} (hI : RingCode.IsCoded I) {c : FormulaClass}
    (hc : c.ContainsDelta01) {f : (Fin k → 𝔐.N) → R.Elem} (hf : DefinableFn fun v ↦ (f v).code) :
    𝔐.Definable c fun v ↦ f v ∈ I :=
  (Definable.mem_fn (X := {x | ∃ a ∈ I, a.code = x}) hI hc hf).of_iff fun _ ↦
    ⟨fun ⟨_, ha, h⟩ ↦ AbGroupCode.Elem.ext h ▸ ha, fun h ↦ ⟨_, h, rfl⟩⟩

end Model

end Definability

namespace RingCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {R : RingCode 𝔐} {f : 𝔐.N → R.Elem}

/-- `a · ∑ f i = ∑ a · f i`. -/
lemma mul_sum (a : R.Elem) (n : 𝔐.N)
    (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code := by rm_definability) :
    a * R.sum f n = R.sum (fun i ↦ a * f i) n := by
  refine RCA₀.induction (P := fun n ↦ a * R.sum f n = R.sum (fun i ↦ a * f i) n)
    (by rw [AbGroupCode.sum_zero, AbGroupCode.sum_zero, mul_zero]) (fun i ih ↦ ?_) n
  rw [AbGroupCode.sum_succ, AbGroupCode.sum_succ, _root_.mul_add, ih]

/-- `(∑ f i) · a = ∑ f i · a`. -/
lemma sum_mul (a : R.Elem) (n : 𝔐.N)
    (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code := by rm_definability) :
    R.sum f n * a = R.sum (fun i ↦ f i * a) n := by
  rw [_root_.mul_comm, mul_sum]
  exact AbGroupCode.sum_congr fun i _ ↦ _root_.mul_comm _ _

/-! ### Finite sequences of elements -/

section Entry

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {R : RingCode 𝔐}

/-- The entry with index `i` of the finite sequence `s`, read as an element of `R`; it is `0` from
the end of `s` on. A formula can thus speak about all families of elements that are `0` from some
number on by quantifying over numbers `s`, without quantifying over functions. -/
noncomputable def entry (R : RingCode 𝔐) (s i : 𝔐.N) : R.Elem :=
  R.ofCode (if i < lh s then znth s i else R.zero)

/-- The entry of a finite sequence is definable from the sequence and the index. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_entry {k : ℕ}
    {f g : (Fin k → 𝔐.N) → 𝔐.N} (hf : Model.DefinableFn f) (hg : Model.DefinableFn g) :
    Model.DefinableFn fun v ↦ (R.entry (f v) (g v)).code := by
  unfold entry
  rm_definability

/-- Entries beyond the length are `0`. -/
lemma entry_of_le {s i : 𝔐.N} (h : lh s ≤ i) : R.entry s i = 0 := by
  rw [entry, ite_eq_right h.not_gt]
  exact AbGroupCode.ofCode_code 0

/-- A family of elements that is `0` from `n` on is listed by a sequence of length `n`. -/
lemma exists_entry_eq {c : 𝔐.N → R.Elem} {n : 𝔐.N} (hn : ∀ i, n ≤ i → c i = 0)
    (hc : Model.DefinableFn (k := 1) fun v ↦ (c (v 0)).code := by rm_definability) :
    ∃ s, lh s = n ∧ R.entry s = c := by
  obtain ⟨s, -, hl, hs⟩ := RCA₀.exists_seq (f := fun i ↦ (c i).code) n
  refine ⟨s, hl, funext fun i ↦ ?_⟩
  rcases lt_or_ge i n with h | h
  · rw [entry, ite_eq_left (hl ▸ h), hs i h, AbGroupCode.ofCode_code]
  · rw [entry_of_le (hl ▸ h), hn i h]

end Entry

end RingCode

namespace FieldCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- The elements of the field `K`, as a type (`AbGroupCode.Elem`). -/
abbrev Elem (K : FieldCode 𝔐) : Type u := K.toAbGroupCode.Elem

variable {K : FieldCode 𝔐}

open Classical in
/-- The inverse in `K`, with `0⁻¹ = 0`. -/
noncomputable instance : Inv K.Elem :=
  ⟨fun a ↦ if h : ∃ b : K.Elem, a * b = 1 then h.choose else 0⟩

private lemma elem_mul_inv (a : K.Elem) (h : a ≠ 0) : a * a⁻¹ = 1 := by
  obtain ⟨b, hb, hab⟩ := K.exists_inv a.code a.code_mem fun h' ↦ h (AbGroupCode.Elem.ext h')
  have h : ∃ b : K.Elem, a * b = 1 := ⟨K.elem b hb, AbGroupCode.Elem.ext hab⟩
  have h' : a⁻¹ = h.choose := dite_eq_left h
  rw [h']
  exact h.choose_spec

private lemma elem_inv_zero : (0 : K.Elem)⁻¹ = 0 := by
  have h : ¬∃ b : K.Elem, 0 * b = 1 := fun ⟨b, hb⟩ ↦ zero_ne_one ((zero_mul b).symm.trans hb)
  exact dite_eq_right h

/-- The elements of a coded field form a field. -/
noncomputable instance instField : Field K.Elem where
  __ := RingCode.instCommRing
  exists_pair_ne := exists_pair_ne _
  mul_inv_cancel := by exact elem_mul_inv
  inv_zero := by exact elem_inv_zero
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

/-- The code of `a⁻¹` is definable from that of `a`: search for an element `b` with `a b = 1`. For
`a = 0`, the inverse is `0`, as everywhere in Mathlib. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_inv {k : ℕ}
    {f : (Fin k → 𝔐.N) → K.Elem} (hf : Model.DefinableFn fun v ↦ (f v).code) :
    Model.DefinableFn fun v ↦ ((f v)⁻¹).code := by
  have h : Model.DefinableFn (k := 1) fun v ↦ ((K.ofCode (v 0))⁻¹).code := by
    have hcar := K.carrier_mem
    have h' : 𝔐.Definable (𝚺⁰ 1) fun w : Fin 2 → 𝔐.N ↦ w 0 ∈ K.carrier ∧
        (K.ofCode (w 1) * K.ofCode (w 0) = 1 ∨ K.ofCode (w 1) = 0 ∧ w 0 = K.zero) := by
      rm_definability
    refine h'.of_iff fun w ↦ ⟨fun ⟨h0, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · change w 0 = ((K.ofCode (w 1))⁻¹).code
      rcases h with h | ⟨h, hz⟩
      · rw [← eq_inv_of_mul_eq_one_right h, AbGroupCode.code_ofCode_of_mem h0]
      · rw [h, hz, inv_zero]
        rfl
    · change w 0 = ((K.ofCode (w 1))⁻¹).code at h
      rw [h, AbGroupCode.ofCode_code]
      refine ⟨AbGroupCode.Elem.code_mem _, (eq_or_ne (K.ofCode (w 1)) 0).symm.imp
        mul_inv_cancel₀ fun h ↦ ⟨h, ?_⟩⟩
      rw [h, inv_zero]
      rfl
  simpa using h.comp₁ (g := fun x ↦ ((K.ofCode x)⁻¹).code) hf

/-- `K` is *formally real*: `-1` is not a sum of squares `c₀² + … + cₙ₋₁²`
([Simpson2009], Definition IV.4.1). The length `n` is any number of the model, and `c` is a function
of the model. -/
def FormallyReal (K : FieldCode 𝔐) : Prop :=
  ¬∃ c : 𝔐.N → K.Elem, (fun i ↦ (c i).code) ∈ 𝔐.funs ∧ ∃ n, K.sum (fun i ↦ c i * c i) n = -1

/-- `K` is *orderable*: a binary relation of the model, coded by a set of pairs, makes it an ordered
field ([Simpson2009], Definition IV.4.2). -/
def Orderable (K : FieldCode 𝔐) : Prop :=
  ∃ _ : LinearOrder K.Elem, IsStrictOrderedRing K.Elem ∧
    {p | ∃ a b : K.Elem, a < b ∧ p = ⟪a.code, b.code⟫} ∈ 𝔐.sets

end FieldCode

end ReverseMath
