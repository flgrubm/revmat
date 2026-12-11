module

public import ReverseMath.RCA0.Functions
public import ReverseMath.RCA0.Finite
public import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
# Countable abelian groups

A model `𝔐` of [`RCA₀`](##ReverseMath.RCA₀) has only numbers and sets of numbers, so a countable
group must be coded by them. Its elements are numbers, the *codes* of the elements, and its
operations are functions of the model ([Simpson2009], Definition III.6.1). For example, the group of
integers can be coded with `2n` as the code of `n` and `2n + 1` as the code of `-(n + 1)`.

Calculating with codes is awkward in Lean, because every step needs a proof that the numbers are
codes of elements. The type `G.Elem` of the elements of `G` contains these proofs. It is an abelian
group in the sense of Mathlib, so Mathlib's lemmas and tactics such as `abel` apply to it.

The file also defines sums `f 0 + … + f (n - 1)`, where the length `n` is any number of the model.
These are not the finite sums of Mathlib, whose length is a natural number: a nonstandard model has
numbers greater than every natural number. Instead, the model itself has a finite sequence, coded by
one of its numbers, that lists the partial sums.

## Main definitions

* `AbGroupCode 𝔐`: a countable abelian group in the model `𝔐`.
* `AbGroupCode.Elem G`: the type of elements of `G`, an abelian group.
* `AbGroupCode.Elem.code a`: the number that codes the element `a`. Conversely, `G.elem x h` is the
  element with code `x`, where `h` proves that there is one; `G.ofCode x` needs no proof and is `0`
  if there is none.
* `AbGroupCode.sum G f n`: the sum `f 0 + … + f (n - 1)`.
* `AbGroupCode.nmul G n a`: the multiple `n a`, the sum of `n` terms `a`.

## Main results

* `AbGroupCode.sum_zero`, `sum_succ`: the recursion that determines the sum.
* `AbGroupCode.sum_add`, `map_sum`, `sum_comm`, `sum_eq_single`: calculating with sums, by `Σ⁰₁`
  induction on the number of terms.
* `Model.DefinableFn.code_sum`: sums of definable families are definable.

## Implementation notes

* The operations of a code are functions on all numbers. Their values outside the carrier are never
  used.
* A family `f` of elements is called definable if `fun x ↦ (f x).code` is a definable function
  ([`Model.DefinableFn`](##ReverseMath.Model.DefinableFn)). The lemmas about sums assume this,
  because induction in `RCA₀` applies only to definable properties. The tactic
  [`rm_definability`](##ReverseMath.Meta.Definability) proves the assumption, so it is rarely
  visible.

## References

* [Simpson2009], §III.6
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

/-- A countable abelian group in the model `𝔐` ([Simpson2009], Definition III.6.1): a set `A` of
numbers, the codes of the elements, with operations `+` and `-` and an element `0` that satisfy the
axioms on `A`. The operations are functions of the model on all numbers; only their values on `A`
are used. -/
structure AbGroupCode (𝔐 : Model.{u}) [RCA₀ 𝔐] where
  /-- The set `A` of elements. -/
  carrier : Set 𝔐.N
  /-- Addition. -/
  add : 𝔐.N → 𝔐.N → 𝔐.N
  /-- The inverse. -/
  neg : 𝔐.N → 𝔐.N
  /-- The neutral element. -/
  zero : 𝔐.N
  /-- `A` is a set of the model. -/
  carrier_mem : carrier ∈ 𝔐.sets
  /-- Addition is a function of the model. -/
  add_mem_funs : (fun p ↦ add (π₁ p) (π₂ p)) ∈ 𝔐.funs
  /-- The inverse is a function of the model. -/
  neg_mem_funs : neg ∈ 𝔐.funs
  /-- `A` is closed under `+`. -/
  add_mem : ∀ a ∈ carrier, ∀ b ∈ carrier, add a b ∈ carrier
  /-- `A` is closed under `-`. -/
  neg_mem : ∀ a ∈ carrier, neg a ∈ carrier
  /-- `0 ∈ A`. -/
  zero_mem : zero ∈ carrier
  /-- `(a + b) + c = a + (b + c)`. -/
  add_assoc : ∀ a ∈ carrier, ∀ b ∈ carrier, ∀ c ∈ carrier, add (add a b) c = add a (add b c)
  /-- `a + b = b + a`. -/
  add_comm : ∀ a ∈ carrier, ∀ b ∈ carrier, add a b = add b a
  /-- `0 + a = a`. -/
  zero_add : ∀ a ∈ carrier, add zero a = a
  /-- `-a + a = 0`. -/
  neg_add_cancel : ∀ a ∈ carrier, add (neg a) a = zero

namespace AbGroupCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- The elements of the group `G`, as a type. An element is a number together with a proof that it
is in the carrier of `G`. -/
def Elem (G : AbGroupCode 𝔐) : Type u := G.carrier

variable (G : AbGroupCode 𝔐)

/-- The element of the group with code `x`. -/
def elem (x : 𝔐.N) (h : x ∈ G.carrier) : G.Elem := ⟨x, h⟩

variable {G}

/-- The number that codes an element of a group. -/
def Elem.code (a : G.Elem) : 𝔐.N := Subtype.val a

/-- The code of an element is in the carrier. -/
lemma Elem.code_mem (a : G.Elem) : a.code ∈ G.carrier := Subtype.property a

/-- Elements with the same code are equal. -/
@[ext (iff := false)] lemma Elem.ext {a b : G.Elem} (h : a.code = b.code) : a = b := Subtype.ext h

/-- Elements are equal iff their codes are. -/
lemma code_inj {a b : G.Elem} : a.code = b.code ↔ a = b := ⟨Elem.ext, congrArg _⟩

/-- The element with code `x` has code `x`. -/
@[simp] lemma code_elem (x : 𝔐.N) (h : x ∈ G.carrier) : (G.elem x h).code = x := rfl

/-- An element is the element with its code. -/
@[simp] lemma elem_code (a : G.Elem) (h : a.code ∈ G.carrier) : G.elem a.code h = a := rfl

noncomputable instance : Zero G.Elem := ⟨G.elem G.zero G.zero_mem⟩
noncomputable instance : Add G.Elem := ⟨fun a b ↦ G.elem (G.add a.code b.code)
  (G.add_mem _ a.code_mem _ b.code_mem)⟩
noncomputable instance : Neg G.Elem := ⟨fun a ↦ G.elem (G.neg a.code) (G.neg_mem _ a.code_mem)⟩

/-- The code of `0`. -/
lemma code_zero : (0 : G.Elem).code = G.zero := rfl
/-- The code of `a + b`. -/
lemma code_add (a b : G.Elem) : (a + b).code = G.add a.code b.code := rfl
/-- The code of `-a`. -/
lemma code_neg (a : G.Elem) : (-a).code = G.neg a.code := rfl

/-- The elements of a coded abelian group form an abelian group. -/
noncomputable instance instAddCommGroup : AddCommGroup G.Elem where
  add_assoc a b c := Elem.ext (G.add_assoc _ a.code_mem _ b.code_mem _ c.code_mem)
  add_comm a b := Elem.ext (G.add_comm _ a.code_mem _ b.code_mem)
  zero_add a := Elem.ext (G.zero_add _ a.code_mem)
  add_zero a := Elem.ext ((G.add_comm _ a.code_mem _ G.zero_mem).trans (G.zero_add _ a.code_mem))
  neg_add_cancel a := Elem.ext (G.neg_add_cancel _ a.code_mem)
  nsmul := nsmulRec
  zsmul := zsmulRec

end AbGroupCode

open Classical in
/-- The element with code `x`, and `0` if `x` is not the code of an element. -/
noncomputable def AbGroupCode.ofCode {𝔐 : Model.{u}} [RCA₀ 𝔐] (G : AbGroupCode 𝔐) (x : 𝔐.N) :
    G.Elem :=
  if h : x ∈ G.carrier then G.elem x h else 0

namespace AbGroupCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {G : AbGroupCode 𝔐}

/-- `G.ofCode x` is the element with code `x` if there is one. -/
lemma ofCode_of_mem {x : 𝔐.N} (h : x ∈ G.carrier) : G.ofCode x = G.elem x h := dite_eq_left h

/-- `G.ofCode` inverts `code`. -/
@[simp] lemma ofCode_code (a : G.Elem) : G.ofCode a.code = a := ofCode_of_mem a.code_mem

/-- `G.ofCode x` is `0` if `x` is not the code of an element. -/
lemma ofCode_of_notMem {x : 𝔐.N} (h : x ∉ G.carrier) : G.ofCode x = 0 := dite_eq_right h

/-- The code of `G.ofCode x` is `x` if `x` is the code of an element. -/
lemma code_ofCode_of_mem {x : 𝔐.N} (h : x ∈ G.carrier) : (G.ofCode x).code = x := by
  rw [ofCode_of_mem h, code_elem]

end AbGroupCode

/-! ### Definability of the operations -/

section Definability

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {G : AbGroupCode 𝔐} {k : ℕ}

namespace Model

/-- A function of two numbers is definable if its pullback along the pairing is in the model. -/
lemma DefinableFn.of_pair_mem_funs {g : 𝔐.N → 𝔐.N → 𝔐.N}
    (hg : (fun p ↦ g (π₁ p) (π₂ p)) ∈ 𝔐.funs) : DefinableFn (k := 2) fun v ↦ g (v 0) (v 1) := by
  have := (DefinableFn.of_mem_funs hg).comp₁ (g := fun p ↦ g (π₁ p) (π₂ p))
    (f := fun v : Fin 2 → 𝔐.N ↦ ⟪v 0, v 1⟫) (by rm_definability)
  simpa using this

/-- The addition of a group code is definable. -/
@[rm_definability] lemma DefinableFn.groupAdd {f g : (Fin k → 𝔐.N) → 𝔐.N} (hf : DefinableFn f)
    (hg : DefinableFn g) : DefinableFn fun v ↦ G.add (f v) (g v) :=
  (DefinableFn.of_pair_mem_funs G.add_mem_funs).comp₂ (g := G.add) hf hg

/-- The inverse of a group code is definable. -/
@[rm_definability] lemma DefinableFn.groupNeg {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : DefinableFn f) :
    DefinableFn fun v ↦ G.neg (f v) :=
  (DefinableFn.of_mem_funs G.neg_mem_funs).comp₁ (g := G.neg) hf

/-- The code of `G.elem x h` is `x`. -/
@[rm_definability] lemma DefinableFn.code_elem {f : (Fin k → 𝔐.N) → 𝔐.N}
    {h : ∀ v, f v ∈ G.carrier} (hf : DefinableFn f) :
    DefinableFn fun v ↦ (G.elem (f v) (h v)).code := hf

/-- The code of `a + b` is definable from those of `a` and `b`. -/
@[rm_definability] lemma DefinableFn.code_add {f g : (Fin k → 𝔐.N) → G.Elem}
    (hf : DefinableFn fun v ↦ (f v).code) (hg : DefinableFn fun v ↦ (g v).code) :
    DefinableFn fun v ↦ (f v + g v).code := groupAdd hf hg

/-- The code of `-a` is definable from that of `a`. -/
@[rm_definability] lemma DefinableFn.code_neg {f : (Fin k → 𝔐.N) → G.Elem}
    (hf : DefinableFn fun v ↦ (f v).code) : DefinableFn fun v ↦ (-f v).code := groupNeg hf

/-- The code of `a - b` is definable from those of `a` and `b`. -/
@[rm_definability] lemma DefinableFn.code_sub {f g : (Fin k → 𝔐.N) → G.Elem}
    (hf : DefinableFn fun v ↦ (f v).code) (hg : DefinableFn fun v ↦ (g v).code) :
    DefinableFn fun v ↦ (f v - g v).code := by
  simp only [sub_eq_add_neg]
  exact code_add hf (code_neg hg)

/-- The code of `G.ofCode x` is definable. -/
@[rm_definability] lemma DefinableFn.code_ofCode {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : DefinableFn f) :
    DefinableFn fun v ↦ (G.ofCode (f v)).code := by
  classical
  have := G.carrier_mem
  have h (v : Fin k → 𝔐.N) : (G.ofCode (f v)).code = if f v ∈ G.carrier then f v else G.zero := by
    split_ifs with h
    · exact AbGroupCode.code_ofCode_of_mem h
    · rw [AbGroupCode.ofCode_of_notMem h]; rfl
  simp only [h]
  rm_definability

/-- Definitions by cases with a decidable condition are definable. -/
@[rm_definability] lemma DefinableFn.code_ite {P : (Fin k → 𝔐.N) → Prop} [∀ v, Decidable (P v)]
    (hP : 𝔐.DeltaDefinable 1 P) {f g : (Fin k → 𝔐.N) → G.Elem}
    (hf : DefinableFn fun v ↦ (f v).code) (hg : DefinableFn fun v ↦ (g v).code) :
    DefinableFn fun v ↦ (if P v then f v else g v).code := by
  simp only [apply_ite AbGroupCode.Elem.code]
  exact .ite hP hf hg

/-- Equality of definable elements is decidable, as it is equality of their codes. -/
@[rm_definability] lemma Definable.elem_eq {c : FormulaClass} (hc : c.ContainsDelta01)
    {f g : (Fin k → 𝔐.N) → G.Elem} (hf : DefinableFn fun v ↦ (f v).code)
    (hg : DefinableFn fun v ↦ (g v).code) : 𝔐.Definable c fun v ↦ f v = g v :=
  (Definable.eq_fn hc hf hg).of_iff fun _ ↦ AbGroupCode.code_inj

end Model

end Definability

/-! ### Finite sums -/

namespace AbGroupCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- `x` is the code of `f 0 + … + f (n - 1)`: some finite sequence of the model lists the codes of
the partial sums `0`, `f 0`, `f 0 + f 1`, … and ends with `x`. -/
def IsSum (G : AbGroupCode 𝔐) (f : 𝔐.N → G.Elem) (n x : 𝔐.N) : Prop :=
  ∃ s, Seq s ∧ lh s = n + 1 ∧ znth s 0 = G.zero ∧
    (∀ i < n, znth s (i + 1) = G.add (znth s i) (f i).code) ∧ znth s n = x

open Classical in
/-- The sum `f 0 + … + f (n - 1)` of elements of `G`, where `n` is any number of the model: the
element whose code satisfies `AbGroupCode.IsSum`. There is one if `f` is definable, the only case of
interest. If there is none, the value is `0`. -/
noncomputable def sum (G : AbGroupCode 𝔐) (f : 𝔐.N → G.Elem) (n : 𝔐.N) : G.Elem :=
  if h : ∃ x : G.Elem, G.IsSum f n x.code then h.choose else 0

/-- The multiple `n a = a + … + a` of `a`, where `n` is any number of the model
([Simpson2009], Definition III.6.1). -/
noncomputable def nmul (G : AbGroupCode 𝔐) (n : 𝔐.N) (a : G.Elem) : G.Elem := G.sum (fun _ ↦ a) n

variable {G H : AbGroupCode 𝔐} {f g : 𝔐.N → G.Elem}

/-- The value of a sum is unique: two sequences of partial sums agree, by induction. -/
private lemma IsSum.unique {n x y : 𝔐.N} (hx : G.IsSum f n x) (hy : G.IsSum f n y) : x = y := by
  obtain ⟨s, hs, -, hs0, hsS, rfl⟩ := hx
  obtain ⟨t, ht, -, ht0, htS, rfl⟩ := hy
  have h (i : 𝔐.N) : i ≤ n → znth s i = znth t i := by
    refine RCA₀.induction (P := fun i ↦ i ≤ n → znth s i = znth t i) (fun _ ↦ hs0.trans ht0.symm)
      (fun i ih hi ↦ ?_) i
    have hi : i < n := succ_le_iff_lt.1 hi
    rw [hsS i hi, htS i hi, ih hi.le]
  exact h n le_rfl

/-- The sequence of partial sums exists, by primitive recursion. -/
private lemma exists_isSum
    (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code) :
    ∃ S : 𝔐.N → G.Elem, S 0 = 0 ∧ (∀ n, S (n + 1) = S n + f n) ∧ ∀ n, G.IsSum f n (S n).code := by
  obtain ⟨S, hS, hS0, hSS⟩ := RCA₀.primrec G.zero (g := fun n s ↦ G.add s (f n).code)
  have := G.carrier_mem
  have hmem (n : 𝔐.N) : S n ∈ G.carrier := by
    refine RCA₀.induction (P := fun n ↦ S n ∈ G.carrier) (hS0 ▸ G.zero_mem) (fun n ih ↦ ?_) n
    rw [hSS]
    exact G.add_mem _ ih _ (f n).code_mem
  refine ⟨fun n ↦ G.elem (S n) (hmem n), Elem.ext hS0, fun n ↦ Elem.ext (hSS n), fun n ↦ ?_⟩
  obtain ⟨s, hs, hl, hsS⟩ := RCA₀.exists_seq (f := S) (n + 1)
  refine ⟨s, hs, hl, (hsS 0 (by simp)).trans hS0, fun i hi ↦ ?_, hsS n (lt_add_one n)⟩
  rw [hsS _ (by simpa using hi), hsS i (hi.trans (lt_add_one n)), hSS]

/-- The defining property of the sum. -/
private lemma isSum_sum (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code) (n : 𝔐.N) :
    G.IsSum f n (G.sum f n).code := by
  obtain ⟨S, -, -, hS⟩ := exists_isSum hf
  have h : ∃ x : G.Elem, G.IsSum f n x.code := ⟨_, hS n⟩
  rw [sum, dite_eq_left h]
  exact h.choose_spec

/-- The empty sum is `0`. -/
@[simp] lemma sum_zero (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code := by
    rm_definability) : G.sum f 0 = 0 := by
  obtain ⟨S, hS0, -, hS⟩ := exists_isSum hf
  exact (Elem.ext ((isSum_sum hf 0).unique (hS 0))).trans hS0

/-- `f 0 + … + f n = (f 0 + … + f (n - 1)) + f n`. -/
lemma sum_succ (n : 𝔐.N) (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code := by
    rm_definability) : G.sum f (n + 1) = G.sum f n + f n := by
  obtain ⟨S, -, hSS, hS⟩ := exists_isSum hf
  rw [Elem.ext ((isSum_sum hf _).unique (hS _)), Elem.ext ((isSum_sum hf n).unique (hS n)), hSS]

end AbGroupCode

/-- Sums of definable families, with a definable number of terms, are definable. -/
@[rm_definability] lemma Model.DefinableFn.code_sum {𝔐 : Model.{u}} [RCA₀ 𝔐] {G : AbGroupCode 𝔐}
    {k : ℕ} {f : (Fin k → 𝔐.N) → 𝔐.N → G.Elem} {n : (Fin k → 𝔐.N) → 𝔐.N}
    (hf : DefinableFn fun w : Fin (k + 1) → 𝔐.N ↦ (f (fun i ↦ w i.succ) (w 0)).code)
    (hn : DefinableFn n) : DefinableFn fun v ↦ (G.sum (f v) (n v)).code := by
  have hf' (v : Fin k → 𝔐.N) : DefinableFn (k := 1) fun w ↦ (f v (w 0)).code := by
    have := hf.comp (t := fun i (w : Fin 1 → 𝔐.N) ↦ (w 0 :> v) i)
      (Fin.cases (DefinableFn.var 0) fun i ↦ DefinableFn.const (v i))
    simpa using this
  have h : 𝔐.Definable (𝚺⁰ 1) fun w : Fin (k + 1) → 𝔐.N ↦
      G.IsSum (f fun i ↦ w i.succ) (n fun i ↦ w i.succ) (w 0) := by
    have hc : (𝚺⁰ 1 : FormulaClass).ContainsDelta01 := one_pos
    refine Definable.exs one_pos (.and (by rm_definability) (.and ?_ (.and (by rm_definability)
      (.and ?_ ?_))))
    · exact .eq_fn hc (.lh (.var 0)) (.add (hn.comp_var fun i ↦ i.succ.succ) (.const 1))
    · refine .of_family (DefinableFamily.ball_fn (P' := fun _ i w ↦
        Arithmetic.znth (w 0) (i + 1) =
        G.add (Arithmetic.znth (w 0) i) (f (fun j ↦ w j.succ.succ) i).code) one_pos
        (hn.comp_var fun i ↦ i.succ.succ) (Definable.eq_fn hc (by rm_definability) ?_).to_family)
      refine .groupAdd (by rm_definability) ?_
      exact hf.comp_var (n := k + 3) (0 :> fun i ↦ i.succ.succ.succ)
    · exact .eq_fn hc (.znth (.var 0) (hn.comp_var fun i ↦ i.succ.succ)) (.var 1)
  exact h.of_iff fun w ↦ ⟨fun h ↦ h.unique (AbGroupCode.isSum_sum (hf' _) _),
    fun h ↦ by rw [h]; exact AbGroupCode.isSum_sum (hf' _) _⟩

namespace AbGroupCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {G H : AbGroupCode 𝔐} {f g : 𝔐.N → G.Elem}

/-- A sum has the property `P` if `0` has it and adding a term `f i` preserves it. The proof is by
induction on the number of terms, so "`P` holds for the sum of the first `i` terms" must be `Σ⁰₁`
in `i`. -/
lemma sum_induction {P : G.Elem → Prop}
    (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code) (zero : P 0) (n : 𝔐.N)
    (add : ∀ i < n, ∀ a, P a → P (a + f i))
    (hP : 𝔐.DefinablePred (𝚺⁰ 1) fun i ↦ P (G.sum f i)) : P (G.sum f n) := by
  refine RCA₀.induction (P := fun i ↦ i ≤ n → P (G.sum f i)) (fun _ ↦ by rwa [sum_zero])
    (fun i ih hi ↦ ?_) n
    (.imp (Γ := 𝚺) (by rm_definability) hP) le_rfl
  have hi : i < n := succ_le_iff_lt.1 hi
  rw [sum_succ]
  exact add i hi _ (ih hi.le)

/-- Sums with equal terms are equal. -/
lemma sum_congr {n : 𝔐.N} (h : ∀ i < n, f i = g i)
    (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code := by rm_definability)
    (hg : Model.DefinableFn (k := 1) fun v ↦ (g (v 0)).code := by rm_definability) :
    G.sum f n = G.sum g n := by
  refine RCA₀.induction (P := fun i ↦ i ≤ n → G.sum f i = G.sum g i) 
    (fun _ ↦ by rw [sum_zero, sum_zero]) (fun i ih hi ↦ ?_) n (by rm_definability) le_rfl
  have hi : i < n := succ_le_iff_lt.1 hi
  rw [sum_succ, sum_succ, ih hi.le, h i hi]

/-- A homomorphism with a definable action on codes commutes with sums. -/
lemma map_sum (φ : G.Elem →+ H.Elem) (n : 𝔐.N)
    (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code := by rm_definability)
    (hφ : Model.DefinableFn (k := 1) fun v ↦ (φ (f (v 0))).code := by rm_definability)
    (hφs : Model.DefinableFn (k := 1) fun v ↦ (φ (G.sum f (v 0))).code := by rm_definability) :
    φ (G.sum f n) = H.sum (fun i ↦ φ (f i)) n := by
  refine RCA₀.induction (P := fun i ↦ φ (G.sum f i) = H.sum (fun i ↦ φ (f i)) i)
    (by rw [sum_zero, sum_zero, map_zero]) (fun i ih ↦ ?_) n
  rw [sum_succ, sum_succ, map_add, ih]

/-- The sum of sums is the sum of the termwise sums. -/
lemma sum_add (n : 𝔐.N)
    (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code := by rm_definability)
    (hg : Model.DefinableFn (k := 1) fun v ↦ (g (v 0)).code := by rm_definability) :
    G.sum (fun i ↦ f i + g i) n = G.sum f n + G.sum g n := by
  refine RCA₀.induction (P := fun i ↦ G.sum (fun i ↦ f i + g i) i = G.sum f i + G.sum g i)
    (by rw [sum_zero, sum_zero, sum_zero, _root_.add_zero]) (fun i ih ↦ ?_) n
  rw [sum_succ, sum_succ, sum_succ, ih]
  abel

/-- The sum of the negatives is the negative of the sum. -/
lemma sum_neg (n : 𝔐.N)
    (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code := by rm_definability) :
    G.sum (fun i ↦ -f i) n = -G.sum f n := by
  refine RCA₀.induction (P := fun i ↦ G.sum (fun i ↦ -f i) i = -G.sum f i)
    (by rw [sum_zero, sum_zero, neg_zero]) (fun i ih ↦ ?_) n
  rw [sum_succ, sum_succ, ih]
  abel

/-- A sum of zeros is zero. -/
@[simp] lemma sum_const_zero (n : 𝔐.N) : G.sum (fun _ ↦ 0) n = 0 := by
  refine RCA₀.induction (P := fun i ↦ G.sum (fun _ ↦ 0) i = 0)
    sum_zero (fun i ih ↦ ?_) n
  rw [sum_succ, ih, _root_.add_zero]

/-- A sum whose terms vanish is zero. -/
lemma sum_eq_zero {n : 𝔐.N} (h : ∀ i < n, f i = 0)
    (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code := by rm_definability) :
    G.sum f n = 0 :=
  (sum_congr h).trans (sum_const_zero n)

/-- Terms that vanish from `n` on can be left out. -/
lemma sum_of_le {n m : 𝔐.N} (hnm : n ≤ m) (h : ∀ i, n ≤ i → i < m → f i = 0)
    (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code := by rm_definability) :
    G.sum f m = G.sum f n := by
  obtain ⟨d, rfl⟩ := le_iff_exists_add.1 hnm
  refine RCA₀.induction (P := fun i ↦ i ≤ d → G.sum f (n + i) = G.sum f n) (by simp)
    (fun i ih hi ↦ ?_) d (by rm_definability) le_rfl
  have hi : i < d := succ_le_iff_lt.1 hi
  rw [← _root_.add_assoc, sum_succ, ih hi.le, h _ (by simp) (by simpa using hi), _root_.add_zero]

/-- A sum with at most one nonzero term, the one with index `j`. -/
lemma sum_eq_single {n : 𝔐.N} (j : 𝔐.N) (hj : j < n) (h : ∀ i < n, i ≠ j → f i = 0)
    (hf : Model.DefinableFn (k := 1) fun v ↦ (f (v 0)).code := by rm_definability) :
    G.sum f n = f j := by
  rw [sum_of_le (succ_le_iff_lt.2 hj) fun i hi hin ↦ h i hin (succ_le_iff_lt.1 hi).ne',
    sum_succ, sum_eq_zero fun i hi ↦ h i (hi.trans hj) hi.ne, _root_.zero_add]

/-- Double sums can be computed in either order. -/
lemma sum_comm {f : 𝔐.N → 𝔐.N → G.Elem} (n m : 𝔐.N)
    (hf : Model.DefinableFn (k := 2) fun v ↦ (f (v 0) (v 1)).code := by rm_definability) :
    G.sum (fun i ↦ G.sum (f i) m) n = G.sum (fun j ↦ G.sum (fun i ↦ f i j) n) m := by
  refine RCA₀.induction (P := fun n ↦ G.sum (fun i ↦ G.sum (f i) m) n =
    G.sum (fun j ↦ G.sum (fun i ↦ f i j) n) m) ?_ (fun n ih ↦ ?_) n
   
  · rw [sum_zero, sum_eq_zero fun j _ ↦ sum_zero]
  · rw [sum_succ, ih, ← sum_add]
    exact sum_congr fun j _ ↦ (sum_succ n).symm

/-- `0 a = 0`. -/
@[simp] lemma zero_nmul (a : G.Elem) : G.nmul 0 a = 0 := sum_zero

/-- `(n + 1) a = n a + a`. -/
lemma succ_nmul (n : 𝔐.N) (a : G.Elem) : G.nmul (n + 1) a = G.nmul n a + a := sum_succ n

/-- Multiples are definable. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_nmul {k : ℕ}
    {n : (Fin k → 𝔐.N) → 𝔐.N} {f : (Fin k → 𝔐.N) → G.Elem} (hn : Model.DefinableFn n)
    (hf : Model.DefinableFn fun v ↦ (f v).code) :
    Model.DefinableFn fun v ↦ (G.nmul (n v) (f v)).code :=
  .code_sum (hf.comp_var Fin.succ) hn

/-- `(n + m) a = n a + m a`. -/
lemma add_nmul (n m : 𝔐.N) (a : G.Elem) : G.nmul (n + m) a = G.nmul n a + G.nmul m a := by
  refine RCA₀.induction (P := fun m ↦ G.nmul (n + m) a = G.nmul n a + G.nmul m a) (by simp)
    (fun m ih ↦ ?_) m
  rw [← _root_.add_assoc, succ_nmul, succ_nmul, ih, _root_.add_assoc]

/-- `n (a + b) = n a + n b`. -/
lemma nmul_add (n : 𝔐.N) (a b : G.Elem) : G.nmul n (a + b) = G.nmul n a + G.nmul n b :=
  sum_add n

/-- `n (-a) = -(n a)`. -/
lemma nmul_neg (n : 𝔐.N) (a : G.Elem) : G.nmul n (-a) = -G.nmul n a := sum_neg n

/-- `n 0 = 0`. -/
@[simp] lemma nmul_zero (n : 𝔐.N) : G.nmul n 0 = 0 := sum_const_zero n

/-- `1 a = a`. -/
@[simp] lemma one_nmul (a : G.Elem) : G.nmul 1 a = a := by
  simpa using succ_nmul 0 a

/-- `(n m) a = m (n a)`. -/
lemma mul_nmul (n m : 𝔐.N) (a : G.Elem) : G.nmul (n * m) a = G.nmul m (G.nmul n a) := by
  refine RCA₀.induction (P := fun m ↦ G.nmul (n * m) a = G.nmul m (G.nmul n a)) (by simp)
    (fun m ih ↦ ?_) m
  rw [mul_add, mul_one, add_nmul, ih, succ_nmul]

end AbGroupCode

end ReverseMath
