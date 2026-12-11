module

public import ReverseMath.Algebra.Presentation
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Functions of finite support

The free module with generators `x₀, x₁, …` over a countable ring `R`, in a model of
[`RCA₀`](##ReverseMath.RCA₀). Groups and vector spaces given by generators and relations are
quotients of it: abelian groups for the ring of integers, vector spaces for a field.

An element of the free module is a linear combination `∑ a i · xᵢ` with finitely many coefficients
`a i ≠ 0`. It is given by its coefficients: a function `a` of the model from numbers to `R` that is
`0` from some number on. Such a function has many names, the finite sequences that list its values
up to some point where only `0` follows. For example, `⟨2, 5⟩` and `⟨2, 5, 0⟩` both name
`2 x₀ + 5 x₁`. Two sequences can be compared entry by entry, so these names form a presentation
([`Algebra.Presentation`](##ReverseMath.Algebra.Presentation)).

"Finite" is meant in the sense of the model: the number from which on `a` is `0` may be nonstandard.
So a nonstandard model has more of these functions than Mathlib's finitely supported ones.

## Main definitions

* `RingCode.finSupp R`: the module of functions of finite support.
* `RingCode.finSuppPres R`: its presentation by finite sequences.
* `RingCode.gen R n`: the generator `xₙ`.
* `RingCode.bound a`: a number from which on `a` is `0`.

## Main results

* `Model.DefinableFn.code_finSupp`: a family of functions of finite support has definable codes if
  their values are definable and they have a definable bound.

## See also

* [`Principles.Torsion`](##ReverseMath.Principles.Torsion),
  [`Principles.Basis`](##ReverseMath.Principles.Basis): a group and a vector space given by
  generators and relations.
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

namespace RingCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- The functions of the model from numbers to the ring `R` that are `0` from some number on. In the
sense of the model, they form the free `R`-module on countably many generators: `a` stands for the
linear combination `∑ a i · xᵢ`. -/
def finSupp (R : RingCode 𝔐) : Submodule R.Elem (𝔐.N → R.Elem) where
  carrier := {c | Model.DefinableFn (k := 1) (fun v ↦ (c (v 0)).code) ∧ ∃ n, ∀ i, n ≤ i → c i = 0}
  zero_mem' := ⟨by simp only [Pi.zero_apply]; rm_definability, 0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro a b ⟨ha, n, hn⟩ ⟨hb, m, hm⟩
    refine ⟨by simp only [Pi.add_apply]; rm_definability, max n m, fun i hi ↦ ?_⟩
    simp [hn i ((le_max_left _ _).trans hi), hm i ((le_max_right _ _).trans hi)]
  smul_mem' := by
    rintro r a ⟨ha, n, hn⟩
    refine ⟨by simp only [Pi.smul_apply, smul_eq_mul]; rm_definability, n, fun i hi ↦ ?_⟩
    simp [hn i hi]

variable {R : RingCode 𝔐}

/-- The entries of a finite sequence form a function of finite support. -/
lemma entry_mem_finSupp (s : 𝔐.N) : R.entry s ∈ R.finSupp :=
  ⟨by rm_definability, lh s, fun _ ↦ entry_of_le⟩

/-- The presentation of the functions of finite support by finite sequences: a sequence `s` names
the function that lists its entries, followed by `0`. Equality is decidable, because two such
functions are equal iff they agree at the finitely many indices below the two lengths. -/
noncomputable def finSuppPres (R : RingCode 𝔐) : Presentation 𝔐 R.finSupp where
  val s := ⟨R.entry s, entry_mem_finSupp s⟩
  surjective := by
    rintro ⟨c, hc, n, hn⟩
    obtain ⟨s, -, hs⟩ := exists_entry_eq hn
    exact ⟨s, Subtype.ext hs⟩
  eq_mem := by
    have h (p : 𝔐.N) :
        (⟨_, entry_mem_finSupp (π₁ p)⟩ : R.finSupp) = ⟨_, entry_mem_finSupp (π₂ p)⟩ ↔
          ∀ i < lh (π₁ p) + lh (π₂ p), R.entry (π₁ p) i = R.entry (π₂ p) i := by
      refine ⟨fun h i _ ↦ congrFun (congrArg Subtype.val h) i,
        fun h ↦ Subtype.ext (funext fun i ↦ ?_)⟩
      change R.entry (π₁ p) i = R.entry (π₂ p) i
      rcases lt_or_ge i (lh (π₁ p) + lh (π₂ p)) with hi | hi
      · exact h i hi
      · rw [entry_of_le ((le_add_right le_rfl).trans hi),
          entry_of_le ((le_add_left le_rfl).trans hi)]
    simp only [h]
    exact RCA₀.setOf_mem

/-- The function named by `s` has the entries of `s` as its values. -/
lemma finSuppPres_val_apply (s i : 𝔐.N) : (R.finSuppPres.val s).1 i = R.entry s i := rfl

/-- The *bound* of a function of finite support, a number from which on it is `0`: the length of the
sequence that is its code. -/
noncomputable def bound (a : R.finSupp) : 𝔐.N := lh (R.finSuppPres.code a)

/-- A function of finite support is `0` from its bound on. -/
lemma apply_of_bound_le {a : R.finSupp} {i : 𝔐.N} (h : bound a ≤ i) : a.1 i = 0 := by
  rw [← R.finSuppPres.val_code a]
  exact entry_of_le h

/-- If a function of finite support is not `0` at `i`, then `i` is below its bound. -/
lemma lt_bound {a : R.finSupp} {i : 𝔐.N} (h : a.1 i ≠ 0) : i < bound a :=
  not_le.1 fun h' ↦ h (apply_of_bound_le h')

end RingCode

namespace Model

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {R : RingCode 𝔐} {k : ℕ}

/-- The bound of a function of finite support is definable from its code. -/
@[rm_definability] lemma DefinableFn.finSupp_bound {f : (Fin k → 𝔐.N) → R.finSupp}
    (hf : DefinableFn fun v ↦ R.finSuppPres.code (f v)) :
    DefinableFn fun v ↦ RingCode.bound (f v) := .lh hf

/-- The value of a function of finite support is definable from its code and the argument. -/
@[rm_definability] lemma DefinableFn.code_finSupp_apply {f : (Fin k → 𝔐.N) → R.finSupp}
    {g : (Fin k → 𝔐.N) → 𝔐.N} (hf : DefinableFn fun v ↦ R.finSuppPres.code (f v))
    (hg : DefinableFn g) : DefinableFn fun v ↦ ((f v).1 (g v)).code := by
  have h (v : Fin k → 𝔐.N) : (f v).1 (g v) = R.entry (R.finSuppPres.code (f v)) (g v) := by
    rw [← RingCode.finSuppPres_val_apply, R.finSuppPres.val_code]
  simp only [h]
  exact .code_entry hf hg

/-- The codes of a family of functions of finite support are definable if their values are definable
and they have a definable bound `b`. The bound makes it decidable whether a sequence names a given
function of the family: only finitely many values have to be compared. -/
lemma DefinableFn.code_finSupp {f : (Fin k → 𝔐.N) → R.finSupp} {b : (Fin k → 𝔐.N) → 𝔐.N}
    (hf : DefinableFn fun w : Fin (k + 1) → 𝔐.N ↦ ((f fun i ↦ w i.succ).1 (w 0)).code)
    (hb : DefinableFn b) (hfb : ∀ v i, b v ≤ i → (f v).1 i = 0) :
    DefinableFn fun v ↦ R.finSuppPres.code (f v) := by
  refine R.finSuppPres.definableFn_code ?_
  have h : 𝔐.Definable (𝚺⁰ 1) fun w : Fin (k + 1) → 𝔐.N ↦
      ∀ i < Arithmetic.lh (w 0) + b (fun i ↦ w i.succ),
        R.entry (w 0) i = (f fun i ↦ w i.succ).1 i := by
    refine .of_family (DefinableFamily.ball_fn (P' := fun _ i w ↦
      R.entry (w 0) i = (f fun i ↦ w i.succ).1 i) one_pos
      (.add (.lh (.var 0)) (hb.comp_var Fin.succ))
      (Definable.elem_eq one_pos (by rm_definability) ?_).to_family)
    exact hf.comp_var (0 :> fun i ↦ i.succ.succ)
  refine h.of_iff fun w ↦ ⟨fun h ↦ Subtype.ext (funext fun i ↦ ?_), fun h i _ ↦ ?_⟩
  · rcases lt_or_ge i (Arithmetic.lh (w 0) + b fun i ↦ w i.succ) with hi | hi
    · exact h i hi
    · rw [hfb _ i ((le_add_left le_rfl).trans hi)]
      exact RingCode.entry_of_le ((le_add_right le_rfl).trans hi)
  · rw [← h]
    rfl

end Model

namespace RingCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {R : RingCode 𝔐} {k : ℕ}

/-- The code of the sum `a + b` is definable from those of `a` and `b`. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_finSupp_add
    {f g : (Fin k → 𝔐.N) → R.finSupp} (hf : Model.DefinableFn fun v ↦ R.finSuppPres.code (f v))
    (hg : Model.DefinableFn fun v ↦ R.finSuppPres.code (g v)) :
    Model.DefinableFn fun v ↦ R.finSuppPres.code (f v + g v) := by
  refine .code_finSupp (b := fun v ↦ bound (f v) + bound (g v)) ?_ (by rm_definability)
    fun v i hi ↦ ?_
  · exact .code_add (.code_finSupp_apply (hf.comp_var Fin.succ) (.var 0))
      (.code_finSupp_apply (hg.comp_var Fin.succ) (.var 0))
  · simp [apply_of_bound_le ((le_add_right le_rfl).trans hi),
      apply_of_bound_le ((le_add_left le_rfl).trans hi)]

/-- The code of the multiple `r a` is definable from those of `r` and `a`. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_finSupp_smul
    {a : (Fin k → 𝔐.N) → R.Elem} {f : (Fin k → 𝔐.N) → R.finSupp}
    (ha : Model.DefinableFn fun v ↦ (a v).code)
    (hf : Model.DefinableFn fun v ↦ R.finSuppPres.code (f v)) :
    Model.DefinableFn fun v ↦ R.finSuppPres.code (a v • f v) := by
  refine .code_finSupp (b := fun v ↦ bound (f v)) ?_ (by rm_definability) fun v i hi ↦ ?_
  · exact .code_mul (ha.comp_var Fin.succ) (.code_finSupp_apply (hf.comp_var Fin.succ) (.var 0))
  · simp [apply_of_bound_le hi]

/-- The code of `-a` is definable from that of `a`. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_finSupp_neg
    {f : (Fin k → 𝔐.N) → R.finSupp} (hf : Model.DefinableFn fun v ↦ R.finSuppPres.code (f v)) :
    Model.DefinableFn fun v ↦ R.finSuppPres.code (-f v) := by
  refine .code_finSupp (b := fun v ↦ bound (f v)) ?_ (by rm_definability) fun v i hi ↦ ?_
  · exact .code_neg (.code_finSupp_apply (hf.comp_var Fin.succ) (.var 0))
  · simp [apply_of_bound_le hi]

open Classical in
/-- The generator `xₙ`: the function that is `1` at `n` and `0` elsewhere. -/
noncomputable def gen (R : RingCode 𝔐) (n : 𝔐.N) : R.finSupp :=
  ⟨fun i ↦ if i = n then 1 else 0, by
    have h (i : 𝔐.N) : (if i = n then (1 : R.Elem) else 0).code =
        if i = n then R.one else R.zero := by split_ifs <;> rfl
    simp only [h]
    rm_definability, n + 1, fun i hi ↦ ite_eq_right (succ_le_iff_lt.1 hi).ne'⟩

/-- The generator `xₙ` is `1` at `n`. -/
@[simp] lemma gen_self (n : 𝔐.N) : (R.gen n).1 n = 1 := ite_eq_left rfl

/-- The generator `xₙ` is `0` at every `i ≠ n`. -/
lemma gen_of_ne {n i : 𝔐.N} (h : i ≠ n) : (R.gen n).1 i = 0 := ite_eq_right h

/-- The code of the generator `xₙ` is definable from `n`. -/
@[rm_definability] lemma _root_.ReverseMath.Model.DefinableFn.code_gen {f : (Fin k → 𝔐.N) → 𝔐.N}
    (hf : Model.DefinableFn f) : Model.DefinableFn fun v ↦ R.finSuppPres.code (R.gen (f v)) := by
  classical
  refine .code_finSupp (b := fun v ↦ f v + 1) ?_ (by rm_definability) fun v i hi ↦
    gen_of_ne (succ_le_iff_lt.1 hi).ne'
  have hf' : Model.DefinableFn fun w : Fin (k + 1) → 𝔐.N ↦ f fun i ↦ w i.succ :=
    hf.comp_var Fin.succ
  have h (w : Fin (k + 1) → 𝔐.N) : ((R.gen (f fun i ↦ w i.succ)).1 (w 0)).code =
      if w 0 = f (fun i ↦ w i.succ) then R.one else R.zero := by
    change (if _ then _ else _ : R.Elem).code = _
    split_ifs <;> rfl
  simp only [h]
  exact .ite ⟨.eq_fn one_pos (.var 0) hf', .eq_fn one_pos (.var 0) hf'⟩ (.const _) (.const _)

end RingCode

end ReverseMath
