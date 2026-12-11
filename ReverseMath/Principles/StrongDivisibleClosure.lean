module

public import ReverseMath.Algebra.DivisibleClosure
public import ReverseMath.Principles.ACA
import ReverseMath.Algebra.InjectionGroup

/-!
# Strong divisible closures and arithmetical comprehension

[`RCA₀`](##ReverseMath.RCA₀) proves that every countable abelian group `A` has a divisible closure:
a divisible group `D` that contains a copy of `A` and is not larger than necessary
([`Algebra.DivisibleClosure`](##ReverseMath.Algebra.DivisibleClosure)). This does not mean that one
can decide which elements of `D` belong to the copy of `A`. A divisible closure in which this can be
decided is called *strong*. The statement that every countable abelian group has a strong divisible
closure is equivalent over `RCA₀` to arithmetical comprehension ([`ACA`](##ReverseMath.ACA);
[Solomon1998], Theorem 6.21, cited in [Simpson2009], Remark III.6.6).

## Strong divisible closures

A group is *divisible* if its elements can be divided by every `n ≥ 1`. A *divisible closure* of `A`
is an injective homomorphism `h : A → D` to a divisible group `D` such that every `d ≠ 0` in `D` has
a multiple that is not `0` and lies in the image of `h`. The image of `h` is the copy of `A` in `D`.
For example, the inclusion of the integers in the rational numbers is a divisible closure.

The divisible closure `h` is *strong* if its image is a set. In the example it is one, because one
can decide whether a rational number is an integer. In general, one can compute `h a` for one `a`
after the other. If `d` is in the image, it turns up at some point. If not, the search does not end.

## The proof

**`ACA` proves that strong divisible closures exist.** The image of `h` is defined by an
arithmetical formula: there is an `a` with `h a = d`. By `ACA`, such a formula defines a set. So in
`ACA₀` every divisible closure is strong.

**The existence of strong divisible closures proves `ACA`** (the *reversal*). It is enough that the
range of every injective function `f` exists
([`RCA₀.aca_iff_rangeInj`](##ReverseMath.RCA₀.aca_iff_rangeInj)).

1. `RCA₀` constructs from `f` a countable abelian group `A` with elements `a₀, a₁, …` such that `aₖ`
   can be divided by `2` in `A` iff `k` is in the range of `f`
   ([`Algebra.InjectionGroup`](##ReverseMath.Algebra.InjectionGroup)).
2. Let `h : A → D` be a strong divisible closure. Given `k`, search for a `d` in `D` with
   `2 d = h aₖ`. The search ends, because `D` is divisible.
3. Decide whether `d` is in the image of `h`. This is possible because `h` is strong. If `d = h b`,
   then `h (2 b) = h aₖ`, so `2 b = aₖ`, and `k` is in the range of `f`.
4. If `d` is not in the image, `k` is not in the range of `f`. Otherwise there is a `b` in `A` with
   `2 b = aₖ`, and `d' = h b` is another element with `2 d' = h aₖ`. Let `t = d - d'`. Then
   `2 t = 0` and `t ≠ 0`, so `t` is its only multiple other than `0`. Since `h` is a divisible
   closure, some multiple of `t` other than `0` is in the image, and this is `t`. Hence `d = d' + t`
   is in the image as well, a contradiction.

## Main definitions

* `AbGroupCode.IsStrongDivisibleClosure h`: `h` is a strong divisible closure.
* `StrongDivisibleClosure`: every countable abelian group has a strong divisible closure.

## Main results

* `ACA₀.strongDivisibleClosure`: `ACA₀` proves `StrongDivisibleClosure`.
* `RCA₀.rangeInj_of_strongDivisibleClosure`: over `RCA₀`, `StrongDivisibleClosure` proves that the
  range of every injective function exists.
* `RCA₀.strongDivisibleClosure_iff_aca`: over `RCA₀`, `StrongDivisibleClosure` is equivalent to
  `ACA`.
* `aca₀_iff_strongDivisibleClosure`: `ACA₀` is `RCA₀` plus `StrongDivisibleClosure`.

## See also

* [`Principles.DivisibleClosure`](##ReverseMath.Principles.DivisibleClosure): the uniqueness of
  divisible closures is also equivalent to `ACA`.

## References

* [Simpson2009], §III.6
* [Solomon1998]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open AbGroupCode

/-- `h : A → D` is a *strong divisible closure* of `A` ([Simpson2009], Remark III.6.6): a divisible
closure such that `h` is an isomorphism of `A` onto a subgroup of `D`. In second-order arithmetic a
subgroup is by definition a set, so this says that the image of `h` is a set of the model. -/
structure AbGroupCode.IsStrongDivisibleClosure {𝔐 : Model.{u}} [RCA₀ 𝔐] {A D : AbGroupCode 𝔐}
    (h : A.Elem →+ D.Elem) : Prop extends IsDivisibleClosure h where
  /-- The image of `h` is a set of the model. -/
  codeSet_range_mem : codeSet h.range ∈ 𝔐.sets

/-- Every countable abelian group has a strong divisible closure, that is, a divisible closure in
which the copy of the group is a set ([Simpson2009], Remark III.6.6). -/
def StrongDivisibleClosure (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ A : AbGroupCode 𝔐, ∃ (D : AbGroupCode 𝔐) (h : A.Elem →+ D.Elem), IsStrongDivisibleClosure h

variable {𝔐 : Model.{u}}

/-- **`ACA₀` proves that every countable abelian group has a strong divisible closure.** Every
divisible closure `h : A → D` is strong, because its image is defined by an arithmetical formula:
there is an `a` with `h a = d`. -/
theorem ACA₀.strongDivisibleClosure [ACA₀ 𝔐] : StrongDivisibleClosure 𝔐 := by
  intro A
  obtain ⟨D, h, hh⟩ := RCA₀.exists_isDivisibleClosure A
  have hc := hh.isCodedHom
  have hrange : 𝔐.DefinablePred .arith fun x ↦ D.ofCode x ∈ h.range := by
    simp only [AddMonoidHom.mem_range, exists_elem]
    rm_definability
  exact ⟨D, h, hh, codeSet_mem (ACA₀.deltaDefinable hrange).1 (ACA₀.deltaDefinable hrange).2⟩

section Reversal

variable [RCA₀ 𝔐]

/-- Let `h : A → D` be a divisible closure, and call `d` in `D` a *half* of `h a` if `d + d = h a`.
The element `a` can be divided by `2` in `A` iff some half of `h a` is in the image of `h`, and iff
all halves of `h a` are.

If `b + b = a`, then `h b` is a half of `h a`. Every other half differs from `h b` by an element `t`
with `t + t = 0`. This `t` is in the image, and so is the other half. Conversely, `h a` has a half,
because `D` is divisible. If all halves are in the image, so is this one. If a half `h b` is in the
image, then `b + b = a`, because `h` is injective. -/
private lemma exists_add_self_eq_iff_mem_range {A D : AbGroupCode 𝔐} {h : A.Elem →+ D.Elem}
    (hh : IsDivisibleClosure h) (a : A.Elem) :
    ((∃ b, b + b = a) ↔ ∃ d, d + d = h a ∧ d ∈ h.range) ∧
      ((∃ b, b + b = a) ↔ ∀ d, d + d = h a → d ∈ h.range) := by
  have h₁ : (∃ b, b + b = a) ↔ ∃ d, d + d = h a ∧ d ∈ h.range := by
    refine ⟨fun ⟨b, hb⟩ ↦ ⟨h b, by rw [← map_add, hb], b, rfl⟩, ?_⟩
    rintro ⟨_, hd, b, rfl⟩
    exact ⟨b, hh.injective (by rw [map_add, hd])⟩
  refine ⟨h₁, fun hb d hd ↦ ?_, fun hd ↦ h₁.2 ?_⟩
  · obtain ⟨d', hd', hmem⟩ := h₁.1 hb
    have ht : d - d' + (d - d') = 0 := by rw [sub_add_sub_comm, hd, hd', _root_.sub_self]
    simpa using h.range.add_mem (hh.mem_range_of_add_self_eq_zero ht) hmem
  · obtain ⟨d, h2⟩ := hh.isDivisible (h a) (1 + 1) (by simp)
    rw [succ_nmul, one_nmul] at h2
    exact ⟨d, h2, hd d h2⟩

/-- **If every countable abelian group has a strong divisible closure, the range of every injective
function exists** ([Solomon1998]; [Simpson2009], Remark III.6.6).

Let `A` be the group of [`InjectionGroup.exists_group`](##ReverseMath.InjectionGroup.exists_group),
in which `aₖ` can be divided by `2` iff `k` is in the range of `f`, and let `g : A → D` be a strong
divisible closure. By `exists_add_self_eq_iff_mem_range`, `k` is in the range of `f` iff some `d`
with `d + d = g aₖ` is in the image of `g`, and iff all such `d` are. The first condition is
`Σ⁰₁` and the second is `Π⁰₁`, because the image is a set. So the range exists by `Δ⁰₁`
comprehension. -/
theorem RCA₀.rangeInj_of_strongDivisibleClosure (h : StrongDivisibleClosure 𝔐) : RangeInj 𝔐 := by
  intro f hf' hf
  obtain ⟨A, a, hac, hrange⟩ := InjectionGroup.exists_group hf' hf
  obtain ⟨D, g, hg⟩ := h A
  have hgc := hg.isCodedHom
  have hgr := hg.codeSet_range_mem
  have hD := D.carrier_mem
  have hhalf (k : 𝔐.N) := exists_add_self_eq_iff_mem_range hg.toIsDivisibleClosure (a k)
  -- the range is `Σ⁰₁`: some half of `g aₖ` is in the image
  have hσ (k : 𝔐.N) : k ∈ Set.range f ↔
      ∃ x, D.ofCode x + D.ofCode x = g (a k) ∧ D.ofCode x ∈ g.range := by
    rw [← hrange, (hhalf k).1, exists_elem]
  -- the range is `Π⁰₁`: all halves of `g aₖ` are in the image
  have hπ (k : 𝔐.N) : k ∈ Set.range f ↔
      ∀ x, D.ofCode x + D.ofCode x = g (a k) → D.ofCode x ∈ g.range := by
    rw [← hrange, (hhalf k).2]
    exact ⟨fun h x ↦ h _, fun h d ↦ by simpa using h d.code⟩
  exact RCA₀.setOf_mem (P := fun k ↦ k ∈ Set.range f)
    (by simp only [hσ]; rm_definability) (by simp only [hπ]; rm_definability)

/-- Over `RCA₀`, the statement that every countable abelian group has a strong divisible closure is
equivalent to arithmetical comprehension ([Solomon1998]; [Simpson2009], Remark III.6.6). -/
theorem RCA₀.strongDivisibleClosure_iff_aca : StrongDivisibleClosure 𝔐 ↔ ACA 𝔐 := by
  refine ⟨fun h ↦ aca_iff_rangeInj.2 (rangeInj_of_strongDivisibleClosure h), fun h ↦ ?_⟩
  have : ACA₀ 𝔐 := (aca₀_iff 𝔐).2 ⟨‹RCA₀ 𝔐›, h⟩
  exact ACA₀.strongDivisibleClosure

end Reversal

/-- `ACA₀` is `RCA₀` plus the statement that every countable abelian group has a strong divisible
closure. -/
theorem aca₀_iff_strongDivisibleClosure (𝔐 : Model.{u}) :
    ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, StrongDivisibleClosure 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.strongDivisibleClosure_iff_aca.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.strongDivisibleClosure_iff_aca.1 h⟩⟩

end ReverseMath
