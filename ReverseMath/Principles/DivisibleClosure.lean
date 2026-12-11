module

public import ReverseMath.Algebra.DivisibleClosure
public import ReverseMath.Principles.ACA
import ReverseMath.Algebra.MaximalSubgroup

/-!
# Uniqueness of divisible closures, injective groups and arithmetical comprehension

Over [`RCA₀`](##ReverseMath.RCA₀), each of the following two theorems about countable abelian groups
is equivalent to arithmetical comprehension ([`ACA`](##ReverseMath.ACA); [Simpson2009], Theorem
III.6.5).

* **Divisible groups are injective.** A group is *divisible* if its elements can be divided by every
  `n ≥ 1`, as in the group of the rational numbers. A group `D` is *injective* if every homomorphism
  from a group `A` to `D` extends to every group `B` that contains `A`.
* **Divisible closures are unique.** A *divisible closure* of `A` is a divisible group that contains
  a copy of `A` and is not larger than necessary: each of its elements other than `0` has a multiple
  that is not `0` and lies in the copy of `A`. Any two divisible closures of `A` are isomorphic, by
  an isomorphism that is the identity on `A`.

`RCA₀` proves that divisible closures exist
([`Algebra.DivisibleClosure`](##ReverseMath.Algebra.DivisibleClosure)). So for divisible closures,
uniqueness is harder than existence: a divisible closure of `A` can be computed from `A`, but an
isomorphism between two divisible closures that is the identity on `A` cannot always be computed
from them. The condition on `A` matters: in the proof below that uniqueness implies `ACA`, the two
divisible closures are the same group `D` with two different embeddings of `A`, so without the
condition the identity of `D` would be an isomorphism between them.

The converse of the first theorem, that every injective group is divisible, is provable in `RCA₀`.

## The proof

The proof goes in a circle: `ACA` proves that divisible groups are injective, this proves that
divisible closures are unique, and this proves `ACA`.

**`ACA` proves that divisible groups are injective.** Let `A` be a subgroup of `B`, let `D` be
divisible and `h : A → D` a homomorphism. To extend `h` to one more element `b` of `B`, let `n b` be
its least multiple in `A` with `n ≥ 1`. The value `d` of `b` has to satisfy `n d = h (n b)`, and
there is such a `d` because `D` is divisible. If no multiple of `b` with `n ≥ 1` is in `A`, every
`d` will do. The formal proof extends `h` to all elements of `B` at once, by constructing the graph
of the extension.

* The graph of `h` is a subgroup of `B × D`. Take a subgroup `L` of `B × D` that contains this
  graph, contains no other pair `(a, d)` with `a` in `A`, and is maximal with this property
  ([`Algebra.MaximalSubgroup`](##ReverseMath.Algebra.MaximalSubgroup)). `ACA` is used to construct
  `L`.
* For every `b` there is at most one `d` with `(b, d)` in `L`. If `(b, d)` and `(b, d')` are in `L`,
  so is `(0, d - d')`. As `0` is in `A`, this pair is in the graph of `h`, so `d - d' = h 0 = 0`.
* For every `b` there is at least one `d` with `(b, d)` in `L`. Suppose that there is none. Let
  `n ≥ 1` be the least number such that `L` contains a pair `(n b, d)`, and write `d = n d'`. Then
  `(b, d')` can be added to `L` without generating a pair `(a, d'')` with `a` in `A` that is not in
  the graph of `h`. This is impossible, because `L` is maximal. (If there is no such `n`, then
  `(b, 0)` can be added.)

So `L` is the graph of a homomorphism `B → D`, and this homomorphism extends `h`.

**Injectivity proves uniqueness.** Let `D₁` and `D₂` be divisible closures of `A`. Since `D₂` is
injective, the embedding of `A` in `D₂` extends to a homomorphism `e : D₁ → D₂`. It is injective:
every `d ≠ 0` in `D₁` has a multiple `n d ≠ 0` in `A`, and `e (n d) ≠ 0`, so `e d ≠ 0`. Since `D₁`
is injective, the inverse of `e` on the image of `e` extends to a homomorphism `g : D₂ → D₁`. It is
injective for the same reason as `e`. As `g (e (g d)) = g d`, it follows that `e (g d) = d` for
every `d` in `D₂`. So `e` is surjective, hence an isomorphism.

**Uniqueness proves `ACA`** (the *reversal*). It is enough that the range of every injective
function `f` exists, because this is equivalent to `ACA`
([`RCA₀.aca_iff_rangeInj`](##ReverseMath.RCA₀.aca_iff_rangeInj)). `RCA₀` constructs from `f` a group
`A` with two divisible closures such that every isomorphism between them that is the identity on `A`
computes the range of `f`. The docstring of `RCA₀.rangeInj_of_divisibleClosureUnique` explains how.

## Main definitions

* `AbGroupCode.IsInjective D`: `D` is injective.
* `DivisibleInjective`: every countable divisible abelian group is injective.
* `DivisibleClosureUnique`: the divisible closure of a countable abelian group is unique.

## Main results

* `ACA₀.divisibleInjective`: `ACA₀` proves `DivisibleInjective`.
* `AbGroupCode.IsInjective.isDivisible`: `RCA₀` proves the converse, that every injective group is
  divisible.
* `RCA₀.divisibleClosureUnique_of_divisibleInjective`: over `RCA₀`, `DivisibleInjective` implies
  `DivisibleClosureUnique`.
* `RCA₀.rangeInj_of_divisibleClosureUnique`: over `RCA₀`, `DivisibleClosureUnique` proves that the
  range of every injective function exists.
* `RCA₀.divisibleInjective_iff_aca`, `RCA₀.divisibleClosureUnique_iff_aca`: over `RCA₀`, each of the
  two statements is equivalent to `ACA`.
* `aca₀_iff_divisibleInjective`, `aca₀_iff_divisibleClosureUnique`: `ACA₀` is `RCA₀` plus either
  statement.

## Implementation notes

* [Simpson2009] proves injectivity by extending `h` to one element of `B` after the other. The
  maximal subgroup `L` replaces this recursion.
* For the reversal, [Simpson2009] uses a group with the generators `x`, `y_(i,j)`, `z_(i,j)` and
  the relations `x = y_(i,0) = z_(i,0)`, `y_(i,j) = p y_(i,j+1)` and `z_(i,j) = p z_(i,j+1)`, where
  `p` is the prime number with the index `f i`. The group used here is different and needs no prime
  numbers.

## References

* [Simpson2009], §III.6
* [FriedmanSimpsonSmith1983]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open AbGroupCode

/-- The group `D` is *injective* ([Simpson2009], §III.6): for every injective homomorphism
`f : A → B` and every homomorphism `h : A → D` there is a homomorphism `h' : B → D` with
`h' (f a) = h a` for all `a`. In other words, if `A` is identified with its image in `B`, then `h`
extends to `B`. All groups and homomorphisms are those of the model. -/
def AbGroupCode.IsInjective {𝔐 : Model.{u}} [RCA₀ 𝔐] (D : AbGroupCode 𝔐) : Prop :=
  ∀ (A B : AbGroupCode 𝔐) (f : A.Elem →+ B.Elem) (h : A.Elem →+ D.Elem), IsCodedHom f →
    IsCodedHom h → Function.Injective f →
      ∃ h' : B.Elem →+ D.Elem, IsCodedHom h' ∧ ∀ a, h' (f a) = h a

/-- Every countable divisible abelian group is injective ([Simpson2009], Theorem III.6.5, item
2). -/
def DivisibleInjective (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ D : AbGroupCode 𝔐, D.IsDivisible → D.IsInjective

/-- The divisible closure of a countable abelian group is unique ([Simpson2009], Theorem III.6.5,
item 3): for any two divisible closures `h₁ : A → D₁` and `h₂ : A → D₂` of the same group there is
an isomorphism `e : D₁ → D₂` of the model with `e (h₁ a) = h₂ a` for all `a`. -/
def DivisibleClosureUnique (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ (A D₁ D₂ : AbGroupCode 𝔐) (h₁ : A.Elem →+ D₁.Elem) (h₂ : A.Elem →+ D₂.Elem),
    IsDivisibleClosure h₁ → IsDivisibleClosure h₂ →
      ∃ e : D₁.Elem ≃+ D₂.Elem, IsCodedHom e.toAddMonoidHom ∧ ∀ a, e (h₁ a) = h₂ a

variable {𝔐 : Model.{u}}

/-! ### `ACA₀` proves that divisible groups are injective -/

section Injective

variable [ACA₀ 𝔐] {A B D : AbGroupCode 𝔐}

/-- In `ACA₀`, the maximal subgroups of
[`exists_maximal_subgroup`](##ReverseMath.AbGroupCode.exists_maximal_subgroup) always exist. That
theorem assumes that the finite sets that generate no element of `C` outside `K` form a set of the
model, and this holds because the condition on them is arithmetical. -/
private lemma ACA₀.exists_maximal_subgroup {G : AbGroupCode 𝔐} {C K : AddSubgroup G.Elem}
    (hC : codeSet C ∈ 𝔐.sets) (hK : codeSet K ∈ 𝔐.sets) (hKC : K ≤ C) :
    ∃ L : AddSubgroup G.Elem, codeSet L ∈ 𝔐.sets ∧ (∀ a, a ∈ L ∧ a ∈ C ↔ a ∈ K) ∧
      ∀ a ∉ L, ∃ n, ∃ b ∈ L, G.nmul n a + b ∈ C ∧ G.nmul n a + b ∉ K := by
  refine AbGroupCode.exists_maximal_subgroup hK hKC ?_
  have hdef := definable_inSpan (G := G)
  have h (y : 𝔐.N) : (∀ a ∈ G.span y, a ∈ C → a ∈ K) ↔
      ∀ x, G.InSpan y (G.ofCode x).code → G.ofCode x ∈ C → G.ofCode x ∈ K :=
    ⟨fun h x ↦ h _, fun h a ↦ by simpa [mem_span] using h a.code⟩
  simp only [h]
  exact ACA₀.setOf_mem

/-- The graph of `h`, with `A` identified with its image in `B`: the subgroup of the pairs
`(f a, h a)` of `B × D`. -/
private def graphSubgroup (f : A.Elem →+ B.Elem) (h : A.Elem →+ D.Elem) :
    AddSubgroup (B.prod D).Elem where
  carrier := {p | ∃ a, prodEquiv B D p = (f a, h a)}
  zero_mem' := ⟨0, by simp; rfl⟩
  add_mem' := by
    rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb, map_add, map_add]; rfl⟩
  neg_mem' := by
    rintro p ⟨a, ha⟩
    exact ⟨-a, by rw [map_neg, ha, map_neg, map_neg]; rfl⟩

/-- The subgroup of the pairs `(f a, d)` of `B × D`, with `d` any element of `D`. -/
private def baseSubgroup (f : A.Elem →+ B.Elem) (D : AbGroupCode 𝔐) :
    AddSubgroup (B.prod D).Elem where
  carrier := {p | ∃ a, (prodEquiv B D p).1 = f a}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, Prod.fst_add, ha, hb, map_add]⟩
  neg_mem' := by
    rintro p ⟨a, ha⟩
    exact ⟨-a, by rw [map_neg, Prod.fst_neg, ha, map_neg]⟩

private lemma mem_graphSubgroup {f : A.Elem →+ B.Elem} {h : A.Elem →+ D.Elem}
    {p : (B.prod D).Elem} : p ∈ graphSubgroup f h ↔ ∃ a, prodEquiv B D p = (f a, h a) := Iff.rfl

private lemma mem_baseSubgroup {f : A.Elem →+ B.Elem} {p : (B.prod D).Elem} :
    p ∈ baseSubgroup f D ↔ ∃ a, (prodEquiv B D p).1 = f a := Iff.rfl

/-- `ACA₀` proves that there is a subgroup `L` of `B × D` that contains the graph of `h`, contains
no other pair `(f a, d)`, and is maximal with this property: for every pair `p` not in `L`, some
`n p + q` with `q` in `L` is a pair `(f a, d)` that is not in the graph. -/
private lemma exists_maximal_graph {f : A.Elem →+ B.Elem} {h : A.Elem →+ D.Elem}
    (hf : IsCodedHom f) (hh : IsCodedHom h) :
    ∃ L : AddSubgroup (B.prod D).Elem, codeSet L ∈ 𝔐.sets ∧
      (∀ p, p ∈ L ∧ p ∈ baseSubgroup f D ↔ p ∈ graphSubgroup f h) ∧
      ∀ p ∉ L, ∃ n, ∃ q ∈ L, (B.prod D).nmul n p + q ∈ baseSubgroup f D ∧
        (B.prod D).nmul n p + q ∉ graphSubgroup f h := by
  have hC : 𝔐.DefinablePred .arith fun x ↦ (B.prod D).ofCode x ∈ baseSubgroup f D := by
    simp only [mem_baseSubgroup, exists_elem]
    rm_definability
  have hK : 𝔐.DefinablePred .arith fun x ↦ (B.prod D).ofCode x ∈ graphSubgroup f h := by
    simp only [mem_graphSubgroup, exists_elem, Prod.ext_iff]
    rm_definability
  refine ACA₀.exists_maximal_subgroup
    (codeSet_mem (ACA₀.deltaDefinable hC).1 (ACA₀.deltaDefinable hC).2)
    (codeSet_mem (ACA₀.deltaDefinable hK).1 (ACA₀.deltaDefinable hK).2) ?_
  rintro p ⟨a, ha⟩
  exact ⟨a, congrArg Prod.fst ha⟩

/-- Let `L` be as in `exists_maximal_graph`, and let `(b, d)` not be in `L`. Then some multiple
`n b` is the first component of a pair in `L`, and `n (b, d)` is not in `L`. -/
private lemma exists_nmul_of_notMem {f : A.Elem →+ B.Elem} {h : A.Elem →+ D.Elem}
    {L : AddSubgroup (B.prod D).Elem}
    (hLC : ∀ p, p ∈ L ∧ p ∈ baseSubgroup f D ↔ p ∈ graphSubgroup f h)
    (hmax : ∀ p ∉ L, ∃ n, ∃ q ∈ L, (B.prod D).nmul n p + q ∈ baseSubgroup f D ∧
      (B.prod D).nmul n p + q ∉ graphSubgroup f h) {b : B.Elem} {d : D.Elem}
    (hb : (prodEquiv B D).symm (b, d) ∉ L) :
    ∃ n, (∃ d', (prodEquiv B D).symm (B.nmul n b, d') ∈ L) ∧
      (B.prod D).nmul n ((prodEquiv B D).symm (b, d)) ∉ L := by
  obtain ⟨n, q, hq, ⟨a, ha⟩, hK⟩ := hmax _ hb
  refine ⟨n, ⟨h a - (prodEquiv B D q).2, ?_⟩, fun hn ↦ hK ((hLC _).1 ⟨L.add_mem hn hq, a, ha⟩)⟩
  have hgraph : (prodEquiv B D).symm (f a, h a) ∈ L := ((hLC _).2 ⟨a, by simp⟩).1
  convert L.sub_mem hgraph hq using 1
  refine (prodEquiv B D).injective (Prod.ext ?_ ?_)
  · rw [map_add, prodEquiv_nmul, Prod.fst_add] at ha
    simp only [AddEquiv.apply_symm_apply, map_sub, Prod.fst_sub] at ha ⊢
    rw [← ha, add_sub_cancel_right]
  · simp

/-- If `D` is divisible, the subgroup `L` of `exists_maximal_graph` contains a pair `(b, d)` for
every `b` in `B`.

Suppose that `L` contains no pair with the first component `b`.

1. By `exists_nmul_of_notMem`, `L` contains a pair whose first component is a multiple `n b` with
   `n ≥ 1`. Take the least such `n`, and let `(n b, d)` be in `L`.
2. Since `D` is divisible, `d = n d'` for some `d'`. So `n (b, d')` is in `L`.
3. The pair `(b, d')` is not in `L`. By `exists_nmul_of_notMem` there is an `m` such that
   `m (b, d')` is not in `L`, although `L` contains a pair with the first component `m b`.
4. Let `r` be the remainder of `m` modulo `n`. By 2 and 3, `L` also contains a pair with the first
   component `r b`. Since `r < n` and `n` is the least, `r = 0`.
5. So `m` is a multiple of `n`, and by 2, `m (b, d')` is in `L`. This contradicts 3. -/
private lemma exists_mem_of_maximal {f : A.Elem →+ B.Elem} {h : A.Elem →+ D.Elem}
    (hD : D.IsDivisible) {L : AddSubgroup (B.prod D).Elem} (hL : codeSet L ∈ 𝔐.sets)
    (hLC : ∀ p, p ∈ L ∧ p ∈ baseSubgroup f D ↔ p ∈ graphSubgroup f h)
    (hmax : ∀ p ∉ L, ∃ n, ∃ q ∈ L, (B.prod D).nmul n p + q ∈ baseSubgroup f D ∧
      (B.prod D).nmul n p + q ∉ graphSubgroup f h) (b : B.Elem) :
    ∃ d, (prodEquiv B D).symm (b, d) ∈ L := by
  by_contra hb
  have hmul (d : D.Elem) := exists_nmul_of_notMem hLC hmax fun h ↦ hb ⟨d, h⟩
  -- step 1: the least `n ≥ 1` such that `n b` is the first component of a pair in `L`
  obtain ⟨n, ⟨hn, d, hd⟩, hmin⟩ : ∃ n, (0 < n ∧ ∃ d, (prodEquiv B D).symm (B.nmul n b, d) ∈ L) ∧
      ∀ m < n, ¬(0 < m ∧ ∃ d, (prodEquiv B D).symm (B.nmul m b, d) ∈ L) := by
    obtain ⟨n, hn, hn'⟩ := hmul 0
    have hn0 : 0 < n := pos_iff_ne_zero.2 fun h ↦ hn' (by rw [h, zero_nmul]; exact L.zero_mem)
    simp only [exists_elem] at hn ⊢
    exact RCA₀.least_number
      (P := fun n ↦ 0 < n ∧ ∃ x, (prodEquiv B D).symm (B.nmul n b, D.ofCode x) ∈ L) ⟨hn0, hn⟩
  -- step 2: divide `d` by `n`
  obtain ⟨d', rfl⟩ := hD d n hn
  have hnL : (B.prod D).nmul n ((prodEquiv B D).symm (b, d')) ∈ L := by
    convert hd using 1
    exact (prodEquiv B D).injective (by rw [prodEquiv_nmul]; simp)
  -- step 3: `m (b, d')` is not in `L`
  obtain ⟨m, ⟨d'', hm⟩, hmL⟩ := hmul d'
  refine hmL ?_
  have hdiv : m = n * (m / n) + m % n := (div_add_mod m n).symm
  have hqL := nmul_mem hL hnL (m / n)
  rw [← mul_nmul] at hqL
  -- step 4: the remainder is `0`
  have hr : m % n = 0 := by
    by_contra hr
    refine hmin (m % n) (mod_lt m hn) ⟨pos_iff_ne_zero.2 hr, d'' - D.nmul (n * (m / n)) d', ?_⟩
    convert L.sub_mem hm hqL using 1
    refine (prodEquiv B D).injective (Prod.ext ?_ ?_)
    · rw [map_sub, prodEquiv_nmul]
      simp only [AddEquiv.apply_symm_apply, Prod.fst_sub]
      nth_rewrite 2 [hdiv]
      rw [add_nmul, add_sub_cancel_left]
    · rw [map_sub, prodEquiv_nmul]
      simp
  -- step 5: `m` is a multiple of `n`
  rw [hdiv, hr, _root_.add_zero]
  exact hqL

/-- **`ACA₀` proves that every countable divisible abelian group is injective** ([Simpson2009],
Theorem III.6.5, `1 → 2`). The extension of `h : A → D` to `B` is the homomorphism whose graph is
the maximal subgroup `L` of `exists_maximal_graph`. -/
theorem ACA₀.divisibleInjective : DivisibleInjective 𝔐 := by
  intro D hD A B f h hf hh hinj
  obtain ⟨L, hL, hLC, hmax⟩ := exists_maximal_graph hf hh
  -- for every `b` there is at most one `d` with `(b, d)` in `L`
  have huniq {b : B.Elem} {d d' : D.Elem} (h₁ : (prodEquiv B D).symm (b, d) ∈ L)
      (h₂ : (prodEquiv B D).symm (b, d') ∈ L) : d = d' := by
    have hL0 : (prodEquiv B D).symm (0, d - d') ∈ L := by
      convert L.sub_mem h₁ h₂ using 1
      rw [← map_sub, Prod.mk_sub_mk, _root_.sub_self]
    obtain ⟨a, ha⟩ := (hLC _).1 ⟨hL0, 0, by simp⟩
    rw [AddEquiv.apply_symm_apply, Prod.mk.injEq] at ha
    have ha0 : a = 0 := hinj (by rw [← ha.1, map_zero])
    rw [← sub_eq_zero, ha.2, ha0, map_zero]
  -- and there is at least one, so `L` is the graph of a function `g`
  choose g hg using exists_mem_of_maximal hD hL hLC hmax
  let g' : B.Elem →+ D.Elem := AddMonoidHom.mk' g fun b c ↦ huniq (hg _) <| by
    convert L.add_mem (hg b) (hg c) using 1
    rw [← map_add, Prod.mk_add_mk]
  refine ⟨g', ?_, fun a ↦ huniq (hg _) ((hLC _).2 ⟨a, by simp⟩).1⟩
  have hcar := D.carrier_mem
  have h : 𝔐.Definable (𝚺⁰ 1) fun w : Fin 2 → 𝔐.N ↦ w 0 ∈ D.carrier ∧
      (prodEquiv B D).symm (B.ofCode (w 1), D.ofCode (w 0)) ∈ L := by rm_definability
  refine .of_definable (h.of_iff fun w ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ?_⟩)
  · change w 0 = (g (B.ofCode (w 1))).code
    rw [← huniq h₂ (hg _), code_ofCode_of_mem h₁]
  · change w 0 = (g (B.ofCode (w 1))).code at h
    rw [h, ofCode_code]
    exact ⟨(g _).code_mem, hg _⟩

end Injective

/-! ### `RCA₀` proves that injective groups are divisible -/

/-- **`RCA₀` proves that every injective group is divisible** ([Simpson2009], §III.6).

Let `d` be in the injective group `D`, and let `n ≥ 1`. To divide `d` by `n`, let `h` be the
homomorphism from the integers to `D` with `h 1 = d`. Multiplication by `n` is an injective
homomorphism from the integers to the integers. Since `D` is injective, there is a homomorphism `h'`
from the integers to `D` with `h' (n v) = h v` for all `v`. Then `n (h' 1) = h' n = h 1 = d`, so
`h' 1` is the element sought.

The formal proof uses the group `C` of the integer vectors instead of the integers, and a basis
vector `x` instead of `1`. The homomorphism `h` takes `∑ vᵢ xᵢ` to `∑ vᵢ dᵢ`, where `dᵢ` is the
element of `D` with code `i`, or `0` if there is none, and `x` is `xᵢ` for the code `i` of `d`. -/
theorem AbGroupCode.IsInjective.isDivisible [RCA₀ 𝔐] {D : AbGroupCode 𝔐} (hD : D.IsInjective) :
    D.IsDivisible := by
  intro d n hn
  -- the group `C` of the integer vectors, with the inclusion `ι` in the rational vectors
  obtain ⟨C, ι, hι, hC⟩ := exists_subgroup (codeSet_intVec_mem (𝔐 := 𝔐))
  have hιc : IsCodedHom ι := .of_definable (by simp only [hι]; rm_definability)
  have hιinj {a b : C.Elem} (h : ι a = ι b) : a = b := Elem.ext (by rw [← hι, h, hι])
  have hιmem (a : C.Elem) : ι a ∈ intVec 𝔐 := (hC _).1 ⟨a, rfl⟩
  -- `h` takes `∑ vᵢ xᵢ` to `∑ vᵢ dᵢ`, and `μ` is the multiplication by `n`
  let h : C.Elem →+ D.Elem := AddMonoidHom.mk' (fun a ↦ intComb D (ι a)) fun a b ↦ by
    rw [map_add, intComb_add (hιmem a) (hιmem b)]
  let μ : C.Elem →+ C.Elem := AddMonoidHom.mk' (C.nmul n) (nmul_add n)
  have hh : IsCodedHom h := .of_definable <| by
    change Model.DefinableFn fun v ↦ (intComb D (ι (C.ofCode (v 0)))).code
    rm_definability
  have hμ : IsCodedHom μ := .of_definable <| by
    change Model.DefinableFn fun v ↦ (C.nmul n (C.ofCode (v 0))).code
    rm_definability
  -- since `μ` is injective, there is an `h'` with `h' (n v) = h v`
  obtain ⟨h', hh', hext⟩ := hD C C μ h hμ hh <| (injective_iff_map_eq_zero μ).2 fun a ha ↦ by
    refine hιinj ?_
    rw [map_zero]
    refine eq_zero_of_nmul_eq_zero hn ?_
    rw [← hιc.map_nmul]
    exact (congrArg ι ha).trans (map_zero ι)
  -- `h x = d` for the basis vector `x` whose index is the code of `d`, so `n (h' x) = d`
  obtain ⟨x, hx⟩ := (hC _).2 (basisVec_mem_intVec d.code)
  refine ⟨h' x, ?_⟩
  rw [← hh'.map_nmul]
  refine (hext x).trans ?_
  change intComb D (ι x) = d
  rw [hx, intComb_basisVec, ofCode_code]

/-! ### Injectivity gives uniqueness -/

section Unique

variable [RCA₀ 𝔐]

/-- Let `h₁ : A → D₁` be a divisible closure and `g : D₁ → D₂` a homomorphism such that `g ∘ h₁` is
injective. Then `g` is injective: every `d ≠ 0` in `D₁` has a multiple `n d = h₁ a` with `a ≠ 0`,
and `n (g d) = g (h₁ a)` is not `0`, so `g d` is not `0`. -/
private lemma injective_of_comp {A D₁ D₂ : AbGroupCode 𝔐}
    {h₁ : A.Elem →+ D₁.Elem} (hh : IsDivisibleClosure h₁) {g : D₁.Elem →+ D₂.Elem}
    (hg : IsCodedHom g) (hinj : Function.Injective fun a ↦ g (h₁ a)) : Function.Injective g := by
  refine (injective_iff_map_eq_zero g).2 fun d hd ↦ ?_
  by_contra hd0
  obtain ⟨n, a, ha, h⟩ := hh.exists_nmul_eq d hd0
  refine ha (hinj ?_)
  dsimp only
  rw [← h, hg.map_nmul, hd, nmul_zero, map_zero, map_zero]

/-- **If every countable divisible abelian group is injective, divisible closures are unique**
([Simpson2009], Theorem III.6.5, `2 → 3`).

Let `h₁ : A → D₁` and `h₂ : A → D₂` be divisible closures of `A`. Since `D₂` is injective, there is
a homomorphism `e : D₁ → D₂` with `e (h₁ a) = h₂ a` for all `a`. By `injective_of_comp`, `e` is
injective. Since `D₁` is injective, there is a homomorphism `g : D₂ → D₁` with `g (e d) = d` for all
`d`. It is injective for the same reason. Now `g (e (g d)) = g d`, so `e (g d) = d` for every `d` in
`D₂`. Hence `e` is surjective, and so an isomorphism. -/
theorem RCA₀.divisibleClosureUnique_of_divisibleInjective (h : DivisibleInjective 𝔐) :
    DivisibleClosureUnique 𝔐 := by
  intro A D₁ D₂ h₁ h₂ hh₁ hh₂
  obtain ⟨e, he, heh⟩ := h D₂ hh₂.isDivisible A D₁ h₁ h₂ hh₁.isCodedHom hh₂.isCodedHom
    hh₁.injective
  have hinj : Function.Injective e :=
    injective_of_comp hh₁ he (by simpa only [heh] using hh₂.injective)
  obtain ⟨g, hg, hge⟩ := h D₁ hh₁.isDivisible D₁ D₂ e (AddMonoidHom.id _) he
    (.of_definable (by simpa using (by rm_definability : Model.DefinableFn (𝔐 := 𝔐) (k := 1)
      fun v ↦ (D₁.ofCode (v 0)).code))) hinj
  have hginj : Function.Injective g := by
    refine injective_of_comp hh₂ hg ?_
    simp only [← heh, hge]
    exact hh₁.injective
  exact ⟨AddEquiv.ofBijective e ⟨hinj, fun d ↦ ⟨g d, hginj (hge _)⟩⟩, he, heh⟩

end Unique

/-! ### The reversal

The docstring of `RCA₀.rangeInj_of_divisibleClosureUnique` at the end of this section explains the
proof and its notation:

* `V` is the group of the rational vectors, with the basis `x₀, x₁, …`.
* `T` is the quotient of `V` by the integer vectors, with the projection `π : V → T`.
* `V'` is the group of the rational vectors whose coordinate at `k` is an integer unless `k` is a
  value of `f`.
* `κ : V' → T` is the homomorphism that takes `v` to the class of a vector whose coordinate at `m`
  is that of `v` at `f m`.
* `A` is the group with the two divisible closures: the triples `(v, κ v, u)` with `v` in `V'` and
  `u` in `T`. -/

section Reversal

variable [RCA₀ 𝔐] {f : 𝔐.N → 𝔐.N} {v w c d : (ratSpace 𝔐).Elem}

/-- The relation that defines the homomorphism `κ` of the reversal. For rational vectors `v` and
`c`, it says that `v` is in the domain `V'` of `κ` and that `κ v` is the class of `c` modulo the
integer vectors:

* for every `m`, the coordinate of `c` at `m` is that of `v` at `f m`, up to an integer;
* for every `k`, the coordinate of `v` at `k` is an integer, or `k` is a value of `f`. -/
private def IsKappa (f : 𝔐.N → 𝔐.N) (v c : (ratSpace 𝔐).Elem) : Prop :=
  (∀ m, coord c m - coord v (f m) ∈ ratInt 𝔐) ∧ ∀ k, coord v k ∈ ratInt 𝔐 ∨ ∃ m, f m = k

/-- If the coordinate of `c` at `m` is not an integer, then `m` is below the bound of `c`. -/
private lemma lt_coordBound {m : 𝔐.N} (h : coord c m ∉ ratInt 𝔐) : m < coordBound c :=
  not_le.1 fun h' ↦ h (by rw [coord_of_bound_le h']; exact (ratInt 𝔐).zero_mem)

/-- `IsKappa` is decidable, because all quantifiers in it can be bounded. The only difficulty is the
search for an `m` with `f m = k`. It is needed only if the coordinate of `v` at `k` is not an
integer. But then the coordinate of `c` at `m` is not an integer either, so `m` is below the bound
of `c`. -/
private lemma isKappa_iff (hf : Function.Injective f) : IsKappa f v c ↔
    (∀ m < coordBound c, coord c m - coord v (f m) ∈ ratInt 𝔐) ∧
      ∀ k < coordBound v, coord v k ∈ ratInt 𝔐 ∨ ∃ m < coordBound c, f m = k := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun m _ ↦ h₁ m, fun k _ ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun m ↦ ?_, fun k ↦ ?_⟩⟩
  · refine or_iff_not_imp_left.2 fun hk ↦ ?_
    obtain ⟨m, rfl⟩ := (h₂ k).resolve_left hk
    exact ⟨m, lt_coordBound fun hc ↦ hk (by simpa using (ratInt 𝔐).sub_mem hc (h₁ m)), rfl⟩
  · by_cases hm : m < coordBound c
    · exact h₁ m hm
    · rw [coord_of_bound_le (not_lt.1 hm), _root_.zero_sub, neg_mem_iff]
      by_contra hv
      obtain ⟨m', hm', h⟩ := (h₂ _ (lt_coordBound hv)).resolve_left hv
      exact hm (hf h ▸ hm')
  · by_cases hk : coord v k ∈ ratInt 𝔐
    · exact .inl hk
    · exact (h₂ k (lt_coordBound hk)).imp_right fun ⟨m, _, h⟩ ↦ ⟨m, h⟩

private lemma IsKappa.add (h : IsKappa f v c) (h' : IsKappa f w d) :
    IsKappa f (v + w) (c + d) := by
  refine ⟨fun m ↦ ?_, fun k ↦ ?_⟩
  · convert (ratInt 𝔐).add_mem (h.1 m) (h'.1 m) using 1
    rw [coord_add, coord_add]
    abel
  · rcases h.2 k with hv | hv
    · rcases h'.2 k with hw | hw
      · exact .inl (by rw [coord_add]; exact (ratInt 𝔐).add_mem hv hw)
      · exact .inr hw
    · exact .inr hv

private lemma IsKappa.neg (h : IsKappa f v c) : IsKappa f (-v) (-c) := by
  refine ⟨fun m ↦ ?_, fun k ↦ ?_⟩
  · convert (ratInt 𝔐).neg_mem (h.1 m) using 1
    rw [coord_neg, coord_neg]
    abel
  · rw [coord_neg, neg_mem_iff]
    exact h.2 k

/-- `κ v = 0` for integer vectors `v`: the class `κ v` is that of every integer vector `c`. -/
private lemma IsKappa.of_mem_intVec (hv : v ∈ intVec 𝔐) (hc : c ∈ intVec 𝔐) : IsKappa f v c :=
  ⟨fun m ↦ (ratInt 𝔐).sub_mem (hc m) (hv _), fun k ↦ .inl (hv k)⟩

/-- If `κ v` is the class of `c`, it is also the class of every `d` that differs from `c` by an
integer vector. -/
private lemma IsKappa.congr (h : IsKappa f v c) (hd : d - c ∈ intVec 𝔐) : IsKappa f v d := by
  simpa using h.add (IsKappa.of_mem_intVec (intVec 𝔐).zero_mem hd)

/-- `κ (x_k / 2) = x_m / 2` if `k = f m`. -/
private lemma isKappa_half (hf : Function.Injective f) (m : 𝔐.N) :
    IsKappa f ((ratOf (2 : 𝔐.N))⁻¹ • basisVec (f m)) ((ratOf (2 : 𝔐.N))⁻¹ • basisVec m) := by
  refine ⟨fun m' ↦ ?_, fun k ↦ ?_⟩
  · rcases eq_or_ne m' m with rfl | h
    · simp [(ratInt 𝔐).zero_mem]
    · simp [coord_basisVec_of_ne h, coord_basisVec_of_ne (hf.ne h), (ratInt 𝔐).zero_mem]
  · rcases eq_or_ne k (f m) with rfl | h
    · exact .inr ⟨m, rfl⟩
    · simp [coord_basisVec_of_ne h, (ratInt 𝔐).zero_mem]

/-! #### The group `A` and its two divisible closures

The group `A` of the triples `(v, κ v, u)` is a subgroup of `V × (T × T)`. -/

variable {T : AbGroupCode 𝔐} {π : (ratSpace 𝔐).Elem →+ T.Elem}

/-- The first component `v` of a triple `(v, t, u)` in `V × (T × T)`. -/
private noncomputable def fstV (T : AbGroupCode 𝔐) :
    ((ratSpace 𝔐).prod (T.prod T)).Elem →+ (ratSpace 𝔐).Elem :=
  (AddMonoidHom.fst _ _).comp (prodEquiv _ _).toAddMonoidHom

/-- The second component `t` of a triple `(v, t, u)`. -/
private noncomputable def sndT (T : AbGroupCode 𝔐) :
    ((ratSpace 𝔐).prod (T.prod T)).Elem →+ T.Elem :=
  ((AddMonoidHom.fst _ _).comp (prodEquiv _ _).toAddMonoidHom).comp
    ((AddMonoidHom.snd _ _).comp (prodEquiv _ _).toAddMonoidHom)

/-- The third component `u` of a triple `(v, t, u)`. -/
private noncomputable def thdT (T : AbGroupCode 𝔐) :
    ((ratSpace 𝔐).prod (T.prod T)).Elem →+ T.Elem :=
  ((AddMonoidHom.snd _ _).comp (prodEquiv _ _).toAddMonoidHom).comp
    ((AddMonoidHom.snd _ _).comp (prodEquiv _ _).toAddMonoidHom)

/-- The triple `(v, t, u)`. -/
private noncomputable def triple (v : (ratSpace 𝔐).Elem) (t u : T.Elem) :
    ((ratSpace 𝔐).prod (T.prod T)).Elem :=
  (prodEquiv _ _).symm (v, (prodEquiv _ _).symm (t, u))

@[simp] private lemma fstV_triple (t u : T.Elem) : fstV T (triple v t u) = v := by
  simp [fstV, triple]

@[simp] private lemma sndT_triple (t u : T.Elem) : sndT T (triple v t u) = t := by
  simp [sndT, triple]

@[simp] private lemma thdT_triple (t u : T.Elem) : thdT T (triple v t u) = u := by
  simp [thdT, triple]

private lemma triple_ext {p q : ((ratSpace 𝔐).prod (T.prod T)).Elem} (h₁ : fstV T p = fstV T q)
    (h₂ : sndT T p = sndT T q) (h₃ : thdT T p = thdT T q) : p = q :=
  (prodEquiv _ _).injective (Prod.ext h₁ ((prodEquiv _ _).injective (Prod.ext h₂ h₃)))

private lemma isCodedHom_fstV : IsCodedHom (fstV T) :=
  .of_definable (.code_prodEquiv_fst (.code_ofCode (.var 0)))

private lemma isCodedHom_sndT : IsCodedHom (sndT T) :=
  .of_definable (.code_prodEquiv_fst (.code_prodEquiv_snd (.code_ofCode (.var 0))))

private lemma isCodedHom_thdT : IsCodedHom (thdT T) :=
  .of_definable (.code_prodEquiv_snd (.code_prodEquiv_snd (.code_ofCode (.var 0))))

/-- The subgroup `A` of `V × (T × T)`: the triples `(v, κ v, u)`, where `v` is in the domain `V'` of
`κ`. -/
private def kappaSubgroup (f : 𝔐.N → 𝔐.N) (π : (ratSpace 𝔐).Elem →+ T.Elem) :
    AddSubgroup ((ratSpace 𝔐).prod (T.prod T)).Elem where
  carrier := {p | ∃ c, π c = sndT T p ∧ IsKappa f (fstV T p) c}
  zero_mem' := ⟨0, by simp, by
    simpa using IsKappa.of_mem_intVec (intVec 𝔐).zero_mem (intVec 𝔐).zero_mem⟩
  add_mem' := by
    rintro p q ⟨c, hc, h⟩ ⟨d, hd, h'⟩
    exact ⟨c + d, by rw [map_add, map_add, hc, hd], by rw [map_add]; exact h.add h'⟩
  neg_mem' := by
    rintro p ⟨c, hc, h⟩
    exact ⟨-c, by rw [map_neg, map_neg, hc], by rw [map_neg]; exact h.neg⟩

private lemma mem_kappaSubgroup {p : ((ratSpace 𝔐).prod (T.prod T)).Elem} :
    p ∈ kappaSubgroup f π ↔ ∃ c, π c = sndT T p ∧ IsKappa f (fstV T p) c := Iff.rfl

/-- The group `A` of the reversal is a set of the model: whether `(v, t, u)` is in `A` is decided by
`IsKappa`, applied to `v` and a vector of the class `t`. -/
private lemma codeSet_kappaSubgroup_mem (hf' : f ∈ 𝔐.funs) (hf : Function.Injective f)
    (hπs : ∀ t, π ((ratSpace 𝔐).ofCode t.code) = t) (hπ0 : ∀ v, π v = 0 ↔ v ∈ intVec 𝔐) :
    codeSet (kappaSubgroup f π) ∈ 𝔐.sets := by
  have hint := codeSet_ratInt_mem (𝔐 := 𝔐)
  have h₁ := isCodedHom_fstV (T := T)
  have h₂ := isCodedHom_sndT (T := T)
  have h (p : ((ratSpace 𝔐).prod (T.prod T)).Elem) : p ∈ kappaSubgroup f π ↔
      IsKappa f (fstV T p) ((ratSpace 𝔐).ofCode (sndT T p).code) :=
    ⟨fun ⟨c, hc, h⟩ ↦ h.congr ((hπ0 _).1 (by rw [map_sub, hπs, hc, _root_.sub_self])),
      fun h ↦ ⟨_, hπs _, h⟩⟩
  refine codeSet_mem ?_ ?_ <;> simp only [h, isKappa_iff hf] <;> rm_definability

/-- Let `φ` be a homomorphism from `V × (T × T)` to `V × T` that is injective on `A` and takes
`(v, 0, u)` to `(v, u)` for all `v` and `u`. Then its restriction to `A` is a divisible closure of
`A`.

It has to be shown that every `(v, u) ≠ 0` in `V × T` has a multiple that is not `0` and is the
image of an element of `A`. If `v ≠ 0`, take `n ≥ 1` such that `n v` is an integer vector. Then
`n v ≠ 0` and `κ (n v) = 0`, so `(n v, 0, n u)` is in `A`, and `φ` takes it to `n (v, u)`. If
`v = 0`, then `(0, 0, u)` is in `A`, and `φ` takes it to `(v, u)`. -/
private lemma isDivisibleClosure_comp (hπ : IsCodedHom π) (hπs : Function.Surjective π)
    {A : AbGroupCode 𝔐} {ι : A.Elem →+ ((ratSpace 𝔐).prod (T.prod T)).Elem}
    (hι : ∀ a, (ι a).code = a.code) (hA : ∀ p, (∃ a, ι a = p) ↔ p ∈ kappaSubgroup f π)
    {φ : ((ratSpace 𝔐).prod (T.prod T)).Elem →+ ((ratSpace 𝔐).prod T).Elem} (hφ : IsCodedHom φ)
    (hφ0 : ∀ v u, φ (triple v 0 u) = (prodEquiv _ _).symm (v, u))
    (hinj : ∀ p ∈ kappaSubgroup f π, φ p = 0 → p = 0) : IsDivisibleClosure (φ.comp ι) := by
  have hιc : IsCodedHom ι := .of_definable (by simp only [hι]; rm_definability)
  refine ⟨.of_definable ?_, (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_,
    isDivisible_ratSpace.prod (isDivisible_ratSpace.of_surjective hπ hπs), fun d hd ↦ ?_⟩
  · change Model.DefinableFn fun v ↦ (φ (ι (A.ofCode (v 0)))).code
    rm_definability
  · have := hinj _ ((hA _).1 ⟨a, rfl⟩) ha
    exact Elem.ext (by rw [← hι, this, ← map_zero ι, hι])
  · obtain ⟨⟨v, u⟩, rfl⟩ := (prodEquiv _ _).symm.surjective d
    -- a multiple `(n v, n u) ≠ 0` such that `n v` is an integer vector
    obtain ⟨n, hnv, hne⟩ : ∃ n, (ratSpace 𝔐).nmul n v ∈ intVec 𝔐 ∧
        ((ratSpace 𝔐).nmul n v, T.nmul n u) ≠ 0 := by
      by_cases hv : v = 0
      · refine ⟨1, by simp [hv, (intVec 𝔐).zero_mem], fun h ↦ hd ?_⟩
        rw [one_nmul, one_nmul] at h
        rw [h, map_zero]
      · obtain ⟨n, hn, h⟩ := exists_nmul_mem_intVec v
        exact ⟨n, h, fun h0 ↦ hv (eq_zero_of_nmul_eq_zero hn (congrArg Prod.fst h0))⟩
    obtain ⟨a, ha⟩ := (hA (triple ((ratSpace 𝔐).nmul n v) 0 (T.nmul n u))).2
      ⟨0, by simp, by simpa using IsKappa.of_mem_intVec hnv (intVec 𝔐).zero_mem⟩
    refine ⟨n, a, fun h0 ↦ hne ?_, (prodEquiv _ _).injective ?_⟩
    · rw [h0, map_zero] at ha
      have h₁ := congrArg (fstV T) ha
      have h₂ := congrArg (thdT T) ha
      rw [map_zero, fstV_triple] at h₁
      rw [map_zero, thdT_triple] at h₂
      rw [← h₁, ← h₂]
      rfl
    · rw [prodEquiv_nmul, AddMonoidHom.comp_apply, ha, hφ0]
      simp

/-- The group `A` has the two divisible closures `h₁ (v, κ v, u) = (v, u)` and
`h₂ (v, κ v, u) = (v, u + κ v)`. The statement gives only the values that the reversal uses, those
for `u = 0`: if `κ v` is the class of `c`, some `a` in `A` has `h₁ a = (v, 0)` and
`h₂ a = (v, π c)`. -/
private lemma exists_two_closures (hf' : f ∈ 𝔐.funs) (hf : Function.Injective f)
    (hπ : IsCodedHom π) (hπs : ∀ t, π ((ratSpace 𝔐).ofCode t.code) = t)
    (hπ0 : ∀ v, π v = 0 ↔ v ∈ intVec 𝔐) :
    ∃ (A : AbGroupCode 𝔐) (h₁ h₂ : A.Elem →+ ((ratSpace 𝔐).prod T).Elem),
      IsDivisibleClosure h₁ ∧ IsDivisibleClosure h₂ ∧ ∀ v c, IsKappa f v c →
        ∃ a, h₁ a = (prodEquiv _ _).symm (v, 0) ∧ h₂ a = (prodEquiv _ _).symm (v, π c) := by
  have hA := codeSet_kappaSubgroup_mem hf' hf hπs hπ0
  obtain ⟨A, ι, hι, hιA⟩ := exists_subgroup hA
  have hsurj : Function.Surjective π := fun t ↦ ⟨_, hπs t⟩
  have hv := isCodedHom_fstV (T := T)
  have ht := isCodedHom_sndT (T := T)
  have hu := isCodedHom_thdT (T := T)
  let φ₁ : ((ratSpace 𝔐).prod (T.prod T)).Elem →+ ((ratSpace 𝔐).prod T).Elem :=
    (prodEquiv _ _).symm.toAddMonoidHom.comp ((fstV T).prod (thdT T))
  let φ₂ : ((ratSpace 𝔐).prod (T.prod T)).Elem →+ ((ratSpace 𝔐).prod T).Elem :=
    (prodEquiv _ _).symm.toAddMonoidHom.comp ((fstV T).prod (thdT T + sndT T))
  have h₁ (p) : φ₁ p = (prodEquiv _ _).symm (fstV T p, thdT T p) := rfl
  have h₂ (p) : φ₂ p = (prodEquiv _ _).symm (fstV T p, thdT T p + sndT T p) := rfl
  have hφ₁ : IsCodedHom φ₁ := .of_definable (by simp only [h₁]; rm_definability)
  have hφ₂ : IsCodedHom φ₂ := .of_definable (by simp only [h₂]; rm_definability)
  -- if `v = 0`, then `κ v = 0`
  have hκ0 (p) (hp : p ∈ kappaSubgroup f π) (h : fstV T p = 0) : sndT T p = 0 := by
    obtain ⟨c, hc, hk⟩ := hp
    rw [← hc, hπ0]
    intro m
    simpa [h] using hk.1 m
  refine ⟨A, φ₁.comp ι, φ₂.comp ι, isDivisibleClosure_comp hπ hsurj hι hιA hφ₁ (by simp [h₁]) ?_,
    isDivisibleClosure_comp hπ hsurj hι hιA hφ₂ (by simp [h₂]) ?_, fun v c hvc ↦ ?_⟩
  · intro p hp h
    rw [h₁, map_eq_zero_iff _ (prodEquiv _ _).symm.injective, Prod.mk_eq_zero] at h
    exact triple_ext (by rw [h.1, map_zero]) (by rw [hκ0 p hp h.1, map_zero])
      (by rw [h.2, map_zero])
  · intro p hp h
    rw [h₂, map_eq_zero_iff _ (prodEquiv _ _).symm.injective, Prod.mk_eq_zero] at h
    have h0 := hκ0 p hp h.1
    rw [h0, _root_.add_zero] at h
    exact triple_ext (by rw [h.1, map_zero]) (by rw [h0, map_zero]) (by rw [h.2, map_zero])
  · obtain ⟨a, ha⟩ := (hιA (triple v (π c) 0)).2 ⟨c, by simp, by simpa using hvc⟩
    exact ⟨a, by simp [ha, h₁], by simp [ha, h₂]⟩

/-- **[Simpson2009], Theorem III.6.5, `3 → 1`** (Friedman, Simpson and Smith): if divisible closures
are unique, the range of every injective function `f` exists.

The proof constructs from `f` a group `A` with two divisible closures. An isomorphism between them
tells for every `k` where to search for an `m` with `f m = k`, and this makes the range of `f`
decidable.

**The groups.** Let `V` be the group of the rational vectors, with the basis `x₀, x₁, …`. Let `T` be
its quotient by the integer vectors: two vectors have the same class in `T` if their coordinates
differ by integers. Both groups are divisible, and so is the product `D = V × T`.

**A homomorphism that encodes `f`.** There is a homomorphism `κ` with values in `T` that takes `x_k`
to `0` for every `k`, and `x_k / 2` to the class of `x_m / 2` if `k = f m`. For example, if
`f 5 = 3`, then `κ (x₃ / 2)` is the class of `x₅ / 2`. In general, `κ v` is the class of a vector
whose coordinate at `m` is that of `v` at `f m`; only finitely many of these are not `0`, because
`f` is injective. The domain `V'` of `κ` consists of the rational vectors whose coordinate at `k` is
an integer unless `k` is a value of `f`. So `x_k / 2` is in `V'` iff `k` is in the range of `f`.

**Two divisible closures.** Let `A = V' × T`. Two injective homomorphisms from `A` to `D` are given
by `h₁ (v, u) = (v, u)` and `h₂ (v, u) = (v, u + κ v)`. Both are divisible closures of `A`. Indeed,
let `(v, u) ≠ 0` be in `D`. Some multiple `(n v, n u) ≠ 0` has an integer vector `n v` as its first
component. It is in `A`, and since `κ (n v) = 0`, both `h₁` and `h₂` take it to itself.

**The range of `f`.** By assumption there is an isomorphism `e` from `D` to `D` with
`e (h₁ a) = h₂ a` for all `a` in `A`. Given `k`, let `c` be a vector whose class is the second
component of `e (x_k / 2, 0)`. This can be computed for every `k`. If `k = f m`, then `(x_k / 2, 0)`
is in `A`, so `e (x_k / 2, 0) = (x_k / 2, κ (x_k / 2))`, and `c` is in the class of `x_m / 2`. Hence
the coordinate of `c` at `m` is `1/2` plus an integer, which is not `0`. In the example, `c` has a
coordinate other than `0` at `5`. So `k` is in the range of `f` iff `f m = k` for some `m` below a
bound from which on the coordinates of `c` are `0`. To decide this, only finitely many `m` have to
be checked.

**The group `A` is a set of the model.** This needs an argument, because `V'` need not be one: to
decide whether `x_k / 2` is in `V'` is to decide whether `k` is in the range of `f`, and in general
`RCA₀` alone cannot do this. So the elements of `A` are given not as the pairs `(v, u)` but as the
triples `(v, κ v, u)`. It is decidable whether `(v, t, u)` is such a triple. The only difficulty is
to decide whether `v` is in `V'`: for every `k` at which the coordinate of `v` is not an integer,
one has to find an `m` with `f m = k`. If `t = κ v`, every vector of the class `t` has a coordinate
other than `0` at this `m`. So the search for `m` is bounded, as before. -/
theorem RCA₀.rangeInj_of_divisibleClosureUnique (h : DivisibleClosureUnique 𝔐) : RangeInj 𝔐 := by
  intro f hf' hf
  obtain ⟨T, π, hπ, hπs, hπ0⟩ := exists_quotient (codeSet_intVec_mem (𝔐 := 𝔐))
  obtain ⟨A, h₁, h₂, hh₁, hh₂, hA⟩ := exists_two_closures hf' hf hπ hπs hπ0
  obtain ⟨e, he, heh⟩ := h A _ _ h₁ h₂ hh₁ hh₂
  -- a rational vector `c k` whose class is the second component of `e (x_k / 2, 0)`
  let c (k : 𝔐.N) : (ratSpace 𝔐).Elem := (ratSpace 𝔐).ofCode (prodEquiv _ _ (e
    ((prodEquiv (ratSpace 𝔐).toAbGroupCode T).symm ((ratOf (2 : 𝔐.N))⁻¹ • basisVec k, 0)))).2.code
  have hc : Model.DefinableFn (k := 1) fun v ↦ (c (v 0)).code :=
    .code_ofCode (.code_prodEquiv_snd (.code_hom he (.code_prodEquiv_symm (by rm_definability)
      (.const _))))
  -- `k = f m` is possible only for the `m` below the bound of `c k`
  have hrange (k : 𝔐.N) : k ∈ Set.range f ↔ ∃ m < coordBound (c k), f m = k := by
    refine ⟨?_, fun ⟨m, _, h⟩ ↦ ⟨m, h⟩⟩
    rintro ⟨m, rfl⟩
    -- the coordinate of `c (f m)` at `m` is `1 / 2` up to an integer, hence not an integer
    refine ⟨m, lt_coordBound fun hm ↦ inv_two_notMem_ratInt (𝔐 := 𝔐) ?_, rfl⟩
    obtain ⟨a, ha₁, ha₂⟩ := hA _ _ (isKappa_half hf m)
    have hcm : c (f m) - (ratOf (2 : 𝔐.N))⁻¹ • basisVec m ∈ intVec 𝔐 := by
      rw [← hπ0, map_sub, hπs, ← ha₁, heh, ha₂, AddEquiv.apply_symm_apply, _root_.sub_self]
    simpa [sub_eq_add_neg] using (ratInt 𝔐).sub_mem hm (hcm m)
  have : Set.range f = {k | ∃ m < coordBound (c k), f m = k} := Set.ext hrange
  rw [this]
  exact RCA₀.setOf_mem

/-- Over `RCA₀`, the statement that every countable divisible abelian group is injective is
equivalent to arithmetical comprehension ([Simpson2009], Theorem III.6.5, `1 ↔ 2`). -/
theorem RCA₀.divisibleInjective_iff_aca : DivisibleInjective 𝔐 ↔ ACA 𝔐 := by
  refine ⟨fun h ↦ aca_iff_rangeInj.2 (rangeInj_of_divisibleClosureUnique
    (divisibleClosureUnique_of_divisibleInjective h)), fun h ↦ ?_⟩
  have : ACA₀ 𝔐 := (aca₀_iff 𝔐).2 ⟨‹RCA₀ 𝔐›, h⟩
  exact ACA₀.divisibleInjective

/-- Over `RCA₀`, the uniqueness of divisible closures is equivalent to arithmetical comprehension
([Simpson2009], Theorem III.6.5, `1 ↔ 3`). -/
theorem RCA₀.divisibleClosureUnique_iff_aca : DivisibleClosureUnique 𝔐 ↔ ACA 𝔐 :=
  ⟨fun h ↦ aca_iff_rangeInj.2 (rangeInj_of_divisibleClosureUnique h), fun h ↦
    divisibleClosureUnique_of_divisibleInjective (divisibleInjective_iff_aca.2 h)⟩

end Reversal

/-- `ACA₀` is `RCA₀` plus the statement that every countable divisible abelian group is injective
([Simpson2009], Theorem III.6.5). -/
theorem aca₀_iff_divisibleInjective (𝔐 : Model.{u}) :
    ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, DivisibleInjective 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.divisibleInjective_iff_aca.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.divisibleInjective_iff_aca.1 h⟩⟩

/-- `ACA₀` is `RCA₀` plus the uniqueness of divisible closures ([Simpson2009], Theorem
III.6.5). -/
theorem aca₀_iff_divisibleClosureUnique (𝔐 : Model.{u}) :
    ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, DivisibleClosureUnique 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.divisibleClosureUnique_iff_aca.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.divisibleClosureUnique_iff_aca.1 h⟩⟩

end ReverseMath
