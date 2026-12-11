module

public import ReverseMath.Principles.AnalyticSeparation
public import ReverseMath.Principles.Comparability
public import ReverseMath.Principles.OrderingEmbedding
public import ReverseMath.Principles.RamseyBounding

/-!
# Comparability of well-orderings implies `ATR₀`

`CWO` says that any two countable well-orderings are comparable: one of them is isomorphic to an
initial segment of the other. Over [`RCA₀`](##ReverseMath.RCA₀), this basic fact about countable
ordinals is equivalent to arithmetical transfinite recursion, [`ATR`](##ReverseMath.ATR)
([Simpson2009], Theorem V.6.8; earlier versions are due to [Steel1976] and [Friedman1975]).

[`Principles.Comparability`](##ReverseMath.Principles.Comparability) proves that
[`ATR₀`](##ReverseMath.ATR₀) implies `CWO`. This file proves the converse. It follows that `ATR` is
also equivalent to `Σ¹₁` bounding ([Simpson2009], Theorem V.6.9): if a `Σ¹₁` formula defines a class
of countable well-orderings, then these have a common upper bound.

## Main definitions

* `Sigma11Bounding`: `Σ¹₁` bounding. For every `Σ¹₁` class of countable well-orderings there is a
  well-ordering such that every ordering in the class is isomorphic to an initial segment of it.

## Main results

* `RCA₀.aca_of_cwo`: comparability implies arithmetical comprehension ([Simpson2009], Lemma V.6.1).
* `ACA₀.exists_forall_isInitIso_of_cwo`: if any two well-orderings are comparable, then for two
  sequences `Xₙ` and `Yₙ` of well-orderings there is a sequence of maps that compare `Xₙ` with `Yₙ`.
* `ACA₀.sigma11Sep_of_cwo`: comparability implies `Σ¹₁` separation.
* `RCA₀.atr_iff_cwo`: `ATR ↔ CWO` ([Simpson2009], Theorem V.6.8).
* `RCA₀.atr_iff_sigma11Bounding`: `ATR ↔ Sigma11Bounding` ([Simpson2009], Theorem V.6.9).

## Implementation notes

### Comparability implies arithmetical comprehension

It is enough that the range of every injective function `f` on the numbers exists
([`RCA₀.aca_iff_rangeInj`](##ReverseMath.RCA₀.aca_iff_rangeInj)). Order the numbers by their values
under `f`, so that `m` comes before `n` iff `f m < f n`, and compare this well-ordering with the
usual order of the numbers. The comparison gives a function `g` that lists all numbers in the new
order, so `f (g 0) < f (g 1) < ⋯` are the values of `f` in increasing order. For example, if `f`
takes the values `5, 2, 7, 9, 11, …`, then `g` takes the values `1, 0, 2, 3, 4, …`. An increasing
list satisfies `n ≤ f (g n)`. So `n` is in the range of `f` iff it is one of the numbers
`f (g 0), …, f (g n)`, and `RCA₀` proves that the set of these `n` exists.

### Comparability implies `Σ¹₁` separation

`Σ¹₁` separation implies `ATR`
([`RCA₀.atr_of_sigma11Sep`](##ReverseMath.RCA₀.atr_of_sigma11Sep)). So let `P` and `Q` be disjoint
`Σ¹₁` predicates of numbers. The task is to find a set that contains every `n` with `P n` and no `n`
with `Q n`. By the `Σ¹₁` normal form
([`ACA₀.exists_lo_iff_not_wo`](##ReverseMath.ACA₀.exists_lo_iff_not_wo)) there are linear orderings
`Xₙ` and `Yₙ` such that

* `P n` holds iff `Xₙ` is not a well-ordering,
* `Q n` holds iff `Yₙ` is not a well-ordering.

The proof turns the question whether `Yₙ` is a well-ordering into a question about lengths of
well-orderings. The tool is the ordering `V ∗ Y` for two orderings `V` and `Y`: the Kleene–Brouwer
ordering of the tree of those finite sequences of pairs whose first components descend in `V` and
whose second components descend in `Y`. It has two properties
([`Principles.OrderingEmbedding`](##ReverseMath.Principles.OrderingEmbedding)):

* If `V` or `Y` is a well-ordering, then so is `V ∗ Y`.
* If `V` is a well-ordering and the linear ordering `Y` is not, then `V` embeds in `V ∗ Y`, that is,
  there is an order-preserving map from `V` to `V ∗ Y`.

The proof has three steps.

1. *The choice of `U`.* If `P n` holds, then `Q n` does not, so `Yₙ` is a well-ordering, and so is
   `V ∗ Yₙ` for every `V`. The orderings `V ∗ Yₙ`, for all `V` and all `n` with `P n`, form a `Σ¹₁`
   class. So there is a well-ordering `U` that embeds in none of them
   ([`exists_wo_not_isOrdEmb_of_sigma11`](##ReverseMath.ACA₀.exists_wo_not_isOrdEmb_of_sigma11)).
2. *Two cases.* Let `Zₙ = U ∗ Yₙ`. This is a well-ordering for every `n`, because `U` is one. If
   `P n` holds, then `U` does not embed in `Zₙ`, by the choice of `U`, applied to `V = U`. If `Q n`
   holds, then `Yₙ` is not a well-ordering, so `U` embeds in `Zₙ`. So the numbers `n` such that `U`
   does not embed in `Zₙ` separate `P` from `Q`.
3. *These `n` form a set.* "`U` embeds in `Zₙ`" quantifies over functions, so arithmetical
   comprehension does not apply to it. But let `Fₙ` be a comparison map between `Zₙ` and `U`, that
   is, an isomorphism of one of them onto an initial segment of the other, as a set of pairs
   `⟪z, u⟫`. Then `U` embeds in `Zₙ` iff every `u` in `U` occurs in a pair of `Fₙ`, and this is an
   arithmetical condition on `n` if the maps `F₀, F₁, …` are given as one set.

### A sequence of comparison maps

It remains to find this sequence `F₀, F₁, …`. `CWO` gives a comparison map for each `n`, but to
collect these maps into one set is a choice of sets, which is not an instance of arithmetical
comprehension. Instead, `CWO` is applied only once, to two sums that contain all the orderings `Zₙ`
and `U`.

The first idea is to compare `Z₀ + Z₁ + ⋯` with `U + U + ⋯`. This fails, because the summands do not
stay aligned. If `Z₀` has two elements and `U` has three, then the first element of `Z₁` is mapped
to the last element of the first `U`, and the map gives no comparison of `Z₁` with `U`.

The remedy is to replace the summands by blocks that are equally long. For each `n`, let

* `Aₙ = Zₙ + U + Zₙ + U + ⋯`,
* `Bₙ = U + Zₙ + U + Zₙ + ⋯`.

Each of the two blocks embeds in the other by a shift, which maps every summand to the next summand
of the other block. Here are the two blocks if `Zₙ` consists of `a < b`, and `U` of `0 < 1 < 2`:

```
Aₙ :  a b | 0 1 2 | a b | 0 1 2 | ⋯
Bₙ :  0 1 2 | a b | 0 1 2 | a b | ⋯
```

The shift maps the first `a b` of `Aₙ` to the first `a b` of `Bₙ`, then the first `0 1 2` of `Aₙ` to
the second `0 1 2` of `Bₙ`, and so on. A comparison map between `Aₙ` and `Bₙ` leaves no gaps, so it
maps the first `a b` of `Aₙ` to the first two elements `0 1` of `Bₙ`. This part of it is an
isomorphism of `Zₙ` onto the initial segment `0 < 1` of `U`. The element `2` of `U` is not in the
range of this part, so `U` does not embed in `Zₙ`.

Now let `F` be a comparison map between `A₀ + A₁ + ⋯` and `B₀ + B₁ + ⋯`. The blocks stay aligned
(`ACA₀.eq_of_pair_mem_isIsoSeg_ordSum`): for every `n`, `F` maps elements of `Aₙ` only to `Bₙ`, and
no other elements to `Bₙ`.

This is proved by induction on `n`. Suppose that it holds for all blocks before `n`. Then `F` maps
no element of `Aₙ` to a block before `Bₙ`. Suppose that `F` maps an element `a` of `Aₙ` to a block
after `Bₙ`. Then all of `Bₙ` lies below the image of `a`, so it is in the range of `F`, and the
converse of `F` embeds `Bₙ` in the part of `Aₙ` below `a`. Followed by the shift from `Aₙ` to `Bₙ`,
this embeds `Bₙ` in itself, and it moves the image of `a` under the shift down. But an embedding of
a well-ordering in itself moves no element down
([`RCA₀.not_ordLT_of_isOrdEmb`](##ReverseMath.RCA₀.not_ordLT_of_isOrdEmb)). The same argument with
the two sums exchanged shows that `F` maps no element of another block to `Bₙ`.

So the part of `F` between the first summand `Zₙ` of `Aₙ` and the first summand `U` of `Bₙ` is a
comparison map `Fₙ` between `Zₙ` and `U`. All `Fₙ` are obtained from the single set `F`, so they
form a sequence. The argument works for any two sequences of well-orderings, and
`ACA₀.exists_forall_isInitIso_of_cwo` states it in this generality.

### `Σ¹₁` bounding

Given a `Σ¹₁` class of well-orderings, `ACA₀` proves that some well-ordering `Y` embeds in none of
them, as in step 1 above. `ATR₀` proves comparability, so each of them is isomorphic to an initial
segment of `Y`.

Conversely, let `X` and `Y` be well-orderings. The class whose members are `X` and `Y` is `Σ¹₁`, so
by `Σ¹₁` bounding both are isomorphic to initial segments of one well-ordering, and hence
comparable. So `Σ¹₁` bounding implies `CWO`, and `CWO` implies `ATR`.

### Comparison with Simpson's proof

The idea of the proof is Simpson's: to separate `P` from `Q` by comparing `U` with orderings of the
form `V ∗ Yₙ`, for all `n` at once. The details differ in three points.

* *The sums.* Simpson takes a well-ordering `W` that is longer than `U` and all `Zₙ`, and compares
  the sum of the blocks `Zₙ + W + W + ⋯` with the sum of the blocks `W + W + W + ⋯`. The alternating
  blocks need no such `W`.
* *The orderings `Zₙ`.* Simpson takes `Zₙ = (U + Xₙ) ∗ Yₙ`, because his condition on `U` speaks
  only of those `V ∗ Yₙ` where `V` is not a well-ordering. If `P n` holds, `U + Xₙ` is such a `V`,
  but `U` is not. Step 1 allows every `V`, so `Zₙ = U ∗ Yₙ` is enough.
* *The condition on `U`.* Simpson asks that `U` is longer than `V ∗ Yₙ` for every `n` and every
  linear ordering `V` that is not a well-ordering. If some `Yₙ` is not a well-ordering, then neither
  is `V ∗ Yₙ` for these `V`, so no `U` satisfies the condition as stated. The proof uses it only for
  those `n` with `P n`, and step 1 states it only for them.

## See also

* [`Principles.Comparability`](##ReverseMath.Principles.Comparability): `ATR₀` proves `CWO`.
* [`Principles.OrderingEmbedding`](##ReverseMath.Principles.OrderingEmbedding): embeddings, and the
  ordering `X ∗ Y`.
* [`Principles.OrderingSum`](##ReverseMath.Principles.OrderingSum): sums of orderings.
* [`Principles.AnalyticSeparation`](##ReverseMath.Principles.AnalyticSeparation): `Σ¹₁` separation
  is equivalent to `ATR`.

## References

* [Friedman1975]
* [Simpson2009]
* [Steel1976]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open Model

/-! ## Comparability implies arithmetical comprehension -/

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {f : 𝔐.N → 𝔐.N}

/-- The numbers, ordered by their values under `f`: `m` comes before `n` iff `f m ≤ f n`. -/
private def valueOrd (f : 𝔐.N → 𝔐.N) : Set 𝔐.N := {p | f (π₁ p) ≤ f (π₂ p)}

/-- The ordering of the numbers by the values of an injection `f` is a well-ordering: `f` maps a
descending sequence in it to a descending sequence of numbers. -/
private lemma wo_valueOrd (hf : f ∈ 𝔐.funs) (hinj : Function.Injective f) : WO (valueOrd f) where
  lo := { left_mem_field := fun _ ↦ by simp [valueOrd]
          right_mem_field := fun _ ↦ by simp [valueOrd]
          antisymm := fun h h' ↦ hinj (le_antisymm (by simpa [valueOrd] using h)
            (by simpa [valueOrd] using h'))
          trans := fun h h' ↦ by
            simp only [valueOrd, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair] at h h' ⊢
            exact h.trans h'
          total := fun _ _ ↦ by simpa [valueOrd] using le_total _ _ }
  wf := by
    rintro ⟨g, hg, hdesc⟩
    refine wo_leSet.wf ⟨fun n ↦ f (g n), fun_mem (by rm_definability), fun n ↦ ?_⟩
    obtain ⟨h, hne⟩ := hdesc n
    rw [ordLT_leSet]
    exact lt_of_le_of_ne (by simpa [valueOrd] using h) (hinj.ne hne)

/-- If the numbers in their usual order are isomorphic to an initial segment of the ordering by the
values of an injection `f`, then the range of `f` exists.

Let `g` be the isomorphism. Then `f (g 0) < f (g 1) < ⋯`, and so `n ≤ f (g n)` for every `n`. Every
number `m` is a value of `g`: otherwise `m` comes after all values of `g`, so `f (g k) ≤ f m` for
every `k`, which is false for `k = f m + 1`. So `n` is in the range of `f` iff `f (g k) = n` for
some `k`, and then `k ≤ f (g k) = n`. This bound on `k` makes the condition `Δ⁰₁`. -/
private lemma range_mem_of_isInitIso (hf : f ∈ 𝔐.funs) (hinj : Function.Injective f)
    {G : Set 𝔐.N} (hG : G ∈ 𝔐.sets) (h : IsInitIso leSet (valueOrd f) G) :
    Set.range f ∈ 𝔐.sets := by
  have hlo := (wo_valueOrd hf hinj).lo
  obtain ⟨g, hg, rfl⟩ := exists_mem_funs_of_isFunction hG (fun n ↦ h.2 n (mem_field_leSet n))
    (fun n m m' ↦ h.1.eq_of_pair hlo.toPO) fun p _ ↦ ⟨π₁ p, π₂ p, (pair_unpair p).symm⟩
  have hle (n m : 𝔐.N) : n ≤ m ↔ f (g n) ≤ f (g m) := by
    simpa [valueOrd] using h.1.order (pair_mem_graph.2 rfl) (pair_mem_graph.2 rfl)
  have hid (n : 𝔐.N) : n ≤ f (g n) :=
    le_apply_of_strictMono (f := fun n ↦ f (g n)) (fun_mem (by rm_definability))
      (fun n m hnm ↦ lt_of_not_ge fun hmn ↦ hnm.not_ge ((hle m n).2 hmn)) n
  have hsurj (m : 𝔐.N) : ∃ k, g k = m := by
    by_contra! hne
    have hlt : ¬OrdLT (valueOrd f) m (g (f m + 1)) := fun hlt ↦ by
      obtain ⟨k, hk⟩ := h.1.right_initial (pair_mem_graph.2 rfl) hlt
      exact hne k (pair_mem_graph.1 hk).symm
    have : f (g (f m + 1)) ≤ f m := by
      simpa [valueOrd] using (hlo.not_ordLT_iff (by simp [valueOrd]) (by simp [valueOrd])).1 hlt
    exact absurd ((hid (f m + 1)).trans this) (by simp)
  have : Set.range f = {n | ∃ k < n + 1, f (g k) = n} := by
    ext n
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨k, rfl⟩ := hsurj m
      exact ⟨k, lt_succ_iff_le.2 (hid k), rfl⟩
    · rintro ⟨k, -, rfl⟩
      exact ⟨g k, rfl⟩
  rw [this]
  exact setOf_mem

/-- **Comparability implies arithmetical comprehension** over `RCA₀` ([Simpson2009], Lemma V.6.1).
It is enough that the range of every injection `f` exists. Compare the numbers ordered by the values
of `f` with the numbers in their usual order.

* If the usual order is isomorphic to an initial segment of the ordering by values, the range of `f`
  exists by the previous lemma.
* Otherwise the ordering by values is isomorphic to an initial segment of the usual order. This
  segment contains all numbers, since by the pigeonhole principle no injection maps all numbers to
  numbers below some `k`. So the converse of the isomorphism is as in the first case. -/
theorem aca_of_cwo (h : CWO 𝔐) : ACA 𝔐 := by
  refine aca_iff_rangeInj.2 fun f hf hinj ↦ ?_
  have hX : valueOrd f ∈ 𝔐.sets := by
    unfold valueOrd
    exact setOf_mem
  have hwo := wo_valueOrd hf hinj
  rcases h _ hX _ leSet_mem hwo wo_leSet with ⟨F, hF, hFi⟩ | ⟨G, hG, hGi⟩
  · refine range_mem_of_isInitIso hf hinj (revOrd_mem hF) (hFi.1.isInitIso_revOrd fun k _ ↦ ?_)
    -- if `k` is not a value of `F`, then all values are below `k`, against the pigeonhole principle
    by_contra! hk
    obtain ⟨g, hg, rfl⟩ := exists_mem_funs_of_isFunction hF
      (fun n ↦ hFi.2 n (by simp [valueOrd])) (fun n m m' ↦ hFi.1.eq_of_pair wo_leSet.lo.toPO)
      fun p _ ↦ ⟨π₁ p, π₂ p, (pair_unpair p).symm⟩
    obtain ⟨x, -, y, -, hxy, he⟩ := exists_lt_apply_eq (H := {x | x = x}) (k := k) setOf_mem
      (fun n ↦ ⟨n + 1, rfl, lt_add_one n⟩) hg fun n _ ↦ lt_of_not_ge fun hle ↦ by
        obtain ⟨i, hi⟩ : ∃ i, ⟪i, k⟫ ∈ graph g := by
          rcases hle.lt_or_eq with hlt | rfl
          · exact hFi.1.right_initial (pair_mem_graph.2 rfl) (ordLT_leSet.2 hlt)
          · exact ⟨n, pair_mem_graph.2 rfl⟩
        exact hk i hi
    exact hxy.ne (hFi.1.eq_of_pair_right hwo.lo.toPO (pair_mem_graph.2 rfl)
      (pair_mem_graph.2 he))
  · exact range_mem_of_isInitIso hf hinj hG hGi

end RCA₀

/-! ## Comparing two sums block by block -/

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {A B F : Set 𝔐.N} {n m a b : 𝔐.N}

/-- One half of the induction step for `eq_of_pair_mem_isIsoSeg_ordSum`: `F` maps no element `a` of
`Aₙ` to a block `Bₘ` with `n < m`, if it maps elements of `Aᵢ` only to `Bᵢ` for every `i < n`.

Suppose that `F` maps `a` to such a block. Then all of `Bₙ` lies below the image of `a`, so it is in
the range of `F`. Its elements are images of elements below `a`. These lie in `Aₙ`, because `F` maps
the elements of an earlier block `Aᵢ` to `Bᵢ`. So the converse of `F` gives an embedding `φ` of `Bₙ`
in the part of `Aₙ` below `a`. Let `e` be an embedding of `Aₙ` in `Bₙ`. Then `x ↦ e (φ x)` embeds
`Bₙ` in itself. It moves `e a` down, because `φ (e a)` is below `a`. This is impossible in a
well-ordering. -/
private lemma not_lt_of_pair_mem (hB : B ∈ 𝔐.sets) (hA : A ∈ 𝔐.sets) (hF : F ∈ 𝔐.sets)
    (hAw : ∀ n, LO (column A n)) (hBw : ∀ n, WO (column B n))
    (hAB : ∃ e ∈ 𝔐.funs, IsOrdEmb (column A n) (column B n) e)
    (h : IsIsoSeg (ordSum A) (ordSum B) F)
    (ih : ∀ i < n, ∀ x m y : 𝔐.N, ⟪⟪i, x⟫, ⟪m, y⟫⟫ ∈ F → m = i)
    (hab : ⟪⟪n, a⟫, ⟪m, b⟫⟫ ∈ F) : ¬n < m := by
  intro hnm
  obtain ⟨e, he, hee⟩ := hAB
  have hAo := lo_ordSum hAw
  have hBo := lo_ordSum fun n ↦ (hBw n).lo
  have haA : a ∈ field (column A n) := pair_mem_field_ordSum.1 (h.left_mem_field hab)
  have hbB : b ∈ field (column B m) := pair_mem_field_ordSum.1 (h.right_mem_field hab)
  -- the whole block `Bₙ` is below `⟪m, b⟫`, so it is mapped to the part of `Aₙ` below `a`
  obtain ⟨φ, hφ, hφF⟩ := exists_fun_of_forall_mem (D := fun x ↦ x ∈ field (column B n))
    (R := fun x y ↦ ⟪⟪n, y⟫, ⟪n, x⟫⟫ ∈ F ∧ OrdLT (column A n) y a) fun x hx ↦ by
      have hlt : OrdLT (ordSum B) ⟪n, x⟫ ⟪m, b⟫ := ordLT_ordSum.2 (.inr ⟨hnm, hx, hbB⟩)
      obtain ⟨p, hp⟩ := h.right_initial hab hlt
      have hpa : OrdLT (ordSum A) p ⟪n, a⟫ :=
        h.revOrd.ordLT hBo.toPO (pair_mem_revOrd.2 hp) (pair_mem_revOrd.2 hab) hlt
      rw [← pair_unpair p] at hp hpa
      rcases ordLT_ordSum.1 hpa with ⟨hi, hlt'⟩ | ⟨hi, -⟩
      · rw [hi] at hp hlt'
        exact ⟨_, hp, hlt'⟩
      · exact absurd (ih _ hi _ _ _ hp) hi.ne'
  have hφe : IsOrdEmb (column B n) (column A n) φ := by
    refine ⟨fun x hx ↦ (hAw n).ordLT_left_mem_field (hφF x hx).2, fun x y hxy ↦ ?_⟩
    have hx := (hφF x ((hBw n).lo.ordLT_left_mem_field hxy)).1
    have hy := (hφF y ((hBw n).lo.ordLT_right_mem_field hxy)).1
    have hlt := h.revOrd.ordLT hBo.toPO (pair_mem_revOrd.2 hx) (pair_mem_revOrd.2 hy)
      (ordLT_ordSum.2 (.inl ⟨rfl, hxy⟩))
    exact (ordLT_ordSum.1 hlt).elim (·.2) fun h ↦ absurd h.1 (_root_.lt_irrefl _)
  exact RCA₀.not_ordLT_of_isOrdEmb (RCA₀.column_mem hB n) (hBw n)
    (f := fun x ↦ e (φ x)) (RCA₀.fun_mem (by rm_definability)) (hee.comp hφe) (e a)
    (hee.2 _ _ (hφF (e a) (hee.1 a haA)).2)

/-- **A comparison map between sums respects the blocks.** Let `F` be an isomorphism of an initial
segment of `A₀ + A₁ + ⋯` onto an initial segment of `B₀ + B₁ + ⋯`, where for every `n` the
well-orderings `Aₙ` and `Bₙ` embed in each other. Then `F` maps elements of `Aₙ` only to elements of
`Bₙ`. In the statement, `⟪n, a⟫` is the element `a` of `Aₙ`, and `⟪m, b⟫` the element `b` of
`Bₘ`. -/
theorem eq_of_pair_mem_isIsoSeg_ordSum (hA : A ∈ 𝔐.sets) (hB : B ∈ 𝔐.sets) (hF : F ∈ 𝔐.sets)
    (hAw : ∀ n, WO (column A n)) (hBw : ∀ n, WO (column B n))
    (hAB : ∀ n, ∃ e ∈ 𝔐.funs, IsOrdEmb (column A n) (column B n) e)
    (hBA : ∀ n, ∃ e ∈ 𝔐.funs, IsOrdEmb (column B n) (column A n) e)
    (h : IsIsoSeg (ordSum A) (ordSum B) F) (hab : ⟪⟪n, a⟫, ⟪m, b⟫⟫ ∈ F) : n = m := by
  -- strong induction on `n`: `F` maps elements of `Aₙ` only to `Bₙ`, and no other elements to `Bₙ`
  have key (n : 𝔐.N) : ∀ m : 𝔐.N, (∀ a b : 𝔐.N, ⟪⟪n, a⟫, ⟪m, b⟫⟫ ∈ F → m = n) ∧
      ∀ a b : 𝔐.N, ⟪⟪m, a⟫, ⟪n, b⟫⟫ ∈ F → m = n := by
    refine transfinite_induction RCA₀.leSet_mem RCA₀.wo_leSet.wf (P := fun n ↦ ∀ m : 𝔐.N,
      (∀ a b : 𝔐.N, ⟪⟪n, a⟫, ⟪m, b⟫⟫ ∈ F → m = n) ∧
      ∀ a b : 𝔐.N, ⟪⟪m, a⟫, ⟪n, b⟫⟫ ∈ F → m = n) (fun n ih ↦ ?_) n
    replace ih (i : 𝔐.N) (hi : i < n) := ih i (ordLT_leSet.2 hi)
    refine fun m ↦ ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · rcases lt_trichotomy m n with hlt | rfl | hlt
      · exact ((ih m hlt n).2 a b hab).symm
      · rfl
      · exact absurd hlt (not_lt_of_pair_mem hB hA hF (fun n ↦ (hAw n).lo) hBw (hAB n) h
          (fun i hi x m y ↦ (ih i hi m).1 x y) hab)
    · rcases lt_trichotomy m n with hlt | rfl | hlt
      · exact ((ih m hlt n).1 a b hab).symm
      · rfl
      · exact absurd hlt (not_lt_of_pair_mem hA hB (RCA₀.revOrd_mem hF) (fun n ↦ (hBw n).lo) hAw
          (hBA n) h.revOrd
          (fun i hi x m y hxy ↦ (ih i hi m).2 y x (pair_mem_revOrd.1 hxy))
          (pair_mem_revOrd.2 hab))
  exact ((key n m).1 a b hab).symm

end ACA₀

/-! ## Comparison maps

A comparison map between `X` and `Y` is an isomorphism `F` of an initial segment of `X` onto an
initial segment of `Y` such that the domain of `F` is all of `X` or the range of `F` is all of `Y`.
-/

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X Y F : Set 𝔐.N} {p q : 𝔐.N}

/-- Along a comparison map `F`, every element `p` of `X` can be compared with every element `q` of
`Y`: `F` maps `p` to some `q' <_Y q`, or it maps some `p' ≤_X p` to `q`. -/
private lemma IsIsoSeg.lt_or_le (h : IsIsoSeg X Y F) (hX : LO X) (hY : LO Y)
    (hmax : (∀ i ∈ field X, ∃ k, ⟪i, k⟫ ∈ F) ∨ ∀ k ∈ field Y, ∃ i, ⟪i, k⟫ ∈ F)
    (hp : p ∈ field X) (hq : q ∈ field Y) :
    (∃ q', ⟪p, q'⟫ ∈ F ∧ OrdLT Y q' q) ∨ ∃ p', ⟪p', q⟫ ∈ F ∧ ⟪p', p⟫ ∈ X := by
  rcases hmax with htot | honto
  · obtain ⟨q', hq'⟩ := htot p hp
    by_cases hlt : OrdLT Y q' q
    · exact .inl ⟨q', hq', hlt⟩
    · have hle := (hY.not_ordLT_iff hq (h.right_mem_field hq')).1 hlt
      obtain ⟨p', hp'⟩ : ∃ p', ⟪p', q⟫ ∈ F := by
        by_cases heq : q = q'
        · exact ⟨p, heq ▸ hq'⟩
        · exact h.right_initial hq' ⟨hle, heq⟩
      exact .inr ⟨p', hp', (h.order hp' hq').2 hle⟩
  · obtain ⟨p', hp'⟩ := honto q hq
    by_cases hlt : OrdLT X p p'
    · obtain ⟨q', hq'⟩ := h.left_initial hp' hlt
      exact .inl ⟨q', hq', h.ordLT hX.toPO hq' hp' hlt⟩
    · exact .inr ⟨p', hp', (hX.not_ordLT_iff (h.left_mem_field hp') hp).1 hlt⟩

end Model

/-- If any two well-orderings are comparable, there is a comparison map `F` between two given
well-orderings `X` and `Y`. Comparability gives an isomorphism of `X` onto an initial segment of
`Y`, or one of `Y` onto an initial segment of `X`. In the second case, `F` is its converse. -/
private lemma exists_isIsoSeg_of_cwo {𝔐 : Model.{u}} [RCA₀ 𝔐] (h : CWO 𝔐) {X Y : Set 𝔐.N}
    (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) (hXw : WO X) (hYw : WO Y) :
    ∃ F ∈ 𝔐.sets, IsIsoSeg X Y F ∧
      ((∀ i ∈ field X, ∃ k, ⟪i, k⟫ ∈ F) ∨ ∀ k ∈ field Y, ∃ i, ⟪i, k⟫ ∈ F) := by
  rcases h _ hX _ hY hXw hYw with ⟨F, hF, hi⟩ | ⟨F, hF, hi⟩
  · exact ⟨F, hF, hi.1, .inl hi.2⟩
  · exact ⟨Model.revOrd F, RCA₀.revOrd_mem hF, hi.1.revOrd,
      .inr fun k hk ↦ (hi.2 k hk).imp fun _ ↦ pair_mem_revOrd.2⟩

/-! ## Alternating sums

The sums `V + W + V + W + ⋯` and `W + V + W + V + ⋯` embed in each other by a shift.
-/

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {V W : Set 𝔐.N} {i : 𝔐.N}

/-- The sequence `V, W, V, W, …`: the column `i` is `V` for even `i` and `W` for odd `i`. -/
private def altSeq (V W : Set 𝔐.N) : Set 𝔐.N :=
  {p | ((∃ k ≤ π₁ p, π₁ p = 2 * k) ∧ π₂ p ∈ V) ∨ ((¬∃ k ≤ π₁ p, π₁ p = 2 * k) ∧ π₂ p ∈ W)}

end Model

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {V W : Set 𝔐.N} {i : 𝔐.N}

/-- `i + 1` is even iff `i` is not even. -/
private lemma even_succ_iff (i : 𝔐.N) :
    (∃ k ≤ i + 1, i + 1 = 2 * k) ↔ ¬∃ k ≤ i, i = 2 * k := by
  have hodd (i : 𝔐.N) : (∃ k ≤ i, i = 2 * k) ∨ ∃ k ≤ i, i = 2 * k + 1 := by
    refine induction (P := fun i ↦ (∃ k ≤ i, i = 2 * k) ∨ ∃ k ≤ i, i = 2 * k + 1)
      (.inl ⟨0, le_rfl, by simp⟩) (fun i ih ↦ ?_) i
    rcases ih with ⟨k, hk, hi⟩ | ⟨k, hk, hi⟩
    · exact .inr ⟨k, hk.trans (lt_add_one i).le, by rw [← hi]⟩
    · exact .inl ⟨k + 1, by simpa using hk, by
        rw [hi, mul_add, mul_one, ← one_add_one_eq_two, _root_.add_assoc]⟩
  constructor
  · rintro ⟨k, -, hk⟩ ⟨l, -, hl⟩
    exact RCA₀.two_mul_add_one_ne_two_mul l k (hl ▸ hk)
  · intro h
    obtain ⟨k, hk, hi⟩ := (hodd i).resolve_left h
    exact ⟨k + 1, by simpa using hk, by
      rw [hi, mul_add, mul_one, ← one_add_one_eq_two, _root_.add_assoc]⟩

/-- The first member of the sequence `V, W, V, W, …` is `V`. -/
private lemma column_altSeq_zero : column (altSeq V W) 0 = V := by
  ext x
  simp [altSeq]

/-- Without its first member, the sequence `V, W, V, W, …` is the sequence `W, V, W, V, …`. -/
private lemma column_altSeq_succ : column (altSeq V W) (i + 1) = column (altSeq W V) i := by
  ext x
  simp only [mem_column, altSeq, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair, even_succ_iff, not_not]
  exact Or.comm

/-- `V + W + V + W + ⋯` is a well-ordering if `V` and `W` are. -/
private lemma wo_ordSum_altSeq (hV : WO V) (hW : WO W) : WO (ordSum (altSeq V W)) := by
  refine RCA₀.wo_ordSum fun i ↦ ?_
  by_cases hi : ∃ k ≤ i, i = 2 * k
  · have : column (altSeq V W) i = V := by
      ext x
      simp only [mem_column, altSeq, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair, hi, true_and,
        not_true_eq_false, false_and, or_false]
    rwa [this]
  · have : column (altSeq V W) i = W := by
      ext x
      simp only [mem_column, altSeq, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair, hi, true_and,
        not_false_eq_true, false_and, false_or]
    rwa [this]

/-- **The shift**: `V + W + V + ⋯` embeds in `W + V + W + ⋯`. The summand `i` of the first sum is
the same ordering as the summand `i + 1` of the second, and the embedding maps `⟪i, x⟫`, the element
`x` of the summand `i`, to `⟪i + 1, x⟫`. -/
private lemma exists_isOrdEmb_altSeq (V W : Set 𝔐.N) :
    ∃ e ∈ 𝔐.funs, IsOrdEmb (ordSum (altSeq V W)) (ordSum (altSeq W V)) e := by
  refine ⟨fun p ↦ ⟪π₁ p + 1, π₂ p⟫, RCA₀.fun_mem, fun p hp ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [← pair_unpair p, pair_mem_field_ordSum] at hp
    rwa [pair_mem_field_ordSum, column_altSeq_succ]
  · rw [← pair_unpair p, ← pair_unpair q, ordLT_ordSum] at hpq
    rw [ordLT_ordSum]
    simpa only [column_altSeq_succ, add_left_inj, add_lt_add_iff_right] using hpq

/-- The sequence whose `n`-th ordering is the block `Xₙ + Yₙ + Xₙ + Yₙ + ⋯`. In the sum of these
blocks, `⟪n, ⟪i, x⟫⟫` is the element `x` of the summand `i` of the `n`-th block. So the pairs
`⟪n, ⟪0, x⟫⟫` form the first copy of `Xₙ`. -/
private def altSums (X Y : Set 𝔐.N) : Set 𝔐.N :=
  {p | π₂ p ∈ ordSum (altSeq (column X (π₁ p)) (column Y (π₁ p)))}

/-- The sequence of the blocks `Xₙ + Yₙ + Xₙ + ⋯` is in the model. -/
private lemma altSums_mem {X Y : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) :
    altSums X Y ∈ 𝔐.sets := by
  simp only [altSums, ordSum, altSeq, column, field]
  exact setOf_mem

/-- The `n`-th ordering of the sequence is the block `Xₙ + Yₙ + Xₙ + ⋯`. -/
private lemma column_altSums (X Y : Set 𝔐.N) (n : 𝔐.N) :
    column (altSums X Y) n = ordSum (altSeq (column X n) (column Y n)) := by
  ext x
  simp [altSums]

variable {X Y F : Set 𝔐.N} {n x x' p q : 𝔐.N}

/-- `⟪n, ⟪0, x⟫⟫` is an element of the sum of the blocks iff `x` is an element of `Xₙ`. -/
private lemma mem_field_altSums :
    ⟪n, ⟪0, x⟫⟫ ∈ field (ordSum (altSums X Y)) ↔ x ∈ field (column X n) := by
  rw [pair_mem_field_ordSum, column_altSums, pair_mem_field_ordSum, column_altSeq_zero]

/-- The first copy of `Xₙ` in the `n`-th block is ordered as `Xₙ` is. -/
private lemma pair_mem_altSums :
    ⟪⟪n, ⟪0, x⟫⟫, ⟪n, ⟪0, x'⟫⟫⟫ ∈ ordSum (altSums X Y) ↔ ⟪x, x'⟫ ∈ column X n := by
  simp [pair_mem_ordSum, column_altSums, column_altSeq_zero, -mem_column]

/-- The first copy of `Xₙ` is an initial segment of the `n`-th block: an element of the block that
is below an element of this copy is in this copy. -/
private lemma exists_eq_of_mem_altSums {a : 𝔐.N}
    (h : ⟪⟪n, a⟫, ⟪n, ⟪0, x⟫⟫⟫ ∈ ordSum (altSums X Y)) : ∃ x', a = ⟪0, x'⟫ := by
  rw [← pair_unpair a, pair_mem_ordSum, column_altSums, pair_mem_ordSum] at h
  have h0 : π₁ a = 0 := by simpa using h.resolve_right (by simp) |>.2 |>.imp And.left And.left
  exact ⟨π₂ a, by rw [← h0, pair_unpair]⟩

/-- **From the sums to the blocks.** Let `F` be a comparison map between the sum of the blocks
`Xₙ + Yₙ + Xₙ + ⋯` and the sum of the blocks `Yₙ + Xₙ + Yₙ + ⋯`, and suppose that `F` maps elements
of the `n`-th block only to elements of the `n`-th block, for every `n`. Let `G` be the part of `F`
between the first copy of `Xₙ` in the first sum and the first copy of `Yₙ` in the second sum. Then
`G` is a comparison map between `Xₙ` and `Yₙ`.

The copies are initial segments of their blocks, so `G` is an isomorphism of initial segments.
Suppose that some `y` in `Yₙ` is not in the range of `G`, and let `x` be in `Xₙ`. Then `F` maps no
element of the first copy of `Xₙ` to `y`, so it maps `x` below `y`, that is, into the first copy of
`Yₙ`. So the domain of `G` is all of `Xₙ`. -/
private lemma isInitIso_or_of_isIsoSeg_altSums (hX : LO (ordSum (altSums X Y)))
    (hY : LO (ordSum (altSums Y X)))
    (hi : IsIsoSeg (ordSum (altSums X Y)) (ordSum (altSums Y X)) F)
    (hmax : (∀ i ∈ field (ordSum (altSums X Y)), ∃ k, ⟪i, k⟫ ∈ F) ∨
      ∀ k ∈ field (ordSum (altSums Y X)), ∃ i, ⟪i, k⟫ ∈ F)
    (hblock : ∀ {n m a b : 𝔐.N}, ⟪⟪n, a⟫, ⟪m, b⟫⟫ ∈ F → n = m) {G : Set 𝔐.N}
    (hG : ∀ {x y : 𝔐.N}, ⟪x, y⟫ ∈ G ↔ ⟪⟪n, ⟪0, x⟫⟫, ⟪n, ⟪0, y⟫⟫⟫ ∈ F) :
    IsInitIso (column X n) (column Y n) G ∨
      IsInitIso (column Y n) (column X n) (Model.revOrd G) := by
  -- if `F` maps an element of the first copy of `Xₙ` below an element of the first copy of `Yₙ`,
  -- then it maps it into this copy; `hleft` is the same with the two sums exchanged
  have hright {x y q : 𝔐.N} (hq : ⟪⟪n, ⟪0, x⟫⟫, q⟫ ∈ F)
      (hle : ⟪q, ⟪n, ⟪0, y⟫⟫⟫ ∈ ordSum (altSums Y X)) : ∃ y', q = ⟪n, ⟪0, y'⟫⟫ := by
    rw [← pair_unpair q] at hq hle ⊢
    rw [← hblock hq] at hle ⊢
    obtain ⟨y', hy'⟩ := exists_eq_of_mem_altSums hle
    exact ⟨y', by rw [hy']⟩
  have hleft {x y p : 𝔐.N} (hp : ⟪p, ⟪n, ⟪0, y⟫⟫⟫ ∈ F)
      (hle : ⟪p, ⟪n, ⟪0, x⟫⟫⟫ ∈ ordSum (altSums X Y)) : ∃ x', p = ⟪n, ⟪0, x'⟫⟫ := by
    rw [← pair_unpair p] at hp hle ⊢
    rw [hblock hp] at hle ⊢
    obtain ⟨x', hx'⟩ := exists_eq_of_mem_altSums hle
    exact ⟨x', by rw [hx']⟩
  have hiso : IsIsoSeg (column X n) (column Y n) G :=
    { left_mem_field := fun hxy ↦ mem_field_altSums.1 (hi.left_mem_field (hG.1 hxy))
      right_mem_field := fun hxy ↦ mem_field_altSums.1 (hi.right_mem_field (hG.1 hxy))
      order := fun hxy hxy' ↦ by
        rw [← pair_mem_altSums (Y := Y), hi.order (hG.1 hxy) (hG.1 hxy'), pair_mem_altSums]
      left_initial := fun {x y x'} hxy hlt ↦ by
        have hle := (pair_mem_altSums (Y := Y)).2 hlt.1
        obtain ⟨q, hq⟩ := hi.left_initial (hG.1 hxy) ⟨hle, by simpa using hlt.ne⟩
        obtain ⟨y', rfl⟩ := hright hq ((hi.order hq (hG.1 hxy)).1 hle)
        exact ⟨y', hG.2 hq⟩
      right_initial := fun {x y y'} hxy hlt ↦ by
        have hle := (pair_mem_altSums (Y := X)).2 hlt.1
        obtain ⟨p, hp⟩ := hi.right_initial (hG.1 hxy) ⟨hle, by simpa using hlt.ne⟩
        obtain ⟨x', rfl⟩ := hleft hp ((hi.order hp (hG.1 hxy)).2 hle)
        exact ⟨x', hG.2 hp⟩ }
  by_cases honto : ∀ y ∈ field (column Y n), ∃ x, ⟪x, y⟫ ∈ G
  · exact .inr (hiso.isInitIso_revOrd honto)
  · push Not at honto
    obtain ⟨y, hy, hne⟩ := honto
    refine .inl ⟨hiso, fun x hx ↦ ?_⟩
    rcases hi.lt_or_le hX hY hmax (mem_field_altSums.2 hx) (mem_field_altSums.2 hy) with
      ⟨q, hq, hlt⟩ | ⟨p, hp, hle⟩
    · obtain ⟨y', rfl⟩ := hright hq hlt.1
      exact ⟨y', hG.2 hq⟩
    · obtain ⟨x', rfl⟩ := hleft hp hle
      exact absurd (hG.2 hp) (hne x')

/-- **Comparability is uniform**, in `ACA₀`: if any two well-orderings are comparable, then for two
sequences `Xₙ` and `Yₙ` of well-orderings there is a sequence `Fₙ` of comparison maps, given as the
columns of one set `F`. For every `n`, `Fₙ` is an isomorphism of `Xₙ` onto an initial segment of
`Yₙ`, or the converse of `Fₙ` is an isomorphism of `Yₙ` onto an initial segment of `Xₙ`.

Compare the sum of the blocks `Xₙ + Yₙ + Xₙ + ⋯` with the sum of the blocks `Yₙ + Xₙ + Yₙ + ⋯`. For
every `n`, the two `n`-th blocks embed in each other by a shift. So the comparison map respects the
blocks, and it contains a comparison map between the first copies of `Xₙ` and `Yₙ`. -/
theorem exists_forall_isInitIso_of_cwo (h : CWO 𝔐) (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets)
    (hXw : ∀ n, WO (column X n)) (hYw : ∀ n, WO (column Y n)) :
    ∃ F ∈ 𝔐.sets, ∀ n, IsInitIso (column X n) (column Y n) (column F n) ∨
      IsInitIso (column Y n) (column X n) (Model.revOrd (column F n)) := by
  have hA := altSums_mem hX hY
  have hB := altSums_mem hY hX
  have hAw (n : 𝔐.N) : WO (column (altSums X Y) n) :=
    column_altSums X Y n ▸ wo_ordSum_altSeq (hXw n) (hYw n)
  have hBw (n : 𝔐.N) : WO (column (altSums Y X) n) :=
    column_altSums Y X n ▸ wo_ordSum_altSeq (hYw n) (hXw n)
  obtain ⟨F, hF, hi, hmax⟩ := exists_isIsoSeg_of_cwo h (RCA₀.ordSum_mem hA) (RCA₀.ordSum_mem hB)
    (RCA₀.wo_ordSum hAw) (RCA₀.wo_ordSum hBw)
  have hblock {n m a b : 𝔐.N} (hab : ⟪⟪n, a⟫, ⟪m, b⟫⟫ ∈ F) : n = m :=
    eq_of_pair_mem_isIsoSeg_ordSum hA hB hF hAw hBw
      (fun n ↦ by rw [column_altSums, column_altSums]; exact exists_isOrdEmb_altSeq _ _)
      (fun n ↦ by rw [column_altSums, column_altSums]; exact exists_isOrdEmb_altSeq _ _) hi hab
  exact ⟨{p | ⟪⟪π₁ p, ⟪0, π₁ (π₂ p)⟫⟫, ⟪π₁ p, ⟪0, π₂ (π₂ p)⟫⟫⟫ ∈ F}, setOf_mem, fun n ↦
    isInitIso_or_of_isIsoSeg_altSums (RCA₀.wo_ordSum hAw).lo (RCA₀.wo_ordSum hBw).lo hi hmax
      hblock (by simp)⟩

/-! ## The reversal -/

/-- **Deciding embeddability**, in `ACA₀` with comparability: for a well-ordering `U` and a sequence
`Zₙ` of well-orderings, the set of the `n` such that `U` does not embed in `Zₙ` exists. Let `Fₙ` be
a sequence of comparison maps between `Zₙ` and `U`. Then `U` embeds in `Zₙ` iff every element of `U`
is in the range of `Fₙ`, and this is an arithmetical condition. -/
theorem exists_mem_iff_not_isOrdEmb_of_cwo (h : CWO 𝔐) {U Z : Set 𝔐.N} (hU : U ∈ 𝔐.sets)
    (hZ : Z ∈ 𝔐.sets) (hUw : WO U) (hZw : ∀ n, WO (column Z n)) :
    ∃ S ∈ 𝔐.sets, ∀ n, n ∈ S ↔ ¬∃ f ∈ 𝔐.funs, IsOrdEmb U (column Z n) f := by
  have hUc (n : 𝔐.N) : column {p | π₂ p ∈ U} n = U := by ext x; simp
  obtain ⟨F, hF, hFn⟩ := exists_forall_isInitIso_of_cwo h hZ (Y := {p | π₂ p ∈ U})
    RCA₀.setOf_mem hZw fun n ↦ (hUc n).symm ▸ hUw
  simp only [hUc] at hFn
  refine ⟨{n | ∃ u, ⟪u, u⟫ ∈ U ∧ ∀ z, ⟪n, ⟪z, u⟫⟫ ∉ F}, setOf_mem, fun n ↦ ⟨?_, fun hne ↦ ?_⟩⟩
  · rintro ⟨u, hu, hnz⟩
    rcases hFn n with hi | hi
    · exact not_isOrdEmb_of_isInitIso (RCA₀.column_mem hZ n) hU (RCA₀.column_mem hF n) (hZw n).lo
        hUw hi hu hnz
    · obtain ⟨z, hz⟩ := hi.2 u hu
      exact absurd ((pair_mem_revOrd (X := column F n)).1 hz) (hnz z)
  · -- if every element of `U` is in the range of `Fₙ`, the converse of `Fₙ` embeds `U` in `Zₙ`
    by_contra hn
    have hiso : IsIsoSeg (column Z n) U (column F n) := (hFn n).elim And.left fun h ↦
      revOrd_revOrd (X := column F n) ▸ h.1.revOrd
    have honto (u : 𝔐.N) (hu : u ∈ field U) : ∃ z, ⟪z, u⟫ ∈ column F n := by
      by_contra! hz
      exact hn ⟨u, hu, hz⟩
    obtain ⟨f, hf, hfe, -⟩ := exists_isOrdEmb_of_isInitIso hU
      (RCA₀.revOrd_mem (RCA₀.column_mem hF n)) hUw.lo (hiso.isInitIso_revOrd honto)
    exact hne ⟨f, hf, hfe⟩

/-- **The choice of `U`.** Let `Xₙ` and `Yₙ` be sequences of orderings such that `Yₙ` is
well-founded whenever `Xₙ` is not. Then there is a well-ordering `U` that embeds in none of the
orderings `V ∗ Yₙ`, for all sets `V` and all `n` such that `Xₙ` is not well-founded. These orderings
form a `Σ¹₁` class of well-orderings, so
[`exists_wo_not_isOrdEmb_of_sigma11`](##ReverseMath.ACA₀.exists_wo_not_isOrdEmb_of_sigma11) applies.
-/
private lemma exists_wo_not_isOrdEmb_doubleDescent (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets)
    (hwf : ∀ n, ¬WF (column X n) → WF (column Y n)) :
    ∃ U ∈ 𝔐.sets, WO U ∧ ∀ V ∈ 𝔐.sets, ∀ n, ¬WF (column X n) →
      ¬∃ f ∈ 𝔐.funs, IsOrdEmb U (kleeneBrouwer (doubleDescent V (column Y n))) f := by
  -- `Φ W` says that `W = V ∗ Yₙ` for some `V` and `n` such that `Xₙ` is not well-founded, that is,
  -- some nonempty set `D` has no `Xₙ`-minimal element
  obtain ⟨U, hU, hUw, hne⟩ := exists_wo_not_isOrdEmb_of_sigma11 (𝔐 := 𝔐)
    (Φ := fun W ↦ ∃ V ∈ 𝔐.sets, ∃ D ∈ 𝔐.sets, ∃ n, ((∃ i, i ∈ D) ∧
      ∀ i, i ∈ D → ∃ j, j ∈ D ∧ OrdLT (column X n) j i) ∧
      ∀ p, p ∈ W ↔ p ∈ kleeneBrouwer (doubleDescent V (column Y n)))
    (by
      simp only [kleeneBrouwer, KBLT, doubleDescent, column, field, OrdLT, Set.mem_ofPred_eq]
      rm_definability)
    (by
      rintro W hW ⟨V, hV, D, hD, n, ⟨hne, hdesc⟩, hWeq⟩
      obtain rfl : W = kleeneBrouwer (doubleDescent V (column Y n)) := Set.ext hWeq
      refine wo_doubleDescent hV (RCA₀.column_mem hY n) (.inr (hwf n fun hXn ↦ ?_))
      obtain ⟨i, hi, hmin⟩ := RCA₀.exists_minimal (RCA₀.column_mem hX n) hXn hD hne
      obtain ⟨j, hj, hji⟩ := hdesc i hi
      exact hmin j hj hji)
  refine ⟨U, hU, hUw, fun V hV n hXn ↦ ?_⟩
  rw [wf_iff_exists_minimal (RCA₀.column_mem hX n)] at hXn
  push Not at hXn
  obtain ⟨D, hD, hDne, hdesc⟩ := hXn
  exact hne _ (RCA₀.kleeneBrouwer_mem (doubleDescent_mem hV (RCA₀.column_mem hY n)))
    ⟨V, hV, D, hD, n, ⟨hDne, hdesc⟩, fun _ ↦ Iff.rfl⟩

/-- **Comparability implies `Σ¹₁` separation** in `ACA₀` ([Simpson2009], proof of Theorem V.6.8).

Let `P` and `Q` be disjoint `Σ¹₁` predicates of numbers. By the normal form, there are linear
orderings `Xₙ` and `Yₙ` such that `P n` holds iff `Xₙ` is not a well-ordering, and `Q n` holds iff
`Yₙ` is not a well-ordering. Let `U` be a well-ordering that embeds in no ordering `V ∗ Yₙ` with
`P n`.

* If `P n` holds, then `U` does not embed in `U ∗ Yₙ`, by the choice of `U`.
* If `Q n` holds, then `U` embeds in `U ∗ Yₙ`, because `Yₙ` is not a well-ordering.

So the set of the `n` such that `U` does not embed in `U ∗ Yₙ` separates `P` from `Q`. It exists by
`exists_mem_iff_not_isOrdEmb_of_cwo`. -/
theorem sigma11Sep_of_cwo (h : CWO 𝔐) : Sigma11Sep 𝔐 := by
  intro P Q hP hQ hPQ
  obtain ⟨X, hX, hXP⟩ := exists_lo_iff_not_wo hP
  obtain ⟨Y, hY, hYQ⟩ := exists_lo_iff_not_wo hQ
  have hXwf (n : 𝔐.N) : P n ↔ ¬WF (column X n) :=
    (hXP n).2.trans (not_congr ⟨WO.wf, fun h ↦ ⟨(hXP n).1, h⟩⟩)
  obtain ⟨U, hU, hUw, hUne⟩ := exists_wo_not_isOrdEmb_doubleDescent hX hY fun n hn ↦
    (not_not.1 fun hYn ↦ hPQ n ((hXwf n).2 hn) ((hYQ n).2.2 hYn)).wf
  let Z : Set 𝔐.N := {p | π₂ p ∈ kleeneBrouwer (doubleDescent U (column Y (π₁ p)))}
  have hZ : Z ∈ 𝔐.sets := by
    simp only [Z, kleeneBrouwer, KBLT, doubleDescent, column, field, OrdLT, Set.mem_ofPred_eq]
    exact setOf_mem
  have hZc (n : 𝔐.N) : column Z n = kleeneBrouwer (doubleDescent U (column Y n)) := by
    ext x; simp [Z]
  obtain ⟨S, hS, hSn⟩ := exists_mem_iff_not_isOrdEmb_of_cwo h hU hZ hUw fun n ↦ by
    rw [hZc]; exact wo_doubleDescent hU (RCA₀.column_mem hY n) (.inl hUw.wf)
  refine ⟨S, hS, fun n hn ↦ (hSn n).2 ?_, fun n hn hnS ↦ (hSn n).1 hnS ?_⟩
  · rw [hZc]
    exact hUne U hU n ((hXwf n).1 hn)
  · rw [hZc]
    exact exists_isOrdEmb_doubleDescent hU (RCA₀.column_mem hY n) hUw (hYQ n).1 ((hYQ n).2.1 hn)

end ACA₀

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- **Comparability of countable well-orderings implies `ATR`** over `RCA₀` ([Simpson2009], Theorem
V.6.8). It implies arithmetical comprehension, then `Σ¹₁` separation, and this implies `ATR`. -/
theorem atr_of_cwo (h : CWO 𝔐) : ATR 𝔐 := by
  have : ACA₀ 𝔐 := { arith_comprehension := aca_of_cwo h }
  exact atr_of_sigma11Sep (ACA₀.sigma11Sep_of_cwo h)

/-- **`ATR` is equivalent to the comparability of countable well-orderings** over `RCA₀`
([Simpson2009], Theorem V.6.8). -/
theorem atr_iff_cwo : ATR 𝔐 ↔ CWO 𝔐 :=
  ⟨fun h ↦ have := atr₀_iff.2 h; ATR₀.cwo, atr_of_cwo⟩

end RCA₀

/-! ## `Σ¹₁` bounding -/

/-- **`Σ¹₁` bounding** holds in `𝔐` ([Simpson2009], Theorem V.6.9 (2)). Let `Φ` be a property of
sets that is defined by a `Σ¹₁` formula with parameters, such that every `X` with `Φ X` is a
well-ordering. Then there is a well-ordering `Y` such that every `X` with `Φ X` is isomorphic to an
initial segment of `Y`. -/
def Sigma11Bounding (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ Φ : Set 𝔐.N → Prop, 𝔐.UDefinable (𝚺¹ 1) (k := 0) (fun X _ ↦ Φ X) →
    (∀ X ∈ 𝔐.sets, Φ X → WO X) →
      ∃ Y ∈ 𝔐.sets, WO Y ∧ ∀ X ∈ 𝔐.sets, Φ X → ∃ F ∈ 𝔐.sets, IsInitIso X Y F

/-- `ATR₀` proves `Σ¹₁` bounding ([Simpson2009], Lemma V.6.2). Some well-ordering `Y` embeds in no
`X` with `Φ X`. In particular, `Y` is not isomorphic to an initial segment of such an `X`. Since `X`
and `Y` are comparable, `X` is isomorphic to an initial segment of `Y`. -/
theorem ATR₀.sigma11Bounding {𝔐 : Model.{u}} [ATR₀ 𝔐] : Sigma11Bounding 𝔐 := by
  intro Φ hΦ h
  obtain ⟨Y, hY, hYw, hne⟩ := ACA₀.exists_wo_not_isOrdEmb_of_sigma11 hΦ h
  refine ⟨Y, hY, hYw, fun X hX hXΦ ↦ (ATR₀.cwo X hX Y hY (h X hX hXΦ) hYw).resolve_right ?_⟩
  rintro ⟨F, hF, hi⟩
  obtain ⟨f, hf, hfe, -⟩ := ACA₀.exists_isOrdEmb_of_isInitIso hY hF hYw.lo hi
  exact hne X hX hXΦ ⟨f, hf, hfe⟩

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- Two linear orderings `X` and `Y` that are isomorphic to initial segments of the same linear
ordering `Z` are comparable. The comparison map `H` sends `x` to `y` if both have the same image in
`Z`. If some `x` has no image under `H`, then its image in `Z` lies above the images of all `y`, so
the range of `H` is all of `Y`. -/
private lemma isInitIso_or_of_isInitIso {X Y Z F G : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hF : F ∈ 𝔐.sets)
    (hG : G ∈ 𝔐.sets) (hXl : LO X) (hYl : LO Y) (hZ : LO Z) (h : IsInitIso X Z F)
    (h' : IsInitIso Y Z G) :
    (∃ H ∈ 𝔐.sets, IsInitIso X Y H) ∨ ∃ H ∈ 𝔐.sets, IsInitIso Y X H := by
  let H : Set 𝔐.N := {p | ∃ v, ⟪π₁ p, v⟫ ∈ F ∧ ⟪π₂ p, v⟫ ∈ G}
  have hmem {x y : 𝔐.N} : ⟪x, y⟫ ∈ H ↔ ∃ v, ⟪x, v⟫ ∈ F ∧ ⟪y, v⟫ ∈ G := by simp [H]
  have hH : H ∈ 𝔐.sets := by
    have hπ (p : 𝔐.N) : (∃ v, ⟪π₁ p, v⟫ ∈ F ∧ ⟪π₂ p, v⟫ ∈ G) ↔
        π₁ p ∈ field X ∧ ∀ v, ⟪π₁ p, v⟫ ∈ F → ⟪π₂ p, v⟫ ∈ G := by
      constructor
      · rintro ⟨v, hv, hv'⟩
        exact ⟨h.1.left_mem_field hv, fun w hw ↦ h.1.eq_of_pair hZ.toPO hv hw ▸ hv'⟩
      · rintro ⟨hp, hv⟩
        obtain ⟨v, hv'⟩ := h.2 _ hp
        exact ⟨v, hv', hv v hv'⟩
    refine setOf_mem (by rm_definability) (Model.Definable.of_iff (P := fun v ↦
      π₁ (v 0) ∈ field X ∧ ∀ w, ⟪π₁ (v 0), w⟫ ∈ F → ⟪π₂ (v 0), w⟫ ∈ G) (by rm_definability)
      fun v ↦ (hπ (v 0)).symm)
  have hiso : IsIsoSeg X Y H :=
    { left_mem_field := fun hp ↦ by
        obtain ⟨v, hv, -⟩ := hmem.1 hp
        exact h.1.left_mem_field hv
      right_mem_field := fun hp ↦ by
        obtain ⟨v, -, hv⟩ := hmem.1 hp
        exact h'.1.left_mem_field hv
      order := fun hp hq ↦ by
        obtain ⟨v, hv, hv'⟩ := hmem.1 hp
        obtain ⟨w, hw, hw'⟩ := hmem.1 hq
        rw [h.1.order hv hw, h'.1.order hv' hw']
      left_initial := fun hp hlt ↦ by
        obtain ⟨v, hv, hv'⟩ := hmem.1 hp
        obtain ⟨w, hw⟩ := h.1.left_initial hv hlt
        obtain ⟨y, hy⟩ := h'.1.right_initial hv' (h.1.ordLT hXl.toPO hw hv hlt)
        exact ⟨y, hmem.2 ⟨w, hw, hy⟩⟩
      right_initial := fun hp hlt ↦ by
        obtain ⟨v, hv, hv'⟩ := hmem.1 hp
        obtain ⟨w, hw⟩ := h'.1.left_initial hv' hlt
        obtain ⟨x, hx⟩ := h.1.right_initial hv (h'.1.ordLT hYl.toPO hw hv' hlt)
        exact ⟨x, hmem.2 ⟨w, hx, hw⟩⟩ }
  by_cases htot : ∀ x ∈ field X, ∃ y, ⟪x, y⟫ ∈ H
  · exact .inl ⟨H, hH, hiso, htot⟩
  · push Not at htot
    obtain ⟨x, hx, hne⟩ := htot
    refine .inr ⟨Model.revOrd H, revOrd_mem hH, hiso.isInitIso_revOrd fun y hy ↦ ?_⟩
    obtain ⟨v, hv⟩ := h.2 x hx
    obtain ⟨w, hw⟩ := h'.2 y hy
    -- `v` is not in the range of `G`, so the image `w` of `y` is below `v`
    have hwv : OrdLT Z w v := by
      by_contra hnlt
      have hle := (hZ.not_ordLT_iff (h.1.right_mem_field hv) (h'.1.right_mem_field hw)).1 hnlt
      by_cases heq : v = w
      · exact hne y (hmem.2 ⟨v, hv, heq ▸ hw⟩)
      · obtain ⟨y', hy'⟩ := h'.1.right_initial hw ⟨hle, heq⟩
        exact hne y' (hmem.2 ⟨v, hv, hy'⟩)
    obtain ⟨x', hx'⟩ := h.1.right_initial hv hwv
    exact ⟨x', hmem.2 ⟨w, hx', hw⟩⟩

/-- **`ATR` is equivalent to `Σ¹₁` bounding** over `RCA₀` ([Simpson2009], Theorem V.6.9).

For the converse, let `X` and `Y` be well-orderings, and apply `Σ¹₁` bounding to the class whose
members are `X` and `Y`. Both are isomorphic to initial segments of one well-ordering, so they are
comparable. Comparability implies `ATR`. -/
theorem atr_iff_sigma11Bounding : ATR 𝔐 ↔ Sigma11Bounding 𝔐 := by
  refine ⟨fun h ↦ have := atr₀_iff.2 h; ATR₀.sigma11Bounding, fun h ↦ atr_of_cwo ?_⟩
  intro X hX Y hY hXw hYw
  obtain ⟨Z, hZ, hZw, hle⟩ := h
    (fun W ↦ (∀ p, p ∈ W ↔ p ∈ X) ∨ ∀ p, p ∈ W ↔ p ∈ Y) (by rm_definability) fun W _ hW ↦ by
      rcases hW with hW | hW
      · exact Set.ext hW ▸ hXw
      · exact Set.ext hW ▸ hYw
  obtain ⟨F, hF, hFi⟩ := hle X hX (.inl fun _ ↦ Iff.rfl)
  obtain ⟨G, hG, hGi⟩ := hle Y hY (.inr fun _ ↦ Iff.rfl)
  exact isInitIso_or_of_isInitIso hX hF hG hXw.lo hYw.lo hZw.lo hFi hGi

end RCA₀

end ReverseMath
