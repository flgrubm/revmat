module

public import ReverseMath.Principles.Pseudohierarchy

/-!
# Embeddings of countable orderings

An *embedding* of a countable ordering `X` in `Y` is an order-preserving function from the field of
`X` to the field of `Y`. An isomorphism of `X` onto an initial segment of `Y` is an embedding, but
an embedding may also leave gaps: `n ↦ 2n` embeds the numbers in themselves.

Embeddings are the tool for the proof that comparability of countable well-orderings implies
[`ATR₀`](##ReverseMath.ATR₀) ([Simpson2009], §V.6), in
[`Principles.ComparabilityReversal`](##ReverseMath.Principles.ComparabilityReversal). That proof
needs two facts from this file. For every class of well-orderings that is defined by a `Σ¹₁` formula
there is a well-ordering that embeds in none of them. And a well-ordering `X` and a linear ordering
`Y` can be combined into a well-ordering `X ∗ Y` in which `X` embeds whenever `Y` is not a
well-ordering.

## Main definitions

* `Model.IsOrdEmb X Y f`: `f` embeds `X` in `Y`.
* `Model.doubleDescent X Y`: the double descent tree `T(X, Y)`. Its nodes are the finite sequences
  of pairs whose first components descend in `X` and whose second components descend in `Y`
  ([Simpson2009], Definition V.6.4). The Kleene–Brouwer ordering of this tree is `X ∗ Y`.

## Main results

* `RCA₀.not_ordLT_of_isOrdEmb`: an embedding of a well-ordering in itself moves no element down.
* `ACA₀.exists_wo_not_isOrdEmb_of_sigma11`: for every `Σ¹₁` class of well-orderings there is a
  well-ordering that embeds in none of them.
* `ACA₀.wo_doubleDescent`: `X ∗ Y` is a well-ordering if `X` or `Y` is well-founded
  ([Simpson2009], Lemma V.6.5 (i)).
* `ACA₀.exists_isOrdEmb_doubleDescent`: `X` embeds in `X ∗ Y` if `X` is a well-ordering and the
  linear ordering `Y` is not (compare [Simpson2009], Lemma V.6.5 (ii)).

## Implementation notes

### A well-ordering that embeds in no member of a class

A well-ordering is a linear ordering that is well-founded, that is, without infinite descending
sequences. Let `Φ` be a `Σ¹₁` property that only well-orderings have. Suppose that every
well-ordering embeds in some `X` with `Φ X`. Then a linear ordering is a well-ordering iff it embeds
in some `X` with `Φ X`, because an ordering that embeds in a well-ordering is well-founded. The
right-hand side is a `Σ¹₁` property. But no `Σ¹₁` formula defines the well-orderings
([`ACA₀.not_sigma11_wo`](##ReverseMath.ACA₀.not_sigma11_wo)), a contradiction.

### The ordering `X ∗ Y`

Let `X` consist of `0 <_X 1`, and let `Y` be the descending sequence `y₀ >_Y y₁ >_Y y₂ >_Y ⋯`. Then
the nodes of `T(X, Y)` are

* the empty sequence,
* `⟨⟪0, yᵢ⟫⟩` and `⟨⟪1, yᵢ⟫⟩` for every `i`,
* `⟨⟪1, yᵢ⟫, ⟪0, yⱼ⟫⟩` for `i < j`.

No node is longer, because no descending sequence in `X` is. In the Kleene–Brouwer ordering
([`Principles.KleeneBrouwer`](##ReverseMath.Principles.KleeneBrouwer)), a node comes after all its
extensions. Two nodes of which neither extends the other are compared at the first entry where they
differ, by the size of the entries as numbers.

**If `X` or `Y` is well-founded, `X ∗ Y` is a well-ordering.** The Kleene–Brouwer ordering of a tree
is a well-ordering iff the tree has no path. A path through `T(X, Y)` would give a descending
sequence in `X` and one in `Y`.

**If `X` is a well-ordering and `Y` is not, `X` embeds in `X ∗ Y`.** Let `g 0 >_Y g 1 >_Y ⋯` be a
descending sequence in `Y`. The first idea is to map `x` to the node `⟨⟪x, g 0⟫⟩`. This fails,
because these nodes are ordered by the size of the numbers `⟪x, g 0⟫` and not by `X`. The order of
`X` becomes visible when nodes are extended. Consider the nodes whose last entry is `⟪x, g l⟫`,
where `l + 1` is the length of the node, and map `x` to the least of them in `X ∗ Y`. Now let
`x <_X y`, and let `s` be the node for `y`, with last entry `⟪y, g l⟫`. Then `s` can be extended by
`⟪x, g (l + 1)⟫`. The extension comes before `s`, and it is one of the nodes considered for `x`. So
the node for `x` comes before `s`, too.

In the example, with `g i = yᵢ`, the element `1` is mapped to `⟨⟪1, y₀⟫⟩`. The node for `0` comes
before it, since `⟨⟪1, y₀⟫, ⟪0, y₁⟫⟩` does.

### Comparison with Simpson's proofs

Simpson states these results with `|X| ≤ |Y|`, which means that `X` is isomorphic to an initial
segment of `Y`. He assumes that all countable well-orderings are comparable, and uses this to pass
from an embedding to such an isomorphism ([Simpson2009], Lemma V.6.3). Stated with embeddings, the
results need no such assumption, and `ACA₀` proves them.

For `Σ¹₁` classes the difference matters. The `Σ¹₁` bounding principle of [Simpson2009], Lemma
V.6.2, says that some well-ordering is longer than all members of the class, and it is equivalent to
`ATR₀` ([Simpson2009], Theorem V.6.9). `ACA₀` proves only the weak form above, in which the
well-ordering embeds in no member of the class.

## See also

* [`Principles.Ordering`](##ReverseMath.Principles.Ordering): countable orderings and isomorphisms
  of initial segments.
* [`Principles.ComparabilityReversal`](##ReverseMath.Principles.ComparabilityReversal):
  comparability and `Σ¹₁` bounding are equivalent to `ATR`.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X Y Z : Set 𝔐.N} {f g : 𝔐.N → 𝔐.N}

/-- `f` embeds the ordering `X` in `Y`: it maps the field of `X` to the field of `Y`, and `i <_X j`
implies `f i <_Y f j`. For linear orderings this says that `f` is an isomorphism of `X` onto a
subordering of `Y`. The values of `f` outside the field of `X` do not matter. -/
def IsOrdEmb (X Y : Set 𝔐.N) (f : 𝔐.N → 𝔐.N) : Prop :=
  (∀ i ∈ field X, f i ∈ field Y) ∧ ∀ i j : 𝔐.N, OrdLT X i j → OrdLT Y (f i) (f j)

/-- Embeddings compose: if `f` embeds `X` in `Y` and `g` embeds `Y` in `Z`, then `i ↦ g (f i)`
embeds `X` in `Z`. -/
lemma IsOrdEmb.comp (hg : IsOrdEmb Y Z g) (hf : IsOrdEmb X Y f) :
    IsOrdEmb X Z fun i ↦ g (f i) :=
  ⟨fun i hi ↦ hg.1 _ (hf.1 i hi), fun i j h ↦ hg.2 _ _ (hf.2 i j h)⟩

/-- "`X` embeds in `Y`", written with the graph `F` of the embedding instead of the function. After
the quantifier over `F` the formula is arithmetical, so "`X` embeds in `Y`" is a `Σ¹₁` property of
`X` and `Y`. -/
lemma exists_isOrdEmb_iff : (∃ f ∈ 𝔐.funs, IsOrdEmb X Y f) ↔ ∃ F ∈ 𝔐.sets,
    (∀ i, ∃ k, ⟪i, k⟫ ∈ F) ∧ (∀ i k k' : 𝔐.N, ⟪i, k⟫ ∈ F → ⟪i, k'⟫ ∈ F → k = k') ∧
      (∀ i k : 𝔐.N, ⟪i, k⟫ ∈ F → i ∈ field X → k ∈ field Y) ∧
      ∀ i j k l : 𝔐.N, ⟪i, k⟫ ∈ F → ⟪j, l⟫ ∈ F → OrdLT X i j → OrdLT Y k l := by
  constructor
  · rintro ⟨f, hf, h1, h2⟩
    exact ⟨graph f, hf, by simp, by simp, by simpa using h1, by simpa using h2⟩
  · rintro ⟨F, hF, htot, huniq, h1, h2⟩
    obtain ⟨f, hf, rfl⟩ := exists_mem_funs_of_isFunction hF htot huniq
      fun p _ ↦ ⟨π₁ p, π₂ p, (pair_unpair p).symm⟩
    exact ⟨f, hf, by simpa using h1, by simpa using h2⟩

end Model

open Model

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X Y : Set 𝔐.N} {f : 𝔐.N → 𝔐.N}

/-- An ordering `X` that embeds in a well-founded ordering `Y` is well-founded, as the embedding
maps a descending sequence in `X` to one in `Y`. -/
theorem wf_of_isOrdEmb (hY : WF Y) (hf : f ∈ 𝔐.funs) (h : IsOrdEmb X Y f) : WF X :=
  fun ⟨g, hg, hdesc⟩ ↦ hY ⟨fun n ↦ f (g n), fun_mem (by rm_definability),
    fun n ↦ h.2 _ _ (hdesc n)⟩

/-- **An embedding `f` of a well-ordering `X` in itself moves no element down**: no `x` satisfies
`f x <_X x`. If one does, then `f (f x) <_X f x`, because `f` preserves the order. So `f` also moves
down the smaller element `f x`, and transfinite induction shows that there is no such `x`. -/
theorem not_ordLT_of_isOrdEmb (hX : X ∈ 𝔐.sets) (hwo : WO X) (hf : f ∈ 𝔐.funs)
    (h : IsOrdEmb X X f) (x : 𝔐.N) : ¬OrdLT X (f x) x := by
  refine transfinite_induction hX hwo.wf (P := fun x ↦ ¬OrdLT X (f x) x) (fun x ih hx ↦ ?_) x
  exact ih (f x) hx (h.2 _ _ hx)

end RCA₀

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

/-- An isomorphism of `X` onto an initial segment of `Y`, given as a set `F` of pairs, is an
embedding: some function `f` of the model embeds `X` in `Y` and maps every `i` in the field of `X`
to its image under `F`. -/
theorem exists_isOrdEmb_of_isInitIso {X Y F : Set 𝔐.N} (hXm : X ∈ 𝔐.sets) (hF : F ∈ 𝔐.sets)
    (hX : LO X) (h : IsInitIso X Y F) :
    ∃ f ∈ 𝔐.funs, IsOrdEmb X Y f ∧ ∀ i ∈ field X, ⟪i, f i⟫ ∈ F := by
  obtain ⟨f, hf, hfF⟩ := exists_fun_of_forall_mem h.2
  exact ⟨f, hf, ⟨fun i hi ↦ h.1.right_mem_field (hfF i hi), fun i j hij ↦ h.1.ordLT hX.toPO
    (hfF i (hX.ordLT_left_mem_field hij)) (hfF j (hX.ordLT_right_mem_field hij)) hij⟩, hfF⟩

/-- If an isomorphism `F` of `X` onto an initial segment of a well-ordering `Y` misses an element
`u` of `Y`, then `Y` does not embed in `X`. The range of `F` is an initial segment without `u`, so
it lies below `u`. An embedding of `Y` in `X`, followed by `F`, would embed `Y` in itself and move
`u` down. -/
theorem not_isOrdEmb_of_isInitIso {X Y F : Set 𝔐.N} {u : 𝔐.N} (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets)
    (hF : F ∈ 𝔐.sets) (hXl : LO X) (hYw : WO Y) (h : IsInitIso X Y F) (hu : u ∈ field Y)
    (hne : ∀ i, ⟪i, u⟫ ∉ F) : ¬∃ e ∈ 𝔐.funs, IsOrdEmb Y X e := by
  rintro ⟨e, he, hee⟩
  obtain ⟨f, hf, hfe, hfF⟩ := exists_isOrdEmb_of_isInitIso hX hF hXl h
  have hlt {i k : 𝔐.N} (hik : ⟪i, k⟫ ∈ F) : OrdLT Y k u := by
    by_contra hnlt
    have hle := (hYw.lo.not_ordLT_iff hu (h.1.right_mem_field hik)).1 hnlt
    by_cases heq : u = k
    · exact hne i (heq ▸ hik)
    · obtain ⟨i', hi'⟩ := h.1.right_initial hik ⟨hle, heq⟩
      exact hne i' hi'
  exact RCA₀.not_ordLT_of_isOrdEmb hY hYw (f := fun x ↦ f (e x))
    (RCA₀.fun_mem (by rm_definability)) (hfe.comp hee) u (hlt (hfF _ (hee.1 u hu)))

/-- **A weak form of `Σ¹₁` bounding**, in `ACA₀`. Let `Φ` be a `Σ¹₁` property of sets such that
every `X` with `Φ X` is a well-ordering. Then some well-ordering `Y` embeds in no `X` with `Φ X`.

Otherwise every well-ordering has the property "it embeds in some `X` with `Φ X`". The property is
`Σ¹₁`, so it also holds for some linear ordering that is not a well-ordering
([`ACA₀.exists_not_wo_of_sigma11`](##ReverseMath.ACA₀.exists_not_wo_of_sigma11)). But an ordering
that embeds in a well-ordering is well-founded.

The bounding principle of [Simpson2009], Lemma V.6.2, says more: every `X` with `Φ X` is isomorphic
to a proper initial segment of `Y`. It is equivalent to `ATR₀`. -/
theorem exists_wo_not_isOrdEmb_of_sigma11 {Φ : Set 𝔐.N → Prop}
    (hΦ : 𝔐.UDefinable (𝚺¹ 1) (k := 0) fun X _ ↦ Φ X) (h : ∀ X ∈ 𝔐.sets, Φ X → WO X) :
    ∃ Y ∈ 𝔐.sets, WO Y ∧ ∀ X ∈ 𝔐.sets, Φ X → ¬∃ f ∈ 𝔐.funs, IsOrdEmb Y X f := by
  by_contra! hne
  obtain ⟨Y, hY, hlo, hwo, X, hX, hXΦ, hf⟩ := exists_not_wo_of_sigma11
    (Φ := fun Y ↦ ∃ X ∈ 𝔐.sets, Φ X ∧ ∃ F ∈ 𝔐.sets,
      (∀ i, ∃ k, ⟪i, k⟫ ∈ F) ∧ (∀ i k k' : 𝔐.N, ⟪i, k⟫ ∈ F → ⟪i, k'⟫ ∈ F → k = k') ∧
      (∀ i k : 𝔐.N, ⟪i, k⟫ ∈ F → i ∈ field Y → k ∈ field X) ∧
      ∀ i j k l : 𝔐.N, ⟪i, k⟫ ∈ F → ⟪j, l⟫ ∈ F → OrdLT Y i j → OrdLT X k l) (by rm_definability)
    fun Y hY hwo ↦ by
      obtain ⟨X, hX, hXΦ, hf⟩ := hne Y hY hwo
      exact ⟨X, hX, hXΦ, exists_isOrdEmb_iff.1 hf⟩
  obtain ⟨f, hf, hfe⟩ := exists_isOrdEmb_iff.2 hf
  exact hwo ⟨hlo, RCA₀.wf_of_isOrdEmb (h X hX hXΦ).wf hf hfe⟩

end ACA₀

/-! ## The double descent tree -/

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The **double descent tree** `T(X, Y)` ([Simpson2009], Definition V.6.4): the finite sequences
`⟨⟪x₀, y₀⟫, …, ⟪xₖ, yₖ⟫⟩` such that `x₀ >_X ⋯ >_X xₖ` in the field of `X` and `y₀ >_Y ⋯ >_Y yₖ` in
that of `Y`, and the empty sequence. Simpson writes `X ∗ Y` for the Kleene–Brouwer ordering of this
tree, in Lean `kleeneBrouwer (doubleDescent X Y)`. -/
def doubleDescent (X Y : Set 𝔐.N) : Set 𝔐.N :=
  {s | Seq s ∧ (∀ i < lh s, π₁ (znth s i) ∈ field X ∧ π₂ (znth s i) ∈ field Y) ∧
    ∀ i, i + 1 < lh s → OrdLT X (π₁ (znth s (i + 1))) (π₁ (znth s i)) ∧
      OrdLT Y (π₂ (znth s (i + 1))) (π₂ (znth s i))}

/-- The double descent tree is a tree: an initial segment of a node is a node. -/
lemma isTree_doubleDescent (X Y : Set 𝔐.N) : IsTree (doubleDescent X Y) := by
  refine ⟨fun s hs ↦ hs.1, fun s ⟨hs, h1, h2⟩ t ht hts ↦ ?_⟩
  obtain ⟨hl, hz⟩ := (ht.subset_iff hs).1 hts
  refine ⟨ht, fun i hi ↦ hz i hi ▸ h1 i (hi.trans_le hl), fun i hi ↦ ?_⟩
  rw [hz i ((lt_add_one i).trans hi), hz _ hi]
  exact h2 i (hi.trans_le hl)

end Model

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {X Y : Set 𝔐.N}

/-- The double descent tree of two orderings in the model is in the model. -/
lemma doubleDescent_mem (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : doubleDescent X Y ∈ 𝔐.sets := by
  unfold doubleDescent
  exact setOf_mem

/-- **`X ∗ Y` is a well-ordering** if `X` or `Y` is well-founded ([Simpson2009], Lemma V.6.5 (i)).
Otherwise the double descent tree has a path, an infinite sequence of pairs. Its first components
form a descending sequence in `X`, and its second components one in `Y`. -/
theorem wo_doubleDescent (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) (h : WF X ∨ WF Y) :
    WO (kleeneBrouwer (doubleDescent X Y)) := by
  rw [wo_kleeneBrouwer_iff (doubleDescent_mem hX hY) (isTree_doubleDescent X Y)]
  rintro ⟨f, hf, hp⟩
  have hdesc (n : 𝔐.N) : OrdLT X (π₁ (f (n + 1))) (π₁ (f n)) ∧
      OrdLT Y (π₂ (f (n + 1))) (π₂ (f n)) := by
    obtain ⟨s, hs, hl, hsf⟩ := hp (n + 1 + 1)
    have := hs.2.2 n (hl ▸ lt_add_one _)
    rwa [hsf _ (lt_add_one _), hsf n ((lt_add_one n).trans (lt_add_one _))] at this
  rcases h with h | h
  · exact h ⟨fun n ↦ π₁ (f n), RCA₀.fun_mem (by rm_definability), fun n ↦ (hdesc n).1⟩
  · exact h ⟨fun n ↦ π₂ (f n), RCA₀.fun_mem (by rm_definability), fun n ↦ (hdesc n).2⟩

/-- Nodes of length one: `⟨⟪x, y⟫⟩` is in `T(X, Y)` if `x` is in the field of `X` and `y` in that of
`Y`. -/
private lemma singleton_mem_doubleDescent {x y : 𝔐.N} (hx : x ∈ field X) (hy : y ∈ field Y) :
    ∅ ⁀' ⟪x, y⟫ ∈ doubleDescent X Y := by
  have hl : lh ((∅ : 𝔐.N) ⁀' ⟪x, y⟫) = 1 := by simp [seq_empty.lh_seqCons]
  have hz := seq_empty.znth_seqCons_lh (x := ⟪x, y⟫)
  rw [lh_empty] at hz
  refine ⟨seq_empty.seqCons _, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain rfl : i = 0 := by simpa [hl] using hi
    rw [hz]
    simpa using ⟨hx, hy⟩
  · simp [hl] at hi

/-- A node of `T(X, Y)` with last entry `⟪x, y⟫` can be extended by `⟪x', y'⟫` if `x' <_X x` and
`y' <_Y y`. -/
private lemma seqCons_mem_doubleDescent {s l x x' y y' : 𝔐.N} (hXl : LO X) (hYl : LO Y)
    (hs : s ∈ doubleDescent X Y) (hl : lh s = l + 1) (hz : znth s l = ⟪x, y⟫)
    (hx : OrdLT X x' x) (hy : OrdLT Y y' y) : s ⁀' ⟪x', y'⟫ ∈ doubleDescent X Y := by
  have hseq := hs.1
  have hlast := hseq.znth_seqCons_lh (x := ⟪x', y'⟫)
  refine ⟨hseq.seqCons _, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hseq.lh_seqCons, lt_succ_iff_le] at hi
    rcases hi.eq_or_lt with rfl | hi
    · rw [hlast]
      simpa using ⟨hXl.ordLT_left_mem_field hx, hYl.ordLT_left_mem_field hy⟩
    · rw [hseq.znth_seqCons_of_lt hi]
      exact hs.2.1 i hi
  · rw [hseq.lh_seqCons, lt_succ_iff_le] at hi
    rcases hi.eq_or_lt with hi' | hi
    · obtain rfl : i = l := by simpa using hi'.trans hl
      rw [hl] at hlast
      rw [hlast, hseq.znth_seqCons_of_lt (hl ▸ lt_add_one i), hz]
      simpa using ⟨hx, hy⟩
    · rw [hseq.znth_seqCons_of_lt hi, hseq.znth_seqCons_of_lt ((lt_add_one i).trans hi)]
      exact hs.2.2 i hi

/-- **`X` embeds in `X ∗ Y`** if `X` is a well-ordering and the linear ordering `Y` is not one
(compare [Simpson2009], Lemma V.6.5 (ii)).

Let `g` be a descending sequence in `Y`. Consider the nodes of `T(X, Y)` with last entry
`⟪x, g l⟫`, where `l + 1` is the length of the node, and map `x` to the least of them in `X ∗ Y`.
Let `x <_X y`, and let `⟪y, g l⟫` be the last entry of the node for `y`. This node can be extended
by `⟪x, g (l + 1)⟫`. The extension comes before the node for `y`, and it is one of the nodes
considered for `x`. So the node for `x` comes before the node for `y`. -/
theorem exists_isOrdEmb_doubleDescent (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) (hXo : WO X)
    (hYl : LO Y) (hYw : ¬WO Y) :
    ∃ f ∈ 𝔐.funs, IsOrdEmb X (kleeneBrouwer (doubleDescent X Y)) f := by
  obtain ⟨g, hg, hdesc⟩ := not_not.1 fun hwf ↦ hYw ⟨hYl, hwf⟩
  have hT := doubleDescent_mem hX hY
  have hwo := wo_doubleDescent hX hY (.inl hXo.wf)
  -- `D x s`: the node `s` has the last entry `⟪x, g l⟫`, where `l + 1` is its length
  let D (x s : 𝔐.N) : Prop := s ∈ doubleDescent X Y ∧ ∃ l, lh s = l + 1 ∧ znth s l = ⟪x, g l⟫
  have hleast (x : 𝔐.N) (hx : x ∈ field X) : ∃ s, D x s ∧
      ∀ t, D x t → ⟪s, t⟫ ∈ kleeneBrouwer (doubleDescent X Y) := by
    refine RCA₀.exists_least (RCA₀.kleeneBrouwer_mem hT) hwo (Y := {s | D x s}) setOf_mem
      (fun s hs ↦ by rw [field_kleeneBrouwer]; exact hs.1) ⟨∅ ⁀' ⟪x, g 0⟫,
        singleton_mem_doubleDescent hx (hYl.ordLT_right_mem_field (hdesc 0)), 0, ?_, ?_⟩
    · simp [seq_empty.lh_seqCons]
    · simpa using seq_empty.znth_seqCons_lh (x := ⟪x, g 0⟫)
  have hD : 𝔐.DefinableRel .arith D := by
    simp only [D]
    rm_definability
  have hK := RCA₀.kleeneBrouwer_mem hT
  obtain ⟨f, hf, h⟩ := exists_fun_of_forall_mem (D := fun x ↦ x ∈ field X) (R := fun x s ↦ D x s ∧
    ∀ t, D x t → ⟪s, t⟫ ∈ kleeneBrouwer (doubleDescent X Y)) hleast
  refine ⟨f, hf, fun x hx ↦ by rw [field_kleeneBrouwer]; exact (h x hx).1.1, fun x y hxy ↦ ?_⟩
  obtain ⟨⟨hs, l, hl, hz⟩, -⟩ := h y (hXo.lo.ordLT_right_mem_field hxy)
  have hmem := seqCons_mem_doubleDescent hXo.lo hYl hs hl hz hxy (hdesc l)
  have hle := (h x (hXo.lo.ordLT_left_mem_field hxy)).2 (f y ⁀' ⟪x, g (l + 1)⟫)
    ⟨hmem, l + 1, by rw [hs.1.lh_seqCons, hl], by rw [← hl, hs.1.znth_seqCons_lh, hl]⟩
  exact hwo.lo.ordLT_of_mem_of_ordLT hle (ordLT_kleeneBrouwer_seqCons hs.1 hmem hs)

end ACA₀

end ReverseMath
