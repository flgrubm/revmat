module

public import ReverseMath.Principles.AnalyticNormalForm
public import ReverseMath.Principles.ATR
public import ReverseMath.Principles.OrderingSum

/-!
# `Σ¹₁` separation and `ATR₀`

`Σ¹₁` separation says that two disjoint `Σ¹₁` predicates `P` and `Q` of numbers are separated by a
set of the model: the set contains every `n` with `P n` and no `n` with `Q n`. It may treat all
other numbers arbitrarily, so the principle asks for less than `Σ¹₁` comprehension. Over
[`RCA₀`](##ReverseMath.RCA₀), it is equivalent to arithmetical transfinite recursion
([Simpson2009], Theorem V.5.1), as [`Σ⁰₁` separation](##ReverseMath.Sigma01Sep) is to weak König's
lemma.

## Main definitions

* `Sigma11Sep`: `Σ¹₁` separation holds in the model.

## Main results

* `ATR₀.sigma11Sep`: `ATR₀` proves `Σ¹₁` separation.
* `ACA₀.sigma11Sep_of_trees`: in `ACA₀`, `Σ¹₁` separation follows from separation for trees, the
  special case in which both predicates say that the `n`-th tree of a given sequence has a path.
* `RCA₀.atr_of_sigma11Sep`: `Σ¹₁` separation implies [`ATR`](##ReverseMath.ATR) over `RCA₀`.
* `RCA₀.atr_iff_sigma11Sep`: over `RCA₀`, `ATR ↔ Sigma11Sep` ([Simpson2009], Theorem V.5.1).

## Implementation notes

### `ATR₀` proves `Σ¹₁` separation

**A game for each `n`.** By the `Σ¹₁` normal form
([`Principles.AnalyticNormalForm`](##ReverseMath.Principles.AnalyticNormalForm)) there are trees
`Sₙ` and `Tₙ` of finite sequences such that `P n` holds iff `Sₙ` has a path, and `Q n` holds iff
`Tₙ` has a path. Since `P` and `Q` are disjoint, `Sₙ` and `Tₙ` never both have a path.

Two players build sequences entry by entry, player one in `Sₙ` and player two in `Tₙ`. In each round
player one moves first. Whoever leaves their tree first loses. The game always ends, because an
infinite play would give a path through both trees.

* If `Sₙ` has a path, player one wins by playing its entries.
* If `Tₙ` has a path, player two wins by playing its entries.

So the set of all `n` for which player one can force a win separates `P` from `Q`. It remains to
show that this set exists.

**The winning positions.** A position is a pair `(σ, τ)` of sequences of the same length with
`σ ∈ Sₙ` and `τ ∈ Tₙ`: the entries played so far. Write `σa` for `σ` followed by the entry `a`. Let
`Bₙ` be the set of the positions from which player one can force a win. Then

`(σ, τ) ∈ Bₙ ↔ ∃ a, σa ∈ Sₙ ∧ ∀ b, τb ∈ Tₙ → (σa, τb) ∈ Bₙ`,

that is, player one has a move `a` that stays in `Sₙ`, and every answer `b` that stays in `Tₙ` leads
to a position in `Bₙ`. If no answer stays in `Tₙ`, player one has won.

**The transfinite recursion.** The equivalence reduces the question for `(σ, τ)` to the positions
`(σa, τb)` one round later. So it defines `Bₙ` by transfinite recursion along any well-ordering of
the positions in which later positions of a play come first. The positions form a tree `Dₙ`, and in
its Kleene–Brouwer ordering every sequence comes after its extensions. This is a well-ordering,
since a path through `Dₙ` would give a path through both `Sₙ` and `Tₙ`.

The separating set needs the answers for all `n` in one set. So there is a single recursion, along
the sum `KB(D₀) + KB(D₁) + ⋯` of these orderings, which is again a well-ordering
([`Principles.OrderingSum`](##ReverseMath.Principles.OrderingSum)). Its step has to know the current
position, so it uses the form of transfinite recursion with access to the index
([`ATR₀.exists_transfiniteRec`](##ReverseMath.ATR₀.exists_transfiniteRec)).

**Why the set separates.** Let `f` be a path through `Sₙ`. Then `Bₙ` contains every position
`(σ, τ)` such that `σ` is an initial segment of `f`, by arithmetical transfinite induction along
`KB(Dₙ)`: player one plays the next value of `f`, which stays in `Sₙ`, and every answer in `Tₙ`
leads to a position of the same kind that comes earlier in the ordering. In particular, player one
wins from the start. By the same induction, if `g` is a path through `Tₙ`, then `Bₙ` contains no
position `(σ, τ)` such that `τ` is an initial segment of `g`: player two answers every move with the
next value of `g`.

**Comparison with Simpson's proof.** Simpson applies Lusin's theorem, which separates disjoint
analytic sets by a Borel set. One transfinite recursion, along the same kind of tree, builds a code
of the Borel set, and another one evaluates the code. The recursion for `Bₙ` does both at once and
needs no Borel codes.

### `Σ¹₁` separation implies `ATR`

This is Simpson's proof. An arithmetical predicate and its negation are disjoint, and only the set
of the numbers that satisfy the predicate separates them. So `Σ¹₁` separation gives arithmetical
comprehension.

For `ATR`, let `Θ` be an arithmetical operator, which maps a set `W` to a set `Θ(W)`, and let `X` be
a well-ordering. The hierarchy along `X` has the column `Θ(Yʲ)` at each index `j`, where `Yʲ` is the
part of the hierarchy below `j`. Let `Z` separate the following two `Σ¹₁` predicates of `⟪j, n⟫`:

* `n ∈ Θ(W)` for some hierarchy `W` below `j`,
* `n ∉ Θ(W)` for some hierarchy `W` below `j`.

They are disjoint because there is at most one hierarchy below `j`. That there is one is not known
in advance. It follows by transfinite induction on `j`, which shows that the part `Zʲ` of `Z` below
`j` is the hierarchy below `j`. Suppose that this holds for every `i <_X j`. Then `Zⁱ` is the only
possible `W` in the two predicates of `⟪i, n⟫`, so the column `i` of `Z` is `Θ(Zⁱ)`, as a hierarchy
requires. Hence the columns of `Z` at the indices in the field of `X` form the hierarchy along
`X`.

## See also

* [`Principles.SigmaSep`](##ReverseMath.Principles.SigmaSep): `Σ⁰₁` separation, equivalent to `WKL`.
* [`Principles.ATR`](##ReverseMath.Principles.ATR): the scheme `ATR`, and transfinite recursion
  with a step that uses its index.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open Model

/-- **`Σ¹₁` separation** holds in `𝔐` ([Simpson2009], Theorem V.5.1 (2)): for disjoint `Σ¹₁`
predicates `P` and `Q` of numbers (with parameters), some set of `𝔐` contains every `n` with `P n`
and no `n` with `Q n`. -/
def Sigma11Sep (𝔐 : Model.{u}) : Prop :=
  ∀ P Q : 𝔐.N → Prop, 𝔐.DefinablePred (𝚺¹ 1) P → 𝔐.DefinablePred (𝚺¹ 1) Q →
    (∀ n, P n → ¬Q n) → ∃ X ∈ 𝔐.sets, (∀ n, P n → n ∈ X) ∧ ∀ n, Q n → n ∉ X

/-! ## The game on two trees -/

namespace Model

section Pair

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {S T : Set V} {w σ τ a b : V}

/-- `w` codes the pair `(σ, τ)` of sequences of the same length: it is the sequence of the pairs of
their entries. -/
private def IsZip (w σ τ : V) : Prop :=
  Seq w ∧ Seq σ ∧ Seq τ ∧ lh σ = lh w ∧ lh τ = lh w ∧ ∀ i < lh w, znth w i = ⟪znth σ i, znth τ i⟫

/-- The tree of the positions in the game on `S` and `T`: the pairs `(σ, τ)` of sequences of the
same length with `σ ∈ S` and `τ ∈ T`. -/
private def pairTree (S T : Set V) : Set V := {w | ∃ σ ∈ S, ∃ τ ∈ T, IsZip w σ τ}

/-- If `w` codes `(σ, τ)`, then `w` followed by `⟪a, b⟫` codes `(σa, τb)`. -/
private lemma IsZip.seqCons (h : IsZip w σ τ) (a b : V) :
    IsZip (w ⁀' ⟪a, b⟫) (σ ⁀' a) (τ ⁀' b) := by
  obtain ⟨hw, hσ, hτ, hlσ, hlτ, hz⟩ := h
  refine ⟨hw.seqCons _, hσ.seqCons _, hτ.seqCons _, by simp [hw, hσ, hlσ], by simp [hw, hτ, hlτ],
    fun i hi ↦ ?_⟩
  rw [hw.lh_seqCons, lt_succ_iff_le] at hi
  rcases hi.eq_or_lt with rfl | hi
  · rw [hw.znth_seqCons_lh, ← hlσ, hσ.znth_seqCons_lh, hlσ, ← hlτ, hτ.znth_seqCons_lh]
  · rw [hw.znth_seqCons_of_lt hi, hσ.znth_seqCons_of_lt (hlσ ▸ hi),
      hτ.znth_seqCons_of_lt (hlτ ▸ hi), hz i hi]

/-- A code `w` of `(σ, τ)` determines `σ`. -/
private lemma IsZip.unique_left {σ' τ' : V} (h' : IsZip w σ' τ') (h : IsZip w σ τ) : σ' = σ :=
  h'.2.1.ext_znth h.2.1 (h'.2.2.2.1.trans h.2.2.2.1.symm) fun i hi ↦ by
    have hi : i < lh w := h'.2.2.2.1 ▸ hi
    exact (pair_ext_iff.1 ((h'.2.2.2.2.2 i hi).symm.trans (h.2.2.2.2.2 i hi))).1

/-- A code `w` of `(σ, τ)` determines `τ`. -/
private lemma IsZip.unique_right {σ' τ' : V} (h' : IsZip w σ' τ') (h : IsZip w σ τ) : τ' = τ :=
  h'.2.2.1.ext_znth h.2.2.1 (h'.2.2.2.2.1.trans h.2.2.2.2.1.symm) fun i hi ↦ by
    have hi : i < lh w := h'.2.2.2.2.1 ▸ hi
    exact (pair_ext_iff.1 ((h'.2.2.2.2.2 i hi).symm.trans (h.2.2.2.2.2 i hi))).2

/-- The empty sequence codes the pair of empty sequences. -/
private lemma isZip_empty : IsZip (∅ : V) ∅ ∅ :=
  ⟨seq_empty, seq_empty, seq_empty, rfl, rfl, fun i hi ↦ absurd hi (by simp)⟩

/-- If `S` and `T` are trees, the positions form a tree. -/
private lemma isTree_pairTree (hS : IsTree S) (hT : IsTree T) : IsTree (pairTree S T) := by
  refine ⟨fun w ⟨_, _, _, _, h⟩ ↦ h.1, ?_⟩
  rintro w ⟨σ, hσS, τ, hτT, hw, hσ, hτ, hlσ, hlτ, hz⟩ w' hw' hs
  obtain ⟨hl, hz'⟩ := (hw'.subset_iff hw).1 hs
  have h1 : lh w' ≤ lh σ := hlσ ▸ hl
  have h2 : lh w' ≤ lh τ := hlτ ▸ hl
  refine ⟨σ ↾ under (lh w'), hS.mem_of_subset hσS (hσ.restr h1) (restr_subset_self _ _),
    τ ↾ under (lh w'), hT.mem_of_subset hτT (hτ.restr h2) (restr_subset_self _ _), hw', hσ.restr h1,
    hτ.restr h2, hσ.restr_lh h1, hτ.restr_lh h2, fun i hi ↦ ?_⟩
  rw [hσ.znth_restr h1 hi, hτ.znth_restr h2 hi, hz' i hi, hz i (hi.trans_le hl)]

/-- Among the positions `(σ, τ)` in the game on `S` and `T`, the set `B` contains those from which
player one wins: player one has a move `a` that stays in `S`, such that every answer `b` of player
two that stays in `T` leads to a position in `B`. -/
private def IsWinningSet (S T B : Set V) : Prop :=
  ∀ σ ∈ S, ∀ τ ∈ T, ∀ w, IsZip w σ τ →
    (w ∈ B ↔ ∃ a, σ ⁀' a ∈ S ∧ ∀ b, τ ⁀' b ∈ T → w ⁀' ⟪a, b⟫ ∈ B)

end Pair

end Model

/-! ## Separation for trees -/

/-- **Separation for trees implies `Σ¹₁` separation**, in `ACA₀`. The hypothesis `h` is separation
for trees: for two sequences of trees `Sₙ` and `Tₙ` such that for no `n` both `Sₙ` and `Tₙ` have a
path, some set contains every `n` such that `Sₙ` has a path and no `n` such that `Tₙ` has one.

Proof: let `P` and `Q` be disjoint `Σ¹₁` predicates. By the `Σ¹₁` normal form, there are two
sequences of trees such that `P n` holds iff `Sₙ` has a path, and `Q n` holds iff `Tₙ` has a path.
The set that `h` gives for these trees separates `P` from `Q`. -/
theorem ACA₀.sigma11Sep_of_trees {𝔐 : Model.{u}} [ACA₀ 𝔐]
    (h : ∀ S ∈ 𝔐.sets, ∀ T ∈ 𝔐.sets, (∀ n, IsTree (column S n)) → (∀ n, IsTree (column T n)) →
      (∀ n, ¬((∃ f ∈ 𝔐.funs, IsFunPath (column S n) f) ∧
        ∃ f ∈ 𝔐.funs, IsFunPath (column T n) f)) →
      ∃ Z ∈ 𝔐.sets, (∀ n, (∃ f ∈ 𝔐.funs, IsFunPath (column S n) f) → n ∈ Z) ∧
        ∀ n, (∃ f ∈ 𝔐.funs, IsFunPath (column T n) f) → n ∉ Z) : Sigma11Sep 𝔐 := by
  intro P Q hP hQ hPQ
  obtain ⟨A, hA, hPA⟩ := ACA₀.exists_sectionTree (𝔐 := 𝔐) (Φ := fun _ n ↦ P n)
  obtain ⟨C, hC, hQC⟩ := ACA₀.exists_sectionTree (𝔐 := 𝔐) (Φ := fun _ n ↦ Q n)
  have hs {A : Set 𝔐.N} (hA : A ∈ 𝔐.sets) : {p | π₂ p ∈ sectionTree A ∅ (π₁ p)} ∈ 𝔐.sets := by
    simp only [sectionTree, IsInitialSegment, IsBinarySeq, AgreesWith, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false]
    exact ACA₀.setOf_mem
  have hc (A : Set 𝔐.N) (n : 𝔐.N) : column {p | π₂ p ∈ sectionTree A ∅ (π₁ p)} n =
      sectionTree A ∅ n := by
    ext; simp
  obtain ⟨Z, hZ, h1, h2⟩ := h _ (hs hA) _ (hs hC)
    (fun n ↦ hc A n ▸ isTree_sectionTree A ∅ n) (fun n ↦ hc C n ▸ isTree_sectionTree C ∅ n)
    fun n ↦ by
      rw [hc, hc, ← hPA ∅ RCA₀.empty_mem, ← hQC ∅ RCA₀.empty_mem]
      exact fun ⟨hP, hQ⟩ ↦ hPQ n hP hQ
  refine ⟨Z, hZ, fun n hn ↦ h1 n ?_, fun n hn ↦ h2 n ?_⟩
  · rwa [hc, ← hPA ∅ RCA₀.empty_mem]
  · rwa [hc, ← hQC ∅ RCA₀.empty_mem]

/-! ## Winning positions -/

namespace ATR₀

variable {𝔐 : Model.{u}} [ATR₀ 𝔐] {S T : Set 𝔐.N}

/-- If `S` and `T` do not both have a path, the Kleene–Brouwer ordering of the tree of positions is
a well-ordering: the two components of a path through this tree are paths through `S` and `T`. -/
private lemma wo_pairTree (hS : S ∈ 𝔐.sets) (hT : T ∈ 𝔐.sets) (hSt : IsTree S) (hTt : IsTree T)
    (hd : ¬((∃ f ∈ 𝔐.funs, IsFunPath S f) ∧ ∃ f ∈ 𝔐.funs, IsFunPath T f)) :
    WO (kleeneBrouwer (pairTree S T)) := by
  rw [ACA₀.wo_kleeneBrouwer_iff (by unfold pairTree IsZip; exact ACA₀.setOf_mem)
    (isTree_pairTree hSt hTt)]
  rintro ⟨f, hf, hp⟩
  refine hd ⟨⟨fun n ↦ π₁ (f n), RCA₀.fun_mem (by rm_definability), fun n ↦ ?_⟩,
    fun n ↦ π₂ (f n), RCA₀.fun_mem (by rm_definability), fun n ↦ ?_⟩ <;>
  obtain ⟨w, ⟨σ, hσ, τ, hτ, hz⟩, rfl, hw⟩ := hp n
  · exact ⟨σ, hσ, hz.2.2.2.1, fun i hi ↦ by simp [← hw i hi, hz.2.2.2.2.2 i hi]⟩
  · exact ⟨τ, hτ, hz.2.2.2.2.1, fun i hi ↦ by simp [← hw i hi, hz.2.2.2.2.2 i hi]⟩

/-- **The winning positions exist**: one set `B` has as its column `n` the positions from which
player one wins the game on the columns `Sₙ` and `Tₙ`, for all `n`.

The proof is a transfinite recursion along the sum of the Kleene–Brouwer orderings of the trees of
positions. Its index `⟪n, w⟫` stands for the position `w` in the `n`-th game, and the column at this
index contains `0` iff player one wins from `w`. -/
private lemma exists_isWinningSet (hS : S ∈ 𝔐.sets) (hT : T ∈ 𝔐.sets)
    (hwo : ∀ n, WO (kleeneBrouwer (pairTree (column S n) (column T n)))) :
    ∃ B ∈ 𝔐.sets, ∀ n, IsWinningSet (column S n) (column T n) (column B n) := by
  have := adjoin_definableFn (𝔐 := 𝔐)
  -- the sequence of the Kleene–Brouwer orderings of the trees of positions
  let L : Set 𝔐.N := {p | π₂ p ∈ kleeneBrouwer (pairTree (column S (π₁ p)) (column T (π₁ p)))}
  have hL : L ∈ 𝔐.sets := by
    simp only [L, kleeneBrouwer, KBLT, pairTree, IsZip, Set.mem_ofPred_eq, mem_column]
    exact ACA₀.setOf_mem
  have hc (n : 𝔐.N) : column L n = kleeneBrouwer (pairTree (column S n) (column T n)) := by
    ext p; simp [L]
  have hX : WO (ordSum L) := RCA₀.wo_ordSum fun n ↦ hc n ▸ hwo n
  obtain ⟨Y, hY, h⟩ := exists_transfiniteRec (RCA₀.ordSum_mem hL) hX
    (Θ := fun Z j _ ↦ ∃ σ τ, IsZip (π₂ j) σ τ ∧ ∃ a, ⟪π₁ j, σ ⁀' a⟫ ∈ S ∧
      ∀ b, ⟪π₁ j, τ ⁀' b⟫ ∈ T → ⟪⟪π₁ j, π₂ j ⁀' ⟪a, b⟫⟫, 0⟫ ∈ Z) (by
        simp only [IsZip]
        rm_definability)
  refine ⟨{p | ⟪p, 0⟫ ∈ Y}, RCA₀.setOf_mem, fun n σ hσ τ hτ w hw ↦ ?_⟩
  have hwD : w ∈ pairTree (column S n) (column T n) := ⟨σ, hσ, τ, hτ, hw⟩
  have hfield : ⟪n, w⟫ ∈ field (ordSum L) := by
    rw [pair_mem_field_ordSum, hc, field_kleeneBrouwer]
    exact hwD
  change ⟪⟪n, w⟫, 0⟫ ∈ Y ↔ _
  rw [h, and_iff_right hfield]
  simp only [pi₁_pair, pi₂_pair, pair_mem_colsBelow, Set.mem_ofPred_eq, mem_column]
  -- the positions one round later come earlier in the ordering
  have hlt {a b : 𝔐.N} (ha : ⟪n, σ ⁀' a⟫ ∈ S) (hb : ⟪n, τ ⁀' b⟫ ∈ T) :
      OrdLT (ordSum L) ⟪n, w ⁀' ⟪a, b⟫⟫ ⟪n, w⟫ := by
    rw [ordLT_ordSum, hc]
    exact .inl ⟨rfl, ordLT_kleeneBrouwer_seqCons hw.1 ⟨_, ha, _, hb, hw.seqCons a b⟩ hwD⟩
  constructor
  · rintro ⟨σ', τ', hw', a, ha, hab⟩
    obtain rfl := hw'.unique_left hw
    obtain rfl := hw'.unique_right hw
    exact ⟨a, ha, fun b hb ↦ (hab b hb).2⟩
  · rintro ⟨a, ha, hab⟩
    exact ⟨σ, τ, hw, a, ha, fun b hb ↦ ⟨hlt ha hb, hab b hb⟩⟩

variable {B : Set 𝔐.N} {f : 𝔐.N → 𝔐.N}

/-- Player one wins from the start by playing a path `f` through `S`. By transfinite induction along
the Kleene–Brouwer ordering, player one wins from every position `(σ, τ)` such that `σ` is an
initial segment of `f`: the next value of `f` stays in `S`, and after every answer in `T` the new
position is of the same kind and comes earlier in the ordering. -/
private lemma empty_mem_winningSet (h : IsWinningSet S T B) (hS : S ∈ 𝔐.sets) (hT : T ∈ 𝔐.sets)
    (hB : B ∈ 𝔐.sets) (hSt : IsTree S) (hwo : WO (kleeneBrouwer (pairTree S T))) (hf : f ∈ 𝔐.funs)
    (hp : IsFunPath S f) (hT0 : ∅ ∈ T) : ∅ ∈ B := by
  have hD : kleeneBrouwer (pairTree S T) ∈ 𝔐.sets :=
    RCA₀.kleeneBrouwer_mem (by unfold pairTree IsZip; exact ACA₀.setOf_mem)
  have key (w : 𝔐.N) : ∀ σ τ, IsZip w σ τ → σ ∈ S → τ ∈ T → (∀ i < lh σ, znth σ i = f i) →
      w ∈ B := by
    refine ACA₀.transfinite_induction hD hwo.wf (P := fun w ↦ ∀ σ τ, IsZip w σ τ → σ ∈ S → τ ∈ T →
      (∀ i < lh σ, znth σ i = f i) → w ∈ B) (fun w ih σ τ hw hσ hτ hσf ↦ ?_) w
      (by simp only [IsZip]; rm_definability)
    have hmem := hp.seqCons_mem hSt hw.2.1 hσf
    refine (h σ hσ τ hτ w hw).2 ⟨f (lh σ), hmem, fun b hb ↦ ?_⟩
    exact ih _ (ordLT_kleeneBrouwer_seqCons hw.1 ⟨_, hmem, _, hb, hw.seqCons _ _⟩
      ⟨σ, hσ, τ, hτ, hw⟩) _ _ (hw.seqCons _ _) hmem hb (znth_seqCons_eq_of_forall hw.2.1 hσf)
  exact key ∅ ∅ ∅ isZip_empty (hp.empty_mem hSt) hT0 fun i hi ↦ absurd hi (by simp)

/-- Player two wins from the start by playing a path `f` through `T`. By the same induction, player
one wins from no position `(σ, τ)` such that `τ` is an initial segment of `f`: player two answers
every move with the next value of `f`. -/
private lemma empty_not_mem_winningSet (h : IsWinningSet S T B) (hS : S ∈ 𝔐.sets)
    (hT : T ∈ 𝔐.sets) (hB : B ∈ 𝔐.sets) (hTt : IsTree T)
    (hwo : WO (kleeneBrouwer (pairTree S T))) (hf : f ∈ 𝔐.funs) (hp : IsFunPath T f)
    (hS0 : ∅ ∈ S) : ∅ ∉ B := by
  have hD : kleeneBrouwer (pairTree S T) ∈ 𝔐.sets :=
    RCA₀.kleeneBrouwer_mem (by unfold pairTree IsZip; exact ACA₀.setOf_mem)
  have key (w : 𝔐.N) : ∀ σ τ, IsZip w σ τ → σ ∈ S → τ ∈ T → (∀ i < lh τ, znth τ i = f i) →
      w ∉ B := by
    refine ACA₀.transfinite_induction hD hwo.wf (P := fun w ↦ ∀ σ τ, IsZip w σ τ → σ ∈ S → τ ∈ T →
      (∀ i < lh τ, znth τ i = f i) → w ∉ B) (fun w ih σ τ hw hσ hτ hτf hwB ↦ ?_) w
      (by simp only [IsZip]; rm_definability)
    have hmem := hp.seqCons_mem hTt hw.2.2.1 hτf
    obtain ⟨a, ha, hab⟩ := (h σ hσ τ hτ w hw).1 hwB
    exact ih _ (ordLT_kleeneBrouwer_seqCons hw.1 ⟨_, ha, _, hmem, hw.seqCons _ _⟩
      ⟨σ, hσ, τ, hτ, hw⟩) _ _ (hw.seqCons _ _) ha hmem
      (znth_seqCons_eq_of_forall hw.2.2.1 hτf) (hab _ hmem)
  exact key ∅ ∅ ∅ isZip_empty hS0 (hp.empty_mem hTt) fun i hi ↦ absurd hi (by simp)

/-- **Separation for trees**: if for no `n` both columns `Sₙ` and `Tₙ` have a path, some set
contains every `n` such that `Sₙ` has a path and no `n` such that `Tₙ` has one.

It is the set of all `n` for which player one wins the game on `Sₙ` and `Tₙ` from the start. If one
of the trees is empty, there is no position to start from: player one loses if `Sₙ` is empty, and
wins if only `Tₙ` is empty. -/
private theorem exists_separation (hS : S ∈ 𝔐.sets) (hT : T ∈ 𝔐.sets)
    (hSt : ∀ n, IsTree (column S n)) (hTt : ∀ n, IsTree (column T n))
    (hd : ∀ n, ¬((∃ f ∈ 𝔐.funs, IsFunPath (column S n) f) ∧
      ∃ f ∈ 𝔐.funs, IsFunPath (column T n) f)) :
    ∃ Z ∈ 𝔐.sets, (∀ n, (∃ f ∈ 𝔐.funs, IsFunPath (column S n) f) → n ∈ Z) ∧
      ∀ n, (∃ f ∈ 𝔐.funs, IsFunPath (column T n) f) → n ∉ Z := by
  have hSs := RCA₀.column_mem hS
  have hTs := RCA₀.column_mem hT
  have hwo (n : 𝔐.N) := wo_pairTree (hSs n) (hTs n) (hSt n) (hTt n) (hd n)
  obtain ⟨B, hB, h⟩ := exists_isWinningSet hS hT hwo
  refine ⟨{n | ∅ ∈ column S n ∧ (∅ ∈ column T n → ∅ ∈ column B n)}, RCA₀.setOf_mem,
    fun n ⟨f, hf, hp⟩ ↦ ⟨hp.empty_mem (hSt n), fun hT0 ↦ ?_⟩, fun n ⟨f, hf, hp⟩ ⟨hS0, hB0⟩ ↦ ?_⟩
  · exact empty_mem_winningSet (h n) (hSs n) (hTs n) (RCA₀.column_mem hB n) (hSt n) (hwo n)
      hf hp hT0
  · exact empty_not_mem_winningSet (h n) (hSs n) (hTs n) (RCA₀.column_mem hB n) (hTt n) (hwo n)
      hf hp hS0 (hB0 (hp.empty_mem (hTt n)))

/-- **`ATR₀` proves `Σ¹₁` separation** ([Simpson2009], Theorem V.5.1). The private theorem
`exists_separation` proves separation for trees, and this suffices by `ACA₀.sigma11Sep_of_trees`. -/
theorem sigma11Sep : Sigma11Sep 𝔐 :=
  ACA₀.sigma11Sep_of_trees fun _ hS _ hT ↦ exists_separation hS hT

end ATR₀

/-! ## The reversal: `Σ¹₁` separation implies `ATR` -/

namespace RCA₀

variable {𝔐 : Model.{u}}

/-- `Σ¹₁` separation implies arithmetical comprehension: the only set that separates an arithmetical
predicate `P` from its negation is `{n | P n}`. -/
theorem aca_of_sigma11Sep (h : Sigma11Sep 𝔐) : ACA 𝔐 := by
  intro P hP
  obtain ⟨X, hX, h1, h2⟩ := h P (fun n ↦ ¬P n) (by rm_definability) (by rm_definability)
    fun _ h ↦ not_not.2 h
  have : {n | P n} = X := by
    ext n
    exact ⟨h1 n, fun hn ↦ by_contra fun h ↦ h2 n h hn⟩
  exact this ▸ hX

variable [RCA₀ 𝔐]

/-- **`Σ¹₁` separation implies `ATR`** over `RCA₀` ([Simpson2009], Theorem V.5.1).

Let `Z` separate the pairs `⟪i, n⟫` with `Θ W n` for some hierarchy `W` below `i` from those with
`¬Θ W n` for some such `W`. If the part `Zⁱ` of `Z` below `i` is the hierarchy below `i`, then it is
the only such `W`, so the column `i` of `Z` is `{n | Θ Zⁱ n}`, the column `i` of the hierarchy. By
transfinite induction, the part of `Z` below each index is the hierarchy below this index. -/
theorem atr_of_sigma11Sep (h : Sigma11Sep 𝔐) : ATR 𝔐 := by
  have : ACA₀ 𝔐 := { arith_comprehension := aca_of_sigma11Sep h }
  intro Θ hΘ X hX hwo
  obtain ⟨Z, hZ, h1, h0⟩ := h
    (fun p ↦ ∃ W ∈ 𝔐.sets, IsHierarchyBelow Θ X (π₁ p) W ∧ Θ W (π₂ p))
    (fun p ↦ ∃ W ∈ 𝔐.sets, IsHierarchyBelow Θ X (π₁ p) W ∧ ¬Θ W (π₂ p))
    (by simp only [IsHierarchyBelow]; rm_definability)
    (by simp only [IsHierarchyBelow]; rm_definability)
    fun p ⟨W, hW, hh, hΘW⟩ ⟨W', hW', hh', hΘW'⟩ ↦
      hΘW' (ACA₀.isHierarchyBelow_unique hX hwo.wf hW' hW hh' hh ▸ hΘW)
  -- if the part of `Z` below `i` is the hierarchy below `i`, the column `i` of `Z` is that of the
  -- hierarchy
  have hcol {i : 𝔐.N} (hi : IsHierarchyBelow Θ X i (colsBelow (OrdLT X) Z i)) (n : 𝔐.N) :
      ⟪i, n⟫ ∈ Z ↔ Θ (colsBelow (OrdLT X) Z i) n := by
    have hW := colsBelow_mem hX hZ i
    refine ⟨fun hn ↦ by_contra fun hΘ ↦ h0 ⟪i, n⟫ ⟨_, hW, ?_⟩ hn, fun hΘ ↦ h1 ⟪i, n⟫ ⟨_, hW, ?_⟩⟩
    · simpa using ⟨hi, hΘ⟩
    · simpa using ⟨hi, hΘ⟩
  -- the part of `Z` below each index `j` is the hierarchy below `j`
  have key (j : 𝔐.N) : IsHierarchyBelow Θ X j (colsBelow (OrdLT X) Z j) := by
    refine ACA₀.transfinite_induction hX hwo.wf
      (P := fun j ↦ IsHierarchyBelow Θ X j (colsBelow (OrdLT X) Z j)) (fun j ih i n ↦ ?_) j
      (by simp only [IsHierarchyBelow]; rm_definability)
    rw [pair_mem_colsBelow]
    refine and_congr_right fun hij ↦ ?_
    rw [colsBelow_colsBelow hwo.lo hij.mem, hcol (ih i hij)]
  refine ⟨{p | π₁ p ∈ field X ∧ p ∈ Z}, setOf_mem, fun j n ↦ ?_⟩
  have : colsBelow (OrdLT X) {p | π₁ p ∈ field X ∧ p ∈ Z} j = colsBelow (OrdLT X) Z j :=
    colsBelow_congr fun i hi n ↦ by simp [mem_field.1 (hwo.lo.ordLT_left_mem_field hi)]
  rw [this, ← hcol (key j)]
  simp

/-- **Arithmetical transfinite recursion is equivalent to `Σ¹₁` separation** over `RCA₀`
([Simpson2009], Theorem V.5.1). -/
theorem atr_iff_sigma11Sep : ATR 𝔐 ↔ Sigma11Sep 𝔐 :=
  ⟨fun h ↦ have := atr₀_iff.2 h; ATR₀.sigma11Sep, atr_of_sigma11Sep⟩

end RCA₀

end ReverseMath
