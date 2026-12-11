module

public import ReverseMath.Principles.AnalyticSeparation
public import ReverseMath.Principles.Determinacy

/-!
# Determinacy of clopen games implies `ATR₀`

In the infinite games of [`Principles.Determinacy`](##ReverseMath.Principles.Determinacy), two
players `0` and `1` choose numbers in turn. A game is *determined* if one of the players has a
winning strategy. It is *clopen* if its winning condition is a `Δ⁰₁` property of the play, so that
every play is decided after finitely many moves. Over [`RCA₀`](##ReverseMath.RCA₀), the determinacy
of all clopen games implies arithmetical transfinite recursion, [`ATR`](##ReverseMath.ATR).

Conversely, [`ATR₀`](##ReverseMath.ATR₀) proves the determinacy of all *open* games, those in which
the winning condition of player `0` is `Σ⁰₁` ([`ATR₀.sigma01Det`](##ReverseMath.ATR₀.sigma01Det)).
Every clopen game is open. So `ATR`, the determinacy of open games and the determinacy of clopen
games are equivalent over `RCA₀` ([Simpson2009], Theorem V.8.7; a version is due to [Steel1976]).

## Main results

* `RCA₀.exists_separation_of_delta01Det`: `Δ⁰₁` determinacy implies separation for trees, which is
  explained below.
* `RCA₀.aca_of_delta01Det`: `Δ⁰₁` determinacy implies arithmetical comprehension ([Simpson2009],
  Lemma V.8.5).
* `RCA₀.atr_iff_sigma01Det`, `RCA₀.atr_iff_delta01Det`: `Σ⁰₁` determinacy and `Δ⁰₁` determinacy are
  each equivalent to `ATR` ([Simpson2009], Theorem V.8.7).

## Implementation notes

The proof first derives a separation theorem for trees from `Δ⁰₁` determinacy. Two applications of
this theorem then give arithmetical comprehension and `Σ¹₁` separation, and `Σ¹₁` separation implies
`ATR`.

### Separation for trees

A tree is a set of finite sequences closed under initial segments. A path through it is an infinite
sequence whose finite initial segments are all in the tree. Let `S₀, S₁, …` and `T₀, T₁, …` be two
sequences of trees such that for no `k` both `S_k` and `T_k` have a path. The aim is a set `Z` that
contains every `k` such that `S_k` has a path, and no `k` such that `T_k` has one. Consider the
following game.

1. Player `0` chooses a number `k`.
2. Player `1` chooses a number `i`. If `i = 0`, player `0` gets the tree `S_k` and player `1` gets
   `T_k`. If `i ≠ 0`, it is the other way round.
3. Then each player builds a sequence, one entry per move. Whoever first leaves their tree loses.

In every play, somebody leaves their tree, because `S_k` and `T_k` do not both have a path. So the
game is clopen.

*Player `0` has no winning strategy.* Suppose that there is one, and let player `0` follow it in two
plays `f` and `g` at once. Both begin with the same `k`. Player `1` answers `0` in `f` and `1` in
`g`, and then copies: the answer in each play is the move that player `0` has just made in the other
play.

```
player         :  0   1   0    1    0    1    ⋯
play f (i = 0) :  k   0   a₀   b₀   a₁   b₁   ⋯
play g (i = 1) :  k   1   b₀   a₀   b₁   a₁   ⋯
```

So the same two sequences are built in both plays: `a` in `S_k` and `b` in `T_k`. Player `0` wins
`f`, so `b` leaves its tree first. Player `0` also wins `g`, so `a` leaves its tree first. This is a
contradiction.

*A winning strategy of player `1` gives `Z`.* By `Δ⁰₁` determinacy, player `1` has a winning
strategy. Let `Z` be the set of all `k` that it answers by some `i ≠ 0`. Suppose that `S_k` has a
path. If the answer to `k` were `0`, player `0` would get `S_k`, and would win by playing the
entries of the path. So `k ∈ Z`. In the same way, if `T_k` has a path, then `k ∉ Z`.

### Arithmetical comprehension

It is enough that the range of every injective function `h` on the numbers exists
([`RCA₀.aca_iff_rangeInj`](##ReverseMath.RCA₀.aca_iff_rangeInj)). Let `S_k` consist of the empty
sequence and the sequences whose first entry `m` satisfies `h m = k`. Let `T_k` contain a sequence
of length `l` iff `k` is none of the values `h 0, …, h (l - 1)`. For example, if `h 3 = 7`, then
`3, 0, 0, …` is a path through `S_7`, and `T_7` has no path, because its sequences have at most `3`
entries. In general, `S_k` has a path iff `k` is in the range of `h`, and `T_k` has one iff it is
not. So the set `Z` for these trees is the range of `h`.

### `Σ¹₁` separation

Let `P` and `Q` be disjoint `Σ¹₁` predicates of numbers. With arithmetical comprehension, the `Σ¹₁`
normal form is available: there are trees `S_k` and `T_k` such that `P k` holds iff `S_k` has a
path, and `Q k` holds iff `T_k` has one. So the set `Z` for these trees separates `P` from `Q`
([`ACA₀.sigma11Sep_of_trees`](##ReverseMath.ACA₀.sigma11Sep_of_trees)). This is `Σ¹₁` separation,
which implies `ATR` ([`RCA₀.atr_of_sigma11Sep`](##ReverseMath.RCA₀.atr_of_sigma11Sep)).

### Comparison with Simpson's proof

The game is Simpson's, except that his players build descending sequences in two linear orderings
instead of paths through two trees. To show that player `0` has no winning strategy, he applies
`Δ⁰₁` determinacy a second time, to the game without the first two moves: either player `1` has a
winning strategy in it for `i = 0`, or player `0` has one, which player `1` can use after choosing
`i = 1` ([Simpson2009], Lemma V.8.6). The two plays against each other make this second application
unnecessary. For arithmetical comprehension, Simpson uses a separate game with three moves
([Simpson2009], Lemma V.8.5). Here it is another instance of separation for trees.

## References

* [Simpson2009]
* [Steel1976]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open Model

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {S₀ : 𝔐.N → 𝔐.N}

/-- **Two plays against each other.** Player `0` follows the strategy `S₀` in two plays `f` and `g`.
Player `1` begins with `0` in `f` and with `1` in `g`. From then on, the answer of player `1` in
each play is the move that player `0` has just made in the other play. This is possible because
player `0` moves first in every round. The positions of the two plays are defined by a simultaneous
primitive recursion. -/
private lemma exists_two_plays (h₀ : S₀ ∈ 𝔐.funs) :
    ∃ f ∈ 𝔐.funs, ∃ g ∈ 𝔐.funs, (IsPlayOfZero S₀ f ∧ f 0 = S₀ ∅ ∧ f 1 = 0) ∧
      (IsPlayOfZero S₀ g ∧ g 0 = S₀ ∅ ∧ g 1 = 1) ∧
      ∀ j, f (2 * j + 3) = g (2 * j + 2) ∧ g (2 * j + 3) = f (2 * j + 2) := by
  classical
  have := DefinableFn.of_mem_funs h₀
  -- `w n` is the pair of the positions of the two plays after `n` rounds
  obtain ⟨w, hw, hw0, hws⟩ := RCA₀.primrec (⟪∅, ∅⟫ : 𝔐.N) (g := fun n w ↦
    ⟪(π₁ w ⁀' S₀ (π₁ w)) ⁀' (if n = 0 then 0 else S₀ (π₂ w)),
      (π₂ w ⁀' S₀ (π₂ w)) ⁀' (if n = 0 then 1 else S₀ (π₁ w))⟫)
  have := DefinableFn.of_mem_funs hw
  obtain ⟨f, hf, hfp⟩ := exists_play_of_rounds (p := fun n ↦ π₁ (w n))
    (x := fun n ↦ S₀ (π₁ (w n))) (y := fun n ↦ if n = 0 then 0 else S₀ (π₂ (w n))) RCA₀.fun_mem
    (by simp [hw0]) fun n ↦ by simp [hws]
  obtain ⟨g, hg, hgp⟩ := exists_play_of_rounds (p := fun n ↦ π₂ (w n))
    (x := fun n ↦ S₀ (π₂ (w n))) (y := fun n ↦ if n = 0 then 1 else S₀ (π₁ (w n))) RCA₀.fun_mem
    (by simp [hw0]) fun n ↦ by simp [hws]
  have h3 (j : 𝔐.N) : 2 * (j + 1) + 1 = 2 * j + 3 := by
    rw [mul_add, mul_one, add_assoc, two_add_one_eq_three]
  have h2 (j : 𝔐.N) : 2 * (j + 1) = 2 * j + 2 := by rw [mul_add, mul_one]
  have hj (j : 𝔐.N) : j + 1 ≠ 0 := by simp
  refine ⟨f, hf, g, hg, ⟨isPlayOfZero_of_positions fun n ↦ ⟨(hfp n).1, (hfp n).2.1, (hfp n).2.2.1⟩,
    by simpa [hw0] using (hfp 0).2.2.1, by simpa using (hfp 0).2.2.2⟩,
    ⟨isPlayOfZero_of_positions fun n ↦ ⟨(hgp n).1, (hgp n).2.1, (hgp n).2.2.1⟩,
    by simpa [hw0] using (hgp 0).2.2.1, by simpa using (hgp 0).2.2.2⟩, fun j ↦ ⟨?_, ?_⟩⟩
  · rw [← h3, ← h2, (hfp (j + 1)).2.2.2, (hgp (j + 1)).2.2.1, ite_eq_right (hj j)]
  · rw [← h3, ← h2, (hgp (j + 1)).2.2.2, (hfp (j + 1)).2.2.1, ite_eq_right (hj j)]

end RCA₀

/-! ## The game on two sequences of trees -/

section TreeGame

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {G H : Set 𝔐.N} {f S₀ S₁ : 𝔐.N → 𝔐.N}

/-- Player `0` wins the play `f` of the game on the trees `G_e` and `H_e`, where `e = ⟪f 0, f 1⟫` is
the pair of the first two moves. After these two moves, player `0` builds a sequence in `G_e`, and
player `1` one in `H_e`. Player `0` wins if after some number of rounds, the sequence `v` of player
`1` is not in `H_e`, but the sequence `u` of player `0` is still in `G_e`. -/
private def ZeroWins (G H : Set 𝔐.N) (f : 𝔐.N → 𝔐.N) : Prop :=
  ∃ u v, lh u = lh v ∧ IsPosition u (fun j ↦ f (2 * j + 2)) ∧
    IsPosition v (fun j ↦ f (2 * j + 3)) ∧ ⟪⟪f 0, f 1⟫, u⟫ ∈ G ∧ ⟪⟪f 0, f 1⟫, v⟫ ∉ H

/-- Player `1` wins the play `f` of the same game: after some move of player `0`, the sequence `u`
of player `0` is not in `G_e`, but the sequence `v` of player `1`, which is shorter by one, is still
in `H_e`. Player `1` also wins if `G_e` is empty. This is the case `u = ∅`. -/
private def OneWins (G H : Set 𝔐.N) (f : 𝔐.N → 𝔐.N) : Prop :=
  ∃ u, IsPosition u (fun j ↦ f (2 * j + 2)) ∧ ⟪⟪f 0, f 1⟫, u⟫ ∉ G ∧
    (u = ∅ ∨ ∃ v, lh u = lh v + 1 ∧ IsPosition v (fun j ↦ f (2 * j + 3)) ∧ ⟪⟪f 0, f 1⟫, v⟫ ∈ H)

/-- `G` and `H` are sequences of trees, and for no `e` both `G_e` and `H_e` have a path. -/
private structure DisjointTrees (G H : Set 𝔐.N) : Prop where
  /-- Every `G_e` is a tree. -/
  left (e : 𝔐.N) : IsTree (column G e)
  /-- Every `H_e` is a tree. -/
  right (e : 𝔐.N) : IsTree (column H e)
  /-- There is no `e` such that both `G_e` and `H_e` have a path. -/
  not_both (e : 𝔐.N) : ¬((∃ f ∈ 𝔐.funs, IsFunPath (column G e) f) ∧
    ∃ f ∈ 𝔐.funs, IsFunPath (column H e) f)

namespace RCA₀

/-- **Exactly one player wins.** Not both can win, because trees are closed under initial segments:
a sequence that has left its tree does not return. If nobody wins, then by induction on `n` the
first `n` entries of both players stay in their trees. So both trees have a path, which contradicts
`DisjointTrees`. -/
private lemma zeroWins_iff_not_oneWins (hG : G ∈ 𝔐.sets) (h : DisjointTrees G H)
    (hf : f ∈ 𝔐.funs) : ZeroWins G H f ↔ ¬OneWins G H f := by
  have := DefinableFn.of_mem_funs hf
  have ha : (fun j ↦ f (2 * j + 2)) ∈ 𝔐.funs := RCA₀.fun_mem
  have hb : (fun j ↦ f (2 * j + 3)) ∈ 𝔐.funs := RCA₀.fun_mem
  constructor
  · rintro ⟨u, v, hl, hu, hv, huG, hvH⟩ ⟨u', hu', hu'G, rfl | ⟨v', hl', hv', hv'H⟩⟩
    · exact hu'G ((h.left _).mem_of_subset huG seq_empty (by simp))
    · have h1 : lh u < lh u' := not_le.1 fun hle ↦
        hu'G ((h.left _).mem_of_subset huG hu'.1 (hu'.subset hu hle))
      rw [hl', lt_succ_iff_le, hl] at h1
      exact hvH ((h.right _).mem_of_subset hv'H hv.1 (hv.subset hv' h1))
  · intro h1
    by_contra h0
    have hG0 (n : 𝔐.N) : ∃ u, (IsPosition u (fun j ↦ f (2 * j + 2)) ∧ lh u = n) ∧
        ⟪⟪f 0, f 1⟫, u⟫ ∈ G := by
      refine RCA₀.induction (P := fun n ↦ ∃ u, (IsPosition u (fun j ↦ f (2 * j + 2)) ∧ lh u = n) ∧
        ⟪⟪f 0, f 1⟫, u⟫ ∈ G) ⟨∅, by simp, ?_⟩ (fun n ⟨u, ⟨hu, hl⟩, huG⟩ ↦ ?_) n
        (by simp only [IsPosition]; rm_definability)
      · exact by_contra fun h ↦ h1 ⟨∅, by simp, h, .inl rfl⟩
      · obtain ⟨v, hv, hvl⟩ := exists_isPosition hb n
        obtain ⟨u', hu', hul⟩ := exists_isPosition ha (n + 1)
        refine ⟨u', ⟨hu', hul⟩, by_contra fun h ↦
          h1 ⟨u', hu', h, .inr ⟨v, by rw [hul, hvl], hv, ?_⟩⟩⟩
        exact by_contra fun h ↦ h0 ⟨u, v, by rw [hl, hvl], hu, hv, huG, h⟩
    refine h.not_both ⟪f 0, f 1⟫ ⟨⟨_, ha, fun n ↦ ?_⟩, _, hb, fun n ↦ ?_⟩
    · obtain ⟨u, ⟨hu, rfl⟩, huG⟩ := hG0 n
      exact ⟨u, huG, rfl, hu.2⟩
    · obtain ⟨u, ⟨hu, rfl⟩, huG⟩ := hG0 n
      obtain ⟨v, hv, hvl⟩ := exists_isPosition hb (lh u)
      exact ⟨v, by_contra fun h ↦ h0 ⟨u, v, hvl.symm, hu, hv, huG, h⟩, hvl,
        fun i hi ↦ hv.2 i (hvl ▸ hi)⟩

/-- `Δ⁰₁` determinacy applies to the game on trees: "player `0` wins" is a `Σ⁰₁` property of the
play, and so is "player `1` wins", which is its negation. -/
private lemma determined_zeroWins (hdet : Delta01Det 𝔐) (hG : G ∈ 𝔐.sets) (hH : H ∈ 𝔐.sets)
    (h : DisjointTrees G H) : Determined (ZeroWins G H) := by
  have hW := hdet
    (fun F ↦ ∃ k i u v, ⟪0, k⟫ ∈ F ∧ ⟪1, i⟫ ∈ F ∧ lh u = lh v ∧
      (Seq u ∧ ∀ j < lh u, ⟪2 * j + 2, znth u j⟫ ∈ F) ∧
      (Seq v ∧ ∀ j < lh v, ⟪2 * j + 3, znth v j⟫ ∈ F) ∧ ⟪⟪k, i⟫, u⟫ ∈ G ∧ ⟪⟪k, i⟫, v⟫ ∉ H)
    (fun F ↦ ¬∃ k i u, ⟪0, k⟫ ∈ F ∧ ⟪1, i⟫ ∈ F ∧
      (Seq u ∧ ∀ j < lh u, ⟪2 * j + 2, znth u j⟫ ∈ F) ∧ ⟪⟪k, i⟫, u⟫ ∉ G ∧
      (u = ∅ ∨ ∃ v, lh u = lh v + 1 ∧ (Seq v ∧ ∀ j < lh v, ⟪2 * j + 3, znth v j⟫ ∈ F) ∧
        ⟪⟪k, i⟫, v⟫ ∈ H)) (by rm_definability) (by rm_definability)
  have h0 (f : 𝔐.N → 𝔐.N) : (∃ k i u v, ⟪0, k⟫ ∈ graph f ∧ ⟪1, i⟫ ∈ graph f ∧ lh u = lh v ∧
      (Seq u ∧ ∀ j < lh u, ⟪2 * j + 2, znth u j⟫ ∈ graph f) ∧
      (Seq v ∧ ∀ j < lh v, ⟪2 * j + 3, znth v j⟫ ∈ graph f) ∧ ⟪⟪k, i⟫, u⟫ ∈ G ∧
        ⟪⟪k, i⟫, v⟫ ∉ H) ↔ ZeroWins G H f := by
    simp only [pair_mem_graph, ZeroWins, IsPosition]
    simp
  simp only [h0] at hW
  refine hW fun f hf ↦ ?_
  rw [zeroWins_iff_not_oneWins hG h hf]
  simp only [pair_mem_graph, OneWins, IsPosition]
  simp

/-- **A winning strategy of player `1` gives player `0` no tree with a path**: if it answers the
first move `k` by `i`, then the tree `G_e` for `e = ⟪k, i⟫` has no path. Otherwise player `0` would
win by playing `k` and then the entries of the path. -/
private lemma not_exists_isFunPath_of_isPlayOfOne (hG : G ∈ 𝔐.sets) (h : DisjointTrees G H)
    (h₁ : S₁ ∈ 𝔐.funs) (hS : ∀ f ∈ 𝔐.funs, IsPlayOfOne S₁ f → ¬ZeroWins G H f) (k : 𝔐.N) :
    ¬∃ a ∈ 𝔐.funs, IsFunPath (column G ⟪k, S₁ (∅ ⁀' k)⟫) a := by
  rintro ⟨a, ha, hp⟩
  have := DefinableFn.of_mem_funs ha
  -- `m` lists the moves `k, a 0, a 1, …` of player `0`
  obtain ⟨m, hm, hm0, hmS⟩ := RCA₀.primrec k (g := fun n _ ↦ a n)
  obtain ⟨f, hf, hf1, hfm⟩ := exists_play_of_moves h₁ hm
  have h0 : f 0 = k := by simpa [hm0] using hfm 0
  have hpos : IsPosition (∅ ⁀' k) f := by simpa [h0] using (isPosition_empty (f := f)).succ
  have h1 : f 1 = S₁ (∅ ⁀' k) := by
    simpa using hf1 _ 0 hpos (by simp [seq_empty.lh_seqCons])
  have ha' : (fun j ↦ f (2 * j + 2)) = a := funext fun j ↦ by
    have := hfm (j + 1)
    rwa [mul_add, mul_one, hmS] at this
  refine hS f hf hf1 ((zeroWins_iff_not_oneWins hG h hf).2 fun ⟨u, hu, huG, _⟩ ↦ huG ?_)
  rw [ha'] at hu
  obtain ⟨s, hs, hl, hsa⟩ := hp (lh u)
  rw [h0, h1, ← mem_column, hu.eq ⟨(h.left _).seq hs, fun i hi ↦ hsa i (hl ▸ hi)⟩ hl.symm]
  exact hs

/-! ## `Δ⁰₁` determinacy implies `ATR` -/

/-- The trees of player `0` in the game on `S_k` and `T_k`. If the first two moves are `k` and `i`,
this is the tree with index `⟪k, i⟫`: it is `S_k` if `i = 0`, and `T_k` if `i ≠ 0`. The trees of
player `1` are given by `mixTrees T S`. -/
private def mixTrees (S T : Set 𝔐.N) : Set 𝔐.N :=
  {p | (π₂ (π₁ p) = 0 ∧ ⟪π₁ (π₁ p), π₂ p⟫ ∈ S) ∨ (π₂ (π₁ p) ≠ 0 ∧ ⟪π₁ (π₁ p), π₂ p⟫ ∈ T)}

variable {S T : Set 𝔐.N}

private lemma mixTrees_mem (hS : S ∈ 𝔐.sets) (hT : T ∈ 𝔐.sets) : mixTrees S T ∈ 𝔐.sets :=
  RCA₀.setOf_mem

private lemma column_mixTrees_zero (S T : Set 𝔐.N) (k : 𝔐.N) :
    column (mixTrees S T) ⟪k, 0⟫ = column S k := by
  ext; simp [mixTrees]

private lemma column_mixTrees_of_ne_zero (S T : Set 𝔐.N) (k : 𝔐.N) {i : 𝔐.N} (hi : i ≠ 0) :
    column (mixTrees S T) ⟪k, i⟫ = column T k := by
  ext; simp [mixTrees, hi]

/-- The trees of the two players satisfy the condition of the game: for no pair of first moves both
players have a tree with a path. -/
private lemma disjointTrees_mixTrees (h : DisjointTrees S T) :
    DisjointTrees (mixTrees S T) (mixTrees T S) := by
  have h' : DisjointTrees T S := ⟨h.right, h.left, fun e ↦ and_comm.not.1 (h.not_both e)⟩
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩ <;> rw [← pair_unpair e] <;>
    rcases eq_or_ne (π₂ e) 0 with hi | hi
  · rw [hi, column_mixTrees_zero]; exact h.left _
  · rw [column_mixTrees_of_ne_zero _ _ _ hi]; exact h.right _
  · rw [hi, column_mixTrees_zero]; exact h.right _
  · rw [column_mixTrees_of_ne_zero _ _ _ hi]; exact h.left _
  · rw [hi, column_mixTrees_zero, column_mixTrees_zero]; exact h.not_both _
  · rw [column_mixTrees_of_ne_zero _ _ _ hi, column_mixTrees_of_ne_zero _ _ _ hi]
    exact h'.not_both _

/-- **Player `0` has no winning strategy** in the game on the trees `S_k` and `T_k`. Otherwise
player `0` follows it in the two plays of `exists_two_plays`, against the answers `i = 0` and
`i = 1`. Both plays have the same sequence in `S_k` and the same sequence in `T_k`. Since player `0`
wins the first play, the sequence in `T_k` leaves its tree first. Since player `0` wins the second
play, the one in `S_k` does. This is a contradiction. -/
private lemma not_forall_zeroWins (h : DisjointTrees S T) (h₀ : S₀ ∈ 𝔐.funs) :
    ¬∀ f ∈ 𝔐.funs, IsPlayOfZero S₀ f → ZeroWins (mixTrees S T) (mixTrees T S) f := by
  intro hS
  obtain ⟨f, hf, g, hg, ⟨hfS, hf0, hf1⟩, ⟨hgS, hg0, hg1⟩, hfg⟩ := exists_two_plays h₀
  obtain ⟨u, v, hl, hu, hv, huG, hvH⟩ := hS f hf hfS
  obtain ⟨u', v', hl', hu', hv', huG', hvH'⟩ := hS g hg hgS
  rw [← mem_column, hf0, hf1, column_mixTrees_zero] at huG hvH
  rw [← mem_column, hg0, hg1, column_mixTrees_of_ne_zero _ _ _ _root_.one_ne_zero] at huG' hvH'
  rw [funext fun j ↦ (hfg j).1] at hv
  rw [funext fun j ↦ (hfg j).2] at hv'
  rcases le_total (lh u) (lh u') with hle | hle
  · exact hvH ((h.right _).mem_of_subset huG' hv.1 (hv.subset hu' (hl ▸ hle)))
  · exact hvH' ((h.left _).mem_of_subset huG hv'.1 (hv'.subset hu (hl' ▸ hle)))

/-- **`Δ⁰₁` determinacy implies separation for trees**, over `RCA₀`: if for no `k` both trees `S_k`
and `T_k` have a path, then some set contains every `k` such that `S_k` has a path and no `k` such
that `T_k` has one. It is the set of all `k` that a winning strategy of player `1` does not answer
by `0`, in the game on these trees. -/
theorem exists_separation_of_delta01Det (hdet : Delta01Det 𝔐) (hS : S ∈ 𝔐.sets) (hT : T ∈ 𝔐.sets)
    (hSt : ∀ k, IsTree (column S k)) (hTt : ∀ k, IsTree (column T k))
    (hd : ∀ k, ¬((∃ f ∈ 𝔐.funs, IsFunPath (column S k) f) ∧
      ∃ f ∈ 𝔐.funs, IsFunPath (column T k) f)) :
    ∃ Z ∈ 𝔐.sets, (∀ k, (∃ f ∈ 𝔐.funs, IsFunPath (column S k) f) → k ∈ Z) ∧
      ∀ k, (∃ f ∈ 𝔐.funs, IsFunPath (column T k) f) → k ∉ Z := by
  have h : DisjointTrees S T := ⟨hSt, hTt, hd⟩
  have hG := mixTrees_mem hS hT
  have hm := disjointTrees_mixTrees h
  rcases determined_iff.1 (determined_zeroWins hdet hG (mixTrees_mem hT hS) hm) with
    ⟨S₀, h₀, hw⟩ | ⟨S₁, h₁, hw⟩
  · exact absurd hw (not_forall_zeroWins h h₀)
  · have key := not_exists_isFunPath_of_isPlayOfOne hG hm h₁ hw
    have := DefinableFn.of_mem_funs h₁
    refine ⟨{k | S₁ (∅ ⁀' k) ≠ 0}, RCA₀.setOf_mem, fun k hp h0 ↦ key k ?_, fun k hp hk ↦ key k ?_⟩
    · rwa [h0, column_mixTrees_zero]
    · rwa [column_mixTrees_of_ne_zero _ _ _ hk]

/-- `Δ⁰₁` determinacy implies arithmetical comprehension ([Simpson2009], Lemma V.8.5): separation
for trees gives the range of every function `g`. Let `S_k` be the tree of the sequences whose first
entry `m` satisfies `g m = k`, with the empty sequence. It has a path iff `k` is in the range. Let
`T_k` be the tree of the sequences `s` such that `g i ≠ k` for all `i < lh s`. It has a path iff `k`
is not in the range. So the set that separates these two kinds of numbers is the range of `g`. -/
theorem aca_of_delta01Det (h : Delta01Det 𝔐) : ACA 𝔐 := by
  refine aca_iff_rangeInj.2 fun g hg _ ↦ ?_
  have := DefinableFn.of_mem_funs hg
  let S : Set 𝔐.N := {p | Seq (π₂ p) ∧ ∀ i < lh (π₂ p), g (znth (π₂ p) 0) = π₁ p}
  let T : Set 𝔐.N := {p | Seq (π₂ p) ∧ ∀ i < lh (π₂ p), g i ≠ π₁ p}
  have hS (k s : 𝔐.N) : s ∈ column S k ↔ Seq s ∧ ∀ i < lh s, g (znth s 0) = k := by simp [S]
  have hT (k s : 𝔐.N) : s ∈ column T k ↔ Seq s ∧ ∀ i < lh s, g i ≠ k := by simp [T]
  have hSp (k : 𝔐.N) (f : 𝔐.N → 𝔐.N) (hf : IsFunPath (column S k) f) : g (f 0) = k := by
    obtain ⟨s, hs, hl, hsf⟩ := hf 1
    rw [← hsf 0 (by simp)]
    exact ((hS k s).1 hs).2 0 (by simp [hl])
  have hTp (k : 𝔐.N) (f : 𝔐.N → 𝔐.N) (hf : IsFunPath (column T k) f) (i : 𝔐.N) : g i ≠ k := by
    obtain ⟨s, hs, hl, -⟩ := hf (i + 1)
    exact ((hT k s).1 hs).2 i (by simp [hl])
  obtain ⟨Z, hZ, h1, h2⟩ := exists_separation_of_delta01Det h (S := S) (T := T) RCA₀.setOf_mem
    RCA₀.setOf_mem
    (fun k ↦ ⟨fun s hs ↦ ((hS k s).1 hs).1, fun s hs t ht hts ↦ (hS k t).2 ⟨ht, fun i hi ↦ by
      have hs := (hS k s).1 hs
      rw [ht.znth_eq_of_subset hs.1 hts (pos_of_gt hi)]
      exact hs.2 i (hi.trans_le (ht.lh_le_of_subset hs.1 hts))⟩⟩)
    (fun k ↦ ⟨fun s hs ↦ ((hT k s).1 hs).1, fun s hs t ht hts ↦ (hT k t).2 ⟨ht, fun i hi ↦
      have hs := (hT k s).1 hs
      hs.2 i (hi.trans_le (ht.lh_le_of_subset hs.1 hts))⟩⟩)
    fun k ⟨⟨f, _, hf⟩, f', _, hf'⟩ ↦ hTp k f' hf' _ (hSp k f hf)
  -- the constant functions are paths
  have hc (m : 𝔐.N) : (fun _ ↦ m : 𝔐.N → 𝔐.N) ∈ 𝔐.funs := RCA₀.fun_mem
  have hseq (m l : 𝔐.N) : ∃ s, Seq s ∧ lh s = l ∧ ∀ i < l, znth s i = m := RCA₀.exists_seq l
  suffices Set.range g = Z from this ▸ hZ
  ext k
  constructor
  · rintro ⟨m, rfl⟩
    refine h1 _ ⟨_, hc m, fun n ↦ ?_⟩
    obtain ⟨s, hs, hl, hm⟩ := hseq m n
    exact ⟨s, (hS _ s).2 ⟨hs, fun i hi ↦ by rw [hm 0 (hl ▸ pos_of_gt hi)]⟩, hl, hm⟩
  · refine fun hk ↦ by_contra fun hr ↦ h2 k ⟨_, hc 0, fun n ↦ ?_⟩ hk
    obtain ⟨s, hs, hl, hm⟩ := hseq 0 n
    exact ⟨s, (hT _ s).2 ⟨hs, fun i _ hik ↦ hr ⟨i, hik⟩⟩, hl, hm⟩

/-- **`Δ⁰₁` determinacy implies `ATR`** over `RCA₀` ([Simpson2009], Theorem V.8.7). It implies
arithmetical comprehension and separation for trees. Together they give `Σ¹₁` separation, which
implies `ATR`. -/
theorem atr_of_delta01Det (h : Delta01Det 𝔐) : ATR 𝔐 :=
  have : ACA₀ 𝔐 := { arith_comprehension := aca_of_delta01Det h }
  atr_of_sigma11Sep (ACA₀.sigma11Sep_of_trees fun _ hS _ hT ↦
    exists_separation_of_delta01Det h hS hT)

end RCA₀

end TreeGame

/-! ## The equivalences -/

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- `Σ⁰₁` determinacy implies `Δ⁰₁` determinacy, because every clopen game is open. -/
theorem delta01Det_of_sigma01Det (h : Sigma01Det 𝔐) : Delta01Det 𝔐 := fun W _ hW _ _ ↦ h W hW

/-- **`ATR` is equivalent to `Σ⁰₁` determinacy** over `RCA₀` ([Simpson2009], Theorem V.8.7). -/
theorem atr_iff_sigma01Det : ATR 𝔐 ↔ Sigma01Det 𝔐 :=
  ⟨fun h ↦ have := atr₀_iff.2 h; ATR₀.sigma01Det,
    fun h ↦ atr_of_delta01Det (delta01Det_of_sigma01Det h)⟩

/-- **`ATR` is equivalent to `Δ⁰₁` determinacy** over `RCA₀` ([Simpson2009], Theorem V.8.7). -/
theorem atr_iff_delta01Det : ATR 𝔐 ↔ Delta01Det 𝔐 :=
  ⟨fun h ↦ delta01Det_of_sigma01Det (atr_iff_sigma01Det.1 h), atr_of_delta01Det⟩

end RCA₀

end ReverseMath
