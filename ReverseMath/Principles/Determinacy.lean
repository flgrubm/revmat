module

public import ReverseMath.Principles.Pseudohierarchy

/-!
# Determinacy of open games

Two players, `0` and `1`, play a game with infinitely many moves: player `0` chooses a number `f 0`,
then player `1` a number `f 1`, then player `0` a number `f 2`, and so on. Player `0` wins if the
play `f : ℕ → ℕ` has a given property `W`, and player `1` wins otherwise. A *strategy* tells a
player the next move in every position, that is, after every finite sequence of moves. The game is
*determined* if one of the players has a winning strategy, which wins against all moves of the
opponent. The two simplest kinds of games are the following:

* The game is *open* if `W` is a `Σ⁰₁` property. If player `0` wins a play, this is then certain
  after finitely many moves.
* The game is *clopen* if `W` is a `Δ⁰₁` property. Every play is then decided after finitely many
  moves, whoever wins it.

This file proves in [`ATR₀`](##ReverseMath.ATR₀) that every open game is determined ([Simpson2009],
Theorem V.8.2). Conversely, over [`RCA₀`](##ReverseMath.RCA₀) the determinacy of all clopen games
already implies arithmetical transfinite recursion, [`ATR`](##ReverseMath.ATR) ([Simpson2009],
Theorem V.8.7). This is proved in
[`Principles.DeterminacyReversal`](##ReverseMath.Principles.DeterminacyReversal).

## Main definitions

* `Model.IsPosition s f`: the finite sequence `s` is a position of the play `f`, that is, an initial
  segment of `f`.
* `Model.IsPlay S₀ S₁ f`: `f` is the play in which player `0` follows the strategy `S₀` and player
  `1` the strategy `S₁`. Simpson writes `f = S₀ ⊗ S₁`.
* `Model.Determined W`: one of the players has a winning strategy in the game given by `W`.
* `Sigma01Det`, `Delta01Det`: `Σ⁰₁` and `Δ⁰₁` determinacy ([Simpson2009], Definition V.8.1).

## Main results

* `RCA₀.existsUnique_isPlay`: two strategies have exactly one play.
* `ACA₀.exists_positions`: for every open game there is a set of positions such that player `0` wins
  a play iff one of its positions is in the set.
* `ATR₀.sigma01Det`: `ATR₀` proves `Σ⁰₁` determinacy ([Simpson2009], Theorem V.8.2).

## Implementation notes

### An example of an open game

In each round, player `0` forbids a number `m`, and then player `1` names a number `n`. Player `1`
has to keep two rules: `n` is not `m`, and `n` is not greater than the number that player `1` named
in the round before. Player `0` wins iff player `1` breaks a rule in some round. This shows after
finitely many moves, so the game is open. It is not clopen: player `1` wins only by keeping the
rules forever, and no position makes this certain.

Player `0` has a winning strategy: always forbid the number that player `1` named last. Then player
`1` has to name smaller and smaller numbers, which is not possible forever. If `c` is the number
named last, player `0` wins after at most `c + 1` more rounds. In the starting position there is no
such bound, because player `1` can begin with any number. So the time until the win is measured by a
*stage* in the well-ordering `0 < 1 < 2 < ⋯ < ω`, where `ω` is a last element after all numbers:

```
last number named by player 1 :   (rule broken)   0   1   2   3   ⋯   (none yet)
stage of the position         :         0         1   2   3   4   ⋯       ω
```

### `ATR₀` proves `Σ⁰₁` determinacy

This is Simpson's proof. It finds such stages for every open game, by transfinite recursion. First,
there is a set of positions, also called `W`, such that player `0` wins the play `f` iff some
initial segment of `f` is in `W` (`ACA₀.exists_positions`). In these positions player `0` has
already won; in the example, a rule is broken. The stages are the elements of a countable linear
ordering `X`. A *hierarchy of winning positions* along `X` consists of sets `W_j` for `j` in the
field of `X` (the set that `X` orders) with

`σ ∈ W_j ↔ σ ∈ W ∨ ∃ m, ∀ n, ∃ i <_X j, σmn ∈ W_i`,

where `σmn` is `σ` followed by the moves `m` and `n`. So in a position in `W_j`, player `0` has
already won, or has a move `m` such that every answer `n` leads to a position of an earlier stage.

In the example, let `X` be the ordering `0 < 1 < 2 < ⋯ < ω`. Then `W_0 = W`. If no rule is broken
and player `1` named `c` last, the position is in `W_j` for all `j > c`: after the move `m = c`,
every answer is smaller than `c` or breaks a rule. The starting position `∅` is only in `W_ω`,
because the first answer `n` leads to stage `n + 1`, and `n` is arbitrary.

The proof of determinacy has two cases.

* *Some hierarchy along a well-ordering contains the starting position `∅`.* Then player `0` always
  plays a move `m` as in the equivalence. So every round leads to an earlier stage, until the play
  reaches `W`. If player `1` names `5`, then `3`, then `2` in the example, the stages are
  `ω > 6 > 4 > 3`. A well-ordering has no infinite descending sequence, so the play reaches `W`.
* *No hierarchy along a well-ordering contains `∅`.* This is so in the example without forbidden
  numbers, where player `1` wins by naming `0` in every round. By `ATR` there is a hierarchy along
  every well-ordering. So by the method of pseudohierarchies
  ([`Principles.Pseudohierarchy`](##ReverseMath.Principles.Pseudohierarchy)) there is also one along
  some linear ordering `X` that is not a well-ordering, and it does not contain `∅` either. Let
  `g 0 >_X g 1 >_X ⋯` be a descending sequence. Player `1` plays such that the position `σ` after
  `k` rounds is not in `W_{g k}`. This holds for `σ = ∅`. If it holds for `σ`, then after every move
  `m` some answer `n` leads to a position outside `W_{g (k + 1)}`. Otherwise `σ` would be in
  `W_{g k}`, because `g (k + 1) <_X g k`. Since every `W_j` contains `W`, the play never reaches
  `W`.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Games -/

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {f : 𝔐.N → 𝔐.N} {s t : 𝔐.N}

/-- The sequence `s` is a position of the play `f`: it lists the moves `⟨f 0, …, f (n - 1)⟩` made so
far, for some `n`. -/
def IsPosition (s : 𝔐.N) (f : 𝔐.N → 𝔐.N) : Prop := Seq s ∧ ∀ i < lh s, znth s i = f i

/-- In the play `f`, player `0` follows the strategy `S₀`: in every position `s` of even length, the
next move is `S₀ s`. A strategy is a function on all numbers, which include the codes of the
positions. Only its values at positions of even length matter. -/
def IsPlayOfZero (S₀ f : 𝔐.N → 𝔐.N) : Prop :=
  ∀ s k, IsPosition s f → lh s = 2 * k → f (2 * k) = S₀ s

/-- In the play `f`, player `1` follows the strategy `S₁`: in every position `s` of odd length, the
next move is `S₁ s`. -/
def IsPlayOfOne (S₁ f : 𝔐.N → 𝔐.N) : Prop :=
  ∀ s k, IsPosition s f → lh s = 2 * k + 1 → f (2 * k + 1) = S₁ s

/-- `f` is the play `S₀ ⊗ S₁`, in which player `0` follows the strategy `S₀` and player `1` the
strategy `S₁` ([Simpson2009], §V.8). -/
def IsPlay (S₀ S₁ f : 𝔐.N → 𝔐.N) : Prop := IsPlayOfZero S₀ f ∧ IsPlayOfOne S₁ f

/-- `Determined W` says that the game in which player `0` wins a play `f` iff `W f` holds is
determined: player `0` has a strategy that wins against every strategy of player `1`, or the other
way round. The strategies and the plays are functions of the model. -/
def Determined (W : (𝔐.N → 𝔐.N) → Prop) : Prop :=
  (∃ S₀ ∈ 𝔐.funs, ∀ S₁ ∈ 𝔐.funs, ∀ f ∈ 𝔐.funs, IsPlay S₀ S₁ f → W f) ∨
    ∃ S₁ ∈ 𝔐.funs, ∀ S₀ ∈ 𝔐.funs, ∀ f ∈ 𝔐.funs, IsPlay S₀ S₁ f → ¬W f

/-- The empty sequence is a position of every play. -/
@[simp] lemma isPosition_empty : IsPosition ∅ f := by simp [IsPosition]

namespace IsPosition

/-- Of two positions of a play, the longer one extends the shorter one. -/
lemma subset (hs : IsPosition s f) (ht : IsPosition t f) (h : lh s ≤ lh t) : s ⊆ t :=
  (hs.1.subset_iff ht.1).2 ⟨h, fun i hi ↦ (hs.2 i hi).trans (ht.2 i (hi.trans_le h)).symm⟩

/-- A play has only one position of each length. -/
lemma eq (hs : IsPosition s f) (ht : IsPosition t f) (h : lh s = lh t) : s = t :=
  hs.1.eq_of_eq_of_subset ht.1 h (hs.subset ht h.le)

/-- A position followed by the next move is a position. -/
lemma succ (hs : IsPosition s f) : IsPosition (s ⁀' f (lh s)) f :=
  ⟨hs.1.seqCons _, znth_seqCons_eq_of_forall hs.1 hs.2⟩

end IsPosition

end Model

open Model

/-- **`Σ⁰₁` determinacy** ([Simpson2009], Definition V.8.1): every open game is determined. The
condition `W` for a win of player `0` is given by a `Σ⁰₁` formula with parameters from the model.
The formula has a set variable, which stands for the graph of the play. -/
def Sigma01Det (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ W : Set 𝔐.N → Prop, 𝔐.UDefinable (𝚺⁰ 1) (k := 0) (fun F _ ↦ W F) →
    Determined (𝔐 := 𝔐) fun f ↦ W (graph f)

/-- **`Δ⁰₁` determinacy** ([Simpson2009], Definition V.8.1): every clopen game is determined. The
condition for a win of player `0` is given by a `Σ⁰₁` formula `W` and also by a `Π⁰₁` formula `W'`,
which are equivalent for all plays in the model. -/
def Delta01Det (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ W W' : Set 𝔐.N → Prop, 𝔐.UDefinable (𝚺⁰ 1) (k := 0) (fun F _ ↦ W F) →
    𝔐.UDefinable (𝚷⁰ 1) (k := 0) (fun F _ ↦ W' F) →
      (∀ f ∈ 𝔐.funs, W (graph f) ↔ W' (graph f)) → Determined (𝔐 := 𝔐) fun f ↦ W (graph f)

/-! ## Plays -/

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {f S₀ S₁ : 𝔐.N → 𝔐.N}

/-- A function of the model has a position of every length. -/
lemma exists_isPosition (hf : f ∈ 𝔐.funs) (l : 𝔐.N) : ∃ s, IsPosition s f ∧ lh s = l := by
  have := DefinableFn.of_mem_funs hf
  obtain ⟨s, hs, hl, h⟩ := RCA₀.exists_seq (f := f) l
  exact ⟨s, ⟨hs, fun i hi ↦ h i (hl ▸ hi)⟩, hl⟩

/-- Determinacy in terms of one strategy at a time: player `0` has a strategy such that `W` holds
for every play that follows it, or player `1` has one such that `W` fails for every play that
follows it. A strategy for the opponent is not needed, because every play `f` follows the strategy
`s ↦ f (lh s)`. -/
theorem determined_iff {W : (𝔐.N → 𝔐.N) → Prop} :
    Determined W ↔ (∃ S₀ ∈ 𝔐.funs, ∀ f ∈ 𝔐.funs, IsPlayOfZero S₀ f → W f) ∨
      ∃ S₁ ∈ 𝔐.funs, ∀ f ∈ 𝔐.funs, IsPlayOfOne S₁ f → ¬W f := by
  have hS {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) : (fun s ↦ f (lh s)) ∈ 𝔐.funs := by
    have := DefinableFn.of_mem_funs hf
    exact RCA₀.fun_mem
  refine or_congr (exists_congr fun S ↦ and_congr_right fun _ ↦ ?_)
    (exists_congr fun S ↦ and_congr_right fun _ ↦ ?_)
  · exact ⟨fun h f hf hp ↦ h _ (hS hf) f hf ⟨hp, fun s k _ hl ↦ congrArg f hl.symm⟩,
      fun h _ _ f hf hp ↦ h f hf hp.1⟩
  · exact ⟨fun h f hf hp ↦ h _ (hS hf) f hf ⟨fun s k _ hl ↦ congrArg f hl.symm, hp⟩,
      fun h _ _ f hf hp ↦ h f hf hp.2⟩

section Positions

variable {p x y : 𝔐.N → 𝔐.N}

/-- Let `p 0 = ∅`, and let `p (n + 1)` be `p n` followed by `x n` and `y n`. Then `p n` is a
sequence of length `2 * n`. Later rounds do not change its entries: its `i`-th entry is the same for
all `n` with `i < 2 * n`. -/
private lemma seq_of_rounds (hp : p ∈ 𝔐.funs) (h0 : p 0 = ∅)
    (hs : ∀ n, p (n + 1) = (p n ⁀' x n) ⁀' y n) :
    (∀ n, Seq (p n) ∧ lh (p n) = 2 * n) ∧ ∀ n, ∀ i < 2 * n, znth (p n) i = znth (p (i + 1)) i := by
  have := DefinableFn.of_mem_funs hp
  have hl (n : 𝔐.N) : Seq (p n) ∧ lh (p n) = 2 * n := by
    refine RCA₀.induction (P := fun n ↦ Seq (p n) ∧ lh (p n) = 2 * n) (by simp [h0])
      (fun n ⟨h, hl⟩ ↦ ?_) n
    rw [hs n]
    refine ⟨(h.seqCons _).seqCons _, ?_⟩
    rw [(h.seqCons _).lh_seqCons, h.lh_seqCons, hl, mul_add, mul_one, add_assoc, one_add_one_eq_two]
  have hadd (m n : 𝔐.N) : ∀ i < 2 * m, znth (p (m + n)) i = znth (p m) i := by
    refine RCA₀.induction (P := fun n ↦ ∀ i < 2 * m, znth (p (m + n)) i = znth (p m) i)
      (by simp) (fun n ih i hi ↦ ?_) n
    rw [← ih i hi, ← add_assoc, hs (m + n)]
    have hi' : i < lh (p (m + n)) := by
      rw [(hl _).2]
      exact hi.trans_le (mul_le_mul_right (by simp) 2)
    rw [((hl _).1.seqCons _).znth_seqCons_of_lt (by
      rw [(hl _).1.lh_seqCons]; exact hi'.trans (lt_add_one _)), (hl _).1.znth_seqCons_of_lt hi']
  have hle {m n : 𝔐.N} (h : m ≤ n) {i : 𝔐.N} (hi : i < 2 * m) : znth (p n) i = znth (p m) i := by
    obtain ⟨d, rfl⟩ := exists_add_of_le h
    exact hadd m d i hi
  refine ⟨hl, fun n i hi ↦ ?_⟩
  rcases le_total n (i + 1) with h | h
  · exact (hle h hi).symm
  · exact hle h (by rw [two_mul]; exact (lt_add_one i).trans_le le_self_add)

/-- **A play is given by its positions.** Let `p` be a function of the model whose values are codes
of finite sequences: `p 0 = ∅`, and `p (n + 1)` is `p n` followed by two moves `x n` and `y n`. Then
there is a play `f` in the model with the position `p n` after `n` rounds, and with the moves
`f (2 n) = x n` and `f (2 n + 1) = y n`. -/
lemma exists_play_of_rounds (hp : p ∈ 𝔐.funs) (h0 : p 0 = ∅)
    (hs : ∀ n, p (n + 1) = (p n ⁀' x n) ⁀' y n) :
    ∃ f ∈ 𝔐.funs, ∀ n, IsPosition (p n) f ∧ lh (p n) = 2 * n ∧ f (2 * n) = x n ∧
      f (2 * n + 1) = y n := by
  have := DefinableFn.of_mem_funs hp
  obtain ⟨hl, hpos⟩ := seq_of_rounds hp h0 hs
  refine ⟨fun i ↦ znth (p (i + 1)) i, RCA₀.fun_mem, fun n ↦
    ⟨⟨(hl n).1, fun i hi ↦ hpos n i ((hl n).2 ▸ hi)⟩, (hl n).2, ?_, ?_⟩⟩
  · change znth (p (2 * n + 1)) (2 * n) = x n
    rw [← hpos (n + 1) _ (by simp [mul_add]), hs n, ← (hl n).2,
      ((hl n).1.seqCons _).znth_seqCons_of_lt (by simp [(hl n).1.lh_seqCons]),
      (hl n).1.znth_seqCons_lh]
  · have : 2 * n + 1 = lh (p n ⁀' x n) := by rw [(hl n).1.lh_seqCons, (hl n).2]
    change znth (p (2 * n + 1 + 1)) (2 * n + 1) = y n
    rw [← hpos (n + 1) _ (by simp [mul_add]), hs n, this, ((hl n).1.seqCons _).znth_seqCons_lh]

/-- Let `p n` be the position of the play `f` after `n` rounds, which has length `2 n`. If
`f (2 n) = S₀ (p n)` for every `n`, then player `0` follows the strategy `S₀` in `f`. -/
lemma isPlayOfZero_of_positions
    (hp : ∀ n, IsPosition (p n) f ∧ lh (p n) = 2 * n ∧ f (2 * n) = S₀ (p n)) :
    IsPlayOfZero S₀ f := fun s k hs hl ↦ by
  rw [(hp k).2.2, hs.eq (hp k).1 (hl.trans (hp k).2.1.symm)]

/-- Let `p n` be the position of the play `f` after `n` rounds, which has length `2 n`. The next
position is `p n` followed by the move `f (2 n)` of player `0`. If `f (2 n + 1)` is the value of
`S₁` at this position, for every `n`, then player `1` follows the strategy `S₁` in `f`. -/
lemma isPlayOfOne_of_positions
    (hp : ∀ n, IsPosition (p n) f ∧ lh (p n) = 2 * n ∧
      f (2 * n + 1) = S₁ (p n ⁀' f (2 * n))) : IsPlayOfOne S₁ f := fun s k hs hl ↦ by
  obtain ⟨h1, h2, h3⟩ := hp k
  have : IsPosition (p k ⁀' f (2 * k)) f := h2 ▸ h1.succ
  rw [h3, hs.eq this (by rw [hl, h1.1.lh_seqCons, h2])]

end Positions

/-- **Two strategies have exactly one play** `S₀ ⊗ S₁` in the model ([Simpson2009], §V.8). Its
positions are defined by primitive recursion: each round adds the moves of the two strategies. By
induction, every play of the two strategies has the same positions. -/
theorem existsUnique_isPlay (h₀ : S₀ ∈ 𝔐.funs) (h₁ : S₁ ∈ 𝔐.funs) :
    ∃! f, f ∈ 𝔐.funs ∧ IsPlay S₀ S₁ f := by
  have := DefinableFn.of_mem_funs h₀
  have := DefinableFn.of_mem_funs h₁
  obtain ⟨p, hp, hp0, hps⟩ := RCA₀.primrec (∅ : 𝔐.N)
    (g := fun _ s ↦ (s ⁀' S₀ s) ⁀' S₁ (s ⁀' S₀ s))
  obtain ⟨f, hf, h⟩ := exists_play_of_rounds hp hp0 hps
  have hfp : IsPlay S₀ S₁ f := ⟨isPlayOfZero_of_positions fun n ↦
    ⟨(h n).1, (h n).2.1, (h n).2.2.1⟩, isPlayOfOne_of_positions fun n ↦
      ⟨(h n).1, (h n).2.1, by rw [(h n).2.2.2, (h n).2.2.1]⟩⟩
  refine ⟨f, ⟨hf, hfp⟩, fun g ⟨hg, hgp⟩ ↦ funext fun i ↦ ?_⟩
  have := DefinableFn.of_mem_funs hp
  have := DefinableFn.of_mem_funs hg
  have hpg (n : 𝔐.N) : IsPosition (p n) g := by
    refine RCA₀.induction (P := fun n ↦ IsPosition (p n) g) (by simp [hp0])
      (fun n ih ↦ ?_) n (by simp only [IsPosition]; rm_definability)
    have hl := (h n).2.1
    have h0 := hgp.1 _ n ih hl
    have ih' : IsPosition (p n ⁀' S₀ (p n)) g := h0 ▸ hl ▸ ih.succ
    have hl' : lh (p n ⁀' S₀ (p n)) = 2 * n + 1 := by rw [ih.1.lh_seqCons, hl]
    have h1 := hgp.2 _ n ih' hl'
    rw [hps n]
    exact h1 ▸ hl' ▸ ih'.succ
  have hi : i < lh (p (i + 1)) := by
    rw [(h _).2.1, two_mul]
    exact (lt_add_one i).trans_le le_self_add
  exact ((hpg _).2 i hi).symm.trans ((h _).1.2 i hi)

/-- For every strategy `S₁` of player `1` and every sequence `m` of numbers in the model, there is a
play in the model in which player `0` makes the moves `m 0, m 1, …` and player `1` follows `S₁`. -/
lemma exists_play_of_moves (h₁ : S₁ ∈ 𝔐.funs) {m : 𝔐.N → 𝔐.N} (hm : m ∈ 𝔐.funs) :
    ∃ f ∈ 𝔐.funs, IsPlayOfOne S₁ f ∧ ∀ n, f (2 * n) = m n := by
  have := DefinableFn.of_mem_funs h₁
  have := DefinableFn.of_mem_funs hm
  obtain ⟨p, hp, hp0, hps⟩ := RCA₀.primrec (∅ : 𝔐.N)
    (g := fun n s ↦ (s ⁀' m n) ⁀' S₁ (s ⁀' m n))
  obtain ⟨f, hf, h⟩ := exists_play_of_rounds hp hp0 hps
  exact ⟨f, hf, isPlayOfOne_of_positions fun n ↦
    ⟨(h n).1, (h n).2.1, by rw [(h n).2.2.2, (h n).2.2.1]⟩, fun n ↦ (h n).2.2.1⟩

end RCA₀

/-! ## `ATR₀` proves `Σ⁰₁` determinacy -/

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {X Y W : Set 𝔐.N}

/-- **Open games are decided by positions** (compare [Simpson2009], Lemma V.1.4): for every `Σ⁰₁`
property `Φ` there is a set `C` of finite sequences such that a play `f` has the property iff some
position of `f` is in `C`.

Proof: let the set `A` code the parameters of `Φ`. By the universal `Σ⁰₁` formula, `Φ` holds for `f`
iff some finite initial segment `b` of the characteristic function of `A ⊕ graph f` has a certain
arithmetical property. Such a `b` contains information about `f i` only for `i < lh b`, so the
position of `f` of length `lh b` determines `b`. The set `C` consists of the sequences that
determine such a `b`. -/
theorem exists_positions {Φ : Set 𝔐.N → Prop}
    (hΦ : 𝔐.UDefinable (𝚺⁰ 1) (k := 0) fun F _ ↦ Φ F) :
    ∃ C ∈ 𝔐.sets, ∀ f ∈ 𝔐.funs, Φ (graph f) ↔ ∃ s ∈ C, IsPosition s f := by
  obtain ⟨A, hA, e, he⟩ := RCA₀.exists_index_join (Θ := fun F (_ : 𝔐.N) ↦ Φ F)
    (hΦ.comp_var Fin.elim0)
  have hsat := prenexSatisfied_definable (𝔐 := 𝔐)
  have hadj := adjoin_definableFn (𝔐 := 𝔐)
  refine ⟨{s | Seq s ∧ ∃ b, IsInitialSegment b
    (RCA₀.join A {p | π₁ p < lh s ∧ znth s (π₁ p) = π₂ p}) ∧ lh b ≤ lh s ∧
      PrenexSatisfied 𝚺 1 (0 ∷ b ∷ π₂ e) (π₁ e)}, ?_, fun f hf ↦ ?_⟩
  · simp only [IsInitialSegment, IsBinarySeq, AgreesWith, RCA₀.join, Set.mem_ofPred_eq]
    exact ACA₀.setOf_mem
  -- an initial segment `b` with `lh b ≤ lh s` depends only on the part of `f` in the position `s`
  have hagree {s b : 𝔐.N} (hs : IsPosition s f) (hb : lh b ≤ lh s) :
      IsInitialSegment b (RCA₀.join A {p | π₁ p < lh s ∧ znth s (π₁ p) = π₂ p}) ↔
        IsInitialSegment b (RCA₀.join A (graph f)) := by
    refine and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ iff_congr Iff.rfl ?_
    simp only [RCA₀.join, Set.mem_ofPred_eq]
    refine or_congr_right (exists_congr fun y ↦ and_congr_left fun hy ↦ ?_)
    have hlt : π₁ y < lh s := by
      have hyi : y ≤ i := by rw [hy, add_assoc]; exact le_self_add
      exact (pi₁_le_self y).trans_lt ((hyi.trans_lt hi).trans_le hb)
    rw [and_iff_right hlt, hs.2 _ hlt, eq_comm, ← pair_mem_graph (f := f), pair_unpair]
  rw [he _ hf 0]
  constructor
  · rintro ⟨b, hb, hsat⟩
    obtain ⟨s, hs, hl⟩ := RCA₀.exists_isPosition hf (lh b)
    exact ⟨s, ⟨hs.1, b, (hagree hs hl.ge).2 hb, hl.ge, hsat⟩, hs⟩
  · rintro ⟨s, ⟨-, b, hb, hl, hsat⟩, hs⟩
    exact ⟨b, (hagree hs hl).1 hb, hsat⟩

/-- One step of the hierarchy of winning positions. `W` is the set of the positions in which player
`0` has already won, and the columns of `Z` are the sets of winning positions of the earlier stages.
A position `σ` is a winning position of the next stage if it is in `W`, or if player `0` has a move
`m` such that every answer `n` leads to a position in a column of `Z`. -/
private def WinStep (W Z : Set 𝔐.N) (σ : 𝔐.N) : Prop :=
  σ ∈ W ∨ ∃ m, ∀ n, ∃ i, ⟪i, (σ ⁀' m) ⁀' n⟫ ∈ Z

/-- The equivalence that defines the hierarchy `Y` of winning positions along `X` ([Simpson2009],
proof of Theorem V.8.2). The column `Y_j` is the set `W_j` of the module docstring. -/
private lemma mem_winHierarchy_iff (h : IsHierarchy (WinStep W) X Y) (j σ : 𝔐.N) :
    ⟪j, σ⟫ ∈ Y ↔ j ∈ field X ∧
      (σ ∈ W ∨ ∃ m, ∀ n, ∃ i, OrdLT X i j ∧ ⟪i, (σ ⁀' m) ⁀' n⟫ ∈ Y) := by
  rw [h j σ]
  simp [WinStep]

/-- **A strategy for player `0`.** Let `Y` be a hierarchy of winning positions along the
well-ordering `X`. There is a function `S₀` such that for every position `σ` in a column `Y_j`,
either `σ` is in `W`, or after the move `S₀ σ` every answer leads to a position in a column `Y_i`
with `i <_X j`. A move for the least `j` with `σ ∈ Y_j` has this property for all such `j`. -/
private lemma exists_fun_winMove (hX : X ∈ 𝔐.sets) (hwo : WO X) (hY : Y ∈ 𝔐.sets)
    (hW : W ∈ 𝔐.sets) (h : IsHierarchy (WinStep W) X Y) :
    ∃ S₀ ∈ 𝔐.funs, ∀ σ j, ⟪j, σ⟫ ∈ Y →
      σ ∈ W ∨ ∀ n, ∃ i, OrdLT X i j ∧ ⟪i, (σ ⁀' S₀ σ) ⁀' n⟫ ∈ Y := by
  obtain ⟨S₀, h₀, hS⟩ := ACA₀.exists_fun_least (R := fun σ m ↦
      ∀ j, ⟪j, σ⟫ ∈ Y → σ ∈ W ∨ ∀ n, ∃ i, OrdLT X i j ∧ ⟪i, (σ ⁀' m) ⁀' n⟫ ∈ Y) fun σ ↦ by
    by_cases hσ : ∃ j, ⟪j, σ⟫ ∈ Y
    · obtain ⟨j, hj, hmin⟩ := RCA₀.exists_minimal hX hwo.wf (Y := {j | ⟪j, σ⟫ ∈ Y})
        RCA₀.setOf_mem hσ
      obtain ⟨hjf, hW | ⟨m, hm⟩⟩ := (mem_winHierarchy_iff h _ _).1 hj
      · exact ⟨0, fun _ _ ↦ .inl hW⟩
      · refine ⟨m, fun j' hj' ↦ .inr fun n ↦ (hm n).imp fun i hi ↦ ⟨?_, hi.2⟩⟩
        refine hwo.lo.ordLT_of_ordLT_of_mem hi.1 ?_
        rcases hwo.lo.total hjf ((mem_winHierarchy_iff h _ _).1 hj').1 with h | h
        · exact h
        · exact by_contra fun hne ↦ hmin j' hj' ⟨h, fun heq ↦ hne (heq ▸ h)⟩
    · exact ⟨0, fun j hj ↦ absurd ⟨j, hj⟩ hσ⟩
  exact ⟨S₀, h₀, fun σ ↦ (hS σ).1⟩

/-- **Player `0` wins** if a hierarchy `Y` of winning positions along a well-ordering `X` contains
the starting position `∅` in some column `l`. The strategy leads from a position in column `j` that
is not in `W` to a position in an earlier column. So by transfinite induction on `j`, every play
that follows the strategy and passes through a position in column `j` reaches `W`. -/
private lemma exists_strategy_zero (hX : X ∈ 𝔐.sets) (hwo : WO X) (hY : Y ∈ 𝔐.sets)
    (hW : W ∈ 𝔐.sets) (h : IsHierarchy (WinStep W) X Y) {l : 𝔐.N} (hl : ⟪l, ∅⟫ ∈ Y) :
    ∃ S₀ ∈ 𝔐.funs, ∀ f ∈ 𝔐.funs, IsPlayOfZero S₀ f → ∃ s ∈ W, IsPosition s f := by
  obtain ⟨S₀, h₀, hS⟩ := exists_fun_winMove hX hwo hY hW h
  refine ⟨S₀, h₀, fun f hf hp ↦ ?_⟩
  have := DefinableFn.of_mem_funs hf
  have key : ∀ k s, IsPosition s f → lh s = 2 * k → ⟪l, s⟫ ∈ Y → ∃ s ∈ W, IsPosition s f := by
    refine ACA₀.transfinite_induction hX hwo.wf (P := fun j ↦ ∀ k s, IsPosition s f →
      lh s = 2 * k → ⟪j, s⟫ ∈ Y → ∃ s ∈ W, IsPosition s f) (fun j ih k s hs hl hj ↦ ?_) l
      (by simp only [IsPosition]; rm_definability)
    rcases hS s j hj with hW | hn
    · exact ⟨s, hW, hs⟩
    · obtain ⟨i, hij, hi⟩ := hn (f (2 * k + 1))
      have h1 : IsPosition (s ⁀' S₀ s) f := hp s k hs hl ▸ hl ▸ hs.succ
      have hl1 : lh (s ⁀' S₀ s) = 2 * k + 1 := by rw [hs.1.lh_seqCons, hl]
      refine ih i hij (k + 1) _ (hl1 ▸ h1.succ) ?_ hi
      rw [h1.1.lh_seqCons, hl1, mul_add, mul_one, add_assoc, one_add_one_eq_two]
  exact key 0 ∅ isPosition_empty (by simp) hl

/-- **Player `1` wins** if a hierarchy `Y` of winning positions along a linear ordering `X` that is
not well-founded does not contain the starting position `∅`. Let `g` be a descending sequence in
`X`. The strategy of player `1` leads from a position outside column `g k` to one outside column
`g (k + 1)`, whatever player `0` plays. Such an answer exists, because otherwise the position would
be in column `g k`. So the position after `k` rounds is outside column `g k`, and hence not in `W`,
which every column contains. -/
private lemma exists_strategy_one (hlo : LO X) (hwf : ¬WF X) (hY : Y ∈ 𝔐.sets)
    (h : IsHierarchy (WinStep W) X Y) (hl : ∀ l, ⟪l, ∅⟫ ∉ Y) :
    ∃ S₁ ∈ 𝔐.funs, ∀ f ∈ 𝔐.funs, IsPlayOfOne S₁ f → ∀ s k, IsPosition s f → lh s = 2 * k →
      s ∉ W := by
  obtain ⟨g, hg, hdesc⟩ := not_not.1 hwf
  have := DefinableFn.of_mem_funs hg
  have hgf (k : 𝔐.N) : g k ∈ field X := hlo.right_mem_field (hdesc k).mem
  -- in the position `τ` after the move of player `0` in round `k`, player `1` plays the least `n`
  -- that leads to a position outside column `g (k + 1)`, if there is one
  obtain ⟨S₁, h₁, hS⟩ := ACA₀.exists_fun_least (R := fun τ n ↦
      ∀ k, lh τ = 2 * k + 1 → ⟪g (k + 1), τ ⁀' n⟫ ∈ Y → ∀ n', ⟪g (k + 1), τ ⁀' n'⟫ ∈ Y)
    fun τ ↦ by
      by_cases hτ : ∃ k n, lh τ = 2 * k + 1 ∧ ⟪g (k + 1), τ ⁀' n⟫ ∉ Y
      · obtain ⟨k, n, hk, hn⟩ := hτ
        refine ⟨n, fun k' hk' hn' ↦ absurd ?_ hn⟩
        obtain rfl : k = k' := by simpa using hk.symm.trans hk'
        exact hn'
      · push Not at hτ
        exact ⟨0, fun k hk _ n ↦ hτ k n hk⟩
  refine ⟨S₁, h₁, fun f hf hp ↦ ?_⟩
  have := DefinableFn.of_mem_funs hf
  have key (k : 𝔐.N) : ∀ s, IsPosition s f → lh s = 2 * k → ⟪g k, s⟫ ∉ Y := by
    refine ACA₀.induction (P := fun k ↦ ∀ s, IsPosition s f → lh s = 2 * k → ⟪g k, s⟫ ∉ Y)
      (fun s hs h0 ↦ ?_) (fun k ih s hs hlk hsY ↦ ?_) k
      (by simp only [IsPosition]; rm_definability)
    · rw [hs.eq isPosition_empty (by simpa using h0)]
      exact hl _
    obtain ⟨t, ht, hlt⟩ := RCA₀.exists_isPosition hf (2 * k)
    have hlt1 : lh (t ⁀' f (2 * k)) = 2 * k + 1 := by rw [ht.1.lh_seqCons, hlt]
    have ht1 : IsPosition (t ⁀' f (2 * k)) f := hlt ▸ ht.succ
    have ht2 : IsPosition ((t ⁀' f (2 * k)) ⁀' S₁ (t ⁀' f (2 * k))) f :=
      hp _ k ht1 hlt1 ▸ hlt1 ▸ ht1.succ
    rw [hs.eq ht2 (by rw [hlk, ht1.1.lh_seqCons, hlt1, mul_add, mul_one, add_assoc,
      one_add_one_eq_two])] at hsY
    exact ih t ht hlt ((mem_winHierarchy_iff h _ _).2
      ⟨hgf k, .inr ⟨f (2 * k), fun n ↦ ⟨g (k + 1), hdesc k, (hS _).1 k hlt1 hsY n⟩⟩⟩)
  exact fun s k hs hk hsW ↦ key k s hs hk ((mem_winHierarchy_iff h _ _).2 ⟨hgf k, .inl hsW⟩)

end ACA₀

/-- **`ATR₀` proves `Σ⁰₁` determinacy** ([Simpson2009], Theorem V.8.2). If some hierarchy of winning
positions along a well-ordering contains the starting position, player `0` has a winning strategy.
Otherwise there is a hierarchy along a linear ordering that is not a well-ordering, also without the
starting position, and player `1` has a winning strategy. -/
theorem ATR₀.sigma01Det {𝔐 : Model.{u}} [ATR₀ 𝔐] : Sigma01Det 𝔐 := by
  intro Φ hΦ
  obtain ⟨C, hC, hCΦ⟩ := ACA₀.exists_positions hΦ
  -- the positions in which player `0` has already won
  let W : Set 𝔐.N := {s | ∃ t ∈ C, Seq t ∧ t ⊆ s}
  have hW : W ∈ 𝔐.sets := ACA₀.setOf_mem
  have hstep : 𝔐.UDefinablePred .arith (ACA₀.WinStep W) := by
    unfold ACA₀.WinStep
    rm_definability
  rw [RCA₀.determined_iff]
  by_cases hcase : ∃ X ∈ 𝔐.sets, WO X ∧ ∃ Y ∈ 𝔐.sets, IsHierarchy (ACA₀.WinStep W) X Y ∧
      ∃ l, ⟪l, ∅⟫ ∈ Y
  · obtain ⟨X, hX, hwo, Y, hY, hh, l, hl⟩ := hcase
    obtain ⟨S₀, h₀, hS⟩ := ACA₀.exists_strategy_zero hX hwo hY hW hh hl
    refine .inl ⟨S₀, h₀, fun f hf hp ↦ (hCΦ f hf).2 ?_⟩
    obtain ⟨s, ⟨t, ht, htq, hts⟩, hs⟩ := hS f hf hp
    exact ⟨t, ht, htq, fun i hi ↦ (htq.znth_eq_of_subset hs.1 hts hi).trans
      (hs.2 i (hi.trans_le (htq.lh_le_of_subset hs.1 hts)))⟩
  · push Not at hcase
    obtain ⟨X, hX, Y, hY, hlo, hwo, hh, hl⟩ := ACA₀.exists_pseudohierarchy hstep
      (Φ := fun _ Y ↦ ∀ l, ⟪l, ∅⟫ ∉ Y) (by rm_definability) fun X hX hwo ↦ by
        obtain ⟨Y, hY, hh⟩ := ATR₀.exists_isHierarchy hX hwo hstep
        exact ⟨Y, hY, hh, hcase X hX hwo Y hY hh⟩
    obtain ⟨S₁, h₁, hS⟩ := ACA₀.exists_strategy_one hlo (fun hwf ↦ hwo ⟨hlo, hwf⟩) hY hh hl
    refine .inr ⟨S₁, h₁, fun f hf hp hΦf ↦ ?_⟩
    obtain ⟨t, ht, htf⟩ := (hCΦ f hf).1 hΦf
    obtain ⟨s, hs, hls⟩ := RCA₀.exists_isPosition hf (2 * lh t)
    exact hS f hf hp s _ hs hls
      ⟨t, ht, htf.1, htf.subset hs (by rw [hls, two_mul]; exact le_self_add)⟩

end ReverseMath
