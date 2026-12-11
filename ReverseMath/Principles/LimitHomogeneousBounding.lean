module

public import ReverseMath.Principles.RamseyBounding

/-!
# Limit-homogeneous sets and bounding

Over [`RCA₀`](##ReverseMath.RCA₀), the principle `D²₂` implies the bounding scheme `BΣ⁰₂`. This is a
theorem of Chong, Lempp and Yang ([ChongLemppYang2010]).

* **`D²₂`** is about colorings `c` of pairs `x < i` with two colors that are *stable*: each `x` has
  a limit color `lim_i c(x, i)`, the color of `(x, i)` for all large `i`. It says that there is an
  infinite *limit-homogeneous* set, a set whose elements all have the same limit color.
* **`BΣ⁰₂`** is equivalent, by Hirst's theorem, to the infinite pigeonhole principle `RT¹_{<∞}`: if
  the numbers are colored with finitely many colors, then some color occurs infinitely often.

So it is enough to derive the pigeonhole principle from `D²₂`.

**Why the pigeonhole principle needs a proof.** Suppose that each of the `k` colors occurs only
finitely often. A common bound for the last occurrences of all colors would give a contradiction at
once, because the numbers above it would have no color. But in a model of `RCA₀` the number `k` may
be nonstandard, and then there may be no common bound: its existence is what `BΣ⁰₂` would give. The
proof uses only that each single color has a last occurrence.

## Main results

* `D2.rt1`: over `RCA₀`, `D²₂` implies `RT¹_{<∞}`.
* `D2.bSigma0_two`: over `RCA₀`, `D²₂` implies `BΣ⁰₂`. `d2_entails_bSigma0_two` is the same as a
  `⊨ₛ` statement.
* `RCA₀.exists_bounded_of_not_bSigma0_two`: if `BΣ⁰₂` fails, there is a function with bounded values
  such that for every number `v`, either all but finitely many values are below `v`, or all but
  finitely many are above `v` ([FreundPischkeUftring2026], Lemma 3.9).

## Implementation notes

Suppose that a coloring `c` of the numbers with `k` colors uses each color only finitely often. The
proof turns `c` into a stable coloring of pairs without an infinite limit-homogeneous set. The first
two steps follow [FreundPischkeUftring2026], Lemma 3.9.

**The order of last occurrence.** Let `d(i)` be the list of all colors in the order of their last
occurrence before `i`. It starts with `d(0) = ⟨0, 1, …, k - 1⟩`, and `d(i + 1)` is `d(i)` with the
color `c(i)` moved to the end. For example, let `k = 3` and let `c` begin with `1, 0, 1`:

| `i` | `d(i)` | `c(i)` |
|---|---|---|
| `0` | `⟨0, 1, 2⟩` | `1` |
| `1` | `⟨0, 2, 1⟩` | `0` |
| `2` | `⟨2, 1, 0⟩` | `1` |
| `3` | `⟨2, 0, 1⟩` | … |

The color `2` does not occur here, and its place only moves to the left. In general, if a color does
not occur any more, then its place never moves to the right, so it becomes constant. From then on
the colors to its left do not occur either, since moving one of them to the end would shift the
place. So the list up to this place becomes constant as well. The list as a whole need not become
constant, because there may be no common bound for all colors.

**Comparison with a fixed list.** Compare lists lexicographically, that is, by their entries at the
first place where they differ. Let `σ` be any list of the `k` colors, and let `e` be its last color.
Since `e` occurs only finitely often, `d(i)` becomes constant up to the place of `e`. This is not
the last place, because the last place of `d(i + 1)` belongs to `c(i)`. So `σ` has another color
there, and `d(i)` and `σ` differ in the constant part of `d(i)`. Hence `d(i)` is before `σ` for all
large `i`, or `d(i)` is after `σ` for all large `i`. In the example, if the color `2` never occurs,
then `d(i)` begins with `2` for all `i ≥ 2`, so it is after `σ = ⟨0, 1, 2⟩`.

**The contradiction.** Color a pair `x < i` by whether `d(x)` is before `d(i)`. By the comparison
with `σ = d(x)`, this coloring is stable. Let `G` be an infinite limit-homogeneous set. There are
only finitely many lists, so among the lists `d(x)` with `x ∈ G` one is the last in the
lexicographic order and one is the first.

* If the limit color says "`d(x)` is before `d(i)`", take the `x ∈ G` with the last list. Then
  `d(x)` is before `d(i)` for some `i ∈ G`, which is impossible.
* If it says "`d(x)` is not before `d(i)`", then `d(i)` is before `d(x)` for all large `i`. This is
  impossible for the `x ∈ G` with the first list.

**A bounded function that avoids every number.** The first two steps also prove
`RCA₀.exists_bounded_of_not_bSigma0_two`. Read the list `d(i)` as the number with the digits `d(i)`
in base `k`. The lexicographic order of the lists becomes the order of these numbers, so they are
eventually on one side of every number.

## See also

* [`Principles.LimitHomogeneous`](##ReverseMath.Principles.LimitHomogeneous): `SRT²₂ ↔ D²₂`.
* [`Principles.RamseyBounding`](##ReverseMath.Principles.RamseyBounding): Hirst's theorem
  `RT¹_{<∞} ↔ BΣ⁰₂`.
* [`Principles.SlowIntermediateValue`](##ReverseMath.Principles.SlowIntermediateValue): an
  application of the bounded function to analysis.

## References

* [ChongLemppYang2010]
* [FreundPischkeUftring2026]
-/

public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

namespace LastSeen

/-- `t` is a list of all colors below `k`, each of them once. As a sequence, `t` has length `k`, its
entries are below `k`, they are distinct, and every color is an entry. Such a list is called a
*permutation* of the colors, and `j` is called the *place* of the entry `znth t j`. -/
private def IsPerm (k t : 𝔐.N) : Prop :=
  Seq t ∧ lh t = k ∧ (∀ m < k, znth t m < k) ∧
    (∀ m < k, ∀ n < k, znth t m = znth t n → m = n) ∧ ∀ e < k, ∃ m < k, znth t m = e

/-- `t` is before `u` in the lexicographic order of sequences of length `k`: at the first place
where they differ, the entry of `t` is smaller. For example, `⟨0, 2, 1⟩` is before `⟨2, 0, 1⟩`. -/
private def LexLT (k t u : 𝔐.N) : Prop :=
  ∃ l < k, znth t l < znth u l ∧ ∀ m < l, znth t m = znth u m

/-- The lexicographic order is irreflexive. -/
private lemma LexLT.irrefl (k t : 𝔐.N) : ¬LexLT k t t := fun ⟨_, _, h, _⟩ ↦ h.ne rfl

/-- The lexicographic order is transitive. -/
private lemma LexLT.trans {k t u v : 𝔐.N} (h₁ : LexLT k t u) (h₂ : LexLT k u v) : LexLT k t v := by
  obtain ⟨l, hl, hlt, he⟩ := h₁
  obtain ⟨l', hl', hlt', he'⟩ := h₂
  rcases lt_trichotomy l l' with h | rfl | h
  · exact ⟨l, hl, he' l h ▸ hlt, fun m hm ↦ (he m hm).trans (he' m (hm.trans h))⟩
  · exact ⟨l, hl, hlt.trans hlt', fun m hm ↦ (he m hm).trans (he' m hm)⟩
  · exact ⟨l', hl', he l' h ▸ hlt', fun m hm ↦ (he m (hm.trans h)).trans (he' m hm)⟩

/-- `u` is the sequence `t` with its entry `e` moved to the end: the last entry of `u` is `e`, the
entries of `t` after the place of `e` move one place to the left, and the entries before it stay.
For example, moving `2` to the end of `⟨0, 2, 1⟩` gives `⟨0, 1, 2⟩`. -/
private def IsMove (t e u : 𝔐.N) : Prop :=
  Seq u ∧ lh u = lh t ∧ ∀ j < lh t, (j + 1 = lh t → znth u j = e) ∧
    (j + 1 < lh t → (∃ m ≤ j, znth t m = e) → znth u j = znth t (j + 1)) ∧
    (j + 1 < lh t → (∀ m ≤ j, znth t m ≠ e) → znth u j = znth t j)

open Classical in
/-- The sequence `t` with `e` moved to the end exists. -/
private lemma exists_isMove (t e : 𝔐.N) : ∃ u, IsMove t e u := by
  obtain ⟨u, hu, hl, h⟩ := RCA₀.exists_seq (f := fun j ↦ if j + 1 = lh t then e else
    if ∃ m ≤ j, znth t m = e then znth t (j + 1) else znth t j) (lh t)
  refine ⟨u, hu, hl, fun j hj ↦ ⟨fun h' ↦ ?_, fun h' hm ↦ ?_, fun h' hm ↦ ?_⟩⟩
  · rw [h j hj, ite_eq_left h']
  · rw [h j hj, ite_eq_right h'.ne, ite_eq_left hm]
  · rw [h j hj, ite_eq_right h'.ne, ite_eq_right (by simpa using hm)]

/-- Moving `e` to the end has only one result. -/
private lemma IsMove.unique {t e u v : 𝔐.N} (hu : IsMove t e u) (hv : IsMove t e v) : u = v := by
  refine hu.1.ext_znth hv.1 (hu.2.1.trans hv.2.1.symm) fun j hj ↦ ?_
  rw [hu.2.1] at hj
  obtain ⟨a, b, c⟩ := hu.2.2 j hj
  obtain ⟨a', b', c'⟩ := hv.2.2 j hj
  rcases (succ_le_iff_lt.2 hj).eq_or_lt with h | h
  · rw [a h, a' h]
  · by_cases hm : ∃ m ≤ j, znth t m = e
    · rw [b h hm, b' h hm]
    · have hm : ∀ m ≤ j, znth t m ≠ e := by simpa using hm
      rw [c h hm, c' h hm]

/-- Moving `e` to the end of a permutation, in terms of the place `q` of `e`: the entries before `q`
stay, the later ones move one place to the left, and `e` becomes the last entry. -/
private lemma IsMove.exists_pos {k t e u : 𝔐.N} (ht : IsPerm k t) (he : e < k)
    (h : IsMove t e u) : ∃ q < k, znth t q = e ∧ (∀ j < q, znth u j = znth t j) ∧
      (∀ j, q ≤ j → j + 1 < k → znth u j = znth t (j + 1)) ∧ ∀ j, j + 1 = k → znth u j = e := by
  obtain ⟨-, rfl, -, hinj, hsurj⟩ := ht
  obtain ⟨q, hq, rfl⟩ := hsurj e he
  refine ⟨q, hq, rfl, fun j hj ↦ ?_, fun j hj hjk ↦ ?_, fun j hj ↦ ?_⟩
  · exact (h.2.2 j (hj.trans hq)).2.2 ((succ_le_iff_lt.2 hj).trans_lt hq) fun m hm hmq ↦
      (hm.trans_lt hj).ne (hinj m ((hm.trans_lt hj).trans hq) q hq hmq)
  · exact (h.2.2 j ((lt_add_one j).trans hjk)).2.1 hjk ⟨q, hj, rfl⟩
  · exact (h.2.2 j (hj ▸ lt_add_one j)).1 hj

/-- Let the entry at place `q` of a sequence of length `k` be moved to the end. The new entry at
place `j` was at some place `p` before: at `j` if `j < q`, at `j + 1` if `q ≤ j`, and at `q` if `j`
is the last place. The lemma says that different places `j` and `j'` have different old places. -/
private lemma eq_of_source {k p q j j' : 𝔐.N}
    (c : (j < q ∧ p = j) ∨ (q ≤ j ∧ p = j + 1) ∨ (j + 1 = k ∧ p = q))
    (c' : (j' < q ∧ p = j') ∨ (q ≤ j' ∧ p = j' + 1) ∨ (j' + 1 = k ∧ p = q)) : j = j' := by
  have hlt (x : 𝔐.N) (hx : q ≤ x) : q < x + 1 := hx.trans_lt (lt_add_one x)
  rcases c with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases c' with ⟨h', e⟩ | ⟨h', e⟩ | ⟨h', e⟩
  · exact e
  · exact absurd (e ▸ hlt j' h') h.not_gt
  · exact absurd e h.ne
  · exact absurd (e ▸ hlt j h) h'.not_gt
  · exact add_right_cancel e
  · exact absurd e (hlt j h).ne'
  · exact absurd e.symm h'.ne
  · exact absurd e (hlt j' h').ne
  · exact add_right_cancel (h.trans h'.symm)

/-- Moving an entry of a permutation to the end gives a permutation: every new entry is an old one,
different places have different old places (`eq_of_source`), and no entry is lost. -/
private lemma IsPerm.move {k t e u : 𝔐.N} (ht : IsPerm k t) (he : e < k) (h : IsMove t e u) :
    IsPerm k u := by
  obtain ⟨q, hq, hqe, h1, h2, h3⟩ := h.exists_pos ht he
  obtain ⟨-, hl, hlt, hinj, hsurj⟩ := ht
  -- where the entry at `j` comes from
  have hfrom (j) (hj : j < k) : ∃ p < k, znth u j = znth t p ∧
      ((j < q ∧ p = j) ∨ (q ≤ j ∧ p = j + 1) ∨ (j + 1 = k ∧ p = q)) := by
    rcases lt_or_ge j q with hjq | hjq
    · exact ⟨j, hj, h1 j hjq, .inl ⟨hjq, rfl⟩⟩
    · rcases (succ_le_iff_lt.2 hj).eq_or_lt with h | h
      · exact ⟨q, hq, (h3 j h).trans hqe.symm, .inr (.inr ⟨h, rfl⟩)⟩
      · exact ⟨j + 1, h, h2 j hjq h, .inr (.inl ⟨hjq, rfl⟩)⟩
  refine ⟨h.1, h.2.1.trans hl, fun j hj ↦ ?_, fun j hj j' hj' hjj ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨p, hp, hjp, -⟩ := hfrom j hj
    exact hjp ▸ hlt p hp
  · obtain ⟨p, hp, hjp, c⟩ := hfrom j hj
    obtain ⟨p', hp', hjp', c'⟩ := hfrom j' hj'
    obtain rfl := hinj p hp p' hp' (hjp ▸ hjp' ▸ hjj)
    exact eq_of_source c c'
  · obtain ⟨p, hp, rfl⟩ := hsurj a ha
    rcases lt_trichotomy p q with hpq | rfl | hpq
    · exact ⟨p, hp, h1 p hpq⟩
    · obtain ⟨j, rfl⟩ := eq_succ_of_pos (pos_of_gt hp)
      exact ⟨j, lt_add_one j, (h3 j rfl).trans hqe.symm⟩
    · obtain ⟨j, rfl⟩ := eq_succ_of_pos (pos_of_gt hpq)
      exact ⟨j, (lt_add_one j).trans hp, h2 j (lt_succ_iff_le.1 hpq) hp⟩

/-- **The order of last occurrence.** For a coloring `c` with colors below `k` there is a function
`d` of the model such that `d i` lists the colors in the order of their last occurrence before `i`,
in the sense that `d (i + 1)` is `d i` with the color `c i` moved to the end.

Proof: primitive recursion, starting with `d 0 = ⟨0, 1, …, k - 1⟩`. -/
private lemma exists_states {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) {k : 𝔐.N} (hck : ∀ n, c n < k) :
    ∃ d ∈ 𝔐.funs, ∀ i, IsPerm k (d i) ∧ IsMove (d i) (c i) (d (i + 1)) := by
  choose μ hμ using exists_isMove (𝔐 := 𝔐)
  have hμdef : Model.DefinableFn (𝔐 := 𝔐) (k := 2) fun v ↦ μ (v 0) (v 1) := by
    have : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 3 → 𝔐.N ↦ IsMove (v 1) (v 2) (v 0) := by
      unfold IsMove; rm_definability
    exact this.of_iff fun v ↦ ⟨fun h ↦ h.unique (hμ _ _), fun h ↦ h ▸ hμ _ _⟩
  obtain ⟨t₀, h₀, hl₀, hz₀⟩ := RCA₀.exists_seq (f := fun j : 𝔐.N ↦ j) k
  obtain ⟨d, hd, hd0, hds⟩ := RCA₀.primrec t₀ (g := fun i t ↦ μ t (c i))
  have hperm (i) : IsPerm k (d i) := by
    refine RCA₀.induction (P := fun i ↦ IsPerm k (d i)) ?_ (fun i ih ↦ ?_) i
      (by unfold IsPerm; rm_definability)
    · rw [hd0]
      refine ⟨h₀, hl₀, fun m hm ↦ by rwa [hz₀ m hm], fun m hm n hn h ↦ ?_,
        fun e he ↦ ⟨e, he, hz₀ e he⟩⟩
      rwa [hz₀ m hm, hz₀ n hn] at h
    · rw [hds]
      exact ih.move (hck i) (hμ _ _)
  exact ⟨d, hd, fun i ↦ ⟨hperm i, hds i ▸ hμ _ _⟩⟩

/-- **The list becomes constant up to the place of a color.** If the color `e` does not occur from
`i₀` on, then there are a place `l`, not the last one, and a number `i₁` such that `e` is at place
`l` of `d i₁` and the entries of `d i` at the places up to `l` are the same for all `i ≥ i₁`.

Proof: while `e` does not occur, its place in `d i` never moves to the right. Let `l` be the least
place that `e` has in some `d i` with `i ≥ i₀`, and let it have this place in `d i₁`. If from `i₁`
on a color to the left of `e` occurred, it would be moved to the end, and the place of `e` would
become smaller than `l`. So only colors to the right of `e` occur, and the entries up to `l` stay.
-/
private lemma exists_frozen {c d : 𝔐.N → 𝔐.N} (hd : d ∈ 𝔐.funs) {k : 𝔐.N} (hck : ∀ n, c n < k)
    (h : ∀ i, IsPerm k (d i) ∧ IsMove (d i) (c i) (d (i + 1))) {e i₀ : 𝔐.N} (he : e < k)
    (hi₀ : ∀ i, i₀ ≤ i → c i ≠ e) :
    ∃ l, l + 1 < k ∧ ∃ i₁, znth (d i₁) l = e ∧
      ∀ i, i₁ ≤ i → ∀ m ≤ l, znth (d i) m = znth (d i₁) m := by
  obtain ⟨p, hp, hpe⟩ := (h i₀).1.2.2.2.2 e he
  obtain ⟨l, ⟨hlk, i₁, hi₁, hle⟩, hmin⟩ := RCA₀.least_number
    (P := fun l ↦ l < k ∧ ∃ i, i₀ ≤ i ∧ znth (d i) l = e) ⟨hp, i₀, le_rfl, hpe⟩
  -- a position `≤ l` is never the one that moves
  have hstep (i) (hi : i₀ ≤ i) (hil : znth (d i) l = e) :
      l + 1 < k ∧ ∀ m ≤ l, znth (d (i + 1)) m = znth (d i) m := by
    obtain ⟨q, hq, hqe, h1, h2, -⟩ := (h i).2.exists_pos (h i).1 (hck i)
    have hlq : l < q := by
      refine lt_of_not_ge fun hql ↦ ?_
      rcases hql.eq_or_lt with rfl | hql
      · exact hi₀ i hi (hqe.symm.trans hil)
      · obtain ⟨j, rfl⟩ := eq_succ_of_pos (pos_of_gt hql)
        exact hmin j (lt_add_one j) ⟨(lt_add_one j).trans hlk, i + 1, hi.trans le_self_add,
          (h2 j (lt_succ_iff_le.1 hql) hlk).trans hil⟩
    exact ⟨(succ_le_iff_lt.2 hlq).trans_lt hq, fun m hm ↦ h1 m (hm.trans_lt hlq)⟩
  refine ⟨l, (hstep i₁ hi₁ hle).1, i₁, hle, fun i hi ↦ ?_⟩
  obtain ⟨n, rfl⟩ := le_iff_exists_add.1 hi
  refine RCA₀.induction (P := fun n ↦ ∀ m ≤ l, znth (d (i₁ + n)) m = znth (d i₁) m)
    (by simp) (fun n ih m hm ↦ ?_) n
  rw [← add_assoc, (hstep (i₁ + n) (hi₁.trans le_self_add) ((ih l le_rfl).trans hle)).2 m hm,
    ih m hm]

/-- **Comparison with a fixed permutation.** If every color occurs only finitely often, then for
each permutation `σ` either `d i` is before `σ` in the lexicographic order for all large `i`, or `σ`
is before `d i` for all large `i`.

The number `i₁` from which on this holds depends on `σ`: no `i₁` works for `σ = d i₁`.

Proof: apply `exists_frozen` to the last entry `e` of `σ`. From some `i₁` on, the entries of `d i`
up to the place `l` of `e` are constant. As `l` is not the last place, `σ` has another entry there.
So the first place where `d i` and `σ` differ is at most `l`. This place and the entry of `d i`
there are the same for all `i ≥ i₁`, and so is the result of the comparison. -/
private lemma eventually_lex {c d : 𝔐.N → 𝔐.N} (hd : d ∈ 𝔐.funs) {k : 𝔐.N} (hck : ∀ n, c n < k)
    (h : ∀ i, IsPerm k (d i) ∧ IsMove (d i) (c i) (d (i + 1)))
    (hfin : ∀ e < k, ∃ i₀, ∀ i, i₀ ≤ i → c i ≠ e) {σ : 𝔐.N} (hσ : IsPerm k σ) :
    ∃ i₁, (∀ i, i₁ ≤ i → LexLT k (d i) σ) ∨ ∀ i, i₁ ≤ i → LexLT k σ (d i) := by
  obtain ⟨n, rfl⟩ := eq_succ_of_pos (pos_of_gt (hck 0))
  obtain ⟨i₀, hi₀⟩ := hfin _ (hσ.2.2.1 n (lt_add_one n))
  obtain ⟨l, hl, i₁, hle, hfr⟩ := exists_frozen hd hck h (hσ.2.2.1 n (lt_add_one n)) hi₀
  have hln : l < n := by simpa using hl
  have hlk : l < n + 1 := hln.trans (lt_add_one n)
  obtain ⟨m, ⟨hml, hne⟩, hmin⟩ := RCA₀.least_number
    (P := fun m ↦ m ≤ l ∧ znth (d i₁) m ≠ znth σ m) ⟨le_rfl, fun he ↦
      hln.ne (hσ.2.2.2.1 l hlk n (lt_add_one n) (he.symm.trans hle))⟩
  have heq (j) (hj : j < m) : znth (d i₁) j = znth σ j :=
    not_not.1 fun hn ↦ hmin j hj ⟨hj.le.trans hml, hn⟩
  refine ⟨i₁, (lt_or_gt_of_ne hne).imp (fun hlt i hi ↦ ?_) fun hlt i hi ↦ ?_⟩
  · exact ⟨m, hml.trans_lt hlk, by rwa [hfr i hi m hml], fun j hj ↦
      (hfr i hi j (hj.le.trans hml)).trans (heq j hj)⟩
  · exact ⟨m, hml.trans_lt hlk, by rwa [hfr i hi m hml], fun j hj ↦
      ((hfr i hi j (hj.le.trans hml)).trans (heq j hj)).symm⟩

/-- The codes of the permutations are below `2 ^ ⟪k, k⟫`. So the function `d` of `exists_states` has
boundedly many values. -/
private lemma IsPerm.lt_exp {k t : 𝔐.N} (ht : IsPerm k t) : t < Exp.exp ⟪k, k⟫ := by
  refine lt_exp_iff.2 fun p hp ↦ ?_
  rw [← pair_unpair p] at hp ⊢
  obtain ⟨hi, hx⟩ := ht.1.pair_mem_iff.1 hp
  have hi : π₁ p < k := ht.2.1 ▸ hi
  calc ⟪π₁ p, π₂ p⟫ ≤ ⟪π₁ p, k⟫ := pair_le_pair_right _ (hx ▸ (ht.2.2.1 _ hi).le)
    _ < ⟪k, k⟫ := pair_lt_pair_left hi k

/-- A function `d` with boundedly many values has a maximal value on a nonempty set `G`, for every
strict partial ordering `R`: some `x ∈ G` satisfies `R (d x) (d y)` for no `y ∈ G`.

Proof: by bounded `Σ⁰₁` comprehension the values on `G` form a finite set `s`. Induction on `n`
gives a maximal element among the elements of `s` below `n`. -/
private lemma exists_maximal_value {R : 𝔐.N → 𝔐.N → Prop}
    (hR : 𝔐.DefinableRel (𝚷⁰ 1) R)
    (hirr : ∀ t, ¬R t t) (htrans : ∀ {t u v}, R t u → R u v → R t v) {G : Set 𝔐.N}
    (hG : G ∈ 𝔐.sets) {x₀ : 𝔐.N} (hx₀ : x₀ ∈ G) {d : 𝔐.N → 𝔐.N} (hd : d ∈ 𝔐.funs) {b : 𝔐.N}
    (hb : ∀ i, d i < b) : ∃ x ∈ G, ∀ y ∈ G, ¬R (d x) (d y) := by
  obtain ⟨s, hs⟩ := RCA₀.exists_code_of_sigma01 (φ := fun v ↦ ∃ x, x ∈ G ∧ d x = v) b
  have key (n : 𝔐.N) : (∃ v < n, v ∈ s) → ∃ m < n, m ∈ s ∧ ∀ v < n, v ∈ s → ¬R m v := by
    refine RCA₀.induction (P := fun n ↦ (∃ v < n, v ∈ s) →
      ∃ m < n, m ∈ s ∧ ∀ v < n, v ∈ s → ¬R m v) (fun ⟨v, hv, _⟩ ↦ absurd hv (not_neg v))
      (fun n ih hex ↦ ?_) n
    by_cases hlow : ∃ v < n, v ∈ s
    · obtain ⟨m, hm, hms, hmax⟩ := ih hlow
      by_cases hn : n ∈ s ∧ R m n
      · refine ⟨n, lt_add_one n, hn.1, fun v hv hvs hnv ↦ ?_⟩
        rcases (lt_succ_iff_le.1 hv).lt_or_eq with hv | rfl
        · exact hmax v hv hvs (htrans hn.2 hnv)
        · exact hirr _ hnv
      · refine ⟨m, hm.trans (lt_add_one n), hms, fun v hv hvs hmv ↦ ?_⟩
        rcases (lt_succ_iff_le.1 hv).lt_or_eq with hv | rfl
        · exact hmax v hv hvs hmv
        · exact hn ⟨hvs, hmv⟩
    · have hall (v) (hv : v < n + 1) (hvs : v ∈ s) : v = n :=
        (lt_succ_iff_le.1 hv).eq_or_lt.resolve_right fun hv ↦ hlow ⟨v, hv, hvs⟩
      obtain ⟨v, hv, hvs⟩ := hex
      obtain rfl := hall v hv hvs
      exact ⟨v, hv, hvs, fun w hw hws ↦ by rw [hall w hw hws]; exact hirr v⟩
  have hmem (x) (hx : x ∈ G) : d x ∈ s := (hs _).2 ⟨hb x, x, hx, rfl⟩
  obtain ⟨m, -, hms, hmax⟩ := key b ⟨d x₀, hb x₀, hmem x₀ hx₀⟩
  obtain ⟨-, x, hx, rfl⟩ := (hs m).1 hms
  exact ⟨x, hx, fun y hy ↦ hmax _ (hb y) (hmem y hy)⟩

open Classical in
/-- **The stable coloring.** Let `R` be a strict partial ordering and `d` a function with boundedly
many values. If for every `x` either `R (d x) (d i)` for all large `i` or `R (d i) (d x)` for all
large `i`, then `D²₂` fails.

Proof: color `⟪x, i⟫` by whether `R (d x) (d i)`. This coloring is stable. Let `G` be an infinite
limit-homogeneous set.

* If the limit color says `R (d x) (d i)`, take `x ∈ G` with `d x` maximal among the values on `G`.
  Then `R (d x) (d i)` holds for a large `i ∈ G`, a contradiction.
* Otherwise `R (d i) (d x)` holds for every `x ∈ G` and all large `i`. Take `x ∈ G` with `d x`
  minimal among the values on `G`, again a contradiction. -/
private lemma not_d2 {R : 𝔐.N → 𝔐.N → Prop} (hR : 𝔐.DefinableRel (𝚺⁰ 1) R)
    (hR₂ : 𝔐.DefinableRel (𝚷⁰ 1) R)
    (hirr : ∀ t, ¬R t t) (htrans : ∀ {t u v}, R t u → R u v → R t v) {d : 𝔐.N → 𝔐.N}
    (hd : d ∈ 𝔐.funs) {b : 𝔐.N} (hb : ∀ i, d i < b)
    (hlim : ∀ x, ∃ s, (∀ i, s ≤ i → R (d x) (d i)) ∨ ∀ i, s ≤ i → R (d i) (d x)) : ¬D2 𝔐 2 := by
  intro h
  have hR' : 𝔐.DefinableRel (𝚷⁰ 1) fun t u ↦ R u t := by rm_definability
  set C : 𝔐.N → 𝔐.N := fun p ↦ if R (d (π₁ p)) (d (π₂ p)) then 1 else 0 with hC
  have hlimC (x) : ∃ s, (∀ i, s ≤ i → R (d x) (d i) ∧ C ⟪x, i⟫ = 1) ∨
      ∀ i, s ≤ i → R (d i) (d x) ∧ C ⟪x, i⟫ = 0 :=
    (hlim x).imp fun s ↦ Or.imp (fun h i hi ↦ ⟨h i hi, by simp [hC, h i hi]⟩) fun h i hi ↦ by
      have : ¬R (d x) (d i) := fun h' ↦ hirr _ (htrans h' (h i hi))
      exact ⟨h i hi, by simp [hC, this]⟩
  have hstable : Model.IsStable C := fun x ↦ by
    obtain ⟨s, hs⟩ := hlimC x
    have hs₀ : s ≤ s + x + 1 := le_self_add.trans le_self_add
    refine ⟨s + x + 1, lt_succ_iff_le.2 le_add_self, fun j hj ↦ ?_⟩
    rcases hs with hs | hs
    all_goals exact (hs j (hs₀.trans hj.le)).2.trans (hs _ hs₀).2.symm
  have hC2 (p) : C p < 2 := by
    simp only [hC]
    split_ifs
    · exact one_lt_two
    · exact Arithmetic.two_pos
  obtain ⟨G, hG, hinf, a, ha⟩ := h C RCA₀.fun_mem (fun _ _ _ ↦ hC2 _) hstable
  -- for `x ∈ G`, a late element `y` of `G` is on the side of `x` that the limit color `a` says
  have hlate (x) (hx : x ∈ G) : ∃ y ∈ G, (a = 1 ∧ R (d x) (d y)) ∨ (a = 0 ∧ R (d y) (d x)) := by
    obtain ⟨s, hs⟩ := ha x hx
    obtain ⟨s', hs'⟩ := hlimC x
    obtain ⟨y, hy, hsy⟩ := hinf (s + s')
    have hya := hs y (le_self_add.trans_lt hsy)
    have hsy' := le_add_self.trans hsy.le
    exact ⟨y, hy, hs'.imp (fun h ↦ ⟨hya.symm.trans (h y hsy').2, (h y hsy').1⟩)
      fun h ↦ ⟨hya.symm.trans (h y hsy').2, (h y hsy').1⟩⟩
  obtain ⟨x₀, hx₀, -⟩ := hinf 0
  obtain ⟨x, hx, hmax⟩ := exists_maximal_value hR₂ hirr htrans hG hx₀ hd hb
  obtain ⟨z, hz, hmin⟩ := exists_maximal_value hR' hirr (fun h h' ↦ htrans h' h) hG hx₀ hd hb
  obtain ⟨y, hy, ⟨ha1, h1⟩ | ⟨ha0, -⟩⟩ := hlate x hx
  · exact hmax y hy h1
  · obtain ⟨y', hy', ⟨ha1, -⟩ | ⟨-, h0⟩⟩ := hlate z hz
    · exact _root_.one_ne_zero (ha1.symm.trans ha0)
    · exact hmin y' hy' h0

/-- Suppose that `RT¹_k` fails. Then there is a function `d` of the model whose values are
permutations of the `k` colors, such that for every `x` either `d i` is before `d x` in the
lexicographic order for all large `i`, or `d x` is before `d i` for all large `i`.

Proof: a coloring that contradicts `RT¹_k` has each color only finitely often. Let `d i` be the list
of the colors in the order of their last occurrence before `i` (`exists_states`), and apply
`eventually_lex`. -/
private lemma exists_of_not_rt1 {k : 𝔐.N} (h : ¬RT1 𝔐 k) : ∃ d ∈ 𝔐.funs, (∀ i, IsPerm k (d i)) ∧
    ∀ x, ∃ s, (∀ i, s ≤ i → LexLT k (d i) (d x)) ∨ ∀ i, s ≤ i → LexLT k (d x) (d i) := by
  simp only [RT1, not_forall] at h
  obtain ⟨c, hc, hck, hcon⟩ := h
  have hfin (e) (_ : e < k) : ∃ i₀, ∀ i, i₀ ≤ i → c i ≠ e := by
    by_contra hinf
    push Not at hinf
    exact hcon ⟨{n | c n = e}, RCA₀.setOf_mem, fun n ↦
      (hinf (n + 1)).imp fun i hi ↦ ⟨hi.2, succ_le_iff_lt.1 hi.1⟩, e, fun n hn ↦ hn⟩
  obtain ⟨d, hd, hdc⟩ := exists_states hc hck
  exact ⟨d, hd, fun i ↦ (hdc i).1, fun x ↦ eventually_lex hd hck hdc hfin (hdc x).1⟩

/-- **Lists as numbers.** There is a function `S` of the model that maps the sequences of length `k`
with entries below `k` to numbers and turns the lexicographic order into the order of the numbers.

Proof: `S t` is the number whose digits in base `k` are the entries of `t`. -/
private lemma exists_lexVal (k : 𝔐.N) : ∃ S ∈ 𝔐.funs, ∀ t u, (∀ m < k, znth t m < k) →
    LexLT k t u → S t < S u := by
  obtain ⟨S, hS, hS0, hSs⟩ := RCA₀.exists_rec₂ (fun _ ↦ (0 : 𝔐.N))
    (g := fun t m v ↦ k * v + znth t m)
  refine ⟨fun t ↦ S ⟪t, k⟫, RCA₀.fun_mem, fun t u ht ⟨l, hl, hlt, he⟩ ↦ ?_⟩
  have heq (m : 𝔐.N) : m ≤ l → S ⟪t, m⟫ = S ⟪u, m⟫ := by
    refine RCA₀.induction (P := fun m ↦ m ≤ l → S ⟪t, m⟫ = S ⟪u, m⟫) (fun _ ↦ ?_)
      (fun m ih hm ↦ ?_) m
    · rw [hS0, hS0]
    · have hm := succ_le_iff_lt.1 hm
      rw [hSs, hSs, ih hm.le, he m hm]
  have key (n : 𝔐.N) : l + 1 + n ≤ k → S ⟪t, l + 1 + n⟫ < S ⟪u, l + 1 + n⟫ := by
    refine RCA₀.induction (P := fun n ↦ l + 1 + n ≤ k → S ⟪t, l + 1 + n⟫ < S ⟪u, l + 1 + n⟫)
      (fun _ ↦ ?_) (fun n ih hn ↦ ?_) n
    · rw [_root_.add_zero, hSs, hSs, heq l le_rfl]
      gcongr
    · rw [← add_assoc] at hn ⊢
      have hn := succ_le_iff_lt.1 hn
      calc S ⟪t, l + 1 + n + 1⟫ = k * S ⟪t, l + 1 + n⟫ + znth t (l + 1 + n) := hSs _ _
        _ < k * S ⟪t, l + 1 + n⟫ + k := by gcongr; exact ht _ hn
        _ = k * (S ⟪t, l + 1 + n⟫ + 1) := by rw [mul_add, _root_.mul_one]
        _ ≤ k * S ⟪u, l + 1 + n⟫ := by gcongr; exact succ_le_iff_lt.2 (ih hn.le)
        _ ≤ k * S ⟪u, l + 1 + n⟫ + znth u (l + 1 + n) := le_self_add
        _ = S ⟪u, l + 1 + n + 1⟫ := (hSs _ _).symm
  obtain ⟨n, hn⟩ := le_iff_exists_add.1 (succ_le_iff_lt.2 hl)
  simpa only [← hn] using key n hn.ge

end LastSeen

open LastSeen in
/-- **`D²₂` implies `RT¹_{<∞}` over `RCA₀`** ([ChongLemppYang2010]; the proof uses the argument of
[FreundPischkeUftring2026], Lemma 3.9): every coloring of the numbers with `k` colors is constant on
an infinite set, for every number `k` of the model.

Proof: suppose that `c` colors the numbers with `k` colors and each color occurs only finitely
often. Let `d i` be the list of the colors in the order of their last occurrence before `i`
(`exists_states`). For every `x`, either `d i` is before `d x` in the lexicographic order for all
large `i`, or `d x` is before `d i` for all large `i` (`eventually_lex`). By `not_d2` this
contradicts `D²₂`. -/
theorem D2.rt1 (h : D2 𝔐 2) (k : 𝔐.N) : RT1 𝔐 k := by
  by_contra hcon
  obtain ⟨d, hd, hperm, hlim⟩ := exists_of_not_rt1 hcon
  exact not_d2 (R := LexLT k) (by unfold LexLT; rm_definability) (by unfold LexLT; rm_definability)
    (LexLT.irrefl k) LexLT.trans hd (fun i ↦ (hperm i).lt_exp)
    (fun x ↦ (hlim x).imp fun _ ↦ Or.symm) h

open LastSeen in
/-- **A bounded function that avoids every number in the limit** ([FreundPischkeUftring2026], Lemma
3.9, after [ChongLemppYang2010]). If `BΣ⁰₂` fails, there is a function `V` of the model with values
below some `b` such that for every number `v` either `V i < v` for all large `i`, or `v < V i` for
all large `i`. So `V` takes no value infinitely often, although all its values are below `b`; under
`BΣ⁰₂` this is impossible, by the pigeonhole principle. The numbers `v ≤ b` of the first kind
include `b` but not `0`, and they have no least element.

Proof: by Hirst's theorem `RT¹_k` fails for some `k`. Let `d` be the function of
`exists_of_not_rt1`, whose values are lists of colors, and let `V i` be the number with the digits
`d i` in base `k`. Given `v`, let `w = V x` be the greatest value of `V` that is at most `v`. If
`d i` is before `d x` for all large `i`, then `V i < w ≤ v`. If `d i` is after `d x` for all large
`i`, then `V i > w`, so `V i > v` by the choice of `w`. If there is no such `w`, then `V i > v` for
all `i`. -/
theorem RCA₀.exists_bounded_of_not_bSigma0_two (h : ¬BSigma0 2 𝔐) : ∃ V ∈ 𝔐.funs, ∃ b,
    (∀ i, V i < b) ∧ ∀ v, ∃ i₁, (∀ i, i₁ ≤ i → V i < v) ∨ ∀ i, i₁ ≤ i → v < V i := by
  rw [← RCA₀.rt1_all_iff_bSigma0_two, not_forall] at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨d, hd, hperm, hlim⟩ := exists_of_not_rt1 hk
  obtain ⟨S, hS, hSlt⟩ := exists_lexVal k
  obtain ⟨b, hb⟩ := RCA₀.bounding (R := fun t y ↦ S t = y) (a := Exp.exp ⟪k, k⟫)
    fun t _ ↦ ⟨S t, rfl⟩
  have hb (t : 𝔐.N) (ht : t < Exp.exp ⟪k, k⟫) : S t < b := by
    obtain ⟨y, hy, rfl⟩ := hb t ht
    exact hy
  refine ⟨fun i ↦ S (d i), RCA₀.fun_mem, b, fun i ↦ hb _ (hperm i).lt_exp, fun v ↦ ?_⟩
  by_cases hex : ∃ w, w < v + 1 ∧ ∃ x, S (d x) = w
  · obtain ⟨w, ⟨hwv, x, rfl⟩, hmax⟩ := RCA₀.exists_greatest
      (φ := fun w ↦ w < v + 1 ∧ ∃ x, S (d x) = w) (n := v + 1) hex fun _ hw ↦ hw.1
    refine (hlim x).imp fun i₁ ↦ Or.imp (fun hi i hii ↦ ?_) fun hi i hii ↦ ?_
    · exact (hSlt _ _ (hperm i).2.2.1 (hi i hii)).trans_le (lt_succ_iff_le.1 hwv)
    · by_contra hcon
      exact absurd (hmax _ ⟨lt_succ_iff_le.2 (not_lt.1 hcon), i, rfl⟩)
        (not_le.2 (hSlt _ _ (hperm x).2.2.1 (hi i hii)))
  · refine ⟨0, .inr fun i _ ↦ ?_⟩
    by_contra hcon
    exact hex ⟨_, lt_succ_iff_le.2 (not_lt.1 hcon), i, rfl⟩

/-- **`D²₂` implies `BΣ⁰₂` over `RCA₀`** ([ChongLemppYang2010]): `D²₂` implies `RT¹_{<∞}`
(`D2.rt1`), which is equivalent to `BΣ⁰₂` by Hirst's theorem. -/
theorem D2.bSigma0_two (h : D2 𝔐 2) : BSigma0 2 𝔐 := RT1.bSigma0_two h.rt1

/-- `RCA₀ + D²₂` proves `BΣ⁰₂`. -/
theorem d2_entails_bSigma0_two :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, D2 𝔐 2) ⊨ₛ fun 𝔐 ↦ RCA₀ 𝔐 ∧ BSigma0 2 𝔐 :=
  fun _ ⟨h, hd⟩ ↦ ⟨h, hd.bSigma0_two⟩

end ReverseMath
