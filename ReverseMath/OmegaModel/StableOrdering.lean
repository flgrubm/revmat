module

public import ReverseMath.OmegaModel.DyadicOrdering
public import ReverseMath.Principles.StableOrdering
import Mathlib.Tactic.NormNum

/-!
# `RCA₀` does not prove `SADS`

`SADS` says that every infinite stable linear ordering has an infinite ascending or descending
sequence ([`Principles.StableOrdering`](##ReverseMath.Principles.StableOrdering)). It fails in
`REC`, the ω-model whose sets are the computable sets: there is a computable stable linear ordering
of `ℕ` with no computable infinite ascending or descending sequence. As `REC` is a model of `RCA₀`,
`RCA₀` does not prove `SADS`. The ordering is due to Tennenbaum and to Denisov ([Hirschfeldt2014],
Theorem 9.11 and Exercise 9.12). Its order type is `ω + ω*`: a copy of `ℕ` followed by a reversed
copy of `ℕ`.

## Main definitions

* `Model.tennenbaumOrder`: Tennenbaum's ordering of `ℕ`. The construction behind it is in the
  namespace `Model.Tennenbaum`.

## Main results

* `Model.tennenbaumOrder_mem_recSets`, `Model.lo_tennenbaumOrder`,
  `Model.isStableLO_tennenbaumOrder`: Tennenbaum's ordering is a computable stable linear ordering
  of `ℕ`.
* `Model.exists_isSmall_isLarge`: every infinite r.e. set has a small and a large element.
* `Model.not_sads_rec`: `REC` is not a model of `SADS`.

## Implementation notes

**What has to be built.** An element `x` of a linear ordering is *small* if it lies below all but
finitely many elements, and *large* if it lies above all but finitely many; the ordering is
*stable* if every element is small or large. An infinite ascending set `H` (for `i < j` in `H`,
also `i < j` in the ordering) contains no large element `b`: the infinitely many elements of `H`
that are larger numbers than `b` all lie above `b`, but a large element lies below only finitely
many elements. Likewise an infinite descending set contains no small element. Every computable set
is r.e. (recursively enumerable), so it is one of the sets `W₀, W₁, W₂, …` that list all r.e. sets.
It therefore suffices to build a computable stable ordering of `ℕ` in which every infinite r.e. set
has a small and a large element. Such an ordering has type `ω + ω*`: its small elements form an
initial part of type `ω`, its large elements the rest, of type `ω*`, and both are infinite. If
only finitely many elements were small, the remaining numbers would form an infinite computable
set without a small element; likewise for the large ones.

**Positions.** The ordering is built in stages. At stage `s` the number `s` gets a position, a
dyadic rational (a fraction whose denominator is a power of `2`) in `[0, 1]`, and `x ≤ y` in the
ordering iff the position of `x` is at most that of `y`
([`OmegaModel.DyadicOrdering`](##ReverseMath.OmegaModel.DyadicOrdering)). A position never changes
once given, so comparing `x` and `y` only needs the construction up to stage `max x y`; this makes
the ordering computable. The numbers `0` and `1` go to the ends `0` and `1`. Each later `s` goes
into an open interval between the positions of two earlier numbers, just to the right of its left
end, so all that a stage has to decide is the interval.

**Requirements.** The goals are split into infinitely many *requirements*:

* `R_e`: if `W_e` is infinite, it has a small and a large element.
* `S_z`: `z` is small or large.

On its own, each is easy to meet. `R_e` waits until two elements `a` and `b` of `W_e` have
appeared, `a` to the left of `b`, and from then on puts every new number into the interval
`(a, b)`. Then `a` lies below and `b` above all later numbers, so `a` is small and `b` is large.
`S_z` puts every new number on one side of `z`, which makes `z` small or large.

All requirements together conflict: a new number must lie in the interval of every requirement,
so the intervals must be nested. If `R_e` insisted on a pair `a, b` inside the intervals of all
other requirements, it could wait forever although `W_e` is infinite: the other requirements may
keep moving to new, smaller intervals that the new elements of `W_e` always miss. The way out is a
*priority* order, `R₀, S₀, R₁, S₁, …` from strongest to weakest; in Lean `R_e` is requirement `2e`
and `S_z` is requirement `2z + 1`. A requirement looks for its interval only inside the interval of
the stronger requirements, and when it takes one, the weaker requirements lose theirs and start
again inside the new one. Losing an interval in this way is called *injury*.

**One stage.** At stage `s`, a requirement `n < s` *requires attention*
(`Model.Tennenbaum.needs`) if it holds no interval and can take one. Let `(l, r)` be the interval
of the weakest stronger requirement that holds one (`(0, 1)` if there is none); by construction it
lies inside the intervals of all stronger requirements.

* `S_z` can always take an interval: `(z, r)` if `z` lies inside `(l, r)`, and `(l, r)` otherwise.
  Either way `z` is not inside its interval.
* `R_e` can take one if two numbers `a, b < s` have been enumerated into `W_e` by stage `s` and
  lie, in this order, inside `(l, r)`. It takes `(a, b)`.

The strongest requirement that requires attention takes its interval, and all weaker ones lose
theirs. Then `s` is placed just to the right of the left end of the innermost interval now held,
so it lies inside every interval held.

**Why it works.** A requirement loses its interval only when a stronger requirement acts. By
induction on `n`, requirement `n` acts only finitely often: once the stronger requirements have
stopped acting, it acts at most once more and keeps its interval from then on. This kind of
argument is a *finite-injury priority construction* ([Hirschfeldt2014], proof of Theorem 9.11).

* `S_z` requires attention whenever it holds no interval, so in the end it holds one for good. All
  later numbers lie inside it, hence on one side of `z`: `z` is small or large.
* Let `W_e` be infinite. Once the stronger requirements have stopped acting, all later numbers lie
  inside the interval `(l, r)` of the stronger requirements, and so do infinitely many elements of
  `W_e`. Two of them make `R_e` act unless it holds an interval already. Its final interval
  `(a, b)` has its ends in `W_e` and contains all later numbers.

Theorem 9.11 of [Hirschfeldt2014] has only the requirements `R_e`; the requirements `S_z` make the
ordering stable, as Exercise 9.12 asks.

**In Lean.** The state after `s` stages (`Model.Tennenbaum.state`) is a table whose entry `n` is
the interval of requirement `n`, if any, together with the list of numerators of the positions of
`0, …, s - 1`. Each stage is a primitive recursive function of the state, and Mathlib's
`Nat.Partrec.Code.evaln` enumerates the sets `W_e` in stages, so the positions are computable.
`Model.Tennenbaum.Inv` records what every table satisfies: the intervals are nested, the interval
of `S_z` does not contain `z`, and the ends of the interval of `R_e` are in `W_e`.

## See also

* [`OmegaModel.Computable`](##ReverseMath.OmegaModel.Computable): `REC` and `RCA₀ ⊬ ACA₀`.
* [`OmegaModel.LowCohesive`](##ReverseMath.OmegaModel.LowCohesive): `WKL₀ ⊬ ADS`.

## References

* [Hirschfeldt2014], §9.1
* [DzhafarovMummert2022], §9.2
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

open Nat.Partrec (Code)

namespace Tennenbaum

/-- The table of intervals: entry `n` is `some (l, r)` if requirement `n` holds the interval between
the positions of the numbers `l` and `r`, and `none` if it holds no interval. -/
abbrev Tab := List (Option (ℕ × ℕ))

/-- The interval in which requirement `n` works: that of the weakest requirement below `n` that
holds one, and `(0, 1)` if none does. As the intervals are nested, it is the innermost interval
of the requirements below `n`. -/
def inner (P : Tab) (n : ℕ) : ℕ × ℕ := (P.take n).foldl (fun acc o ↦ o.getD acc) (0, 1)

/-- At stage `s`, the numbers `u` and `v` have been enumerated into `W_e` and lie, in this order,
strictly inside the interval in which requirement `2e` (that is, `R_e`) works. -/
def reqR (s : ℕ) (P : Tab) (N : List ℕ) (e u v : ℕ) : Bool :=
  enumBy e s u && enumBy e s v && posLT N (inner P (2 * e)).1 u && posLT N u v &&
    posLT N v (inner P (2 * e)).2

/-- The number `u` has a partner `v < s` such that `reqR s P N e u v`. -/
def hasR (s : ℕ) (P : Tab) (N : List ℕ) (e u : ℕ) : Bool :=
  (List.range s).any fun v ↦ reqR s P N e u v

/-- Requirement `n` requires attention at stage `s`: it holds no interval and can take one. A
requirement `2z + 1` (that is, `S_z`) always can; a requirement `2e` can if some `u < s` satisfies
`hasR`. -/
def needs (s : ℕ) (P : Tab) (N : List ℕ) (n : ℕ) : Bool :=
  (P.getD n none).isNone && (n % 2 == 1 || (List.range s).any fun u ↦ hasR s P N (n / 2) u)

/-- The requirement that acts at stage `s`: the least (strongest) one below `s` that requires
attention, or `s` if there is none. -/
def act (s : ℕ) (P : Tab) (N : List ℕ) : ℕ := (List.range s).findIdx (needs s P N)

/-- The interval that requirement `n` takes at stage `s`. Let `(l, r)` be the interval in which it
works. Requirement `2z + 1` takes `(z, r)` if `z` lies strictly inside `(l, r)`, and `(l, r)`
otherwise. Requirement `2e` takes `(u, v)`, where `u` is the least number with a partner for
`reqR` and `v` its least partner. -/
def newIntv (s : ℕ) (P : Tab) (N : List ℕ) (n : ℕ) : ℕ × ℕ :=
  bif n % 2 == 1 then
    bif posLT N (inner P n).1 (n / 2) && posLT N (n / 2) (inner P n).2 then (n / 2, (inner P n).2)
    else inner P n
  else
    ((List.range s).findIdx (hasR s P N (n / 2)),
      (List.range s).findIdx (reqR s P N (n / 2) ((List.range s).findIdx (hasR s P N (n / 2)))))

/-- The table after stage `s`: the requirement that acts takes its interval, the stronger ones
keep theirs, and the weaker ones lose theirs. -/
def newTab (s : ℕ) (P : Tab) (N : List ℕ) : Tab :=
  (List.range s).map fun m ↦
    bif decide (m < act s P N) then P.getD m none
    else bif m == act s P N then some (newIntv s P N m) else none

/-- The numerator of the position of `s`: `0` and `1` go to the positions `0` and `1`, and each
later `s` just to the right of the left end of the innermost interval of the table `P`. -/
def newNum (s : ℕ) (P : Tab) (N : List ℕ) : ℕ :=
  bif decide (s < 2) then 4 * s else N.getD (inner P s).1 0 * 2 ^ (s - (inner P s).1) + 1

/-- One stage of the construction: update the table, then place `s`. -/
def step (s : ℕ) (st : Tab × List ℕ) : Tab × List ℕ :=
  (newTab s st.1 st.2, st.2 ++ [newNum s (newTab s st.1 st.2) st.2])

/-- The state after `s` stages: the table and the numerators of the positions of `0, …, s - 1`. -/
def state (s : ℕ) : Tab × List ℕ := Nat.rec ([], []) step s

/-! ### The construction is primitive recursive -/

section Primrec

open Primrec

private lemma primrec_inner : Primrec₂ inner :=
  (list_foldl (list_take.comp snd fst) (const ((0 : ℕ), (1 : ℕ)))
    (option_getD.comp (snd.comp snd) (fst.comp snd)).to₂).to₂.of_eq fun _ _ ↦ rfl

/-! Each function of the construction is assembled from Mathlib's closure properties of the
primitive recursive functions (`Primrec.list_range`, `Primrec.list_findIdx`, `Primrec.cond`, …),
following its definition term by term. -/

/-- The context of a stage: the stage, the table and the numerators. -/
private abbrev Ctx := ℕ × Tab × List ℕ

private lemma primrec_reqR :
    Primrec fun x : Ctx × ℕ × ℕ × ℕ ↦ reqR x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2 := by
  have hs : Primrec fun x : Ctx × ℕ × ℕ × ℕ ↦ x.1.1 := fst.comp fst
  have hP : Primrec fun x : Ctx × ℕ × ℕ × ℕ ↦ x.1.2.1 := fst.comp (snd.comp fst)
  have hN : Primrec fun x : Ctx × ℕ × ℕ × ℕ ↦ x.1.2.2 := snd.comp (snd.comp fst)
  have he : Primrec fun x : Ctx × ℕ × ℕ × ℕ ↦ x.2.1 := fst.comp snd
  have hu : Primrec fun x : Ctx × ℕ × ℕ × ℕ ↦ x.2.2.1 := fst.comp (snd.comp snd)
  have hv : Primrec fun x : Ctx × ℕ × ℕ × ℕ ↦ x.2.2.2 := snd.comp (snd.comp snd)
  have hI : Primrec fun x : Ctx × ℕ × ℕ × ℕ ↦ inner x.1.2.1 (2 * x.2.1) :=
    primrec_inner.comp hP (nat_mul.comp (const 2) he)
  unfold reqR
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (primrec_enumBy.comp (pair he (pair hs hu))) (primrec_enumBy.comp (pair he (pair hs hv))))
    (primrec_posLT.comp (pair hN (pair (fst.comp hI) hu))))
    (primrec_posLT.comp (pair hN (pair hu hv))))
    (primrec_posLT.comp (pair hN (pair hv (snd.comp hI))))

private lemma primrec_hasR : Primrec fun x : Ctx × ℕ × ℕ ↦ hasR x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 :=
  list_any (list_range.comp (fst.comp fst))
    (primrec_reqR.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst))
      (pair (snd.comp (snd.comp fst)) snd)))).to₂

private lemma primrec_needs : Primrec fun x : Ctx × ℕ ↦ needs x.1.1 x.1.2.1 x.1.2.2 x.2 := by
  have hget : Primrec fun x : Ctx × ℕ ↦ (x.1.2.1.getD x.2 none : Option (ℕ × ℕ)) :=
    (list_getD none).comp (fst.comp (snd.comp fst)) snd
  have hnone : Primrec fun x : Ctx × ℕ ↦ (x.1.2.1.getD x.2 none : Option (ℕ × ℕ)).isNone :=
    (Primrec.not.comp (option_isSome.comp hget)).of_eq fun _ ↦ by
      simp [← Option.not_isSome]
  have hany : Primrec fun x : Ctx × ℕ ↦
      (List.range x.1.1).any fun u ↦ hasR x.1.1 x.1.2.1 x.1.2.2 (x.2 / 2) u :=
    list_any (list_range.comp (fst.comp fst))
      (primrec_hasR.comp (pair (fst.comp fst) (pair (nat_div.comp (snd.comp fst) (const 2))
        snd))).to₂
  unfold needs
  exact Primrec.and.comp hnone
    (Primrec.or.comp (Primrec.beq.comp (nat_mod.comp snd (const 2)) (const 1)) hany)

private lemma primrec_act : Primrec fun c : Ctx ↦ act c.1 c.2.1 c.2.2 :=
  list_findIdx (list_range.comp fst) (primrec_needs.comp (pair fst snd)).to₂

private lemma primrec_newIntv :
    Primrec fun x : Ctx × ℕ ↦ newIntv x.1.1 x.1.2.1 x.1.2.2 x.2 := by
  have hs : Primrec fun x : Ctx × ℕ ↦ x.1.1 := fst.comp fst
  have hP : Primrec fun x : Ctx × ℕ ↦ x.1.2.1 := fst.comp (snd.comp fst)
  have hN : Primrec fun x : Ctx × ℕ ↦ x.1.2.2 := snd.comp (snd.comp fst)
  have hz : Primrec fun x : Ctx × ℕ ↦ x.2 / 2 := nat_div.comp snd (const 2)
  have hI : Primrec fun x : Ctx × ℕ ↦ inner x.1.2.1 x.2 := primrec_inner.comp hP snd
  have hu : Primrec fun x : Ctx × ℕ ↦
      (List.range x.1.1).findIdx (hasR x.1.1 x.1.2.1 x.1.2.2 (x.2 / 2)) :=
    list_findIdx (list_range.comp hs) (primrec_hasR.comp (pair (fst.comp fst)
      (pair (nat_div.comp (snd.comp fst) (const 2)) snd))).to₂
  have hv : Primrec fun x : Ctx × ℕ ↦ (List.range x.1.1).findIdx
      (reqR x.1.1 x.1.2.1 x.1.2.2 (x.2 / 2)
        ((List.range x.1.1).findIdx (hasR x.1.1 x.1.2.1 x.1.2.2 (x.2 / 2)))) :=
    list_findIdx (list_range.comp hs) (primrec_reqR.comp (pair (fst.comp fst)
      (pair (nat_div.comp (snd.comp fst) (const 2)) (pair (hu.comp fst) snd)))).to₂
  unfold newIntv
  exact cond (Primrec.beq.comp (nat_mod.comp snd (const 2)) (const 1))
    (cond (Primrec.and.comp (primrec_posLT.comp (pair hN (pair (fst.comp hI) hz)))
      (primrec_posLT.comp (pair hN (pair hz (snd.comp hI))))) (pair hz (snd.comp hI)) hI)
    (pair hu hv)

private lemma primrec_newTab : Primrec fun c : Ctx ↦ newTab c.1 c.2.1 c.2.2 := by
  have ha : Primrec fun x : Ctx × ℕ ↦ act x.1.1 x.1.2.1 x.1.2.2 := primrec_act.comp fst
  unfold newTab
  exact list_map (list_range.comp fst) (cond (nat_lt.comp snd ha).decide
    ((list_getD none).comp (fst.comp (snd.comp fst)) snd)
    (cond (Primrec.beq.comp snd ha) (option_some.comp primrec_newIntv) (const none))).to₂

private lemma primrec_newNum : Primrec fun c : Ctx ↦ newNum c.1 c.2.1 c.2.2 := by
  have hl : Primrec fun c : Ctx ↦ (inner c.2.1 c.1).1 :=
    fst.comp (primrec_inner.comp (fst.comp snd) fst)
  unfold newNum
  exact cond (nat_lt.comp fst (const 2)).decide (nat_mul.comp (const 4) fst)
    (succ.comp (nat_mul.comp ((list_getD 0).comp (snd.comp snd) hl)
      (primrec_pow.comp (const 2) (nat_sub.comp fst hl))))

private lemma primrec_state : Primrec state := by
  have hT : Primrec₂ fun (s : ℕ) (st : Tab × List ℕ) ↦ newTab s st.1 st.2 :=
    primrec_newTab.comp (pair fst (pair (fst.comp snd) (snd.comp snd)))
  have hstep : Primrec₂ step :=
    pair hT (list_concat.comp (snd.comp snd) (primrec_newNum.comp (pair fst (pair hT
      (snd.comp snd)))))
  exact nat_rec₁ _ hstep

end Primrec

/-! ### The state after `s` stages -/

/-- The table after `s` stages. -/
def tab (s : ℕ) : Tab := (state s).1

/-- The numerators of the positions of `0, …, s - 1`. -/
def nums (s : ℕ) : List ℕ := (state s).2

private lemma tab_succ (s : ℕ) : tab (s + 1) = newTab s (tab s) (nums s) := rfl

private lemma nums_succ (s : ℕ) : nums (s + 1) = nums s ++ [newNum s (tab (s + 1)) (nums s)] := rfl

private lemma length_nums (s : ℕ) : (nums s).length = s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [nums_succ, ih]

/-- The numerator of the position of `x`, fixed at stage `x`. -/
def num (x : ℕ) : ℕ := (nums (x + 1)).getD x 0

private lemma getD_nums {x s : ℕ} (h : x < s) : (nums s).getD x 0 = num x := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [nums_succ, List.getD_append _ _ _ _ (by rw [length_nums]; exact h), ih h]
    · rfl

private lemma num_eq (s : ℕ) : num s = newNum s (tab (s + 1)) (nums s) := by
  rw [num, nums_succ, List.getD_append_right _ _ _ _ (by rw [length_nums]), length_nums]
  simp

private lemma num_zero : num 0 = 0 := by simp [num_eq, newNum]

private lemma num_one : num 1 = 4 := by simp [num_eq, newNum]

/-- The position of `x`, a dyadic rational in `[0, 1]`. -/
abbrev pos (x : ℕ) : ℚ := dpos num x

private lemma pos_zero : pos 0 = 0 := by simp [dpos, num_zero]

private lemma pos_one : pos 1 = 1 := by
  simp only [dpos, num_one]
  norm_num

private lemma posLT_nums {x y s : ℕ} (hx : x < s) (hy : y < s) :
    posLT (nums s) x y = decide (pos x < pos y) :=
  posLT_eq (getD_nums hx) (getD_nums hy)

/-! ### Searching and the table -/

private lemma inner_zero (P : Tab) : inner P 0 = (0, 1) := rfl

private lemma inner_succ (P : Tab) (n : ℕ) :
    inner P (n + 1) = (P.getD n none).getD (inner P n) := by
  rw [inner, List.take_add_one, List.foldl_append, ← inner, List.getD_eq_getElem?_getD]
  rcases P[n]? with _ | o <;> simp

private lemma inner_congr {P Q : Tab} {n : ℕ} (h : ∀ m < n, P.getD m none = Q.getD m none) :
    inner P n = inner Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inner_succ, inner_succ, ih fun m hm ↦ h m (hm.trans (Nat.lt_succ_self n)),
      h n (Nat.lt_succ_self n)]

private lemma inner_cases (P : Tab) (n : ℕ) :
    inner P n = (0, 1) ∨ ∃ m < n, P.getD m none = some (inner P n) := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [inner_succ]
    rcases h : P.getD n none with _ | I
    · rcases ih with ih | ⟨m, hm, hI⟩
      · exact .inl ih
      · exact .inr ⟨m, hm.trans (Nat.lt_succ_self n), hI⟩
    · exact .inr ⟨n, Nat.lt_succ_self n, h⟩

/-- Entry `n` of the table after `s` stages. -/
def entry (s n : ℕ) : Option (ℕ × ℕ) := (tab s).getD n none

/-- The requirement that acts at stage `s`, or `s` if none does. -/
def actAt (s : ℕ) : ℕ := act s (tab s) (nums s)

private lemma actAt_le (s : ℕ) : actAt s ≤ s := findIdx_range_le _ s

private lemma needs_actAt {s : ℕ} (h : actAt s < s) : needs s (tab s) (nums s) (actAt s) = true :=
  findIdx_range_spec h

private lemma actAt_le_of_needs {s n : ℕ} (h : needs s (tab s) (nums s) n = true) :
    actAt s ≤ n :=
  findIdx_range_le_of h

private lemma entry_succ (s m : ℕ) : entry (s + 1) m =
    if m < s then (if m < actAt s then entry s m
      else if m = actAt s then some (newIntv s (tab s) (nums s) m) else none) else none := by
  unfold actAt
  rw [entry, tab_succ, newTab, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hm : m < s
  · rw [List.getElem?_range hm]
    simp only [Option.map_some, Option.getD_some, hm, ite_true, entry, cond_eq_ite,
      decide_eq_true_eq, beq_iff_eq]
  · rw [List.getElem?_eq_none (by simpa using hm)]
    simp [hm]

private lemma entry_eq_none_of_le {s m : ℕ} (h : s ≤ m) : entry s m = none := by
  cases s with
  | zero => rfl
  | succ s => rw [entry_succ, ite_eq_right (by omega)]

private lemma entry_succ_of_lt_actAt {s m : ℕ} (h : m < actAt s) : entry (s + 1) m = entry s m := by
  have := actAt_le s
  rw [entry_succ, ite_eq_left (by omega), ite_eq_left h]

private lemma entry_succ_of_actAt_lt {s m : ℕ} (h : actAt s < m) : entry (s + 1) m = none := by
  rw [entry_succ]
  split_ifs <;> first | rfl | omega

private lemma entry_actAt {s : ℕ} (h : actAt s < s) : entry s (actAt s) = none ∧
    entry (s + 1) (actAt s) = some (newIntv s (tab s) (nums s) (actAt s)) := by
  refine ⟨?_, by rw [entry_succ, ite_eq_left h, ite_eq_right (_root_.lt_irrefl _), ite_eq_left rfl]⟩
  have := needs_actAt h
  simp only [needs, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  exact this.1

/-! ### The invariant -/

/-- The invariant of the construction after `s` stages. Every interval of the table has ends placed
before the last stage, is nonempty, and lies inside the interval in which its requirement works.
The interval of requirement `2z + 1` does not contain `z`, and the ends of the interval of
requirement `2e` are in `W_e`. -/
structure Inv (s : ℕ) : Prop where
  /-- The ends of the intervals were placed before the last stage. -/
  lt : ∀ n l r, entry s n = some (l, r) → l + 1 < s ∧ r + 1 < s
  /-- The intervals are nonempty. -/
  pos_lt : ∀ n l r, entry s n = some (l, r) → pos l < pos r
  /-- The interval of requirement `n` lies inside the innermost interval below `n`. -/
  sub : ∀ n l r, entry s n = some (l, r) →
    pos (inner (tab s) n).1 ≤ pos l ∧ pos r ≤ pos (inner (tab s) n).2
  /-- The interval of requirement `2z + 1` does not contain `z`. -/
  odd : ∀ z l r, entry s (2 * z + 1) = some (l, r) → pos z ≤ pos l ∨ pos r ≤ pos z
  /-- The ends of the interval of requirement `2e` are in `W_e`. -/
  even : ∀ e l r, entry s (2 * e) = some (l, r) → (∃ k, enumBy e k l) ∧ ∃ k, enumBy e k r

private lemma inner_tab_cases (s n : ℕ) :
    inner (tab s) n = (0, 1) ∨ ∃ m < n, entry s m = some (inner (tab s) n) :=
  inner_cases (tab s) n

namespace Inv

variable {s : ℕ} (hI : Inv s)
include hI

private lemma inner_lt (hs : 2 ≤ s) (n : ℕ) :
    (inner (tab s) n).1 < s ∧ (inner (tab s) n).2 < s := by
  rcases inner_tab_cases s n with h | ⟨m, -, h⟩
  · rw [h]
    exact ⟨by omega, by omega⟩
  · have := hI.lt m (inner (tab s) n).1 (inner (tab s) n).2 h
    omega

private lemma inner_pos_lt (n : ℕ) : pos (inner (tab s) n).1 < pos (inner (tab s) n).2 := by
  rcases inner_tab_cases s n with h | ⟨m, -, h⟩
  · rw [h, pos_zero, pos_one]
    exact one_pos
  · exact hI.pos_lt m (inner (tab s) n).1 (inner (tab s) n).2 h

/-- Later inner intervals lie inside earlier ones. -/
private lemma inner_mono {m n : ℕ} (h : m ≤ n) : pos (inner (tab s) m).1 ≤ pos (inner (tab s) n).1 ∧
    pos (inner (tab s) n).2 ≤ pos (inner (tab s) m).2 := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ n _ ih =>
    rw [inner_succ]
    rcases he : (tab s).getD n none with _ | ⟨l, r⟩
    · exact ih
    · have := hI.sub n l r he
      exact ⟨ih.1.trans this.1, this.2.trans ih.2⟩

/-- The interval that requirement `2e` chooses when it acts: the first pair `u, v` of elements of
`W_e` found in this order inside the innermost earlier interval. -/
private lemma newIntv_even {e : ℕ} (ha : actAt s < s) (he : actAt s = 2 * e) :
    let J := newIntv s (tab s) (nums s) (actAt s)
    J.1 < s ∧ J.2 < s ∧ pos J.1 < pos J.2 ∧
      pos (inner (tab s) (actAt s)).1 ≤ pos J.1 ∧ pos J.2 ≤ pos (inner (tab s) (actAt s)).2 ∧
      (∃ k, enumBy e k J.1) ∧ ∃ k, enumBy e k J.2 := by
  intro J
  set a := actAt s with ha_def
  have hneeds := needs_actAt ha
  rw [← ha_def] at hneeds
  set I := inner (tab s) a with hI_def
  have hmod : (a % 2 == 1) = false := by simp [he]
  have hdiv : a / 2 = e := by omega
  simp only [needs, Bool.and_eq_true, hmod, Bool.false_or, List.any_eq_true, List.mem_range,
    hdiv] at hneeds
  obtain ⟨-, u, hu, hhas⟩ := hneeds
  set u₀ := (List.range s).findIdx (hasR s (tab s) (nums s) e) with hu₀
  have hu₀s : u₀ < s := findIdx_range_lt_of hu hhas
  have hhas₀ := findIdx_range_spec hu₀s
  rw [← hu₀] at hhas₀
  simp only [hasR, List.any_eq_true, List.mem_range] at hhas₀
  obtain ⟨v, hv, hreq⟩ := hhas₀
  set v₀ := (List.range s).findIdx (reqR s (tab s) (nums s) e u₀) with hv₀
  have hv₀s : v₀ < s := findIdx_range_lt_of hv hreq
  have hreq₀ := findIdx_range_spec hv₀s
  rw [← hv₀] at hreq₀
  have hJ : J = (u₀, v₀) := by
    simp only [J, newIntv, hmod, Bool.cond_false, hdiv, ← ha_def]
    rfl
  simp only [reqR, Bool.and_eq_true, ← he, ← hI_def] at hreq₀
  obtain ⟨⟨⟨⟨hu_en, hv_en⟩, hIu⟩, huv⟩, hvI⟩ := hreq₀
  rw [posLT_nums hu₀s hv₀s, decide_eq_true_eq] at huv
  have hs2 : 2 ≤ s := by
    by_contra hs
    have : u₀ = v₀ := by omega
    exact _root_.lt_irrefl _ (this ▸ huv)
  obtain ⟨hI1, hI2⟩ := hI.inner_lt hs2 a
  rw [← hI_def] at hI1 hI2
  rw [posLT_nums hI1 hu₀s, decide_eq_true_eq] at hIu
  rw [posLT_nums hv₀s hI2, decide_eq_true_eq] at hvI
  rw [hJ]
  exact ⟨hu₀s, hv₀s, huv, hIu.le, hvI.le, ⟨s, hu_en⟩, ⟨s, hv_en⟩⟩

/-- The interval that requirement `2z + 1` chooses when it acts: the part of the innermost earlier
interval to the right of `z` if `z` lies inside it, and the whole interval otherwise. -/
private lemma newIntv_odd {z : ℕ} (ha : actAt s < s) (he : actAt s = 2 * z + 1) :
    let J := newIntv s (tab s) (nums s) (actAt s)
    J.1 < s ∧ J.2 < s ∧ pos J.1 < pos J.2 ∧
      pos (inner (tab s) (actAt s)).1 ≤ pos J.1 ∧ pos J.2 ≤ pos (inner (tab s) (actAt s)).2 ∧
      (pos z ≤ pos J.1 ∨ pos J.2 ≤ pos z) := by
  intro J
  set a := actAt s with ha_def
  set I := inner (tab s) a with hI_def
  have hmod : (a % 2 == 1) = true := by simp [he]
  have hdiv : a / 2 = z := by omega
  have hs2 : 2 ≤ s := by omega
  obtain ⟨hI1, hI2⟩ := hI.inner_lt hs2 a
  have hzs : z < s := by omega
  have hIlt := hI.inner_pos_lt a
  rw [← hI_def] at hI1 hI2 hIlt
  have hJ : J = bif posLT (nums s) I.1 z && posLT (nums s) z I.2 then (z, I.2) else I := by
    simp only [J, newIntv, hmod, Bool.cond_true, hdiv, ← ha_def, ← hI_def]
  rw [posLT_nums hI1 hzs, posLT_nums hzs hI2] at hJ
  by_cases hz : pos I.1 < pos z ∧ pos z < pos I.2
  · have : J = (z, I.2) := by simp [hJ, hz.1, hz.2]
    rw [this]
    exact ⟨hzs, hI2, hz.2, hz.1.le, le_rfl, .inl le_rfl⟩
  · have : J = I := by
      rw [hJ]
      by_cases h₁ : pos I.1 < pos z
      · simp [h₁, show ¬pos z < pos I.2 from fun h₂ ↦ hz ⟨h₁, h₂⟩]
      · simp [h₁]
    rw [this]
    rw [not_and_or, not_lt, not_lt] at hz
    exact ⟨hI1, hI2, hIlt, le_rfl, le_rfl, hz⟩

/-- The interval chosen by the requirement that acts at stage `s`. -/
private lemma newIntv_spec (ha : actAt s < s) :
    let J := newIntv s (tab s) (nums s) (actAt s)
    J.1 < s ∧ J.2 < s ∧ pos J.1 < pos J.2 ∧
      pos (inner (tab s) (actAt s)).1 ≤ pos J.1 ∧ pos J.2 ≤ pos (inner (tab s) (actAt s)).2 ∧
      (∀ z, actAt s = 2 * z + 1 → pos z ≤ pos J.1 ∨ pos J.2 ≤ pos z) ∧
      (∀ e, actAt s = 2 * e → (∃ k, enumBy e k J.1) ∧ ∃ k, enumBy e k J.2) := by
  rcases Nat.even_or_odd' (actAt s) with ⟨e, he | he⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hI.newIntv_even ha he
    exact ⟨h₁, h₂, h₃, h₄, h₅, fun z hz ↦ by omega,
      fun e' he' ↦ (show e' = e by omega) ▸ h₆⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hI.newIntv_odd ha he
    exact ⟨h₁, h₂, h₃, h₄, h₅, fun z hz ↦ (show z = e by omega) ▸ h₆, fun e' he' ↦ by omega⟩

end Inv

private lemma entry_succ_eq_some {s n : ℕ} {I : ℕ × ℕ} (h : entry (s + 1) n = some I) :
    (n < actAt s ∧ entry s n = some I) ∨
      (n = actAt s ∧ actAt s < s ∧ I = newIntv s (tab s) (nums s) (actAt s)) := by
  rw [entry_succ] at h
  split_ifs at h with h₁ h₂ h₃
  · exact .inl ⟨h₂, h⟩
  · subst h₃
    exact .inr ⟨rfl, h₁, (Option.some.inj h).symm⟩

private lemma inner_succ_of_le_actAt {s m : ℕ} (h : m ≤ actAt s) :
    inner (tab (s + 1)) m = inner (tab s) m :=
  inner_congr fun _ hk ↦ entry_succ_of_lt_actAt (hk.trans_le h)

/-- The invariant is preserved by each stage. An entry of the new table is either an entry of the
old one, which satisfies the invariant by assumption, or the interval chosen by the requirement
that acts, which satisfies it by `newIntv_spec`. -/
private lemma Inv.succ {s : ℕ} (hI : Inv s) : Inv (s + 1) where
  lt n l r h := by
    rcases entry_succ_eq_some h with ⟨-, h⟩ | ⟨-, ha, hJ⟩
    · have := hI.lt n l r h
      omega
    · obtain ⟨h₁, h₂, -⟩ := hI.newIntv_spec ha
      rw [← hJ] at h₁ h₂
      exact ⟨by simpa using h₁, by simpa using h₂⟩
  pos_lt n l r h := by
    rcases entry_succ_eq_some h with ⟨-, h⟩ | ⟨-, ha, hJ⟩
    · exact hI.pos_lt n l r h
    · have := (hI.newIntv_spec ha).2.2.1
      rwa [← hJ] at this
  sub n l r h := by
    rcases entry_succ_eq_some h with ⟨hn, h⟩ | ⟨rfl, ha, hJ⟩
    · rw [inner_succ_of_le_actAt hn.le]
      exact hI.sub n l r h
    · rw [inner_succ_of_le_actAt le_rfl]
      obtain ⟨-, -, -, h₁, h₂, -⟩ := hI.newIntv_spec ha
      rw [← hJ] at h₁ h₂
      exact ⟨h₁, h₂⟩
  odd z l r h := by
    rcases entry_succ_eq_some h with ⟨-, h⟩ | ⟨hn, ha, hJ⟩
    · exact hI.odd z l r h
    · obtain ⟨-, -, -, -, -, h₁, -⟩ := hI.newIntv_spec ha
      rw [← hJ] at h₁
      exact h₁ z hn.symm
  even e l r h := by
    rcases entry_succ_eq_some h with ⟨-, h⟩ | ⟨hn, ha, hJ⟩
    · exact hI.even e l r h
    · obtain ⟨-, -, -, -, -, -, h₁⟩ := hI.newIntv_spec ha
      rw [← hJ] at h₁
      exact h₁ e hn.symm

private lemma inv (s : ℕ) : Inv s := by
  induction s with
  | zero => exact ⟨fun _ _ _ h ↦ by simp [entry, tab, state] at h,
      fun _ _ _ h ↦ by simp [entry, tab, state] at h,
      fun _ _ _ h ↦ by simp [entry, tab, state] at h,
      fun _ _ _ h ↦ by simp [entry, tab, state] at h,
      fun _ _ _ h ↦ by simp [entry, tab, state] at h⟩
  | succ s ih => exact ih.succ

/-! ### Placing the elements -/

private lemma inner_succ_lt {s : ℕ} (hs : 2 ≤ s) (n : ℕ) :
    (inner (tab (s + 1)) n).1 < s ∧ (inner (tab (s + 1)) n).2 < s := by
  rcases inner_tab_cases (s + 1) n with h | ⟨m, -, h⟩
  · rw [h]
    exact ⟨by omega, by omega⟩
  · have := (inv (s + 1)).lt m (inner (tab (s + 1)) n).1 (inner (tab (s + 1)) n).2 h
    omega

/-- From stage `2` on, `s` is placed next to the left end `l` of the innermost interval, at
`pos l + 2 ^ -(s + 1)`. -/
private lemma num_eq_of_two_le {s : ℕ} (hs : 2 ≤ s) :
    num s = num (inner (tab (s + 1)) s).1 * 2 ^ (s - (inner (tab (s + 1)) s).1) + 1 := by
  rw [num_eq, newNum, ← getD_nums (inner_succ_lt hs s).1]
  simp [show ¬s < 2 by omega]

/-- The left end of the innermost interval after stage `s`, next to which `s` is placed. -/
def leftEnd (s : ℕ) : ℕ := (inner (tab (s + 1)) s).1

private lemma isPlacement : IsPlacement num leftEnd where
  zero := num_zero
  one := num_one
  left_lt hs := (inner_succ_lt hs _).1
  eq hs := num_eq_of_two_le hs

private lemma pos_injective : Function.Injective pos := isPlacement.dpos_injective

/-- From stage `2` on, `s` lies inside the innermost interval of the table after stage `s`. -/
private lemma pos_mem_inner {s : ℕ} (hs : 2 ≤ s) :
    pos (inner (tab (s + 1)) s).1 < pos s ∧ pos s < pos (inner (tab (s + 1)) s).2 :=
  isPlacement.dpos_mem hs (inner_succ_lt hs s).2 ((inv (s + 1)).inner_pos_lt s)

/-- From stage `2` on, `s` lies inside every interval of the table after stage `s`. -/
private lemma pos_mem_entry {s n l r : ℕ} (hs : 2 ≤ s) (h : entry (s + 1) n = some (l, r)) :
    pos l < pos s ∧ pos s < pos r := by
  have hn : n < s := by
    by_contra hn
    rw [entry_succ, ite_eq_right hn] at h
    cases h
  have hmono := (inv (s + 1)).inner_mono (Nat.succ_le_of_lt hn)
  rw [inner_succ, show (tab (s + 1)).getD n none = some (l, r) from h, Option.getD_some] at hmono
  have := pos_mem_inner hs
  exact ⟨hmono.1.trans_lt this.1, this.2.trans_le hmono.2⟩

/-! ### Finite injury -/

/-- If no requirement below `n` acts from stage `t₀` on, then from some stage on requirement `n`
does not act either: it acts at most once more, and its interval stays. -/
private lemma eventually_lt_actAt_of_le {n t₀ : ℕ} (h₀ : ∀ s ≥ t₀, n ≤ actAt s) :
    ∃ t, ∀ s ≥ t, n < actAt s := by
  by_cases h : ∃ s₁ ≥ t₀, actAt s₁ = n ∧ n < s₁
  · obtain ⟨s₁, hs₁, ha, hn⟩ := h
    -- after acting, requirement `n` keeps its interval
    have hdef (k : ℕ) : entry (s₁ + 1 + k) n ≠ none := by
      induction k with
      | zero =>
        rw [← ha, Nat.add_zero, (entry_actAt (ha ▸ hn)).2]
        exact Option.some_ne_none _
      | succ k ih =>
        have hle := h₀ (s₁ + 1 + k) (by omega)
        rcases hle.lt_or_eq with hlt | heq
        · rwa [← Nat.add_assoc, entry_succ_of_lt_actAt hlt]
        · exact absurd (heq ▸ (entry_actAt (by omega)).1) ih
    refine ⟨s₁ + 1, fun s hs ↦ (h₀ s (by omega)).lt_of_ne fun heq ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    exact hdef k (heq ▸ (entry_actAt (by omega)).1)
  · push Not at h
    exact ⟨max t₀ (n + 1), fun s hs ↦ (h₀ s (by omega)).lt_of_ne fun heq ↦
      absurd (by omega) (Nat.not_lt.2 (h s (by omega) heq.symm))⟩

/-- **Finite injury**: from some stage on, no requirement `m ≤ n` acts. -/
private lemma eventually_lt_actAt (n : ℕ) : ∃ t, ∀ s ≥ t, n < actAt s := by
  induction n with
  | zero => exact eventually_lt_actAt_of_le (t₀ := 0) fun _ _ ↦ Nat.zero_le _
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact eventually_lt_actAt_of_le ht

private lemma entry_const {n t : ℕ} (ht : ∀ s ≥ t, n < actAt s) {m s : ℕ} (hm : m ≤ n)
    (hs : t ≤ s) :
    entry s m = entry t m := by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s hs ih => rw [entry_succ_of_lt_actAt (hm.trans_lt (ht s hs)), ih]

private lemma inner_const {n t : ℕ} (ht : ∀ s ≥ t, n < actAt s) {m s : ℕ} (hm : m ≤ n + 1)
    (hs : t ≤ s) :
    inner (tab s) m = inner (tab t) m :=
  inner_congr fun _ hk ↦ entry_const ht (by omega) hs

/-! ### The requirements are met -/

/-- **Every element is small or large**: requirement `2z + 1` keeps all late elements on one side
of `z`. -/
private lemma exists_side (z : ℕ) : ∃ t, (∀ s ≥ t, pos z < pos s) ∨ ∀ s ≥ t, pos s < pos z := by
  obtain ⟨t, ht⟩ := eventually_lt_actAt (2 * z + 1)
  set t₁ := max t (2 * z + 3)
  obtain ⟨⟨l, r⟩, hJ⟩ : ∃ J, entry t₁ (2 * z + 1) = some J := by
    rcases h : entry t₁ (2 * z + 1) with _ | J
    · have hneeds : needs t₁ (tab t₁) (nums t₁) (2 * z + 1) = true := by
        rw [needs, show (tab t₁).getD (2 * z + 1) none = none from h]
        simp [Nat.add_mod]
      exact absurd (actAt_le_of_needs hneeds) (Nat.not_le.2 (ht t₁ (by omega)))
    · exact ⟨J, rfl⟩
  have hside (s : ℕ) (hs : t₁ ≤ s) : pos l < pos s ∧ pos s < pos r :=
    pos_mem_entry (by omega) ((entry_const ht le_rfl (by omega : t ≤ s + 1)).trans
      ((entry_const ht le_rfl (by omega : t ≤ t₁)).symm.trans hJ))
  rcases (inv t₁).odd z l r hJ with h | h
  · exact ⟨t₁, .inl fun s hs ↦ h.trans_lt (hside s hs).1⟩
  · exact ⟨t₁, .inr fun s hs ↦ (hside s hs).2.trans_le h⟩

/-- Once requirement `n` and the stronger ones have stopped acting (from stage `t` on), every late
element lies inside the innermost interval below `n`. -/
private lemma pos_mem_inner_of_lt_actAt {n t : ℕ} (ht : ∀ s ≥ t, n < actAt s) {s : ℕ}
    (hs : max t (n + 2) ≤ s) :
    pos (inner (tab t) n).1 < pos s ∧ pos s < pos (inner (tab t) n).2 := by
  have hmono := (inv (s + 1)).inner_mono (show n ≤ s by omega)
  rw [inner_const ht (by omega) (by omega : t ≤ s + 1)] at hmono
  have := pos_mem_inner (show 2 ≤ s by omega)
  exact ⟨hmono.1.trans_lt this.1, this.2.trans_le hmono.2⟩

/-- Once the requirements up to `2e` have stopped acting (from stage `t` on), two late elements
`u, v` of `W_e` with `u` to the left of `v` give requirement `2e` an interval: otherwise it would
act on them. -/
private lemma exists_entry_even {e t : ℕ} (ht : ∀ s ≥ t, 2 * e < actAt s) {u v ku kv : ℕ}
    (hu : max t (2 * e + 2) ≤ u) (hv : max t (2 * e + 2) ≤ v) (huv : pos u < pos v)
    (hku : enumBy e ku u = true) (hkv : enumBy e kv v = true) :
    ∃ s ≥ max t (2 * e + 2), entry s (2 * e) ≠ none := by
  set s := max (max ku kv) (max u v) + 1
  refine ⟨s, by omega, fun hnone ↦ ?_⟩
  have hus : u < s := by omega
  have hvs : v < s := by omega
  have hIs : inner (tab s) (2 * e) = inner (tab t) (2 * e) := inner_const ht (by omega) (by omega)
  obtain ⟨hI1, hI2⟩ := (inv s).inner_lt (by omega) (2 * e)
  rw [hIs] at hI1 hI2
  have hreq : reqR s (tab s) (nums s) e u v = true := by
    simp only [reqR, Bool.and_eq_true, hIs,
      enumBy_mono (s := s) (by omega) hku, enumBy_mono (s := s) (by omega) hkv,
      posLT_nums hI1 hus, posLT_nums hus hvs, posLT_nums hvs hI2, decide_eq_true_eq]
    exact ⟨⟨⟨⟨trivial, trivial⟩, (pos_mem_inner_of_lt_actAt ht hu).1⟩, huv⟩,
      (pos_mem_inner_of_lt_actAt ht hv).2⟩
  have hneeds : needs s (tab s) (nums s) (2 * e) = true := by
    rw [needs, show (tab s).getD (2 * e) none = none from hnone]
    simp only [Option.isNone_none, Bool.true_and, Bool.or_eq_true, beq_iff_eq,
      List.any_eq_true, List.mem_range, hasR]
    refine .inr ⟨u, hus, v, hvs, ?_⟩
    rwa [show 2 * e / 2 = e by omega]
  exact absurd (actAt_le_of_needs hneeds) (Nat.not_le.2 (ht s (by omega)))

/-- **Every infinite r.e. set has a small and a large element**: requirement `2e` finds `a` and
`b` in `W_e` such that all late numbers lie between them. -/
private lemma exists_small_large {e : ℕ} (hinf : ∀ m, ∃ u, m < u ∧ ∃ k, enumBy e k u = true) :
    ∃ a b, (∃ k, enumBy e k a = true) ∧ (∃ k, enumBy e k b = true) ∧
      ∃ t, ∀ s ≥ t, pos a < pos s ∧ pos s < pos b := by
  obtain ⟨t, ht⟩ := eventually_lt_actAt (2 * e)
  obtain ⟨u, hu, ku, hku⟩ := hinf (max t (2 * e + 2))
  obtain ⟨v, hv, kv, hkv⟩ := hinf u
  obtain ⟨s, hs, hdef⟩ : ∃ s ≥ max t (2 * e + 2), entry s (2 * e) ≠ none := by
    rcases lt_or_gt_of_ne (pos_injective.ne (show u ≠ v by omega)) with h | h
    · exact exists_entry_even ht hu.le (by omega) h hku hkv
    · exact exists_entry_even ht (by omega) hu.le h hkv hku
  obtain ⟨⟨a, b⟩, hab⟩ := Option.ne_none_iff_exists'.1 hdef
  obtain ⟨ha, hb⟩ := (inv s).even e a b hab
  refine ⟨a, b, ha, hb, s, fun s' hs' ↦ pos_mem_entry (n := 2 * e) (by omega) ?_⟩
  rw [entry_const ht le_rfl (by omega : t ≤ s' + 1), ← entry_const ht le_rfl (by omega : t ≤ s),
    hab]

private lemma primrec_num : Primrec num :=
  (Primrec.list_getD 0).comp (Primrec.snd.comp (primrec_state.comp Primrec.succ)) Primrec.id

end Tennenbaum

open Tennenbaum

/-- **Tennenbaum's ordering** of `ℕ`: `x ≤ y` iff the position of `x` is at most that of `y`, where
the positions are given by the priority construction described in the module documentation. -/
def tennenbaumOrder : Set ℕ := posOrder num

/-- Tennenbaum's ordering is computable. -/
theorem tennenbaumOrder_mem_recSets : tennenbaumOrder ∈ recSets :=
  posOrder_mem_recSets primrec_num

/-- Tennenbaum's ordering is a linear ordering of `ℕ`. -/
theorem lo_tennenbaumOrder : LO (𝔐 := REC) tennenbaumOrder := isPlacement.lo_posOrder

/-- Tennenbaum's ordering is stable: every element is small or large. -/
theorem isStableLO_tennenbaumOrder : IsStableLO (𝔐 := REC) tennenbaumOrder := by
  intro z _
  obtain ⟨t, h | h⟩ := exists_side z
  · exact .inl ⟨t, fun y _ hy ↦ pair_mem_posOrder.2 (h y hy.le).le⟩
  · exact .inr ⟨t, fun y _ hy ↦ pair_mem_posOrder.2 (h y hy.le).le⟩

/-- **Every infinite r.e. set has a small and a large element** in Tennenbaum's ordering. -/
theorem exists_isSmall_isLarge {H : Set ℕ} (hH : REPred (· ∈ H)) (hinf : IsInfinite (V := ℕ) H) :
    ∃ a ∈ H, ∃ b ∈ H, IsSmall (𝔐 := REC) tennenbaumOrder a ∧
      IsLarge (𝔐 := REC) tennenbaumOrder b := by
  obtain ⟨e, he⟩ := exists_enumBy_iff hH
  obtain ⟨a, b, ha, hb, t, h⟩ := exists_small_large (e := e) fun m ↦ by
    obtain ⟨u, hu, hmu⟩ := hinf m
    exact ⟨u, hmu, (he u).1 hu⟩
  exact ⟨a, (he a).2 ha, b, (he b).2 hb, ⟨t, fun y _ hy ↦ pair_mem_posOrder.2 (h y hy.le).1.le⟩,
    ⟨t, fun y _ hy ↦ pair_mem_posOrder.2 (h y hy.le).2.le⟩⟩

/-- **`REC` is not a model of `SADS`** ([Hirschfeldt2014], Theorem 9.11 and Exercise 9.12):
Tennenbaum's ordering is a computable stable linear ordering without a computable infinite
ascending or descending sequence. -/
theorem not_sads_rec : ¬SADS REC := by
  intro h
  obtain ⟨H, hH, hinf, -, hmono⟩ := h tennenbaumOrder tennenbaumOrder_mem_recSets
    lo_tennenbaumOrder (fun m ↦ ⟨m + 1, mem_field_posOrder _, Nat.lt_succ_self m⟩)
    isStableLO_tennenbaumOrder
  obtain ⟨a, ha, b, hb, ⟨m, hm⟩, ⟨m', hm'⟩⟩ :=
    exists_isSmall_isLarge (ComputablePred.to_re hH) hinf
  rcases hmono with hasc | hdesc
  · -- `b` is large, but some later element of `H` lies above it
    obtain ⟨y, hy, hlt⟩ := hinf (max m' b)
    have hby := hasc b hb y hy (max_lt_iff.1 hlt).2
    exact hby.2 (lo_tennenbaumOrder.antisymm hby.1
      (hm' y (mem_field_posOrder y) (max_lt_iff.1 hlt).1))
  · -- `a` is small, but some later element of `H` lies below it
    obtain ⟨y, hy, hlt⟩ := hinf (max m a)
    have hya := hdesc a ha y hy (max_lt_iff.1 hlt).2
    exact hya.2 (lo_tennenbaumOrder.antisymm hya.1
      (hm y (mem_field_posOrder y) (max_lt_iff.1 hlt).1))

end Model

end ReverseMath
