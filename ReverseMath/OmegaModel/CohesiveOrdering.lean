module

public import ReverseMath.OmegaModel.DyadicOrdering
public import ReverseMath.Principles.StableOrdering
import Mathlib.Tactic.NormNum

/-!
# `RCA₀` does not prove `CADS`

`CADS` says that every infinite linear ordering is stable on some infinite set
([`Principles.StableOrdering`](##ReverseMath.Principles.StableOrdering)). It fails in `REC`, the
ω-model whose sets are the computable sets: there is a computable linear ordering of `ℕ` that is
stable on no infinite computable set. As `REC` is a model of `RCA₀`, `RCA₀` does not prove `CADS`.
The ordering is due to Lerman ([Hirschfeldt2014], Exercise 9.13). The exercise asks for no
computable suborder of type `ω`, `ω*` or `ω + ω*`; this is equivalent, because up to finitely many
elements these are the order types of the infinite stable orderings. It hints at a finite-injury
construction; the one here uses a tree of strategies and has no injury.

## Main definitions

* `Model.lermanOrder`: Lerman's ordering of `ℕ`. The construction behind it is in the namespace
  `Model.Lerman`.

## Main results

* `Model.lermanOrder_mem_recSets`, `Model.lo_lermanOrder`: Lerman's ordering is a computable
  linear ordering of `ℕ`.
* `Model.not_isStableLO_restrict`: Lerman's ordering is stable on no infinite r.e. set.
* `Model.not_cads_rec`: `REC` is not a model of `CADS`.

## Implementation notes

**What has to be built.** An element of a linear ordering is *small* if it lies below all but
finitely many elements, and *large* if it lies above all but finitely many; the ordering is
*stable* if every element is small or large. So the ordering restricted to a set `W` is not stable
if some element of `W` has infinitely many elements of `W` on each side. Every computable set is
r.e. (recursively enumerable), so it is one of the sets `W₀, W₁, W₂, …` that list all r.e. sets.
It therefore suffices to meet, for every `e`, the requirement

* `R_e`: if `W_e` is infinite, some element of `W_e` has infinitely many elements of `W_e` on each
  side.

**Positions.** As for Tennenbaum's ordering
([`OmegaModel.StableOrdering`](##ReverseMath.OmegaModel.StableOrdering)), at stage `s` the number
`s` gets a dyadic position in `[0, 1]`, and `x ≤ y` iff the position of `x` is at most that of `y`
([`OmegaModel.DyadicOrdering`](##ReverseMath.OmegaModel.DyadicOrdering)). The numbers `0` and `1`
go to the ends `0` and `1`; each later `s` goes into an open interval between the positions of two
earlier numbers, so all that a stage decides is the interval.

**One requirement.** A strategy for `R_e` works inside an interval `I` that receives all new
numbers. It waits for an element `p` of `W_e` inside `I`, its *pivot*, and from then on puts the
new numbers on one side of `p`, at first on the left. Whenever an element of `W_e` appears on that
side, it *switches* to the other side. If `W_e` is infinite, infinitely many of its elements are
new numbers, each placed on the side current at its stage, and each makes the strategy switch once
it is enumerated. So the strategy switches infinitely often, each time because of a new element of
`W_e` on the side it leaves, and `p` gets infinitely many elements of `W_e` on each side.

**All requirements: a tree of strategies.** The same new numbers must serve all requirements, so a
strategy for `R_{e+1}` has to work inside the side of the pivot where the strategy for `R_e`
currently puts them, and that side changes at every switch. Instead of restarting the strategy for
`R_{e+1}` at each switch, the construction keeps a separate one for every interval it may work in.
A *node* `(n, I)` is the strategy for `R_n` working in the interval `I`. It *hands on* the side of
its pivot where the new numbers currently go, and `I` itself while it has no pivot. The nodes form
a tree with root `(0, (0, 1))`; below `(n, I)` are the nodes `(n + 1, J)` for the `J` it hands on.

**One stage.** At stage `s` the construction walks down the tree from the root and visits one node
on each level `n < s`. A visit to `(n, I)` does the following.

* A node without a pivot takes as pivot the least `x < s` that is enumerated into `W_n` by stage
  `s` and lies inside `I`, if there is one.
* A node with a pivot switches sides if some `y < s`, enumerated into `W_n` by stage `s` and placed
  no earlier than the node's last switch, lies on the side where the new numbers go. The condition
  on `y` makes every switch be caused by a new element, not by one that caused an earlier switch.
* The walk goes on to `(n + 1, J)`, where `J` is the interval the node hands on after the visit.

The intervals of the walk are nested, and `s` is placed just to the right of the left end of the
interval reached at level `s`, so it lies inside all of them. A node changes its memory only when
visited and never gives up its pivot, so no strategy is ever injured.

**Why it works.** As a node keeps its pivot, it hands on at most three intervals: `I` and the two
sides of the pivot. By induction on `n`, only finitely many nodes of level `n` are ever visited.
Let `W_e` be infinite. Every stage `y > e` visits a node of level `e`, so by the pigeonhole
principle some node `(e, J)` is visited at infinitely many stages `y` that are elements of `W_e`.
Each such `y ≥ 2` is placed inside `J`, so once one of them is enumerated, the next visit finds a
possible pivot, and from then on the node has a pivot `p` in `W_e`. It switches infinitely often:
otherwise all numbers placed at its later visits go to one side of `p`, and any of them in `W_e`
makes it switch once enumerated. The sides alternate, and each switch is caused by an element of
`W_e` on the side being left, placed no earlier than the previous switch; so `p` has infinitely
many elements of `W_e` on each side.

**In Lean.** The memory of the construction (`Model.Lerman.Mem`) records, for the nodes visited so
far, the pivot, the side where the new numbers go, and the stage of the last switch. The state
after `s` stages (`Model.Lerman.state`) is the memory together with the numerators of the
positions of `0, …, s - 1`; it is computed by primitive recursion
([`Model.stages`](##ReverseMath.Model.stages)), so the positions are computable.
`Model.Lerman.Inv` records that each pivot lies inside the interval of its node and is in `W_n`
for the level `n` of its node.

## See also

* [`OmegaModel.StableOrdering`](##ReverseMath.OmegaModel.StableOrdering): `RCA₀ ⊬ SADS`.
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

namespace Lerman

/-- What a node with a pivot remembers: the pivot, whether the new numbers currently go to its
right, and the stage of the last switch (at first, the stage at which it took the pivot). -/
abbrev Data := ℕ × Bool × ℕ

/-- The memory of the construction: entries `((n, l, r), o)` for the nodes `(n, (l, r))` visited
so far, where `o` is what the node remembers (`none` if it has no pivot). A node may have several
entries; the first one is current. -/
abbrev Mem := List ((ℕ × ℕ × ℕ) × Option Data)

/-- What node `(n, I)` currently remembers: `none` if it has no pivot or was never visited. -/
def data (M : Mem) (n : ℕ) (I : ℕ × ℕ) : Option Data := (M.lookup (n, I)).getD none

/-- At stage `s`, `x` is a possible pivot for node `(n, I)`: `x` is enumerated into `W_n` by stage
`s` and lies strictly inside `I`. The list `N` holds the numerators of the positions of
`0, …, s - 1`. -/
def isCand (s : ℕ) (N : List ℕ) (n : ℕ) (I : ℕ × ℕ) (x : ℕ) : Bool :=
  enumBy n s x && posLT N I.1 x && posLT N x I.2

/-- At stage `s`, `y` makes a node of level `n` that remembers `d` switch sides: `y` is enumerated
into `W_n` by stage `s`, was placed no earlier than the last switch, and lies on the side of the
pivot where the new numbers go. -/
def isWit (s : ℕ) (N : List ℕ) (n : ℕ) (d : Data) (y : ℕ) : Bool :=
  decide (d.2.2 ≤ y) && enumBy n s y && bif d.2.1 then posLT N d.1 y else posLT N y d.1

/-- What node `(n, I)` remembers after a visit at stage `s`, given what it remembered before. A
node without a pivot takes the least possible pivot below `s`, if any, and sends the new numbers to
its left; a node with a pivot switches sides if some `y < s` makes it switch. -/
def newData (s : ℕ) (N : List ℕ) (n : ℕ) (I : ℕ × ℕ) : Option Data → Option Data
  | none =>
    bif decide ((List.range s).findIdx (isCand s N n I) < s) then
      some ((List.range s).findIdx (isCand s N n I), false, s)
    else none
  | some d => bif (List.range s).any (isWit s N n d) then some (d.1, !d.2.1, s) else some d

/-- The interval that a node with interval `I` hands on, given what it remembers: the side of the
pivot where the new numbers go, and `I` itself if there is no pivot. -/
def child (I : ℕ × ℕ) : Option Data → ℕ × ℕ
  | none => I
  | some d => bif d.2.1 then (d.1, I.2) else (I.1, d.1)

/-- What node `(n, I)` remembers after a visit at stage `s`, given the memory `M` before the
stage. -/
def visit (s : ℕ) (N : List ℕ) (M : Mem) (n : ℕ) (I : ℕ × ℕ) : Option Data :=
  newData s N n I (data M n I)

/-- The interval of the node of level `n` visited at stage `s`. The walk starts at `(0, 1)` and goes
on to the interval that each node hands on after its visit. -/
def intv (s : ℕ) (N : List ℕ) (M : Mem) (n : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ × ℕ) (0, 1) (fun n I ↦ child I (visit s N M n I)) n

/-- The memory after stage `s`: the nodes visited at the levels below `s` get new entries in
front. -/
def newMem (s : ℕ) (N : List ℕ) (M : Mem) : Mem :=
  (List.range s).map (fun n ↦ ((n, intv s N M n), visit s N M n (intv s N M n))) ++ M

/-- The numerator of the position of `s`: `0` and `1` go to the positions `0` and `1`, and each
later `s` just to the right of the left end of the interval that the walk reaches at level `s`. -/
def newNum (s : ℕ) (N : List ℕ) (M : Mem) : ℕ :=
  bif decide (s < 2) then 4 * s else N.getD (intv s N M s).1 0 * 2 ^ (s - (intv s N M s).1) + 1

/-- One stage of the construction: update the memory and place `s`. -/
def step (s : ℕ) (M : Mem) (N : List ℕ) : Mem × ℕ := (newMem s N M, newNum s N M)

/-! ### The construction is primitive recursive -/

section Primrec

open Primrec

/-! Each function of the construction is assembled from Mathlib's closure properties of the
primitive recursive functions (`Primrec.list_range`, `Primrec.list_findIdx`, `Primrec.listLookup`,
`Primrec.option_casesOn`, `Primrec.nat_rec`, …), following its definition term by term. -/

private lemma primrec_data : Primrec fun x : Mem × ℕ × (ℕ × ℕ) ↦ data x.1 x.2.1 x.2.2 :=
  option_getD.comp (listLookup.comp (pair (fst.comp snd) (snd.comp snd)) fst) (const none)

/-- The parameters of a node at a stage: the stage, the numerators and the node. -/
private abbrev Par := ℕ × List ℕ × ℕ × (ℕ × ℕ)

private lemma primrec_isCand :
    Primrec fun x : Par × ℕ ↦ isCand x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  have hN : Primrec fun x : Par × ℕ ↦ x.1.2.1 := fst.comp (snd.comp fst)
  have hI : Primrec fun x : Par × ℕ ↦ x.1.2.2.2 := snd.comp (snd.comp (snd.comp fst))
  unfold isCand
  exact Primrec.and.comp (Primrec.and.comp
    (primrec_enumBy.comp (pair (fst.comp (snd.comp (snd.comp fst))) (pair (fst.comp fst) snd)))
    (primrec_posLT.comp (pair hN (pair (fst.comp hI) snd))))
    (primrec_posLT.comp (pair hN (pair snd (snd.comp hI))))

private lemma primrec_isWit :
    Primrec fun x : (ℕ × List ℕ × ℕ × Data) × ℕ ↦
      isWit x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  have hN : Primrec fun x : (ℕ × List ℕ × ℕ × Data) × ℕ ↦ x.1.2.1 := fst.comp (snd.comp fst)
  have hd : Primrec fun x : (ℕ × List ℕ × ℕ × Data) × ℕ ↦ x.1.2.2.2 :=
    snd.comp (snd.comp (snd.comp fst))
  unfold isWit
  exact Primrec.and.comp (Primrec.and.comp
    (nat_le.comp (snd.comp (snd.comp hd)) snd).decide
    (primrec_enumBy.comp (pair (fst.comp (snd.comp (snd.comp fst))) (pair (fst.comp fst) snd))))
    (cond (fst.comp (snd.comp hd)) (primrec_posLT.comp (pair hN (pair (fst.comp hd) snd)))
      (primrec_posLT.comp (pair hN (pair snd (fst.comp hd)))))

private lemma primrec_newData :
    Primrec fun x : Par × Option Data ↦ newData x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  have hs : Primrec fun x : Par × Option Data ↦ x.1.1 := fst.comp fst
  have hx : Primrec fun x : Par × Option Data ↦
      (List.range x.1.1).findIdx (isCand x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) :=
    list_findIdx (list_range.comp hs) (primrec_isCand.comp (pair (fst.comp fst) snd)).to₂
  have hnone : Primrec fun x : Par × Option Data ↦
      (bif decide ((List.range x.1.1).findIdx (isCand x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) < x.1.1)
        then some ((List.range x.1.1).findIdx (isCand x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2), false,
          x.1.1)
        else (none : Option Data)) :=
    cond (nat_lt.comp hx hs).decide (option_some.comp (pair hx (pair (const false) hs)))
      (const none)
  have hsome : Primrec₂ fun (x : Par × Option Data) (d : Data) ↦
      (bif (List.range x.1.1).any (isWit x.1.1 x.1.2.1 x.1.2.2.1 d) then
        some (d.1, !d.2.1, x.1.1) else some d) := by
    have hw : Primrec fun p : (Par × Option Data) × Data ↦
        (List.range p.1.1.1).any (isWit p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.2) :=
      list_any (list_range.comp (fst.comp (fst.comp fst)))
        (primrec_isWit.comp (pair (pair (fst.comp (fst.comp (fst.comp fst)))
          (pair (fst.comp (snd.comp (fst.comp (fst.comp fst))))
            (pair (fst.comp (snd.comp (snd.comp (fst.comp (fst.comp fst))))) (snd.comp fst))))
          snd)).to₂
    exact cond hw (option_some.comp (pair (fst.comp snd)
      (pair (Primrec.not.comp (fst.comp (snd.comp snd))) (fst.comp (fst.comp fst)))))
      (option_some.comp snd)
  exact (option_casesOn snd hnone hsome).of_eq fun x ↦ by
    rcases x with ⟨p, _ | d⟩ <;> rfl

private lemma primrec_child : Primrec fun x : (ℕ × ℕ) × Option Data ↦ child x.1 x.2 := by
  have hsome : Primrec₂ fun (x : (ℕ × ℕ) × Option Data) (d : Data) ↦
      (bif d.2.1 then (d.1, x.1.2) else (x.1.1, d.1)) :=
    cond (fst.comp (snd.comp snd)) (pair (fst.comp snd) (snd.comp (fst.comp fst)))
      (pair (fst.comp (fst.comp fst)) (fst.comp snd))
  exact (option_casesOn snd fst hsome).of_eq fun x ↦ by
    rcases x with ⟨I, _ | d⟩ <;> rfl

/-- The context of a stage: the stage, the numerators and the memory. -/
private abbrev Ctx := ℕ × List ℕ × Mem

private lemma primrec_visit :
    Primrec fun x : Ctx × ℕ × (ℕ × ℕ) ↦ visit x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 :=
  primrec_newData.comp (pair (pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) snd))
    (primrec_data.comp (pair (snd.comp (snd.comp fst)) snd)))

private lemma primrec_intv : Primrec₂ fun (c : Ctx) (n : ℕ) ↦ intv c.1 c.2.1 c.2.2 n :=
  nat_rec (const (0, 1)) (primrec_child.comp (pair (snd.comp snd)
    (primrec_visit.comp (pair fst (pair (fst.comp snd) (snd.comp snd)))))).to₂

private lemma primrec_newMem : Primrec fun c : Ctx ↦ newMem c.1 c.2.1 c.2.2 := by
  have hI : Primrec fun x : Ctx × ℕ ↦ intv x.1.1 x.1.2.1 x.1.2.2 x.2 :=
    primrec_intv.comp fst snd
  unfold newMem
  exact list_append.comp (list_map (list_range.comp fst)
    (pair (pair snd hI) (primrec_visit.comp (pair fst (pair snd hI)))).to₂) (snd.comp snd)

private lemma primrec_newNum : Primrec fun c : Ctx ↦ newNum c.1 c.2.1 c.2.2 := by
  have hl : Primrec fun c : Ctx ↦ (intv c.1 c.2.1 c.2.2 c.1).1 :=
    fst.comp (primrec_intv.comp Primrec.id fst)
  unfold newNum
  exact cond (nat_lt.comp fst (const 2)).decide (nat_mul.comp (const 4) fst)
    (succ.comp (nat_mul.comp ((list_getD 0).comp (fst.comp snd) hl)
      (primrec_pow.comp (const 2) (nat_sub.comp fst hl))))

private lemma primrec_step : Primrec fun p : ℕ × Mem × List ℕ ↦ step p.1 p.2.1 p.2.2 := by
  have hc : Primrec fun p : ℕ × Mem × List ℕ ↦ ((p.1, p.2.2, p.2.1) : Ctx) :=
    pair fst (pair (snd.comp snd) (fst.comp snd))
  exact pair (primrec_newMem.comp hc) (primrec_newNum.comp hc)

end Primrec

/-! ### The state after `s` stages -/

/-- The memory and the numerators of the positions of `0, …, s - 1` after `s` stages. -/
def state (s : ℕ) : Mem × List ℕ := stages [] step s

/-- The memory after `s` stages. -/
def mem (s : ℕ) : Mem := (state s).1

/-- The numerators of the positions of `0, …, s - 1`. -/
def nums (s : ℕ) : List ℕ := (state s).2

/-- The numerator of the position of `x`, fixed at stage `x`. -/
def num : ℕ → ℕ := stagesNum [] step

/-- The position of `x`, a dyadic rational in `[0, 1]`. -/
abbrev pos (x : ℕ) : ℚ := dpos num x

/-- The interval of the node of level `n` on the walk at stage `s`. -/
def cur (s n : ℕ) : ℕ × ℕ := intv s (nums s) (mem s) n

/-- What the node of level `n` on the walk at stage `s` remembers after the visit. -/
def dNew (s n : ℕ) : Option Data := visit s (nums s) (mem s) n (cur s n)

private lemma mem_succ (s : ℕ) : mem (s + 1) = newMem s (nums s) (mem s) := rfl

private lemma num_eq (s : ℕ) : num s = newNum s (nums s) (mem s) := rfl

private lemma cur_zero (s : ℕ) : cur s 0 = (0, 1) := rfl

private lemma cur_succ (s n : ℕ) : cur s (n + 1) = child (cur s n) (dNew s n) := rfl

private lemma posLT_nums {x y s : ℕ} (hx : x < s) (hy : y < s) :
    posLT (nums s) x y = decide (pos x < pos y) :=
  posLT_stages hx hy

private lemma num_zero : num 0 = 0 := by simp [num_eq, newNum]

private lemma num_one : num 1 = 4 := by simp [num_eq, newNum]

private lemma pos_zero : pos 0 = 0 := by simp [dpos, num_zero]

private lemma pos_one : pos 1 = 1 := by
  simp only [dpos, num_one]
  norm_num

/-- Looking up a node in the list of the nodes visited at one stage. -/
private lemma lookup_map_range (f : ℕ → ℕ × ℕ) (g : ℕ → Option Data) (s m : ℕ) (J : ℕ × ℕ) :
    ((List.range s).map fun n ↦ ((n, f n), g n)).lookup (m, J) =
      if m < s ∧ J = f m then some (g m) else none := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.map_append, List.lookup_append, ih]
    simp only [List.map_cons, List.map_nil, List.lookup_cons, List.lookup_nil]
    by_cases hm : m = s
    · subst hm
      by_cases hJ : J = f m
      · simp [hJ]
      · have : ((m, J) == (m, f m)) = false := by simp [hJ]
        simp [hJ, this]
    · have : ((m, J) == (s, f s)) = false := by simp [hm]
      rw [this]
      have hiff : (m < s + 1 ∧ J = f m) ↔ (m < s ∧ J = f m) :=
        ⟨fun h ↦ ⟨by omega, h.2⟩, fun h ↦ ⟨by omega, h.2⟩⟩
      simp only [hiff]
      split <;> rfl

/-- The memory after stage `s` differs from that before only at the nodes visited at levels below
`s`. -/
private lemma data_succ (s m : ℕ) (J : ℕ × ℕ) :
    data (mem (s + 1)) m J = if m < s ∧ J = cur s m then dNew s m else data (mem s) m J := by
  rw [data, mem_succ, newMem, List.lookup_append, lookup_map_range]
  change ((if m < s ∧ J = cur s m then some (dNew s m) else none).or _).getD none = _
  split_ifs <;> rfl

private lemma data_zero (m : ℕ) (J : ℕ × ℕ) : data (mem 0) m J = none := rfl

private lemma dNew_eq (s n : ℕ) :
    dNew s n = newData s (nums s) n (cur s n) (data (mem s) n (cur s n)) :=
  rfl


private lemma getD_nums {x s : ℕ} (h : x < s) : (nums s).getD x 0 = num x := getD_stages h

/-! ### The invariant -/

/-- The invariant of the construction after `s` stages: every pivot lies inside the interval of
its node, is in `W_n` for the level `n` of its node, and was placed before stage `s`; every last
switch was before stage `s`. -/
structure Inv (s : ℕ) : Prop where
  /-- The pivot lies inside the interval of its node. -/
  pivot : ∀ n J d, data (mem s) n J = some d → pos J.1 < pos d.1 ∧ pos d.1 < pos J.2
  /-- The pivot and the last switch are older than stage `s`. -/
  lt : ∀ n J d, data (mem s) n J = some d → d.1 < s ∧ d.2.2 < s
  /-- The pivot of a node of level `n` is in `W_n`. -/
  enum : ∀ n J d, data (mem s) n J = some d → ∃ k, enumBy n k d.1 = true

/-- What a visit at stage `s` leaves in the memory, if the interval has ends placed before `s`: the
pivot lies inside the interval, is in `W_n` and was placed before `s`, and the last switch was at
stage `s` at the latest. -/
private lemma dNew_spec_of_lt {s n : ℕ} (hI : Inv s) (h₁ : (cur s n).1 < s) (h₂ : (cur s n).2 < s)
    {d : Data} (h : dNew s n = some d) :
    pos (cur s n).1 < pos d.1 ∧ pos d.1 < pos (cur s n).2 ∧ d.1 < s ∧ d.2.2 ≤ s ∧
      ∃ k, enumBy n k d.1 = true := by
  rw [dNew_eq] at h
  rcases hd : data (mem s) n (cur s n) with _ | d₀
  · rw [hd, newData] at h
    by_cases hx : (List.range s).findIdx (isCand s (nums s) n (cur s n)) < s
    · simp only [hx, decide_true, Bool.cond_true, Option.some.injEq] at h
      subst h
      have hc := findIdx_range_spec hx
      simp only [isCand, Bool.and_eq_true, posLT_nums h₁ hx, posLT_nums hx h₂,
        decide_eq_true_eq] at hc
      exact ⟨hc.1.2, hc.2, hx, le_rfl, s, hc.1.1⟩
    · simp [hx] at h
  · rw [hd, newData] at h
    obtain ⟨hp₁, hp₂⟩ := hI.pivot n _ d₀ hd
    obtain ⟨hlt₁, hlt₂⟩ := hI.lt n _ d₀ hd
    have hk := hI.enum n _ d₀ hd
    cases hw : (List.range s).any (isWit s (nums s) n d₀) <;>
      simp only [hw, Bool.cond_true, Bool.cond_false, Option.some.injEq] at h <;> subst h
    · exact ⟨hp₁, hp₂, hlt₁, hlt₂.le, hk⟩
    · exact ⟨hp₁, hp₂, hlt₁, le_rfl, hk⟩

/-- From stage `2` on, the intervals of the walk have ends placed before the stage, and the left
end lies to the left of the right end. -/
private lemma cur_spec {s : ℕ} (hs : 2 ≤ s) (hI : Inv s) (n : ℕ) :
    (cur s n).1 < s ∧ (cur s n).2 < s ∧ pos (cur s n).1 < pos (cur s n).2 := by
  induction n with
  | zero =>
    rw [cur_zero, pos_zero, pos_one]
    exact ⟨by omega, by omega, one_pos⟩
  | succ n ih =>
    rw [cur_succ]
    rcases hd : dNew s n with _ | d
    · exact ih
    · obtain ⟨hp₁, hp₂, hlt, -⟩ := dNew_spec_of_lt hI ih.1 ih.2.1 hd
      cases hb : d.2.1
      · simp only [child, hb, Bool.cond_false]
        exact ⟨ih.1, hlt, hp₁⟩
      · simp only [child, hb, Bool.cond_true]
        exact ⟨hlt, ih.2.1, hp₂⟩

/-- What a visit at stage `s ≥ 2` leaves in the memory. -/
private lemma dNew_spec {s n : ℕ} (hs : 2 ≤ s) (hI : Inv s) {d : Data} (h : dNew s n = some d) :
    pos (cur s n).1 < pos d.1 ∧ pos d.1 < pos (cur s n).2 ∧ d.1 < s ∧ d.2.2 ≤ s ∧
      ∃ k, enumBy n k d.1 = true :=
  dNew_spec_of_lt hI (cur_spec hs hI n).1 (cur_spec hs hI n).2.1 h

/-- At stage `1` the only node visited remembers nothing: `0` is no pivot inside `(0, 1)`. -/
private lemma dNew_one : dNew 1 0 = none := by
  rw [dNew_eq, cur_zero, data_succ, data_zero]
  simp [newData, isCand, posLT]

/-- A node remembers something new after stage `s` only if it was visited at stage `s ≥ 2`. -/
private lemma data_succ_eq_some {s n : ℕ} {J : ℕ × ℕ} {d : Data}
    (h : data (mem (s + 1)) n J = some d) :
    data (mem s) n J = some d ∨ 2 ≤ s ∧ n < s ∧ J = cur s n ∧ dNew s n = some d := by
  rw [data_succ] at h
  split_ifs at h with hv
  · rcases lt_or_ge s 2 with hs | hs
    · obtain rfl : s = 1 := by omega
      obtain rfl : n = 0 := by omega
      rw [dNew_one] at h
      cases h
    · exact .inr ⟨hs, hv.1, hv.2, h⟩
  · exact .inl h

/-- The invariant is preserved by each stage. -/
private lemma Inv.succ {s : ℕ} (hI : Inv s) : Inv (s + 1) where
  pivot n J d h := by
    rcases data_succ_eq_some h with h | ⟨hs, -, rfl, h'⟩
    · exact hI.pivot n J d h
    · exact ⟨(dNew_spec hs hI h').1, (dNew_spec hs hI h').2.1⟩
  lt n J d h := by
    rcases data_succ_eq_some h with h | ⟨hs, -, rfl, h'⟩
    · have := hI.lt n J d h
      omega
    · have := dNew_spec hs hI h'
      omega
  enum n J d h := by
    rcases data_succ_eq_some h with h | ⟨hs, -, rfl, h'⟩
    · exact hI.enum n J d h
    · exact (dNew_spec hs hI h').2.2.2.2

private lemma inv (s : ℕ) : Inv s := by
  induction s with
  | zero => exact ⟨fun _ _ _ h ↦ by simp [data_zero] at h, fun _ _ _ h ↦ by simp [data_zero] at h,
      fun _ _ _ h ↦ by simp [data_zero] at h⟩
  | succ s ih => exact ih.succ

/-! ### Placing the numbers -/

/-- The left end of the interval of the node of level `s` visited at stage `s`, next to which `s` is
placed. -/
def leftEnd (s : ℕ) : ℕ := (cur s s).1

private lemma isPlacement : IsPlacement num leftEnd where
  zero := num_zero
  one := num_one
  left_lt hs := (cur_spec hs (inv _) _).1
  eq {s} hs := by
    have hl : leftEnd s < s := (cur_spec hs (inv _) s).1
    change (bif decide (s < 2) then 4 * s
      else (nums s).getD (leftEnd s) 0 * 2 ^ (s - leftEnd s) + 1) = _
    rw [getD_nums hl]
    simp [show ¬s < 2 by omega]

private lemma pos_injective : Function.Injective pos := isPlacement.dpos_injective

/-- The intervals of the walk at one stage are nested. -/
private lemma cur_mono {s m n : ℕ} (hs : 2 ≤ s) (h : m ≤ n) :
    pos (cur s m).1 ≤ pos (cur s n).1 ∧ pos (cur s n).2 ≤ pos (cur s m).2 := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ n _ ih =>
    rw [cur_succ]
    rcases hd : dNew s n with _ | d
    · exact ih
    · obtain ⟨hp₁, hp₂, -⟩ := dNew_spec hs (inv s) hd
      cases hb : d.2.1
      · simp only [child, hb, Bool.cond_false]
        exact ⟨ih.1, hp₂.le.trans ih.2⟩
      · simp only [child, hb, Bool.cond_true]
        exact ⟨ih.1.trans hp₁.le, ih.2⟩

/-- From stage `2` on, `s` lies inside the intervals of the walk at stage `s` up to level `s`. -/
private lemma pos_mem_cur {s n : ℕ} (hs : 2 ≤ s) (hn : n ≤ s) :
    pos (cur s n).1 < pos s ∧ pos s < pos (cur s n).2 := by
  have hc := cur_spec hs (inv s) s
  have h := isPlacement.dpos_mem hs hc.2.1 hc.2.2
  have hmono := cur_mono hs hn
  exact ⟨hmono.1.trans_lt h.1, h.2.trans_le hmono.2⟩

/-! ### The memory of one node -/

/-- Node `(e, J)` is visited at stage `s`. -/
private def Visits (s e : ℕ) (J : ℕ × ℕ) : Prop := e < s ∧ cur s e = J

/-- Node `(e, J)`, remembering `d`, is visited at stage `s` and switches sides. -/
private def Switches (s e : ℕ) (J : ℕ × ℕ) (d : Data) : Prop :=
  Visits s e J ∧ data (mem s) e J = some d ∧ (List.range s).any (isWit s (nums s) e d) = true

open Classical in
/-- A visit leaves a node's memory unchanged unless it switches sides. -/
private lemma data_succ_of_some {s e : ℕ} {J : ℕ × ℕ} {d : Data} (h : data (mem s) e J = some d) :
    data (mem (s + 1)) e J = if Switches s e J d then some (d.1, !d.2.1, s) else some d := by
  rw [data_succ]
  by_cases hv : e < s ∧ J = cur s e
  · rw [ite_eq_left hv, dNew_eq, ← hv.2, h, newData]
    have hv' : Visits s e J := ⟨hv.1, hv.2.symm⟩
    cases hw : (List.range s).any (isWit s (nums s) e d)
    · rw [ite_eq_right fun hsw ↦ by simp [hsw.2.2] at hw]
      rfl
    · rw [ite_eq_left ⟨hv', h, hw⟩]
      rfl
  · rw [ite_eq_right hv, h, ite_eq_right fun hsw ↦ hv ⟨hsw.1.1, hsw.1.2.symm⟩]

/-- What a node remembers after it switches sides. -/
private lemma data_succ_of_switches {s e : ℕ} {J : ℕ × ℕ} {d : Data} (h : Switches s e J d) :
    data (mem (s + 1)) e J = some (d.1, !d.2.1, s) := by
  rw [data_succ_of_some h.2.1, ite_eq_left h]

/-- Once a node has a pivot, it keeps it, and the stage of its last switch only grows. -/
private lemma data_persist {t u e : ℕ} {J : ℕ × ℕ} {d : Data} (h : data (mem t) e J = some d)
    (htu : t ≤ u) : ∃ d', data (mem u) e J = some d' ∧ d'.1 = d.1 ∧ d.2.2 ≤ d'.2.2 := by
  induction u, htu using Nat.le_induction with
  | base => exact ⟨d, h, rfl, le_rfl⟩
  | succ u _ ih =>
    obtain ⟨d', hd', h₁, h₂⟩ := ih
    rw [data_succ_of_some hd']
    split_ifs
    · exact ⟨_, rfl, h₁, h₂.trans ((inv u).lt e J d' hd').2.le⟩
    · exact ⟨d', rfl, h₁, h₂⟩

/-- A node that does not switch sides keeps its memory. -/
private lemma data_const {t u e : ℕ} {J : ℕ × ℕ} {d : Data} (h : data (mem t) e J = some d)
    (htu : t ≤ u) (hno : ∀ s, t ≤ s → s < u → ¬Switches s e J d) : data (mem u) e J = some d := by
  induction u, htu using Nat.le_induction with
  | base => exact h
  | succ u htu ih =>
    have hu := ih fun s hs hsu ↦ hno s hs (by omega)
    rw [data_succ_of_some hu, ite_eq_right (hno u htu (by omega))]

/-- A visit to a node with a pivot keeps the pivot. -/
private lemma dNew_fst {s e : ℕ} {J : ℕ × ℕ} {d₀ d : Data} (hv : Visits s e J)
    (h₀ : data (mem s) e J = some d₀) (h : dNew s e = some d) : d.1 = d₀.1 := by
  rw [dNew_eq, hv.2, h₀, newData] at h
  cases hw : (List.range s).any (isWit s (nums s) e d₀) <;>
    simp only [hw, Bool.cond_true, Bool.cond_false, Option.some.injEq] at h <;> rw [← h]

/-- A visit stores its result in the memory. -/
private lemma data_succ_of_visits {s e : ℕ} {J : ℕ × ℕ} (hv : Visits s e J) :
    data (mem (s + 1)) e J = dNew s e := by
  rw [data_succ, ite_eq_left ⟨hv.1, hv.2.symm⟩]

/-! ### Finitely many nodes on each level -/

/-- The pivots that node `(e, J)` ever has. -/
private def pivots (e : ℕ) (J : ℕ × ℕ) : Set ℕ :=
  {p | ∃ s d, Visits s e J ∧ dNew s e = some d ∧ d.1 = p}

/-- A node has at most one pivot. -/
private lemma pivots_subsingleton (e : ℕ) (J : ℕ × ℕ) : (pivots e J).Subsingleton := by
  have key {s₁ s₂ : ℕ} {d₁ d₂ : Data} (h : s₁ < s₂) (hv₁ : Visits s₁ e J) (hv₂ : Visits s₂ e J)
      (h₁ : dNew s₁ e = some d₁) (h₂ : dNew s₂ e = some d₂) : d₂.1 = d₁.1 := by
    have hd₁ : data (mem (s₁ + 1)) e J = some d₁ := (data_succ_of_visits hv₁).trans h₁
    obtain ⟨d', hd', hfst, -⟩ := data_persist hd₁ (Nat.succ_le_of_lt h)
    exact (dNew_fst hv₂ hd' h₂).trans hfst
  rintro _ ⟨s₁, d₁, hv₁, h₁, rfl⟩ _ ⟨s₂, d₂, hv₂, h₂, rfl⟩
  rcases lt_trichotomy s₁ s₂ with h | rfl | h
  · exact (key h hv₁ hv₂ h₁ h₂).symm
  · rw [h₁, Option.some.injEq] at h₂
    rw [h₂]
  · exact key h hv₂ hv₁ h₂ h₁

/-- Only finitely many nodes of level `e` are ever visited. By induction on `e`: a node has at most
one pivot, so its children have at most three intervals: its own and the two sides of the
pivot. -/
private lemma finite_cur (e : ℕ) : {J | ∃ s, e ≤ s ∧ cur s e = J}.Finite := by
  induction e with
  | zero =>
    refine (Set.finite_singleton ((0, 1) : ℕ × ℕ)).subset ?_
    rintro _ ⟨s, -, rfl⟩
    rfl
  | succ e ih =>
    refine (ih.biUnion fun J _ ↦ ((Set.finite_singleton J).union
      ((pivots_subsingleton e J).finite.image fun p ↦ (p, J.2))).union
      ((pivots_subsingleton e J).finite.image fun p ↦ (J.1, p))).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    refine Set.mem_iUnion₂.2 ⟨cur s e, ⟨s, by omega, rfl⟩, ?_⟩
    rw [cur_succ]
    rcases hd : dNew s e with _ | d
    · exact .inl (.inl rfl)
    · have hp : d.1 ∈ pivots e (cur s e) := ⟨s, d, ⟨by omega, rfl⟩, hd, rfl⟩
      cases hb : d.2.1
      · simp only [child, hb, Bool.cond_false]
        exact .inr ⟨d.1, hp, rfl⟩
      · simp only [child, hb, Bool.cond_true]
        exact .inl (.inr ⟨d.1, hp, rfl⟩)

/-- **Pigeonhole**: some node of level `e` is visited at infinitely many stages in an infinite set
`W`. -/
private lemma exists_infinite_visits (e : ℕ) {W : Set ℕ} (hW : W.Infinite) :
    ∃ J, {y | y ∈ W ∧ Visits y e J}.Infinite := by
  by_contra h
  push Not at h
  have hfin : {y | y ∈ W ∧ e < y}.Finite := by
    refine ((finite_cur e).biUnion fun J _ ↦ h J).subset ?_
    rintro y ⟨hy, hey⟩
    exact Set.mem_iUnion₂.2 ⟨cur y e, ⟨y, hey.le, rfl⟩, hy, hey, rfl⟩
  refine hW ((hfin.union (Set.finite_Iic e)).subset fun y hy ↦ ?_)
  by_cases hey : e < y
  · exact .inl ⟨hy, hey⟩
  · exact .inr (Set.mem_Iic.2 (by omega))

/-! ### The requirements are met -/

section Requirement

variable {e : ℕ} {J : ℕ × ℕ}

/-- From stage `2` on, a number placed at a visit to `(e, J)` lies inside `J`. -/
private lemma pos_mem_of_visits {y : ℕ} (hy : 2 ≤ y) (hv : Visits y e J) :
    pos J.1 < pos y ∧ pos y < pos J.2 := by
  rw [← hv.2]
  exact pos_mem_cur hy hv.1.le

/-- A node visited at infinitely many stages that are elements of `W_e` gets a pivot: one of these
stages, once enumerated into `W_e`, is a possible pivot at a later visit. -/
private lemma exists_data
    (hY : {y | y ∈ {y | ∃ k, enumBy e k y = true} ∧ Visits y e J}.Infinite) :
    ∃ t d, data (mem t) e J = some d := by
  obtain ⟨y, ⟨⟨k, hk⟩, hvy⟩, hy⟩ := hY.exists_gt 1
  obtain ⟨y', ⟨-, hvy'⟩, hy'⟩ := hY.exists_gt (max y k)
  rcases hd : data (mem y') e J with _ | d
  · have hc := cur_spec (by omega : 2 ≤ y') (inv y') e
    rw [hvy'.2] at hc
    have hpos := pos_mem_of_visits (by omega) hvy
    have hcand : isCand y' (nums y') e J y = true := by
      simp only [isCand, Bool.and_eq_true, enumBy_mono (s := y') (by omega) hk,
        posLT_nums hc.1 (by omega : y < y'), posLT_nums (by omega : y < y') hc.2.1,
        decide_eq_true_eq]
      exact ⟨⟨trivial, hpos.1⟩, hpos.2⟩
    have hx : (List.range y').findIdx (isCand y' (nums y') e J) < y' :=
      findIdx_range_lt_of (by omega) hcand
    refine ⟨y' + 1, ((List.range y').findIdx (isCand y' (nums y') e J), false, y'), ?_⟩
    rw [data_succ_of_visits hvy', dNew_eq, hvy'.2, hd, newData]
    simp [hx]
  · exact ⟨y', d, hd⟩

/-- **A node with a pivot switches sides infinitely often.** If it stopped, all later numbers
would go to one side of the pivot; a later element `y` of `W_e` placed at a visit would then make
it switch at the next visit after `y` is enumerated. -/
private lemma exists_switches
    (hY : {y | y ∈ {y | ∃ k, enumBy e k y = true} ∧ Visits y e J}.Infinite) {t₀ : ℕ} {d₀ : Data}
    (hd₀ : data (mem t₀) e J = some d₀) (t : ℕ) : ∃ s ≥ t, ∃ d, Switches s e J d := by
  by_contra hno
  push Not at hno
  obtain ⟨d, hd, -⟩ := data_persist hd₀ (le_max_right t t₀)
  have hconst (u : ℕ) (hu : max t t₀ ≤ u) : data (mem u) e J = some d :=
    data_const hd hu fun s hs _ ↦ hno s (by omega) d
  -- a late element `y` of `W_e`, placed at a visit on the side of the pivot given by `d`
  obtain ⟨y, ⟨⟨k, hk⟩, hvy⟩, hy⟩ := hY.exists_gt (max (max t t₀) (max d.2.2 1))
  have hdy : dNew y e = some d := by
    rw [← data_succ_of_visits hvy, hconst (y + 1) (by omega)]
  have hside := pos_mem_cur (n := e + 1) (by omega : 2 ≤ y) (by have := hvy.1; omega)
  rw [cur_succ, hdy, hvy.2] at hside
  -- the next visit after `y` is enumerated switches
  obtain ⟨y', ⟨-, hvy'⟩, hy'⟩ := hY.exists_gt (max y (max k (max t t₀)))
  have hlt := ((inv y').lt e J d (hconst y' (by omega))).1
  refine hno y' (by omega) d ⟨hvy', hconst y' (by omega), ?_⟩
  simp only [List.any_eq_true, List.mem_range]
  refine ⟨y, by omega, ?_⟩
  simp only [isWit, Bool.and_eq_true, decide_eq_true_eq, enumBy_mono (s := y') (by omega) hk]
  refine ⟨⟨by omega, trivial⟩, ?_⟩
  cases hb : d.2.1
  · simp only [child, hb, Bool.cond_false] at hside ⊢
    rw [posLT_nums (by omega) hlt, decide_eq_true_eq]
    exact hside.2
  · simp only [child, hb, Bool.cond_true] at hside ⊢
    rw [posLT_nums hlt (by omega), decide_eq_true_eq]
    exact hside.1

/-- The next switch: a node that remembers `d` at stage `t` later switches while it still
remembers `d`. -/
private lemma exists_switches_of_data
    (hY : {y | y ∈ {y | ∃ k, enumBy e k y = true} ∧ Visits y e J}.Infinite) {t : ℕ} {d : Data}
    (hd : data (mem t) e J = some d) : ∃ s ≥ t, Switches s e J d := by
  classical
  have hex : ∃ s, t ≤ s ∧ ∃ d', Switches s e J d' := by
    obtain ⟨s, hs, d', h⟩ := exists_switches hY hd t
    exact ⟨s, hs, d', h⟩
  obtain ⟨hs, d', hsw⟩ := Nat.find_spec hex
  have hconst : data (mem (Nat.find hex)) e J = some d :=
    data_const hd hs fun s' hs' hlt hsw' ↦ Nat.find_min hex hlt ⟨hs', d, hsw'⟩
  rw [hsw.2.1, Option.some.injEq] at hconst
  exact ⟨Nat.find hex, hs, hconst ▸ hsw⟩

/-- A switch is caused by an element of `W_e`, placed no earlier than the last switch, on the side
of the pivot where the new numbers went. -/
private lemma exists_wit {s : ℕ} {d : Data} (h : Switches s e J d) :
    ∃ y, d.2.2 ≤ y ∧ (∃ k, enumBy e k y = true) ∧ (d.2.1 = true → pos d.1 < pos y) ∧
      (d.2.1 = false → pos y < pos d.1) := by
  obtain ⟨-, hd, hw⟩ := h
  simp only [List.any_eq_true, List.mem_range] at hw
  obtain ⟨y, hy, hwy⟩ := hw
  have hlt := ((inv s).lt e J d hd).1
  simp only [isWit, Bool.and_eq_true, decide_eq_true_eq] at hwy
  obtain ⟨⟨hl, hk⟩, hside⟩ := hwy
  refine ⟨y, hl, ⟨s, hk⟩, fun hb ↦ ?_, fun hb ↦ ?_⟩
  · rwa [hb, Bool.cond_true, posLT_nums hlt hy, decide_eq_true_eq] at hside
  · rwa [hb, Bool.cond_false, posLT_nums hy hlt, decide_eq_true_eq] at hside

/-- **The pivot has late elements of `W_e` on both sides**: of two consecutive switches after a
given stage, one is caused by an element on the left and one by an element on the right. -/
private lemma exists_both_sides
    (hY : {y | y ∈ {y | ∃ k, enumBy e k y = true} ∧ Visits y e J}.Infinite) {t₀ : ℕ} {d₀ : Data}
    (hd₀ : data (mem t₀) e J = some d₀) (m : ℕ) :
    (∃ y, m < y ∧ (∃ k, enumBy e k y = true) ∧ pos y < pos d₀.1) ∧
      ∃ y, m < y ∧ (∃ k, enumBy e k y = true) ∧ pos d₀.1 < pos y := by
  obtain ⟨d, hd, hfst, -⟩ := data_persist hd₀ (le_max_left t₀ (m + 1))
  obtain ⟨s₁, hs₁, hsw₁⟩ := exists_switches_of_data hY hd
  obtain ⟨s₂, hs₂, hsw₂⟩ := exists_switches_of_data hY (data_succ_of_switches hsw₁)
  obtain ⟨s₃, hs₃, hsw₃⟩ := exists_switches_of_data hY (data_succ_of_switches hsw₂)
  obtain ⟨y₂, hl₂, hk₂, hR₂, hL₂⟩ := exists_wit hsw₂
  obtain ⟨y₃, hl₃, hk₃, hR₃, hL₃⟩ := exists_wit hsw₃
  simp only [Bool.not_not, hfst] at hl₂ hR₂ hL₂ hl₃ hR₃ hL₃
  cases hb : d.2.1
  · exact ⟨⟨y₃, by omega, hk₃, hL₃ hb⟩, ⟨y₂, by omega, hk₂, hR₂ (by simp [hb])⟩⟩
  · exact ⟨⟨y₂, by omega, hk₂, hL₂ (by simp [hb])⟩, ⟨y₃, by omega, hk₃, hR₃ hb⟩⟩

end Requirement

/-- **Every infinite r.e. set `W_e` has an element with infinitely many elements of `W_e` on both
sides**: the pivot of a node of level `e` visited at infinitely many stages in `W_e`. -/
private lemma exists_pivot {e : ℕ} (hinf : ∀ m, ∃ y, m < y ∧ ∃ k, enumBy e k y = true) :
    ∃ p, (∃ k, enumBy e k p = true) ∧ ∀ m,
      (∃ y, m < y ∧ (∃ k, enumBy e k y = true) ∧ pos y < pos p) ∧
        ∃ y, m < y ∧ (∃ k, enumBy e k y = true) ∧ pos p < pos y := by
  have hW : {y | ∃ k, enumBy e k y = true}.Infinite :=
    Set.infinite_of_forall_exists_gt fun m ↦ by
      obtain ⟨y, hy, hk⟩ := hinf m
      exact ⟨y, hk, hy⟩
  obtain ⟨J, hY⟩ := exists_infinite_visits e hW
  obtain ⟨t₀, d₀, hd₀⟩ := exists_data hY
  exact ⟨d₀.1, (inv t₀).enum e J d₀ hd₀, exists_both_sides hY hd₀⟩

private lemma primrec_num : Primrec num := primrec_stagesNum primrec_step

end Lerman

open Lerman

/-- **Lerman's ordering** of `ℕ`: `x ≤ y` iff the position of `x` is at most that of `y`. -/
def lermanOrder : Set ℕ := posOrder num

/-- Lerman's ordering is computable. -/
theorem lermanOrder_mem_recSets : lermanOrder ∈ recSets := posOrder_mem_recSets primrec_num

/-- Lerman's ordering is a linear ordering of `ℕ`. -/
theorem lo_lermanOrder : LO (𝔐 := REC) lermanOrder := isPlacement.lo_posOrder

/-- **Lerman's ordering is stable on no infinite r.e. set**: some element of the set has infinitely
many elements of the set below it and infinitely many above it. -/
theorem not_isStableLO_restrict {H : Set ℕ} (hH : REPred (· ∈ H)) (hinf : IsInfinite (V := ℕ) H) :
    ¬IsStableLO (𝔐 := REC) (restrict (𝔐 := REC) lermanOrder H) := by
  intro hst
  obtain ⟨e, he⟩ := exists_enumBy_iff hH
  obtain ⟨p, hp, hside⟩ := exists_pivot (e := e) fun m ↦ by
    obtain ⟨u, hu, hmu⟩ := hinf m
    exact ⟨u, hmu, (he u).1 hu⟩
  have hfield : field (𝔐 := REC) (restrict (𝔐 := REC) lermanOrder H) = H :=
    field_restrict fun x _ ↦ mem_field_posOrder x
  have hpH : p ∈ field (𝔐 := REC) (restrict (𝔐 := REC) lermanOrder H) := by
    rw [hfield]
    exact (he p).2 hp
  rcases hst p hpH with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- `p` is small, but infinitely many elements of `H` lie below it
    obtain ⟨y, hmy, hk, hlt⟩ := (hside m).1
    have hy : y ∈ field (𝔐 := REC) (restrict (𝔐 := REC) lermanOrder H) := by
      rw [hfield]
      exact (he y).2 hk
    have := pair_mem_posOrder.1 (pair_mem_restrict.1 (hm y hy hmy)).1
    exact absurd this (not_le.2 hlt)
  · -- `p` is large, but infinitely many elements of `H` lie above it
    obtain ⟨y, hmy, hk, hlt⟩ := (hside m).2
    have hy : y ∈ field (𝔐 := REC) (restrict (𝔐 := REC) lermanOrder H) := by
      rw [hfield]
      exact (he y).2 hk
    have := pair_mem_posOrder.1 (pair_mem_restrict.1 (hm y hy hmy)).1
    exact absurd this (not_le.2 hlt)

/-- **`REC` is not a model of `CADS`** ([Hirschfeldt2014], Exercise 9.13): Lerman's ordering is
a computable linear ordering that is stable on no infinite computable set. -/
theorem not_cads_rec : ¬CADS REC := by
  intro h
  obtain ⟨S, hS, hinf, -, hst⟩ := h lermanOrder lermanOrder_mem_recSets lo_lermanOrder
    (fun m ↦ ⟨m + 1, mem_field_posOrder _, Nat.lt_succ_self m⟩)
  exact not_isStableLO_restrict (ComputablePred.to_re hS) hinf hst

end Model

end ReverseMath
