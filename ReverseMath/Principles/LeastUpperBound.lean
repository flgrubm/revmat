module

public import ReverseMath.Principles.Supremum
public import ReverseMath.Numbers.Expansion
public import ReverseMath.Numbers.RealCode
public import ReverseMath.Numbers.RealQuot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE

/-!
# The least upper bound principle for definable classes of reals

The least upper bound principle says that every nonempty set of real numbers that is bounded above
has a least upper bound. A model of second-order arithmetic has no sets of reals as objects, but
its formulas define classes of reals. This file states the principle as a scheme, with one instance
for each formula with parameters, and proves that over [`RCA₀`](##ReverseMath.RCA₀) it is
equivalent to full second-order arithmetic [`Z₂`](##ReverseMath.Z₂), comprehension for all
formulas. The principle for *sequences* of reals is weaker: it is equivalent to arithmetical
comprehension ([Simpson2009], Theorem III.2.2).

## Main definitions

* `ModelReal.DefinableClass C`: the class `C` of reals of the model is defined by a formula with one
  free set variable and with parameters.
* `LeastUpperBound 𝔐`: every definable class of reals that is nonempty and bounded above has a
  least upper bound.
* `LeastUpperBoundREq 𝔐`: the same for the classes that respect equality of reals.

## Main results

* `RCA₀.leastUpperBound_iff_z₂`: over `RCA₀`, `LeastUpperBound` is equivalent to `Z₂`.
* `RCA₀.leastUpperBound_tfae`: `LeastUpperBoundREq` is equivalent to both.
* `Z₂.leastUpperBound`, `RCA₀.z₂_of_leastUpperBoundREq`: the two directions.

## Implementation notes

* A real of the model is a sequence of rationals, and different sequences can be equal as reals
  (`=ℝ`). A formula may distinguish such sequences, so a definable class need not respect `=ℝ`.
  `LeastUpperBound` allows every definable class. `LeastUpperBoundREq` is restricted to the classes
  that are "sets of reals" in the usual sense. The restriction does not change the strength.
* Least upper bounds are Mathlib's `IsLUB`, for the order `≤ℝ` of the reals of the model. They are
  unique up to `=ℝ`.

**The reversal.** Let `P` be defined by any formula. The least upper bound principle has to give the
set `{i | P i}`. The idea is a real `s` whose digits in base `4` are `3` at the places `i` with
`P i` and `0` at the others. If, for example, `P` holds for `0` and `2` only, then `s` is `0.303` in
base `4`.

1. The sum `s = ∑ 3 · 4⁻⁽ⁱ⁺¹⁾` over all `i` with `P i` cannot be formed directly, because the model
   is not yet known to contain `{i | P i}`. But it contains the sum over every finite subset of
   `{i | P i}` that is coded by a number.
2. The class of the reals that are at most one of these finite sums is definable, nonempty and
   bounded by `1`. Let `s` be its least upper bound.
3. A rational approximation of `s` decides the digit of `s` at place `i`: only the digits `0` and
   `3` occur, so sums with different digits lie far enough apart. Hence `{i | P i}` exists by `Δ⁰₁`
   comprehension.

The proof uses no induction for `P`. Induction for all formulas is a consequence, as `Z₂` proves it.

## See also

* [`Principles.Supremum`](##ReverseMath.Principles.Supremum): least upper bounds of sequences.
* [`Numbers.Expansion`](##ReverseMath.Numbers.Expansion): the rationals `dyad d t k` of finite
  sequences of digits, used in the reversal.

## References

* [Simpson2009], §I.2 (second-order arithmetic), §II.4 (real numbers), §III.2 (least upper bounds of
  sequences)
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

open Model

/-! ### The principle -/

section Principle

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- A class `C` of reals of the model is *definable* if some formula `φ(X)` of second-order
arithmetic, with one free set variable `X` and with numbers and sets of the model as parameters,
holds for exactly the reals `x` in `C`. A real `x` is read as the set that codes it, the graph of
its sequence of rationals. The formula may take different truth values at two reals that are
`=ℝ`. -/
def ModelReal.DefinableClass (C : Set (ModelReal 𝔐)) : Prop :=
  ∃ φ : 𝔐.SFormula 1 0, ∀ x : ModelReal 𝔐, x ∈ C ↔ 𝔐.SRealize φ ![graph x.seq] ![]

/-- A class of reals is definable if it is given by a definable family of truth values `Θ X`, the
form in which [`rm_definability`](##ReverseMath.Meta.Definability) proves definability. -/
lemma ModelReal.DefinableClass.of_family {C : Set (ModelReal 𝔐)} {Θ : Set 𝔐.N → Prop}
    (hΘ : 𝔐.UDefinable .all (k := 0) fun X _ ↦ Θ X) (h : ∀ x, x ∈ C ↔ Θ (graph x.seq)) :
    ModelReal.DefinableClass C := by
  obtain ⟨φ, -, hφ⟩ := hΘ
  exact ⟨φ, fun x ↦ (h x).trans (hφ ![graph x.seq] ![])⟩

variable (𝔐)

/-- **The least upper bound principle**: every definable class of reals of the model that is
nonempty and bounded above has a least upper bound. This is a scheme, with one instance for each
formula that defines a class of reals. -/
def LeastUpperBound : Prop :=
  ∀ C : Set (ModelReal 𝔐), ModelReal.DefinableClass C → C.Nonempty → BddAbove C → ∃ s, IsLUB C s

/-- The least upper bound principle for the definable classes of reals that respect equality `=ℝ`
of reals: with `x` they contain every `y =ℝ x`. -/
def LeastUpperBoundREq : Prop :=
  ∀ C : Set (ModelReal 𝔐), ModelReal.DefinableClass C → (∀ x y, ModelReal.REq x y → x ∈ C → y ∈ C) →
    C.Nonempty → BddAbove C → ∃ s, IsLUB C s

variable {𝔐}

/-- The principle for all definable classes includes the classes that respect `=ℝ`. -/
lemma LeastUpperBound.leastUpperBoundREq (h : LeastUpperBound 𝔐) : LeastUpperBoundREq 𝔐 :=
  fun C hC _ ↦ h C hC

end Principle

/-! ### Full comprehension proves the principle -/

/-- `Y` codes a real: it is the graph of a function whose values are rational codes `q_k` with
`|q_k - q_(k+i)| ≤ 2⁻ᵏ` for all `k` and `i`. -/
private def CodesReal {𝔐 : Model.{u}} [RCA₀ 𝔐] (Y : Set 𝔐.N) : Prop :=
  (∀ k, ∃ c, ⟪k, c⟫ ∈ Y) ∧ (∀ k c c', ⟪k, c⟫ ∈ Y → ⟪k, c'⟫ ∈ Y → c = c') ∧
    (∀ p, p ∈ Y → ∃ k c, p = ⟪k, c⟫) ∧ (∀ k c, ⟪k, c⟫ ∈ Y → qValid c) ∧
      ∀ k i c c', ⟪k, c⟫ ∈ Y → ⟪k + i, c'⟫ ∈ Y → qLe (qAbs (qSub c c')) (qInvPow2 k)

/-- The sets of the model that code reals are the graphs of the reals of the model. -/
private lemma codesReal_iff {𝔐 : Model.{u}} [RCA₀ 𝔐] {Y : Set 𝔐.N} (hY : Y ∈ 𝔐.sets) :
    CodesReal Y ↔ ∃ x : ModelReal 𝔐, graph x.seq = Y := by
  have key {a b k : 𝔐.N} (ha : qValid a) (hb : qValid b) :
      qLe (qAbs (qSub a b)) (qInvPow2 k) ↔ |QCode.mk a ha - QCode.mk b hb| ≤ QCode.twoInvPow k := by
    have hd := qValid_qSub ha hb
    rw [← QCode.mk_le_mk (hx := qValid_qAbs hd) (hy := qValid_qInvPow2 k), QCode.mk_qAbs hd,
      QCode.mk_qSub ha hb]
    rfl
  constructor
  · rintro ⟨htot, huniq, hpair, hval, hcauchy⟩
    obtain ⟨f, hf, rfl⟩ := exists_mem_funs_of_isFunction hY htot huniq hpair
    have hv (k : 𝔐.N) : qValid (f k) := hval k _ (pair_mem_graph.2 rfl)
    exact ⟨⟨f, hv, hf, fun k i ↦ (key (hv _) (hv _)).1
      (hcauchy k i _ _ (pair_mem_graph.2 rfl) (pair_mem_graph.2 rfl))⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨fun k ↦ ⟨_, pair_mem_graph.2 rfl⟩, fun k c c' h h' ↦ ?_, fun p ⟨n, hn⟩ ↦ ⟨n, _, hn⟩,
      fun k c h ↦ ?_, fun k i c c' h h' ↦ ?_⟩
    · rw [pair_mem_graph.1 h, pair_mem_graph.1 h']
    · rw [pair_mem_graph.1 h]
      exact x.valid k
    · rw [pair_mem_graph.1 h, pair_mem_graph.1 h']
      exact (key (x.valid _) (x.valid _)).2 (x.cauchy k i)

/-- The lower cut of a definable class `C` of reals, the set of codes of the rationals `q` with
`q ≤ x` for some `x ∈ C`, is a set of the model by full comprehension. -/
private lemma Z₂.lowerCut_mem {𝔐 : Model.{u}} [Z₂ 𝔐] {C : Set (ModelReal 𝔐)}
    (hC : ModelReal.DefinableClass C) :
    {c | ∃ hc : qValid c, ∃ x ∈ C, ModelReal.ofQ (QCode.mk c hc) ≤ x} ∈ 𝔐.sets := by
  obtain ⟨φ, hφ⟩ := hC
  have hΦ : 𝔐.DefinableFamily .all (m := 0) fun _ (v : Fin 1 → 𝔐.N) ↦
      ∃ Y ∈ 𝔐.sets, 𝔐.SRealize φ ![Y] ![] ∧ qValid (v 0) ∧ CodesReal Y ∧
        ∀ m c, ⟪m, c⟫ ∈ Y → qLe (v 0) (qAdd c (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
    refine DefinableFamily.all_class_exs_sets
      (Φ := fun _ Y (v : Fin 1 → 𝔐.N) ↦ 𝔐.SRealize φ ![Y] ![] ∧ qValid (v 0) ∧ CodesReal Y ∧
        ∀ m c, ⟪m, c⟫ ∈ Y → qLe (v 0) (qAdd c (qMul (qOfZ (zNat 2)) (qInvPow2 m)))) ?_
    refine DefinableFamily.all_class_and ?_ (DefinableFamily.to_all_class (c := .arith) ?_)
    · have h : 𝔐.DefinableFamily .all (m := 1) fun V (v : Fin 0 → 𝔐.N) ↦ 𝔐.SRealize φ V v :=
        ⟨φ, trivial, fun _ _ ↦ Iff.rfl⟩
      refine (h.comp (k := 1) (t := ![]) fun i ↦ i.elim0).of_iff fun V v ↦ ?_
      rw [show V = ![V 0] from funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl,
        show (fun i : Fin 0 ↦ (![] : Fin 0 → (Fin 1 → 𝔐.N) → 𝔐.N) i v) = ![] from
          Subsingleton.elim _ _]
      rfl
    · unfold CodesReal
      rm_definability
  have h := Z₂.full_comprehension (fun c ↦ ∃ Y ∈ 𝔐.sets, 𝔐.SRealize φ ![Y] ![] ∧ qValid c ∧
    CodesReal Y ∧ ∀ m c', ⟪m, c'⟫ ∈ Y → qLe c (qAdd c' (qMul (qOfZ (zNat 2)) (qInvPow2 m))))
    (Definable.of_family hΦ)
  convert h using 2
  ext c
  constructor
  · rintro ⟨hc, x, hx, hle⟩
    refine ⟨graph x.seq, x.mem_funs, (hφ x).1 hx, hc, (codesReal_iff x.mem_funs).2 ⟨x, rfl⟩,
      fun m c' h ↦ ?_⟩
    rw [pair_mem_graph.1 h]
    exact (ModelReal.ofQ_mk_le_iff_code hc).1 hle m
  · rintro ⟨Y, hY, hφY, hc, hreal, hle⟩
    obtain ⟨x, rfl⟩ := (codesReal_iff hY).1 hreal
    exact ⟨hc, x, (hφ x).2 hφY, (ModelReal.ofQ_mk_le_iff_code hc).2 fun m ↦
      hle m _ (pair_mem_graph.2 rfl)⟩

/-- The rationals are dense: between two reals `x < y` there is a rational. -/
private lemma exists_ofQ_between {𝔐 : Model.{u}} [RCA₀ 𝔐] {x y : ModelReal 𝔐} (h : x < y) :
    ∃ q : QCode 𝔐.N, x < ModelReal.ofQ q ∧ ModelReal.ofQ q < y := by
  obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt (sub_pos.2 (RealQuot.mk_lt_mk.2 h))
  have h1 := abs_le.1 (RealQuot.abs_mk_sub_val_le x (k + 1 + 1))
  have h2 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) k
  rw [RealQuot.ofQ_twoInvPow_succ, RealQuot.ofQ_twoInvPow_succ] at h1
  refine ⟨x.val (k + 1 + 1) + QCode.twoInvPow (k + 1), ?_, ?_⟩ <;> rw [← RealQuot.mk_lt_mk]
  · change _ < RealQuot.ofQ _
    rw [map_add, RealQuot.ofQ_twoInvPow_succ]
    linarith [h1.2]
  · change RealQuot.ofQ _ < _
    rw [map_add, RealQuot.ofQ_twoInvPow_succ]
    linarith [h1.1]

/-- **A nonempty bounded set of rationals has a least upper bound**, in `ACA₀`. For a nonempty set
`D` of the model whose elements are codes of rationals, all of them `≤ b`, some real `s` is at least
every rational in `D` and at most every upper bound of them. The set `D` is the range of a
sequence of rationals, and bounded sequences have least upper bounds
([`RCA₀.seqSup_of_aca`](##ReverseMath.RCA₀.seqSup_of_aca)). -/
private lemma ACA₀.exists_sup_rationals {𝔐 : Model.{u}} [ACA₀ 𝔐] {D : Set 𝔐.N} (hD : D ∈ 𝔐.sets)
    (hv : ∀ c ∈ D, qValid c) (hne : D.Nonempty) {b : ModelReal 𝔐}
    (hb : ∀ c, ∀ hc : c ∈ D, ModelReal.ofQ (QCode.mk c (hv c hc)) ≤ b) :
    ∃ s : ModelReal 𝔐, (∀ c, ∀ hc : c ∈ D, ModelReal.ofQ (QCode.mk c (hv c hc)) ≤ s) ∧
      ∀ b' : ModelReal 𝔐, (∀ c, ∀ hc : c ∈ D, ModelReal.ofQ (QCode.mk c (hv c hc)) ≤ b') →
        s ≤ b' := by
  classical
  obtain ⟨c₀, hc₀⟩ := hne
  -- the sequence `y` with `y_n = n` for `n ∈ D` and `y_n = c₀` otherwise
  have hqD (n : 𝔐.N) : (if n ∈ D then n else c₀) ∈ D := by split_ifs <;> assumption
  have hq : (fun n ↦ if n ∈ D then n else c₀) ∈ 𝔐.funs := RCA₀.fun_mem
  let y := RealSeq.ofRat _ hq fun n ↦ hv _ (hqD n)
  have hy (n : 𝔐.N) :
      ModelReal.REq (y.row n) (ModelReal.ofQ (QCode.mk _ (hv _ (hqD n)))) := fun k ↦ by
    rw [RealSeq.row_val, RealSeq.val_ofRat, ModelReal.val_ofQ, _root_.sub_self, abs_zero]
    linarith [QCode.twoInvPow_pos k]
  have hyb {b' : ModelReal 𝔐} (h : ∀ c, ∀ hc : c ∈ D, ModelReal.ofQ (QCode.mk c (hv c hc)) ≤ b')
      (n : 𝔐.N) : y.row n ≤ b' :=
    ModelReal.le_congr (hy n).symm (ModelReal.REq.refl b') (h _ (hqD n))
  obtain ⟨N, hN⟩ := ModelReal.exists_lt_ofV b
  obtain ⟨s, hs, hleast⟩ := RCA₀.seqSup_of_aca ACA₀.arith_comprehension y ⟨N, fun n ↦
    ModelReal.le_iff_leAdd.1 (ModelReal.le_trans (hyb hb n) (ModelReal.le_of_lt hN))⟩
  refine ⟨s, fun c hc ↦ ?_, fun b' hb' ↦ hleast b' (hyb hb')⟩
  have hyc : ModelReal.REq (y.row c) (ModelReal.ofQ (QCode.mk c (hv c hc))) := by
    simpa only [ite_eq_left hc] using hy c
  exact ModelReal.le_congr hyc (ModelReal.REq.refl s) (hs c)

/-- **Full second-order arithmetic proves the least upper bound principle.**

Proof: the rationals `q` with `q ≤ x` for some `x` in the class `C` form a set `D`, by full
comprehension. It is nonempty and bounded, so it has a least upper bound `s`. If `s < x` for some
`x ∈ C`, then there is a rational `q` with `s < q < x`; so `q ∈ D` and `q ≤ s`, a contradiction. An
upper bound of `C` is also one of `D`, so `s` is the least upper bound of `C`. -/
theorem Z₂.leastUpperBound {𝔐 : Model.{u}} [Z₂ 𝔐] : LeastUpperBound 𝔐 := by
  intro C hC ⟨x₀, hx₀⟩ ⟨b, hb⟩
  have hD := Z₂.lowerCut_mem hC
  set D := {c | ∃ hc : qValid c, ∃ x ∈ C, ModelReal.ofQ (QCode.mk c hc) ≤ x}
  have hne : D.Nonempty := by
    refine ⟨(x₀.val 0 - 1).rep, QCode.valid_rep _, x₀, hx₀, RealQuot.mk_le_mk.1 ?_⟩
    have h := (abs_le.1 (RealQuot.abs_mk_sub_val_le x₀ 0)).1
    change RealQuot.ofQ _ ≤ _
    rw [QCode.twoInvPow_zero, map_one] at h
    rw [QCode.mk_rep, map_sub, map_one]
    linarith
  have hbD {b : ModelReal 𝔐} (hb : b ∈ upperBounds C) (c : 𝔐.N) (hc : c ∈ D) :
      ModelReal.ofQ (QCode.mk c hc.1) ≤ b :=
    let ⟨_, _, hx, hle⟩ := hc
    ModelReal.le_trans hle (hb hx)
  obtain ⟨s, hs, hleast⟩ := ACA₀.exists_sup_rationals hD (fun _ hc ↦ hc.1) hne (hbD hb)
  refine ⟨s, fun x hx hlt ↦ ?_, fun b hb ↦ hleast b (hbD hb)⟩
  obtain ⟨q, hsq, hqx⟩ := exists_ofQ_between hlt
  have h := hs q.rep ⟨q.valid_rep, x, hx, by rw [QCode.mk_rep]; exact ModelReal.le_of_lt hqx⟩
  rw [QCode.mk_rep] at h
  exact h hsq

/-! ### The principle proves full comprehension -/

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {P : 𝔐.N → Prop}

/-- The code `t` of a finite sequence has only the entries `0` and `1`, and `P i` holds for every
`i` with `t_i = 1`: `t` codes a finite subset of `{i | P i}`. -/
private def CodesSubset (P : 𝔐.N → Prop) (t : 𝔐.N) : Prop :=
  (∀ i, znth t i = 0 ∨ znth t i = 1) ∧ ∀ i, znth t i = 1 → P i

/-- The class of the reals `x` that are at most `∑_{i < k} 3 · t_i · 4⁻⁽ⁱ⁺¹⁾` (`dyad 3 t k`) for
some `k` and some finite subset `t` of `{i | P i}`. -/
private def belowSums (P : 𝔐.N → Prop) : Set (ModelReal 𝔐) :=
  {x | ∃ t, CodesSubset P t ∧ ∃ k, x ≤ ModelReal.ofQ (dyad 3 t k)}

/-- For a definable `P` the class `belowSums P` is definable: "`t` codes a finite subset of
`{i | P i}`" is expressed with the formula for `P`, and the rest is arithmetical. -/
private lemma belowSums_definable (hP : 𝔐.DefinablePred .all P) :
    ModelReal.DefinableClass (belowSums P) := by
  have hP' : 𝔐.DefinableFamily .all (m := 1) fun _ (w : Fin 2 → 𝔐.N) ↦ P (w 0) :=
    (hP.to_family (m := 1)).comp_var ![0]
  have hS : 𝔐.DefinableFamily .all (m := 1) fun _ (w : Fin 1 → 𝔐.N) ↦ CodesSubset P (w 0) := by
    refine DefinableFamily.of_iff (DefinableFamily.all_class_and
      (DefinableFamily.to_all_class (c := .arith) (P := fun _ w ↦
        ∀ i, znth (w 0) i = 0 ∨ znth (w 0) i = 1) (by rm_definability))
      (DefinableFamily.all_class_not (DefinableFamily.all_class_exs
        (P' := fun _ i w ↦ znth (w 0) i = 1 ∧ ¬P i) (DefinableFamily.all_class_and
          (DefinableFamily.to_all_class (c := .arith) (by rm_definability))
          (DefinableFamily.all_class_not hP'))))) fun V w ↦ ?_
    simp only [CodesSubset, not_exists, not_and, not_not]
  refine ModelReal.DefinableClass.of_family (Θ := fun X ↦ ∃ t, CodesSubset P t ∧ ∃ k, ∀ m c,
    ⟪m, c⟫ ∈ X → qLe c (qAdd (qFrac (digitVal 3 t k) (pw 3 k))
      (qMul (qOfZ (zNat 2)) (qInvPow2 m)))) ?_ fun x ↦ ?_
  · refine DefinableFamily.all_class_exs (P' := fun V t _ ↦ CodesSubset P t ∧ ∃ k, ∀ m c,
      ⟪m, c⟫ ∈ V 0 → qLe c (qAdd (qFrac (digitVal 3 t k) (pw 3 k))
        (qMul (qOfZ (zNat 2)) (qInvPow2 m)))) (DefinableFamily.all_class_and hS
          (DefinableFamily.to_all_class (c := .arith) ?_))
    rm_definability
  · refine exists_congr fun t ↦ and_congr_right fun _ ↦ exists_congr fun k ↦ ?_
    rw [dyad_eq_mk, ModelReal.le_ofQ_mk_iff_code]
    exact ⟨fun h m c hc ↦ pair_mem_graph.1 hc ▸ h m, fun h m ↦ h m _ (pair_mem_graph.2 rfl)⟩

/-- If `t` codes a finite subset of `{i | P i}` and `P i` holds, then so does the sequence `u` whose
entries below `i` are those of `t`, whose entry `i` is `1` and whose other entries are `0`. -/
private lemma CodesSubset.exists_insert {t i : 𝔐.N} (ht : CodesSubset P t) (hi : P i) :
    ∃ u, CodesSubset P u ∧ znth u i = 1 ∧ ∀ j < i, znth u j = znth t j := by
  obtain ⟨u, -, hlh, hval⟩ := RCA₀.exists_seq (f := fun j ↦ if j < i then znth t j else 1) (i + 1)
  have hui : znth u i = 1 := by
    rw [hval i (lt_add_one i), ite_eq_right (_root_.lt_irrefl i)]
  have huj (j : 𝔐.N) (hj : j < i) : znth u j = znth t j := by
    rw [hval j (hj.trans (lt_add_one i)), ite_eq_left hj]
  have hcases (j : 𝔐.N) : znth u j = 0 ∨ j = i ∨ znth u j = znth t j := by
    rcases lt_trichotomy j i with h | h | h
    · exact .inr (.inr (huj j h))
    · exact .inr (.inl h)
    · exact .inl (znth_prop_not (.inr (hlh ▸ succ_le_iff_lt.2 h)))
  refine ⟨u, ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩, hui, huj⟩ <;> rcases hcases j with h | rfl | h
  · exact .inl h
  · exact .inr hui
  · exact h ▸ ht.1 j
  · exact absurd (h.symm.trans hj) zero_ne_one
  · exact hi
  · exact ht.2 j (h ▸ hj)

/-- The sums of the finite subsets of `{i | P i}` come arbitrarily close to their least upper bound
`s`: for a rational `p > 0` some sum is above `s - p`, since otherwise `s - p` would be a smaller
upper bound. -/
private lemma exists_sum_gt {s : ModelReal 𝔐} (hs : IsLUB (belowSums P) s) {p : QCode 𝔐.N}
    (hp : 0 < p) : ∃ t, CodesSubset P t ∧ ∃ k, RealQuot.mk s < RealQuot.ofQ (dyad 3 t k + p) := by
  by_contra! hcon
  have hmk : RealQuot.mk (s + ModelReal.ofQ (-p)) = RealQuot.mk s - RealQuot.ofQ p := by
    rw [RealQuot.mk_add, sub_eq_add_neg, ← map_neg]
    rfl
  have hub : s + ModelReal.ofQ (-p) ∈ upperBounds (belowSums P) := fun x ⟨t, ht, k, hx⟩ ↦ by
    have h1 := hcon t ht k
    have h2 : RealQuot.mk x ≤ RealQuot.ofQ (dyad 3 t k) := RealQuot.mk_le_mk.2 hx
    rw [← RealQuot.mk_le_mk, hmk]
    rw [map_add] at h1
    linarith
  have h := RealQuot.mk_le_mk.2 (hs.2 hub)
  rw [hmk] at h
  linarith [RealQuot.ofQ_pos.2 hp]

/-- **The least upper bound decides `P`**: if `s` is a least upper bound of the sums of the finite
subsets of `{i | P i}`, then for each `i` there is a `0`-`1`-sequence `t` whose entry `i` is `1` iff
`P i` holds, and with `l - 4⁻⁽ⁱ⁺¹⁾ < s < l + 2 · 4⁻⁽ⁱ⁺¹⁾` for the sum `l` of its first `i + 1`
digits.

Proof: let `p = 4⁻⁽ⁱ⁺¹⁾`. As `s` is least, some finite subset `t` of `{i | P i}` has a sum above
`s - p`. The digits of `t` after the `i`-th add at most `p`, so `l ≤ s < l + 2p`. If `t_i = 1`, then
`P i` holds. If `t_i = 0` and `P i` held, then the part of `t` below `i` together with `i` would be
a finite subset of `{i | P i}` with sum `l + 3p > s`. -/
private lemma exists_approx {s : ModelReal 𝔐} (hs : IsLUB (belowSums P) s) (i : 𝔐.N) :
    ∃ t, Digits01 t (i + 1) ∧ (znth t i = 1 ↔ P i) ∧
      ModelReal.ofQ (dyad 3 t (i + 1) - pwInv 3 (i + 1)) < s ∧
      s < ModelReal.ofQ (dyad 3 t (i + 1) + 2 * pwInv 3 (i + 1)) := by
  have h3 : (QCode.ofV 3 : QCode 𝔐.N) = 3 := map_ofNat _ 3
  have hp := pwInv_pos (𝔐 := 𝔐) 3 (i + 1)
  set p := pwInv (𝔐 := 𝔐) 3 (i + 1)
  have hle {t k : 𝔐.N} (ht : CodesSubset P t) : RealQuot.ofQ (dyad 3 t k) ≤ RealQuot.mk s :=
    RealQuot.mk_le_mk.2 (hs.1 ⟨t, ht, k, ModelReal.le_refl _⟩)
  obtain ⟨t, ht, k, hk⟩ := exists_sum_gt hs hp
  have hlt : RealQuot.mk s < RealQuot.ofQ (dyad 3 t (i + 1) + 2 * p) := by
    -- compare both sums with the sum of the first `n = max k (i + 1)` digits
    have hd : Digits01 t (max k (i + 1)) := fun j _ ↦ ht.1 j
    have h1 := (dyad_nested (d := 3) hd (le_max_left _ _) le_rfl).1
    have h2 := (dyad_nested (d := 3) hd (le_max_right _ _) le_rfl).2
    have hpn := pwInv_pos (𝔐 := 𝔐) 3 (max k (i + 1))
    exact hk.trans_le (RealQuot.ofQ_le_ofQ.2 (by linarith))
  refine ⟨t, fun j _ ↦ ht.1 j, ⟨ht.2 i, fun hPi ↦ (ht.1 i).resolve_left fun h0 ↦ ?_⟩,
    RealQuot.mk_lt_mk.1 ((RealQuot.ofQ_lt_ofQ.2 (by linarith)).trans_le (hle ht)),
    RealQuot.mk_lt_mk.1 hlt⟩
  obtain ⟨u, hu, hui, huj⟩ := ht.exists_insert hPi
  have hsum : dyad 3 u (i + 1) = dyad 3 t (i + 1) + 3 * p := by
    rw [dyad_succ_of_one hui, dyad_congr huj, ← dyad_succ_of_zero h0, h3]
  have h4 := hsum ▸ hle (k := i + 1) hu
  exact absurd (h4.trans_lt hlt) (not_lt.2 (RealQuot.ofQ_le_ofQ.2 (by linarith)))

/-- The condition of `exists_approx` at the level of codes: some `0`-`1`-sequence `t` with entry
`t_i = e` has `l - 4⁻⁽ⁱ⁺¹⁾ < s < l + 2 · 4⁻⁽ⁱ⁺¹⁾`. It is `Σ⁰₁`. -/
private def ApproxCode (s : ModelReal 𝔐) (e i : 𝔐.N) : Prop :=
  ∃ t, (∀ j < i + 1, znth t j = 0 ∨ znth t j = 1) ∧ znth t i = e ∧
    (∃ m, qLt (qAdd (qSub (qFrac (digitVal 3 t (i + 1)) (pw 3 (i + 1))) (qFrac 1 (pw 3 (i + 1))))
      (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (s.seq m)) ∧
    ∃ m, qLt (qAdd (s.seq m) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))
      (qFrac (digitVal 3 t (i + 1) + 2) (pw 3 (i + 1)))

/-- `ApproxCode` in terms of reals. -/
private lemma approxCode_iff {s : ModelReal 𝔐} {e i : 𝔐.N} :
    ApproxCode s e i ↔ ∃ t, Digits01 t (i + 1) ∧ znth t i = e ∧
      ModelReal.ofQ (dyad 3 t (i + 1) - pwInv 3 (i + 1)) < s ∧
      s < ModelReal.ofQ (dyad 3 t (i + 1) + 2 * pwInv 3 (i + 1)) := by
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hp := pw_pos (𝔐 := 𝔐) 3 (i + 1)
  have hlow : dyad 3 t (i + 1) - pwInv 3 (i + 1) = QCode.mk _ (qValid_qSub
      (qValid_qFrac (a := digitVal 3 t (i + 1)) hp) (qValid_qFrac (a := 1) hp)) := by
    rw [QCode.mk_qSub (qValid_qFrac hp) (qValid_qFrac hp), mk_qFrac hp, mk_qFrac hp, map_one,
      one_div, dyad, pwInv, div_eq_mul_inv]
  have hup : dyad 3 t (i + 1) + 2 * pwInv 3 (i + 1) =
      QCode.mk _ (qValid_qFrac (a := digitVal 3 t (i + 1) + 2) hp) := by
    rw [mk_qFrac hp, map_add, map_ofNat, dyad, pwInv, div_eq_mul_inv, add_mul]
  rw [hlow, hup, ModelReal.ofQ_mk_lt_iff_code, ModelReal.lt_ofQ_mk_iff_code]

/-- `ApproxCode` is `Σ⁰₁`, with the sequence of `s` as a parameter. -/
private lemma approxCode_definable (s : ModelReal 𝔐) (e : 𝔐.N) :
    𝔐.DefinablePred (𝚺⁰ 1) (ApproxCode s e) := by
  have := s.mem_funs
  unfold ApproxCode
  rm_definability

/-- Two sequences whose intervals contain `s` have the same entry `i`: the sums of different
sequences of `i + 1` digits `0` and `3` differ by at least `3 · 4⁻⁽ⁱ⁺¹⁾`, the length of the open
intervals. -/
private lemma approxCode_unique {s : ModelReal 𝔐} {e e' i : 𝔐.N} (h : ApproxCode s e i)
    (h' : ApproxCode s e' i) : e = e' := by
  obtain ⟨t, ht, rfl, h1, h2⟩ := approxCode_iff.1 h
  obtain ⟨u, hu, rfl, h1', h2'⟩ := approxCode_iff.1 h'
  by_contra hne
  have h3 : (QCode.ofV 3 : QCode 𝔐.N) = 3 := map_ofNat _ 3
  have a := ModelReal.ofQ_lt_ofQ.1 (ModelReal.lt_trans h1 h2')
  have b := ModelReal.ofQ_lt_ofQ.1 (ModelReal.lt_trans h1' h2)
  have h1d : (1 : 𝔐.N) ≤ 3 := by
    rw [← QCode.ofV_le_ofV, h3, map_one]
    norm_num
  have hsep := dyad_separated h1d ht hu ⟨i, lt_add_one i, hne⟩
  rw [h3] at hsep
  rcases hsep with h | h <;> linarith

/-- **The least upper bound principle proves comprehension for all formulas**, already for classes
that respect `=ℝ`.

Proof: let `P` be definable. The class of the reals at most `∑_{i ∈ F} 3 · 4⁻⁽ⁱ⁺¹⁾`, for a finite
subset `F` of `{i | P i}`, is definable and respects `=ℝ`. It contains `0` and is bounded by `1`.
Let `s` be its least upper bound, in effect the sum over all of `{i | P i}`. The digit `i` of `s` in
base `4` is `3` if `P i` holds and `0` otherwise (`exists_approx`), and an approximation of `s` by
a rational decides which. So `{i | P i}` exists by `Δ⁰₁` comprehension. -/
theorem comprehension_of_leastUpperBoundREq (h : LeastUpperBoundREq 𝔐) :
    𝔐.ComprehensionScheme .all := by
  intro P hP
  obtain ⟨s, hs⟩ := h (belowSums P) (belowSums_definable hP)
    (fun x y hxy ⟨t, ht, k, hx⟩ ↦ ⟨t, ht, k, ModelReal.le_congr hxy (ModelReal.REq.refl _) hx⟩)
    (by
      have h0 (i : 𝔐.N) : znth (∅ : 𝔐.N) i = 0 := znth_prop_not (.inr (by simp))
      exact ⟨_, ∅, ⟨fun i ↦ .inl (h0 i), fun i hi ↦ absurd ((h0 i).symm.trans hi) zero_ne_one⟩, 0,
        ModelReal.le_refl _⟩)
    ⟨ModelReal.ofQ 1, fun x ⟨t, ht, k, hx⟩ ↦ ModelReal.le_trans hx (ModelReal.ofQ_le_ofQ.2 (by
      have := dyad_add_pwInv_le_one (d := 3) (fun j (_ : j < k) ↦ ht.1 j) le_rfl
      linarith [pwInv_pos (𝔐 := 𝔐) 3 k]))⟩
  have h1 (i : 𝔐.N) : P i ↔ ApproxCode s 1 i := by
    obtain ⟨t, ht, hti, hlt⟩ := exists_approx hs i
    refine ⟨fun hi ↦ approxCode_iff.2 ⟨t, ht, hti.2 hi, hlt⟩, fun hi ↦ hti.1 ?_⟩
    exact approxCode_unique (approxCode_iff.2 ⟨t, ht, rfl, hlt⟩) hi
  have h0 (i : 𝔐.N) : P i ↔ ¬ApproxCode s 0 i := by
    obtain ⟨t, ht, hti, hlt⟩ := exists_approx hs i
    refine ⟨fun hi h ↦ zero_ne_one (approxCode_unique h ((h1 i).1 hi)), fun hi ↦ hti.1 ?_⟩
    exact (ht i (lt_add_one i)).resolve_left fun h ↦ hi (approxCode_iff.2 ⟨t, ht, h, hlt⟩)
  exact RCA₀.setOf_mem ((approxCode_definable s 1).of_iff fun v ↦ (h1 (v 0)).symm)
    ((Definable.not_pi (approxCode_definable s 0)).of_iff fun v ↦ (h0 (v 0)).symm)

/-- The least upper bound principle for the definable classes that respect `=ℝ` proves `Z₂`. -/
theorem z₂_of_leastUpperBoundREq (h : LeastUpperBoundREq 𝔐) : Z₂ 𝔐 where
  arith_comprehension P hP := comprehension_of_leastUpperBoundREq h P (Definable.to_all_class hP)
  full_comprehension := comprehension_of_leastUpperBoundREq h

/-- Over `RCA₀`, the following are equivalent: full second-order arithmetic `Z₂`; the least upper
bound principle for all definable classes of reals; the least upper bound principle for the
definable classes of reals that respect `=ℝ`. -/
theorem leastUpperBound_tfae : [Z₂ 𝔐, LeastUpperBound 𝔐, LeastUpperBoundREq 𝔐].TFAE := by
  tfae_have 1 → 2 := fun _ ↦ Z₂.leastUpperBound
  tfae_have 2 → 3 := LeastUpperBound.leastUpperBoundREq
  tfae_have 3 → 1 := z₂_of_leastUpperBoundREq
  tfae_finish

/-- **The least upper bound principle is equivalent to full second-order arithmetic**: over `RCA₀`,
every nonempty definable class of reals that is bounded above has a least upper bound iff
comprehension holds for all formulas. -/
theorem leastUpperBound_iff_z₂ : LeastUpperBound 𝔐 ↔ Z₂ 𝔐 := leastUpperBound_tfae.out 2 1

end RCA₀

/-- `Z₂` is the theory `RCA₀` together with the least upper bound principle. -/
theorem z₂_iff_leastUpperBound (𝔐 : Model.{u}) : Z₂ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, LeastUpperBound 𝔐 :=
  ⟨fun _ ↦ ⟨inferInstance, Z₂.leastUpperBound⟩, fun ⟨_, h⟩ ↦ RCA₀.leastUpperBound_iff_z₂.1 h⟩

end ReverseMath
