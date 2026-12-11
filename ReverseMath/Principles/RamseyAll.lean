module

public import ReverseMath.Principles.ArithIteration
public import ReverseMath.Principles.RamseyExponents

/-!
# Ramsey's theorem for all exponents of the model

Ramsey's theorem `RT` is the statement "for all `n` and `k`, every coloring of the `n`-element sets
of numbers with `k` colors has an infinite homogeneous set", that is, an infinite set whose
`n`-element subsets all have the same color. This file states `RT` for a model of second-order
arithmetic and proves it in [`ACA₀′`](##ReverseMath.ACA₀Prime), the system in which the first `n`
Turing jumps of every set exist, for every number `n` of the model ([Hirschfeldt2014], Theorem 6.27,
one direction). The converse is in
[`Principles.RamseyJump`](##ReverseMath.Principles.RamseyJump).

The exponent `n` in `RT` ranges over all numbers of the model. A nonstandard model has numbers
besides `0, 1, 2, …`, and `RT` speaks about them too. This makes `RT` stronger than the principles
`RTⁿ_k` of [`Principles.RamseyExponents`](##ReverseMath.Principles.RamseyExponents), of which there
is one for each standard `n`: [`ACA₀`](##ReverseMath.ACA₀) proves each of them, but not `RT`
([`Zoo.not_aca₀_entails_rtAll`](##ReverseMath.Zoo.not_aca₀_entails_rtAll)).

The proof in `ACA₀′` makes the color independent of one entry after the other, from the last to the
first. Let `c` be a coloring of `n`-tuples. There are infinite sets `ℕ = D₀ ⊇ D₁ ⊇ ⋯ ⊇ Dₙ` such that
the color of an increasing `n`-tuple from `Dᵢ` depends only on its first `n - i` entries. For
example, let `n = 3`. The color of a triple `x < y < z` from `D₁` depends only on `x` and `y`, and
from `D₂` only on `x`. All triples from `D₃` have the same color, so `D₃` is homogeneous.

1. **One step.** Suppose that on `D` the color depends only on the first `m + 1` entries. Write
   these as `u, x`, where `u` stands for the first `m` entries. The step finds an infinite `D' ⊆ D`
   on which `x` does not matter either. The elements of `D'` are chosen one after the other, in
   increasing order. Let `σ` be the finite sequence of the elements chosen so far.
   * A number `y ∈ D` above all entries of `σ` is *admissible* for `σ` if it gives the same colors
     as the entries of `σ`: whenever `u, x` are entries of `σ`, the tuples that start with `u, y`
     have the same color as those that start with `u, x`. The sequence `σ` is *good* if infinitely
     many numbers are admissible for it.
   * *Every good sequence has a good extension.* There are only finitely many `u` with entries from
     `σ`, and finitely many colors. By the pigeonhole principle, there are infinitely many
     admissible numbers that all give the same color with each `u`. Append one of them to `σ`. The
     larger ones are admissible for the new sequence.
   * *On `D'` the entry `x` does not matter.* Take two tuples from `D'` that start with `u, x` and
     with `u, x'`. Some good `σ` contains `u`, `x` and `x'`. Let `z` be admissible for `σ`. Then
     both tuples have the color of the tuples that start with `u, z`.
2. **All steps together.** For a nonstandard `n`, the sets `Dᵢ` cannot be obtained by induction on
   `i` in `ACA₀`, because "there are sets `D₀, …, Dᵢ`" is not arithmetical. `ACA₀′` avoids this
   induction: it iterates every arithmetical operator `n` times
   ([`ACA₀Prime.exists_iterate`](##ReverseMath.ACA₀Prime.exists_iterate)). To make the step such an
   operator, choose each new element of `D'` as the least number that keeps the sequence good. Then
   `D'` has an arithmetical definition from `D`, the same for every `D`
   ([`RCA₀.exists_leftmost_isFunPath`](##ReverseMath.RCA₀.exists_leftmost_isFunPath)). So
   `D₀, …, Dₙ` exist as the columns of one set. That each `Dᵢ` is infinite and has the property
   stated above is now arithmetical, and is proved by induction on `i`.

## Main definitions

* `Model.IsIncTuple n H s`: the number `s` codes an increasing sequence of length `n` of elements of
  `H`. Here `n` is any number of the model.
* `Model.HomogeneousForSeqs n c H`: the coloring `c` is constant on these sequences.
* `RTInternal 𝔐 n k`: `RTⁿ_k` in `𝔐`, for numbers `n` and `k` of the model.
* `RTAll 𝔐`: the full theorem `RT`, that is, `RTInternal 𝔐 n k` for all `n` and `k`.

## Main results

* `RCA₀.rtInternal_natCast_iff`: for a standard exponent `n`, `RTInternal 𝔐 n k` is equivalent to
  [`RT 𝔐 n k`](##ReverseMath.RT), the form of `RTⁿ_k` in `Principles.RamseyExponents`.
* `RTAll.aca`: over `RCA₀`, `RT` implies arithmetical comprehension.
* `ACA₀.exists_isIncTuple_extend`: in an infinite set, an increasing `l`-tuple extends to an
  increasing `n`-tuple for every `n ≥ l`.
* `ACA₀Prime.rtAll`: `ACA₀′` proves `RT`. As a `⊨ₛ` statement: `aca₀Prime_entails_rtAll`.

## Implementation notes

* **Tuples.** In [`RT`](##ReverseMath.RT) an `n`-tuple is a map `Fin n → 𝔐.N`, so `n` is standard.
  Here it is a sequence coded by a number of the model, so `n` can be nonstandard.
* **Pre-homogeneous sets.** The set `D₁` is *pre-homogeneous*: the color of a tuple depends only on
  the entries before the last.
  [`Principles.PreHomogeneous`](##ReverseMath.Principles.PreHomogeneous) constructs such sets in the
  same way, as a path through good sequences. Its theorem gives only the existence of a path,
  whereas the iteration needs a definition of `D'`.
* **Sets instead of colorings.** [Hirschfeldt2014] iterates an operator on colorings that lowers the
  exponent by one in each step, and then shows that a homogeneous set for the last coloring is
  homogeneous for all earlier ones. Here the coloring stays the same and the set shrinks, so `Dₙ` is
  homogeneous for `c` itself.

## See also

* [`Principles.IteratedJump`](##ReverseMath.Principles.IteratedJump): the system `ACA₀′`.
* [`Principles.ArithIteration`](##ReverseMath.Principles.ArithIteration): the iteration of
  arithmetical operators in `ACA₀′`.

## References

* [Hirschfeldt2014]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {𝔐 : Model.{u}}

/-! ## Definitions -/

namespace Model

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The number `s` codes an increasing sequence of length `n` of elements of `H`, for a number `n`
of the model, standard or not. These sequences stand for the `n`-element subsets of `H`. -/
def IsIncTuple (n : 𝔐.N) (H : Set 𝔐.N) (s : 𝔐.N) : Prop :=
  Seq s ∧ lh s = n ∧ (∀ i < n, znth s i ∈ H) ∧ ∀ i < n, ∀ j < i, znth s j < znth s i

/-- `H` is homogeneous for the coloring `c` of `n`-tuples, for a number `n` of the model: there is a
color `a` with `c s = a` for all increasing sequences `s` of length `n` of elements of `H`. -/
def HomogeneousForSeqs (n : 𝔐.N) (c : 𝔐.N → 𝔐.N) (H : Set 𝔐.N) : Prop :=
  ∃ a, ∀ s, IsIncTuple n H s → c s = a

/-- An increasing tuple of elements of `H` is also one of elements of every set that contains
`H`. -/
lemma IsIncTuple.mono {n s : 𝔐.N} {H H' : Set 𝔐.N} (h : IsIncTuple n H s) (hH : H ⊆ H') :
    IsIncTuple n H' s := ⟨h.1, h.2.1, fun i hi ↦ hH (h.2.2.1 i hi), h.2.2.2⟩

end Model

/-- `RTⁿ_k` holds in `𝔐`, for numbers `n` and `k` of the model: every coloring `c ∈ 𝔐.funs` of the
increasing sequences of length `n` with values below `k` has an infinite homogeneous set in `𝔐`. -/
def RTInternal (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n k : 𝔐.N) : Prop :=
  ∀ c ∈ 𝔐.funs, (∀ s, Model.IsIncTuple n Set.univ s → c s < k) →
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ Model.HomogeneousForSeqs n c H

/-- **Ramsey's theorem `RT`** holds in `𝔐` ([Hirschfeldt2014], §6.3): `RTⁿ_k` for all numbers `n`
and `k` of the model, standard or not. -/
def RTAll (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop := ∀ n k, RTInternal 𝔐 n k

open Model

/-! ## Agreement with `RTⁿ_k` for standard exponents -/

section Agreement

section Translation

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : ℕ}

/-- For functions `e₀, …, eₙ₋₁`, the code of the sequence `⟨e₀ p, …, eₙ₋₁ p⟩`. -/
private noncomputable def seqOfFns : {n : ℕ} → (Fin n → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N
  | 0, _, _ => ∅
  | _ + 1, e, p => seqOfFns (fun i ↦ e i.castSucc) p ⁀' e (Fin.last _) p

private lemma seqOfFns_definableFn {e : Fin n → 𝔐.N → 𝔐.N}
    (he : ∀ i, DefinableFn (k := 1) fun v ↦ e i (v 0)) :
    DefinableFn (k := 1) fun v ↦ seqOfFns e (v 0) := by
  induction n with
  | zero => exact DefinableFn.const ∅
  | succ n ih => exact (ih fun i ↦ he i.castSucc).seqCons (he (Fin.last n))

private lemma seqOfFns_spec (e : Fin n → 𝔐.N → 𝔐.N) (p : 𝔐.N) :
    Seq (seqOfFns e p) ∧ lh (seqOfFns e p) = n ∧
      ∀ i : Fin n, znth (seqOfFns e p) (i : ℕ) = e i p := by
  induction n with
  | zero => exact ⟨seq_empty, by simp [seqOfFns], fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨hs, hl, hz⟩ := ih fun i ↦ e i.castSucc
    refine ⟨hs.seqCons _, by simp [seqOfFns, hs.lh_seqCons, hl], Fin.lastCases ?_ fun i ↦ ?_⟩
    · simpa [seqOfFns, hl] using hs.znth_seqCons_lh (x := e (Fin.last n) p)
    · rw [← hz i]
      exact hs.znth_seqCons_of_lt (by rw [hl]; exact_mod_cast i.2)

/-- The numbers below a standard `n` are standard. -/
private lemma exists_fin_eq {x : 𝔐.N} (h : x < (n : 𝔐.N)) : ∃ i : Fin n, x = (i : ℕ) := by
  obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat h
  exact ⟨⟨m, by exact_mod_cast h⟩, rfl⟩

/-- For a standard `n`, an increasing sequence of length `n` is an increasing map from `Fin n`. -/
private lemma isIncTuple_natCast {s : 𝔐.N} {H : Set 𝔐.N} :
    IsIncTuple (n : 𝔐.N) H s ↔ Seq s ∧ lh s = n ∧ (∀ i : Fin n, znth s (i : ℕ) ∈ H) ∧
      StrictMono fun i : Fin n ↦ znth s (i : ℕ) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    ⟨fun h i j hij ↦ ?_, fun h i hi j hj ↦ ?_⟩
  · exact h _ (by exact_mod_cast i.2)
  · obtain ⟨i, rfl⟩ := exists_fin_eq hi
    exact h i
  · exact h _ (by exact_mod_cast j.2) _ (by exact_mod_cast hij)
  · obtain ⟨i, rfl⟩ := exists_fin_eq hi
    obtain ⟨j, rfl⟩ := exists_fin_eq (hj.trans hi)
    exact h (by exact_mod_cast hj)

end Translation

variable [RCA₀ 𝔐]

/-- **Agreement**: over `RCA₀` and for a standard exponent `n`, `RTInternal 𝔐 n k` is equivalent to
[`RT 𝔐 n k`](##ReverseMath.RT). The two principles differ only in the code of an `n`-tuple: a
sequence of length `n` in the first, a nested pair `tup v` in the second. Definable functions
translate each code into the other. -/
theorem RCA₀.rtInternal_natCast_iff (n : ℕ) (k : 𝔐.N) :
    RTInternal 𝔐 (n : 𝔐.N) k ↔ RT 𝔐 n k := by
  constructor <;> intro h c hc hck <;> have hcd := Model.DefinableFn.of_mem_funs hc
  · obtain ⟨H, hH, hinf, a, ha⟩ := h (fun s ↦ c (tup fun i : Fin n ↦ znth s (i : ℕ)))
      (RCA₀.fun_mem (hcd.comp₁ (DefinableFn.tup fun i ↦ by rm_definability)))
      fun s hs ↦ hck _ (isIncTuple_natCast.1 hs).2.2.2
    refine ⟨H, hH, hinf, a, fun v hv hvH ↦ ?_⟩
    obtain ⟨hs, hl, hz⟩ := seqOfFns_spec (fun i _ ↦ v i) (0 : 𝔐.N)
    have := ha _ (isIncTuple_natCast.2 ⟨hs, hl, fun i ↦ by rw [hz]; exact hvH i,
      fun i j hij ↦ by simpa only [hz] using hv hij⟩)
    simpa only [hz] using this
  · have hspec (v : Fin n → 𝔐.N) := by simpa using seqOfFns_spec (fun i : Fin n ↦ untup i) (tup v)
    obtain ⟨H, hH, hinf, a, ha⟩ := h (fun p ↦ c (seqOfFns (fun i : Fin n ↦ untup i) p))
      (RCA₀.fun_mem (hcd.comp₁ (seqOfFns_definableFn fun i ↦ (DefinableFn.var 0).untup i)))
      fun v hv ↦ hck _ <| isIncTuple_natCast.2 <| by
        obtain ⟨hs, hl, hz⟩ := hspec v
        exact ⟨hs, hl, fun _ ↦ trivial, by simpa only [hz] using hv⟩
    refine ⟨H, hH, hinf, a, fun s hs ↦ ?_⟩
    obtain ⟨hs, hl, hsH, hinc⟩ := isIncTuple_natCast.1 hs
    rw [← ha (fun i ↦ znth s (i : ℕ)) hinc hsH]
    obtain ⟨hs', hl', hz⟩ := hspec fun i ↦ znth s (i : ℕ)
    congr 1
    refine hs.ext_znth hs' (hl.trans hl'.symm) fun i hi ↦ ?_
    obtain ⟨i, rfl⟩ := exists_fin_eq (hl ▸ hi)
    exact (hz i).symm

/-- `RT` implies arithmetical comprehension over `RCA₀`, because `RT³₂` does
([`RCA₀.rt_iff_aca`](##ReverseMath.RCA₀.rt_iff_aca)). -/
theorem RTAll.aca (h : RTAll 𝔐) : ACA 𝔐 :=
  (RCA₀.rt_iff_aca (n := 3) le_rfl).1 ((RCA₀.rtInternal_natCast_iff 3 2).1 (h _ _))

end Agreement

/-! ## Extending increasing tuples -/

section Extend

variable [ACA₀ 𝔐] {D : Set 𝔐.N} {l m n s : 𝔐.N}

/-- In an infinite set `D`, every increasing `l`-tuple extends to an increasing `n`-tuple, for
`l ≤ n`, with all new entries above a given bound `b`.

Proof: by induction on `n`, appending an element of `D` that is above `b` and above all entries so
far. -/
theorem ACA₀.exists_isIncTuple_extend (hD : D ∈ 𝔐.sets) (hinf : IsInfinite D)
    (hs : IsIncTuple l D s) (hln : l ≤ n) (b : 𝔐.N) :
    ∃ t, IsIncTuple n D t ∧ (∀ i < l, znth t i = znth s i) ∧ ∀ i < n, l ≤ i → b < znth t i := by
  refine ACA₀.induction (P := fun n ↦ l ≤ n → ∃ t, IsIncTuple n D t ∧
    (∀ i < l, znth t i = znth s i) ∧ ∀ i < n, l ≤ i → b < znth t i) (fun h ↦ ?_)
    (fun n ih h ↦ ?_) n (by unfold IsIncTuple; rm_definability) hln
  · obtain rfl : l = 0 := le_antisymm h zero_le
    exact ⟨s, hs, fun _ _ ↦ rfl, fun i hi ↦ absurd hi (not_neg i)⟩
  rcases h.lt_or_eq with h | rfl
  swap
  · exact ⟨s, hs, fun _ _ ↦ rfl, fun i hi h ↦ absurd hi (not_lt.2 h)⟩
  -- append an element `y` of `D` above `b` and above all entries of the tuple `t` of length `n`
  obtain ⟨t, ⟨ht, hl, hD, hinc⟩, hts, hb⟩ := ih (lt_succ_iff_le.1 h)
  obtain ⟨y, hy, hty⟩ := hinf (max t b)
  have hlt (i) (hi : i < n) : znth (t ⁀' y) i = znth t i := ht.znth_seqCons_of_lt (hl ▸ hi)
  have hn : znth (t ⁀' y) n = y := by simpa [hl] using ht.znth_seqCons_lh (x := y)
  have hty' (i) (hi : i < n) : znth t i < y :=
    ((le_pair_right _ _).trans_lt (lt_of_mem (ht.znth (hl ▸ hi)))).trans
      ((le_max_left _ _).trans_lt hty)
  refine ⟨t ⁀' y, ⟨ht.seqCons y, by rw [ht.lh_seqCons, hl], fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩,
    fun i hi ↦ (hlt i (hi.trans_le (lt_succ_iff_le.1 h))).trans (hts i hi), fun i hi hli ↦ ?_⟩ <;>
    rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
  · rw [hlt i hi]; exact hD i hi
  · rwa [hn]
  · rw [hlt i hi, hlt j (hj.trans hi)]; exact hinc i hi j hj
  · rw [hn, hlt j hj]; exact hty' j hj
  · rw [hlt i hi]; exact hb i hi hli
  · rw [hn]; exact (le_max_right _ _).trans_lt hty

/-- Replacing entry `m` of an increasing `n`-tuple `s` by an element `z` of `D` above the first `m`
entries: some increasing `n`-tuple starts with the first `m` entries of `s`, followed by `z`. -/
private lemma exists_isIncTuple_replace (hD : D ∈ 𝔐.sets) (hinf : IsInfinite D)
    (hs : IsIncTuple n D s) (hmn : m < n) {z : 𝔐.N} (hz : z ∈ D) (hsz : ∀ i < m, znth s i < z) :
    ∃ t, IsIncTuple n D t ∧ (∀ i < m, znth t i = znth s i) ∧ znth t m = z := by
  classical
  obtain ⟨r, hr, hrl, hrz⟩ := RCA₀.exists_seq (f := fun l ↦ if l < m then znth s l else z) (m + 1)
  have hrm : znth r m = z := by rw [hrz m (lt_add_one m)]; simp
  have hrlt (l) (hl : l < m) : znth r l = znth s l := by
    rw [hrz l (hl.trans (lt_add_one m))]; simp [hl]
  have hrinc : IsIncTuple (m + 1) D r := by
    refine ⟨hr, hrl, fun l hl ↦ ?_, fun l hl l' hl' ↦ ?_⟩ <;>
      rcases (lt_succ_iff_le.1 hl).lt_or_eq with hl | rfl
    · rw [hrlt l hl]; exact hs.2.2.1 l (hl.trans hmn)
    · rwa [hrm]
    · rw [hrlt l hl, hrlt l' (hl'.trans hl)]; exact hs.2.2.2 l (hl.trans hmn) l' hl'
    · rw [hrm, hrlt l' hl']; exact hsz l' hl'
  obtain ⟨t, ht, htr, -⟩ := ACA₀.exists_isIncTuple_extend hD hinf hrinc (succ_le_iff_lt.2 hmn) 0
  exact ⟨t, ht, fun i hi ↦ (htr i (hi.trans (lt_add_one m))).trans (hrlt i hi),
    (htr m (lt_add_one m)).trans hrm⟩

end Extend

/-! ## One step: the color depends on one entry fewer -/

section Step

section Definitions

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `x` is an entry of the sequence `s`. -/
private def IsEntry (s x : 𝔐.N) : Prop := ∃ i < lh s, znth s i = x

private lemma isEntry_seqCons {s x y : 𝔐.N} (hs : Seq s) :
    IsEntry (s ⁀' x) y ↔ IsEntry s y ∨ y = x := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [hs.lh_seqCons] at hi
    rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
    · exact .inl ⟨i, hi, (hs.znth_seqCons_of_lt hi).symm⟩
    · exact .inr (by simp [hs])
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by rw [hs.lh_seqCons]; exact hi.trans (lt_add_one _), hs.znth_seqCons_of_lt hi⟩
    · exact ⟨lh s, by simp [hs], by simp [hs]⟩

/-- The color `c s` of an increasing `n`-tuple `s` from `D` depends only on the first `m` entries of
`s`. -/
private def DependsOn (c : 𝔐.N → 𝔐.N) (n m : 𝔐.N) (D : Set 𝔐.N) : Prop :=
  ∀ s t, IsIncTuple n D s → IsIncTuple n D t → (∀ i < m, znth s i = znth t i) → c s = c t

/-- `y ∈ D` is *admissible* for the finite sequence `σ` of elements of `D`: it is above all entries
of `σ`, and it gives the same colors as they do. That is, for all entries `u₀ < ⋯ < uₘ₋₁ < x` of
`σ`, the `n`-tuples that start with `u₀, …, uₘ₋₁, x` have the same color as those that start with
`u₀, …, uₘ₋₁, y`. -/
private def Admissible (c : 𝔐.N → 𝔐.N) (n m : 𝔐.N) (D : Set 𝔐.N) (σ y : 𝔐.N) : Prop :=
  y ∈ D ∧ (∀ x, IsEntry σ x → x < y) ∧ ∀ s t, IsIncTuple n D s → IsIncTuple n D t →
    (∀ i < m, znth s i = znth t i ∧ IsEntry σ (znth s i)) → IsEntry σ (znth s m) →
      znth t m = y → c s = c t

/-- The finite sequence `σ` is *good*: it is an increasing sequence of elements of `D`, and
infinitely many `y` are admissible for it. -/
private def GoodSeq (c : 𝔐.N → 𝔐.N) (n m : 𝔐.N) (D : Set 𝔐.N) (σ : 𝔐.N) : Prop :=
  IsIncTuple (lh σ) D σ ∧ ∀ b, ∃ y, Admissible c n m D σ y ∧ b < y

end Definitions

variable [ACA₀ 𝔐] {c : 𝔐.N → 𝔐.N} {n m k σ : 𝔐.N} {D : Set 𝔐.N}

private lemma goodSeq_definable (hc : c ∈ 𝔐.funs) (hD : D ∈ 𝔐.sets) :
    𝔐.DefinablePred .arith (GoodSeq c n m D) := by
  have := Model.DefinableFn.of_mem_funs hc
  unfold GoodSeq Admissible IsIncTuple IsEntry
  rm_definability

/-- The *induced color*: if the color of an `n`-tuple depends only on its first `m + 1` entries, it
is a function `h ⟪u, y⟫` of the sequence `u` of the first `m` entries and of the next entry `y`. The
value `h ⟪u, y⟫` is the color of the least tuple that starts with `u, y`. If there is none, the
value does not matter. -/
private lemma exists_induced_color (hc : c ∈ 𝔐.funs)
    (hk : ∀ s, IsIncTuple n Set.univ s → c s < k) (hD : D ∈ 𝔐.sets)
    (hdep : DependsOn c n (m + 1) D) :
    ∃ h ∈ 𝔐.funs, (∀ p, h p < k + 1) ∧
      ∀ u s, IsIncTuple n D s → (∀ i < m, znth s i = znth u i) → h ⟪u, znth s m⟫ = c s := by
  classical
  have hcd := Model.DefinableFn.of_mem_funs hc
  let T (p s : 𝔐.N) : Prop := IsIncTuple n D s ∧ (∀ i < m, znth s i = znth (π₁ p) i) ∧
    znth s m = π₂ p
  have hT : 𝔐.DefinableRel .arith T := by unfold T IsIncTuple; rm_definability
  have hex (p : 𝔐.N) : ∃ s, (T p s ∨ ¬∃ t, T p t) ∧ ∀ s' < s, ¬(T p s' ∨ ¬∃ t, T p t) := by
    obtain ⟨t, ht⟩ : ∃ s, T p s ∨ ¬∃ t, T p t := by
      by_cases h : ∃ t, T p t
      exacts [h.imp fun _ ↦ .inl, ⟨0, .inr h⟩]
    exact ACA₀.least_number (P := fun s ↦ T p s ∨ ¬∃ t, T p t) ht (by rm_definability)
  choose S hS hSmin using hex
  have hSd : DefinableFn (k := 1) fun v ↦ S (v 0) := RCA₀.definableFn_of_least hS hSmin
    (ACA₀.deltaDefinable (by rm_definability)).1
  refine ⟨fun p ↦ min (c (S p)) k, RCA₀.fun_mem (by simp only [min_def]; rm_definability),
    fun p ↦ lt_succ_iff_le.2 (min_le_right _ _), fun u s hs hsu ↦ ?_⟩
  have hTs : T ⟪u, znth s m⟫ s := ⟨hs, by simpa using hsu, by simp⟩
  obtain ⟨hS1, hS2, hS3⟩ := (hS ⟪u, znth s m⟫).resolve_right (not_not.2 ⟨s, hTs⟩)
  have : c s = c (S ⟪u, znth s m⟫) := hdep _ _ hs hS1 fun i hi ↦ by
    rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
    · rw [hTs.2.1 i hi, hS2 i hi]
    · rw [hS3, pi₂_pair]
  change min (c (S ⟪u, znth s m⟫)) k = c s
  rw [← this, min_eq_left (hk _ (hs.mono (Set.subset_univ _))).le]

/-- Let `x < z` be admissible for the sequence `σ`, and suppose that `h ⟪u, x⟫ = h ⟪u, z⟫` for the
induced color `h` and every sequence `u` of `m` entries of `σ`. Then `z` is admissible for `σ ⁀' x`,
the sequence `σ` followed by `x`. The bound `2 ^ ⟪m, σ⟫` is above the codes of all these `u`. -/
private lemma Admissible.seqCons {h : 𝔐.N → 𝔐.N} (hσ : Seq σ) (hmn : m < n)
    (hh : ∀ u s, IsIncTuple n D s → (∀ i < m, znth s i = znth u i) → h ⟪u, znth s m⟫ = c s)
    {x z : 𝔐.N} (hx : Admissible c n m D σ x) (hz : Admissible c n m D σ z) (hxz : x < z)
    (hag : ∀ u < Exp.exp ⟪m, σ⟫, h ⟪u, z⟫ = h ⟪u, x⟫) : Admissible c n m D (σ ⁀' x) z := by
  refine ⟨hz.1, fun y hy ↦ ?_, fun s t hs ht hst hsm htm ↦ ?_⟩
  · rcases (isEntry_seqCons hσ).1 hy with hy | rfl
    exacts [hz.2.1 y hy, hxz]
  -- the first `m` entries of `s` are entries of `σ`, as they are below entry `m`
  have hlt (i) (hi : i < m) : IsEntry σ (znth s i) := by
    refine ((isEntry_seqCons hσ).1 (hst i hi).2).resolve_right fun h ↦ ?_
    have h1 := hs.2.2.2 m hmn i hi
    rcases (isEntry_seqCons hσ).1 hsm with h2 | h2
    · exact absurd (h ▸ h1) (hx.2.1 _ h2).not_gt
    · exact absurd h1 (by rw [h, h2]; exact _root_.lt_irrefl _)
  rcases (isEntry_seqCons hσ).1 hsm with hsm | hsm
  · exact hz.2.2 s t hs ht (fun i hi ↦ ⟨(hst i hi).1, hlt i hi⟩) hsm htm
  · obtain ⟨u, hu, hul, huz⟩ := RCA₀.exists_seq (f := fun i ↦ znth s i) m
    have hub : u < Exp.exp ⟪m, σ⟫ := lt_exp_iff.2 fun p hp ↦ by
      obtain ⟨hi, hy⟩ := hu.pair_mem_iff.1 (by simpa using hp : ⟪π₁ p, π₂ p⟫ ∈ u)
      rw [hul] at hi
      obtain ⟨j, hj, hjy⟩ := hlt _ hi
      rw [← pair_unpair p, hy, huz _ hi, ← hjy]
      exact pair_lt_pair hi ((le_pair_right _ _).trans_lt (lt_of_mem (hσ.znth hj)))
    rw [← hh u s hs fun i hi ↦ (huz i hi).symm,
      ← hh u t ht fun i hi ↦ (hst i hi).1.symm.trans (huz i hi).symm, hsm, htm]
    exact (hag u hub).symm

/-- Every good sequence `σ` has a good extension `σ ⁀' x`.

Proof: each sequence `u` of `m` entries of `σ` gives a coloring `y ↦ h ⟪u, y⟫` of the admissible
numbers, where `h` is the induced color. By the pigeonhole principle for these finitely many
colorings ([`ACA₀.exists_iterated_color`](##ReverseMath.ACA₀.exists_iterated_color)), some
admissible `x` has the same color as infinitely many larger admissible `z`, in each of the
colorings. These `z` are admissible for `σ ⁀' x` (`Admissible.seqCons`). -/
private lemma exists_good_child (hc : c ∈ 𝔐.funs)
    (hk : ∀ s, IsIncTuple n Set.univ s → c s < k) (hD : D ∈ 𝔐.sets)
    (hdep : DependsOn c n (m + 1) D) (hmn : m < n) (hσ : GoodSeq c n m D σ) :
    ∃ x, GoodSeq c n m D (σ ⁀' x) := by
  have hcd := Model.DefinableFn.of_mem_funs hc
  obtain ⟨⟨hseq, -, hσD, hinc⟩, hadm⟩ := hσ
  have hYs : {y | Admissible c n m D σ y} ∈ 𝔐.sets := by
    unfold Admissible IsIncTuple IsEntry
    exact ACA₀.setOf_mem
  obtain ⟨h, hh, hhk, hhc⟩ := exists_induced_color hc hk hD hdep
  obtain ⟨x, hx, hxinf⟩ := ACA₀.exists_iterated_color hYs hadm hh (k := k + 1)
    (fun i y _ ↦ hhk ⟪i, y⟫) (Exp.exp ⟪m, σ⟫)
  refine ⟨x, ⟨hseq.seqCons x, rfl, ?_, ?_⟩, fun b ↦ ?_⟩
  · rw [hseq.lh_seqCons]
    intro i hi
    rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
    · rw [hseq.znth_seqCons_of_lt hi]; exact hσD i hi
    · rw [hseq.znth_seqCons_lh]; exact hx.1
  · rw [hseq.lh_seqCons]
    intro i hi j hj
    rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
    · rw [hseq.znth_seqCons_of_lt hi, hseq.znth_seqCons_of_lt (hj.trans hi)]
      exact hinc i hi j hj
    · rw [hseq.znth_seqCons_lh, hseq.znth_seqCons_of_lt hj]
      exact hx.2.1 _ ⟨j, hj, rfl⟩
  · obtain ⟨z, ⟨hz, hxz, hag⟩, hbz⟩ := hxinf b
    exact ⟨z, Admissible.seqCons hseq hmn hhc hx hz hxz hag, hbz⟩

/-- Let `f` be an increasing function all of whose initial segments are good. Then on the range `D'`
of `f` the color depends only on the first `m` entries.

Proof: let the `n`-tuples `s` and `t` from `D'` agree on the first `m` entries. A long enough
initial segment `σ` of `f` contains the first `m + 1` entries of both. Take `z` admissible for `σ`,
and an `n`-tuple `w` that starts with the first `m` entries of `s`, followed by `z`. By
admissibility, `s` and `t` both have the color of `w`. -/
private lemma dependsOn_range (hD : D ∈ 𝔐.sets) (hinf : IsInfinite D) (hmn : m < n)
    {f : 𝔐.N → 𝔐.N} (hmono : StrictMono f)
    (hpath : IsFunPath {τ | GoodSeq c n m D τ} f) (hfD : Set.range f ⊆ D) :
    DependsOn c n m (Set.range f) := by
  intro s t hs ht hst
  obtain ⟨i, hi⟩ := hs.2.2.1 m hmn
  obtain ⟨j, hj⟩ := ht.2.2.1 m hmn
  obtain ⟨σ, ⟨-, hadm⟩, hl, hz⟩ := hpath (max i j + 1)
  have hent {x} (hx : x ∈ Set.range f) (hxm : x ≤ f (max i j)) : IsEntry σ x := by
    obtain ⟨l, rfl⟩ := hx
    have hl' := lt_succ_iff_le.2 (hmono.le_iff_le.1 hxm)
    exact ⟨l, hl ▸ hl', hz l hl'⟩
  have hsm : znth s m ≤ f (max i j) := hi ▸ hmono.monotone (le_max_left _ _)
  have htm : znth t m ≤ f (max i j) := hj ▸ hmono.monotone (le_max_right _ _)
  have hslt (l) (hl : l < m) : IsEntry σ (znth s l) :=
    hent (hs.2.2.1 l (hl.trans hmn)) ((hs.2.2.2 m hmn l hl).le.trans hsm)
  obtain ⟨z, hadz, -⟩ := hadm 0
  obtain ⟨w, hw, hws, hwm⟩ := exists_isIncTuple_replace hD hinf (hs.mono hfD) hmn hadz.1
    fun l hl ↦ hadz.2.1 _ (hslt l hl)
  exact (hadz.2.2 s w (hs.mono hfD) hw (fun l hl ↦ ⟨(hws l hl).symm, hslt l hl⟩)
      (hent (hs.2.2.1 m hmn) hsm) hwm).trans
    (hadz.2.2 t w (ht.mono hfD) hw
      (fun l hl ↦ ⟨(hst l hl).symm.trans (hws l hl).symm, hst l hl ▸ hslt l hl⟩)
      (hent (ht.2.2.1 m hmn) htm) hwm).symm

/-- **One step**: suppose that on the infinite set `D` the color depends only on the first `m + 1`
entries. Let `D'` be the set of all entries of the *leftmost* good sequences, those in which each
entry is the least number that keeps the sequence good. Then `D'` is infinite, and on `D'` the color
depends only on the first `m` entries.

Proof: every good sequence has a good extension (`exists_good_child`), so there is a leftmost path
through the good sequences. Its range is `D'`, and `dependsOn_range` applies. -/
private lemma dependsOn_step (hc : c ∈ 𝔐.funs) (hk : ∀ s, IsIncTuple n Set.univ s → c s < k)
    (hD : D ∈ 𝔐.sets) (hinf : IsInfinite D) (hdep : DependsOn c n (m + 1) D) (hmn : m < n)
    {D' : Set 𝔐.N}
    (hD' : D' = {x | ∃ σ, IsLeftmostNode {τ | GoodSeq c n m D τ} σ ∧ IsEntry σ x}) :
    IsInfinite D' ∧ DependsOn c n m D' := by
  have hE : {τ | GoodSeq c n m D τ} ∈ 𝔐.sets := ACA₀.setOf_mem (goodSeq_definable hc hD)
  have hroot : GoodSeq c n m D ∅ := ⟨⟨seq_empty, rfl, by simp, by simp⟩, fun b ↦ by
    obtain ⟨y, hy, hby⟩ := hinf b
    exact ⟨y, ⟨hy, fun x ⟨i, hi, _⟩ ↦ absurd hi (by simp),
      fun s t _ _ _ ⟨i, hi, _⟩ ↦ absurd hi (by simp)⟩, hby⟩⟩
  obtain ⟨f, hf, hpath, hrange⟩ := RCA₀.exists_leftmost_isFunPath hE hroot
    fun σ hσ ↦ exists_good_child hc hk hD hdep hmn hσ
  obtain rfl : D' = Set.range f := hD'.trans (Set.ext fun x ↦ (hrange x).symm)
  have hmono : StrictMono f := fun i j hij ↦ by
    obtain ⟨s, ⟨⟨-, -, -, hs⟩, -⟩, hl, hz⟩ := hpath (j + 1)
    rw [hl] at hs
    have := hs j (lt_add_one j) i hij
    rwa [hz i (hij.trans (lt_add_one j)), hz j (lt_add_one j)] at this
  refine ⟨fun b ↦ ⟨f (b + 1), ⟨_, rfl⟩,
    (lt_add_one b).trans_le (RCA₀.le_apply_of_strictMono hf hmono _)⟩,
    dependsOn_range hD hinf hmn hmono hpath ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨s, ⟨⟨-, -, hs, -⟩, -⟩, hl, hz⟩ := hpath (i + 1)
  rw [← hz i (lt_add_one i)]
  exact hs i (hl ▸ lt_add_one i)

end Step

/-! ## `ACA₀′` proves `RT` -/

/-- **`ACA₀′` proves Ramsey's theorem for all exponents of the model** ([Hirschfeldt2014], Theorem
6.27, one direction).

Proof: the step `D ↦ D'` (`dependsOn_step`) is an arithmetical operator, so `ACA₀′` iterates it `n`
times ([`ACA₀Prime.exists_iterate`](##ReverseMath.ACA₀Prime.exists_iterate)), starting from
`D₀ = ℕ`. By arithmetical induction on `i ≤ n`, the set `Dᵢ` is infinite, and on `Dᵢ` the color
depends only on the first `n - i` entries. For `i = n` it depends on no entry, so `Dₙ` is
homogeneous. -/
theorem ACA₀Prime.rtAll [ACA₀Prime 𝔐] : RTAll 𝔐 := fun n k c hc hk ↦ by
  have hcd := Model.DefinableFn.of_mem_funs hc
  -- column `i` of `Y` is `Dᵢ`
  obtain ⟨Y, hY, h0, hs⟩ := ACA₀Prime.exists_iterate
    (Φ := fun D i x ↦ ∃ m ≤ n, m + i + 1 = n ∧
      ∃ σ, IsLeftmostNode {τ | GoodSeq c n m D τ} σ ∧ IsEntry σ x) (RCA₀.univ_mem (𝔐 := 𝔐)) n
    (by
      unfold IsLeftmostNode GoodSeq Admissible IsIncTuple IsEntry
      simp only [Set.mem_ofPred_eq]
      rm_definability)
  have key : ∀ i, i ≤ n → IsInfinite (column Y i) ∧
      ∀ m, m + i = n → DependsOn c n m (column Y i) := fun i ↦ by
    refine ACA₀.induction (P := fun i ↦ i ≤ n → IsInfinite (column Y i) ∧
      ∀ m, m + i = n → DependsOn c n m (column Y i)) (fun _ ↦ ?_) (fun i ih hi ↦ ?_) i
      (by unfold IsInfinite DependsOn IsIncTuple; rm_definability)
    · rw [h0]
      refine ⟨fun b ↦ ⟨b + 1, trivial, lt_add_one b⟩, fun m hm s t hs ht hst ↦ ?_⟩
      obtain rfl : m = n := by simpa using hm
      rw [hs.1.ext_znth ht.1 (hs.2.1.trans ht.2.1.symm) (by rwa [hs.2.1])]
    obtain ⟨hinf, hdep⟩ := ih (succ_le_iff_lt.1 hi).le
    obtain ⟨m, rfl⟩ : ∃ m, n = m + i + 1 := by
      obtain ⟨m, hm⟩ := le_iff_exists_add.1 hi
      exact ⟨m, by rw [hm, add_assoc m i 1, add_comm]⟩
    have hD' : column Y (i + 1) =
        {x | ∃ σ, IsLeftmostNode {τ | GoodSeq c (m + i + 1) m (column Y i) τ} σ ∧ IsEntry σ x} := by
      rw [hs i (succ_le_iff_lt.1 hi)]
      ext x
      exact ⟨fun ⟨m', _, hm', h⟩ ↦ (by simpa using hm' : m' = m) ▸ h,
        fun h ↦ ⟨m, by rw [add_assoc]; exact le_add_right le_rfl, rfl, h⟩⟩
    have := dependsOn_step hc hk (RCA₀.column_mem hY i) hinf (hdep (m + 1) (add_right_comm _ _ _))
      ((le_add_right le_rfl).trans_lt (lt_add_one _)) hD'
    refine ⟨this.1, fun m' h ↦ ?_⟩
    obtain rfl : m' = m := by simpa [← add_assoc] using h
    exact this.2
  obtain ⟨hinf, hdep⟩ := key n le_rfl
  refine ⟨_, RCA₀.column_mem hY n, hinf, ?_⟩
  by_cases h : ∃ t, IsIncTuple n (column Y n) t
  · obtain ⟨t, ht⟩ := h
    exact ⟨c t, fun s hs ↦ hdep 0 (by simp) s t hs ht fun i hi ↦ absurd hi (not_neg i)⟩
  · exact ⟨0, fun s hs ↦ (h ⟨s, hs⟩).elim⟩

/-- `ACA₀′` proves `RT`, as a `⊨ₛ` statement. -/
theorem aca₀Prime_entails_rtAll : ACA₀Prime ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RTAll 𝔐 :=
  fun _ _ ↦ ⟨inferInstance, ACA₀Prime.rtAll⟩

end ReverseMath
