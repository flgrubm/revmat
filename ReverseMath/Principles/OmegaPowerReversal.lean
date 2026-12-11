module

public import ReverseMath.Principles.OmegaPower

/-!
# Well-orderedness of `ω^X` implies arithmetical comprehension

Over [`RCA₀`](##ReverseMath.RCA₀), the statement that `ω^X` is a well-ordering for every
well-ordering `X` is equivalent to [`ACA`](##ReverseMath.ACA). This is a theorem of Girard
([Girard1987]; [Hirst1994]; [MarconeMontalban2011], Theorem 1.1).

## Main results

* `RCA₀.aca_of_omegaPowWO`: the reversal, over `RCA₀`.
* `RCA₀.omegaPowWO_iff_aca`: the equivalence with `ACA` over `RCA₀`.
* `aca₀_iff_omegaPowWO`: `ACA₀` is `RCA₀` plus the well-orderedness of `ω^X`.

## Implementation notes

`ACA` is equivalent to the existence of the range of every injective function `f`
([`RCA₀.aca_iff_rangeInj`](##ReverseMath.RCA₀.aca_iff_rangeInj)). For a given `f`, the proof builds
a linear ordering `X` such that

1. a descending sequence in `X` computes the range of `f`, and
2. `ω^X` has a descending sequence, in every model of `RCA₀`.

If the range did not exist, then `X` would be a well-ordering by 1, and `ω^X` would not be one by 2.

**The guesses.** At stage `s`, the values `f 0, …, f (s - 1)` are known. A *guess* is a pair
`⟪v, s⟫` of a *number* `v` and a *stage* `s`. It says that no number below `v` is a value `f r` with
`r ≥ s`. A correct guess decides which numbers below `v` are in the range: those that are already
known at stage `s`. To have only one pair for the same information, `s` is the first possible stage
`≥ v`, that is, `s = v` or `f (s - 1) < v`. For example, let `f 0 = 1`, `f 1 = 0` and `f 2 = 3`. The
guess `⟪1, 1⟫` says that `0` does not appear from stage `1` on. It is wrong, because `f 1 = 0`. The
guess `⟪1, 2⟫` is correct, because `f` is injective and `0` has already appeared.

**The ordering `X`.** The elements of `X` are the guesses. Of two guesses `⟪v, s⟫` and `⟪w, t⟫`:

* if a value below both `v` and `w` appears between the stages `s` and `t`, then the guess with the
  earlier stage, which is wrong, is smaller;
* otherwise, the guess with the larger number is smaller.

In the example, `⟪1, 1⟫ < ⟪3, 3⟫ < ⟪2, 2⟫ < ⟪1, 2⟫ < ⟪0, 0⟫`.

**A descending sequence in `X` computes the range.** If a guess is wrong because of `f r`, then all
smaller guesses have stages `≤ r`, so there are only finitely many. So in a descending sequence all
guesses are correct, their numbers increase, and they decide the range of `f`.

**The descending sequence in `ω^X`.** At a stage `s` there is one current guess for each `v ≤ s`:
the one that the known values do not refute. Guesses for larger numbers are smaller. The element of
`ω^X` at stage `s` is the sequence of the current guesses for certain numbers
`c₀ ≤ c₁ ≤ ⋯ ≤ c_{s+1}` (`bound`):

* for `i < s`, `cᵢ` is `i + 1` if `i` is already known to be a value of `f`, and `i` otherwise;
* `c_s = c_{s+1} = s`.

In the example:

| `s` | known values | `c₀, …, c_{s+1}` | sequence of guesses |
|---|---|---|---|
| `0` | none | `0, 0` | `⟨⟪0, 0⟫, ⟪0, 0⟫⟩` |
| `1` | `1` | `0, 1, 1` | `⟨⟪0, 0⟫, ⟪1, 1⟫, ⟪1, 1⟫⟩` |
| `2` | `1, 0` | `1, 2, 2, 2` | `⟨⟪1, 2⟫, ⟪2, 2⟫, ⟪2, 2⟫, ⟪2, 2⟫⟩` |
| `3` | `1, 0, 3` | `1, 2, 2, 3, 3` | `⟨⟪1, 2⟫, ⟪2, 2⟫, ⟪2, 2⟫, ⟪3, 3⟫, ⟪3, 3⟫⟩` |

Each sequence is lexicographically below the one before it, although it is longer, because the first
entry that changes becomes smaller. These entries are `⟪0, 0⟫ > ⟪1, 1⟫` at place `1`, then
`⟪0, 0⟫ > ⟪1, 2⟫` at place `0`, then `⟪2, 2⟫ > ⟪3, 3⟫` at place `3`. In general, from `s` to
`s + 1`:

* If `f s < s`, as for `s = 1`, then the entry at place `f s` changes from the guess for `f s` to
  the guess for `f s + 1`, which is smaller. The earlier entries stay, because they are guesses for
  numbers `≤ f s`, which the value `f s` does not refute. The later entries are guesses for larger
  numbers. They are refuted and replaced, but they do not matter in the lexicographic ordering.
* If `f s ≥ s`, as for `s = 0` and `s = 2`, then no current guess is refuted, and the entries before
  place `s` stay. One of the last two entries changes from the guess for `s` to the guess for
  `s + 1`, which is smaller: the one at place `s` if `s` is now known to be a value of `f`, and the
  one at place `s + 1` otherwise.

**Comparison with the literature.** The proof follows [MarconeMontalban2011], §4, a modification of
the proof in [Hirst1994]. There, the guesses concern the Turing jump and are coded as finite
sequences, and the sequence in `ω^X` drops an entry instead of replacing it.

## See also

* [`Principles.OmegaPower`](##ReverseMath.Principles.OmegaPower): the ordering `ω^X`, and the proof
  in `ACA₀` that it is a well-ordering.
* [`Principles.ACA`](##ReverseMath.Principles.ACA): the existence of ranges of injective functions.

## References

* [Girard1987]
* [Hirst1994]
* [MarconeMontalban2011]
-/

public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic Model

/-! ### The ordering of the guesses -/

section Guesses

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {f : 𝔐.N → 𝔐.N} {v w s t u q : 𝔐.N}

/-- `f` takes no value below `v` at the stages `r` with `s ≤ r < t`. -/
private def Quiet (f : 𝔐.N → 𝔐.N) (v s t : 𝔐.N) : Prop := ∀ r < t, s ≤ r → v ≤ f r

/-- `⟪v, s⟫` is a guess: `s` is the first stage `≥ v` from which on `f` was quiet below `v`, that
is, `s = v`, or `s > v` and `f (s - 1) < v`. -/
private def IsGuess (f : 𝔐.N → 𝔐.N) (v s : 𝔐.N) : Prop :=
  v ≤ s ∧ ∀ r < s, v ≤ r → ¬Quiet f v r s

/-- The strict ordering of the guesses: `⟪v, s⟫` is smaller than `⟪w, t⟫` if `s < t` and `f` takes a
value below both `v` and `w` at a stage from `s` to `t - 1`, or if `w < v` and `f` takes no value
below `w` between the two stages. -/
private def GuessLT (f : 𝔐.N → 𝔐.N) (v s w t : 𝔐.N) : Prop :=
  (s < t ∧ ∃ r < t, s ≤ r ∧ f r < v ∧ f r < w) ∨ (w < v ∧ Quiet f w s t ∧ Quiet f w t s)

/-- The ordering of the guesses, as a set of pairs. -/
private def guessOrd (f : 𝔐.N → 𝔐.N) : Set 𝔐.N :=
  ordOf (fun x ↦ IsGuess f (π₁ x) (π₂ x)) fun x y ↦ GuessLT f (π₁ x) (π₂ x) (π₁ y) (π₂ y)

/-- No guess is smaller than itself. -/
private lemma GuessLT.irrefl : ¬GuessLT f v s v s := by
  rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact _root_.lt_irrefl _ h

/-- The ordering of the guesses is transitive. The proof distinguishes for each of the two steps
whether a common value or the numbers decide. -/
private lemma GuessLT.trans (h₁ : GuessLT f v s w t) (h₂ : GuessLT f w t u q) :
    GuessLT f v s u q := by
  rcases h₁ with ⟨hst, r, hrt, hsr, hrv, hrw⟩ | ⟨hwv, h₁, h₁'⟩ <;>
    rcases h₂ with ⟨htq, r', hrq, htr, hrw', hru⟩ | ⟨huw, h₂, h₂'⟩
  · refine .inl ⟨hst.trans htq, ?_⟩
    rcases le_total (f r) (f r') with h | h
    · exact ⟨r, hrt.trans htq, hsr, hrv, h.trans_lt hru⟩
    · exact ⟨r', hrq, hst.le.trans htr, h.trans_lt hrv, hru⟩
  · by_cases hu : ∃ r < t, s ≤ r ∧ f r < v ∧ f r < u
    · obtain ⟨r, hrt, hsr, hrv, hru⟩ := hu
      have hq : r < q := not_le.1 fun hqr ↦ not_lt.2 (h₂' r hrt hqr) hru
      exact .inl ⟨hsr.trans_lt hq, r, hq, hsr, hrv, hru⟩
    · push Not at hu
      have huv : u < v := (hu r hrt hsr hrv).trans_lt hrv
      have hq (r : 𝔐.N) (hrt : r < t) (hsr : s ≤ r) : u ≤ f r :=
        not_lt.1 fun h ↦ not_lt.2 (hu r hrt hsr (h.trans huv)) h
      exact .inr ⟨huv, fun r hr hsr ↦ (lt_or_ge r t).elim (hq r · hsr) (h₂ r hr),
        fun r hr hqr ↦ h₂' r (hr.trans hst) hqr⟩
  · have h : s ≤ r' := not_lt.1 fun h ↦ not_lt.2 (h₁' r' h htr) hrw'
    exact .inl ⟨h.trans_lt hrq, r', hrq, h, hrw'.trans hwv, hru⟩
  · exact .inr ⟨huw.trans hwv,
      fun r hr hsr ↦ (lt_or_ge r t).elim (fun h ↦ huw.le.trans (h₁ r h hsr)) (h₂ r hr),
      fun r hr hqr ↦ (lt_or_ge r t).elim (h₂' r · hqr) (fun h ↦ huw.le.trans (h₁' r hr h))⟩

/-- Two guesses for the same number `v` are equal if `f` takes no value below `v` between their
stages. -/
private lemma IsGuess.eq_of_quiet (h : IsGuess f v s) (h' : IsGuess f v t) (hq : Quiet f v s t)
    (hq' : Quiet f v t s) : s = t := by
  rcases lt_trichotomy s t with hlt | heq | hlt
  · exact absurd hq (h'.2 s hlt h.1)
  · exact heq
  · exact absurd hq' (h.2 t hlt h'.1)

/-- Two guesses are equal or comparable. -/
private lemma GuessLT.total (h : IsGuess f v s) (h' : IsGuess f w t) :
    (v = w ∧ s = t) ∨ GuessLT f v s w t ∨ GuessLT f w t v s := by
  by_cases h₁ : ∃ r < t, s ≤ r ∧ f r < v ∧ f r < w
  · obtain ⟨r, hr, hsr, hlt⟩ := h₁
    exact .inr (.inl (.inl ⟨hsr.trans_lt hr, r, hr, hsr, hlt⟩))
  by_cases h₂ : ∃ r < s, t ≤ r ∧ f r < w ∧ f r < v
  · obtain ⟨r, hr, hsr, hlt⟩ := h₂
    exact .inr (.inr (.inl ⟨hsr.trans_lt hr, r, hr, hsr, hlt⟩))
  push Not at h₁ h₂
  rcases lt_trichotomy v w with hvw | rfl | hvw
  · refine .inr (.inr (.inr ⟨hvw, fun r hr htr ↦ not_lt.1 fun h ↦ ?_,
      fun r hr hsr ↦ not_lt.1 fun h ↦ ?_⟩))
    · exact not_lt.2 (h₂ r hr htr (h.trans hvw)) h
    · exact not_lt.2 (h₁ r hr hsr h) (h.trans hvw)
  · refine .inl ⟨rfl, h.eq_of_quiet h' (fun r hr hsr ↦ not_lt.1 fun h ↦ ?_)
      fun r hr htr ↦ not_lt.1 fun h ↦ ?_⟩
    · exact not_lt.2 (h₁ r hr hsr h) h
    · exact not_lt.2 (h₂ r hr htr h) h
  · refine .inr (.inl (.inr ⟨hvw, fun r hr htr ↦ not_lt.1 fun h ↦ ?_,
      fun r hr hsr ↦ not_lt.1 fun h ↦ ?_⟩))
    · exact not_lt.2 (h₁ r hr htr (h.trans hvw)) h
    · exact not_lt.2 (h₂ r hr hsr h) (h.trans hvw)

/-- The ordering of the guesses is linear. -/
private lemma lo_guessOrd : LO (guessOrd f) :=
  lo_ordOf (fun _ ↦ GuessLT.irrefl) (fun _ _ _ ↦ GuessLT.trans) fun x y hx hy ↦
    (GuessLT.total hx hy).imp_left fun ⟨h₁, h₂⟩ ↦ by rw [← pair_unpair x, h₁, h₂, pair_unpair]

/-- The strict ordering of `guessOrd f` is `GuessLT f`, for guesses. -/
private lemma ordLT_guessOrd {x y : 𝔐.N} : OrdLT (guessOrd f) x y ↔
    IsGuess f (π₁ x) (π₂ x) ∧ IsGuess f (π₁ y) (π₂ y) ∧ GuessLT f (π₁ x) (π₂ x) (π₁ y) (π₂ y) :=
  ordLT_ordOf fun _ ↦ GuessLT.irrefl

/-- Of two guesses that are not refuted before a common stage `q`, the one for the larger number is
smaller. -/
private lemma GuessLT.of_lt (hvw : v < w) (hs : Quiet f v s q) (ht : Quiet f w t q) (hsq : s ≤ q)
    (htq : t ≤ q) : GuessLT f w t v s :=
  .inr ⟨hvw, fun r hr htr ↦ hvw.le.trans (ht r (hr.trans_le hsq) htr),
    fun r hr hsr ↦ hs r (hr.trans_le htq) hsr⟩

end Guesses

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {f : 𝔐.N → 𝔐.N}

/-- The ordering of the guesses is a set of the model. -/
private lemma guessOrd_mem (hf : f ∈ 𝔐.funs) : guessOrd f ∈ 𝔐.sets := by
  have := Model.DefinableFn.of_mem_funs hf
  unfold guessOrd ordOf IsGuess GuessLT Quiet
  exact RCA₀.setOf_mem

/-! ### A descending sequence of guesses gives the range of `f` -/

/-- **A descending sequence of guesses gives the range of `f`.**

Proof: let `p` be a descending sequence. Every guess `p n` is correct. Otherwise some `f r` refutes
it, and all later guesses in the sequence have stages `≤ r`. But a descending sequence takes
arbitrarily large values (`RCA₀.exists_le_of_descending`). As all guesses are correct, their numbers
increase, so the number of `p (y + 1)` is larger than `y`. Hence `y` is in the range iff `y = f r`
for some `r` before the stage of `p (y + 1)`. -/
private lemma range_mem_of_not_wf (hf : f ∈ 𝔐.funs) (h : ¬WF (guessOrd f)) :
    Set.range f ∈ 𝔐.sets := by
  obtain ⟨p, hp, hdesc⟩ := not_not.1 h
  have := Model.DefinableFn.of_mem_funs hf
  have := Model.DefinableFn.of_mem_funs hp
  have hlt (n : 𝔐.N) := (ordLT_guessOrd.1 (hdesc n)).2.2
  -- every guess `p n` is correct
  have hcorrect (n r : 𝔐.N) (hr : π₂ (p n) ≤ r) : π₁ (p n) ≤ f r := by
    by_contra! hfr
    have hbound (m : 𝔐.N) : p (n + 1 + m) < ⟪r, r⟫ + 1 := by
      have hlt' : OrdLT (guessOrd f) (p (n + 1 + m)) (p n) :=
        RCA₀.ordLT_of_lt_of_descending (guessOrd_mem hf) lo_guessOrd hp hdesc
          ((lt_add_one n).trans_le (le_add_right le_rfl))
      obtain ⟨hg, -, hl⟩ := ordLT_guessOrd.1 hlt'
      have hs : π₂ (p (n + 1 + m)) ≤ r := by
        refine not_lt.1 fun hrs ↦ ?_
        rcases hl with ⟨h, -⟩ | ⟨-, -, h⟩
        · exact _root_.lt_irrefl _ (h.trans_le (hr.trans hrs.le))
        · exact not_lt.2 (h r hrs hr) hfr
      rw [← pair_unpair (p (n + 1 + m))]
      exact lt_succ_iff_le.2 (pair_le_pair (hg.1.trans hs) hs)
    obtain ⟨m, hm⟩ := RCA₀.exists_le_of_descending (guessOrd_mem hf) lo_guessOrd
      (f := fun m ↦ p (n + 1 + m)) (RCA₀.fun_mem)
      (fun m ↦ by simpa only [← add_assoc] using hdesc (n + 1 + m)) (⟪r, r⟫ + 1)
    exact not_lt.2 hm (hbound m)
  have hmono : StrictMono fun n ↦ π₁ (p n) := by
    refine RCA₀.strictMono_of_lt_succ RCA₀.fun_mem fun n ↦ ?_
    rcases hlt n with ⟨-, r, -, hr, hfr, -⟩ | ⟨h, -⟩
    · exact absurd hfr (not_lt.2 (hcorrect _ r hr))
    · exact h
  have hle (n : 𝔐.N) : n ≤ π₁ (p n) :=
    RCA₀.le_apply_of_strictMono (f := fun n ↦ π₁ (p n)) RCA₀.fun_mem hmono n
  have hrange : Set.range f = {y | ∃ r < π₂ (p (y + 1)), f r = y} := by
    ext y
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, not_le.1 fun h ↦ ?_, hr⟩, fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩⟩
    exact not_lt.2 ((hle (y + 1)).trans ((hcorrect _ r h).trans hr.le)) (lt_add_one y)
  rw [hrange]
  exact RCA₀.setOf_mem

/-! ### A descending sequence in `ω^X` -/

section Descending

open Classical in
/-- The number `cᵢ = bound f s i`: the `i`-th guess in the sequence of stage `s` is about the
numbers below it. For `i < s` it is `i + 1` if `i` is one of the values `f 0, …, f (s - 1)`, and `i`
otherwise; for `i ≥ s` it is `s`. -/
private noncomputable def bound (f : 𝔐.N → 𝔐.N) (s i : 𝔐.N) : 𝔐.N :=
  if i < s then (if ∃ r < s, f r = i then i + 1 else i) else s

variable {v w s i j : 𝔐.N}

/-- `bound f s i = i + 1` if `i < s` is a value of `f` before stage `s`. -/
private lemma bound_of_mem (hi : i < s) (h : ∃ r < s, f r = i) : bound f s i = i + 1 := by
  simp [bound, hi, h]

/-- `bound f s i = i` if `i < s` is not a value of `f` before stage `s`. -/
private lemma bound_of_notMem (hi : i < s) (h : ¬∃ r < s, f r = i) : bound f s i = i := by
  simp only [bound, hi, h, ↓reduceIte]

/-- `bound f s i = s` for `i ≥ s`. -/
private lemma bound_of_le (hi : s ≤ i) : bound f s i = s := by
  simp [bound, not_lt.2 hi]

/-- `bound f s i` is at most `s`. -/
private lemma bound_le (s i : 𝔐.N) : bound f s i ≤ s := by
  by_cases hi : i < s
  · by_cases h : ∃ r < s, f r = i
    · exact (bound_of_mem hi h).trans_le (succ_le_iff_lt.2 hi)
    · exact (bound_of_notMem hi h).trans_le hi.le
  · exact (bound_of_le (not_lt.1 hi)).le

/-- `bound f s i` is at most `i + 1`. -/
private lemma bound_le_succ (s i : 𝔐.N) : bound f s i ≤ i + 1 := by
  by_cases hi : i < s
  · by_cases h : ∃ r < s, f r = i
    · exact (bound_of_mem hi h).le
    · exact (bound_of_notMem hi h).trans_le (lt_add_one i).le
  · exact (bound_of_le (not_lt.1 hi)).trans_le ((not_lt.1 hi).trans (lt_add_one i).le)

/-- `bound f s i` is at least `i`, for `i ≤ s`. -/
private lemma le_bound (hi : i ≤ s) : i ≤ bound f s i := by
  rcases hi.lt_or_eq with hi | rfl
  · by_cases h : ∃ r < s, f r = i
    · exact (lt_add_one i).le.trans (bound_of_mem hi h).ge
    · exact (bound_of_notMem hi h).ge
  · exact (bound_of_le le_rfl).ge

/-- `bound f s i` does not decrease when `i` grows. -/
private lemma bound_mono (s : 𝔐.N) (hij : i < j) : bound f s i ≤ bound f s j := by
  by_cases hj : j < s
  · exact (bound_le_succ s i).trans ((succ_le_iff_lt.2 hij).trans (le_bound hj.le))
  · exact (bound_le s i).trans (bound_of_le (not_lt.1 hj)).ge

/-- For `i < s`, the new value `f s` changes `bound f s i` only if `i = f s`. -/
private lemma bound_succ (hi : i < s) (hne : f s ≠ i) : bound f (s + 1) i = bound f s i := by
  have hi' : i < s + 1 := hi.trans (lt_add_one s)
  by_cases h : ∃ r < s, f r = i
  · obtain ⟨r, hr, h'⟩ := h
    rw [bound_of_mem hi ⟨r, hr, h'⟩, bound_of_mem hi' ⟨r, hr.trans (lt_add_one s), h'⟩]
  · have h' : ¬∃ r < s + 1, f r = i := by
      rintro ⟨r, hr, hri⟩
      rcases (lt_succ_iff_le.1 hr).lt_or_eq with hr | rfl
      · exact h ⟨r, hr, hri⟩
      · exact hne hri
    rw [bound_of_notMem hi h, bound_of_notMem hi' h']

/-- The stage of the guess about the numbers below `v` at stage `s`: the least `r ≥ v` such that `f`
is quiet below `v` from `r` to `s`. -/
private lemma exists_stage (hf : f ∈ 𝔐.funs) : ∃ μ : 𝔐.N → 𝔐.N, μ ∈ 𝔐.funs ∧ ∀ v s, v ≤ s →
    μ ⟪v, s⟫ ≤ s ∧ Quiet f v (μ ⟪v, s⟫) s ∧ IsGuess f v (μ ⟪v, s⟫) := by
  have := Model.DefinableFn.of_mem_funs hf
  have hex (p : 𝔐.N) : ∃ r, (π₂ p < π₁ p ∨ π₁ p ≤ r ∧ Quiet f (π₁ p) r (π₂ p)) ∧
      ∀ r' < r, ¬(π₂ p < π₁ p ∨ π₁ p ≤ r' ∧ Quiet f (π₁ p) r' (π₂ p)) := by
    unfold Quiet
    rcases lt_or_ge (π₂ p) (π₁ p) with h | h
    · exact RCA₀.least_number (a := 0) (.inl h)
    · exact RCA₀.least_number (a := π₂ p) (.inr ⟨h, fun r hr h ↦ absurd hr (not_lt.2 h)⟩)
  choose μ hμ hmin using hex
  refine ⟨μ, RCA₀.fun_mem (RCA₀.definableFn_of_least hμ hmin (by unfold Quiet; rm_definability)),
    fun v s hvs ↦ ?_⟩
  have h₁ := hμ ⟪v, s⟫
  have h₂ := hmin ⟪v, s⟫
  simp only [pi₁_pair, pi₂_pair, not_lt.2 hvs, false_or] at h₁ h₂
  have hle : μ ⟪v, s⟫ ≤ s := not_lt.1 fun h ↦
    h₂ s h ⟨hvs, fun r hr h ↦ absurd hr (not_lt.2 h)⟩
  refine ⟨hle, h₁.2, h₁.1, fun r hr hvr hq ↦ h₂ r hr ⟨hvr, fun r' hr' hrr' ↦ ?_⟩⟩
  exact (lt_or_ge r' (μ ⟪v, s⟫)).elim (hq r' · hrr') (h₁.2 r' hr')

/-- `μ ⟪v, s⟫` is the stage of the guess about the numbers below `v` at stage `s ≥ v`. -/
private def IsStage (f μ : 𝔐.N → 𝔐.N) : Prop := ∀ v s, v ≤ s →
  μ ⟪v, s⟫ ≤ s ∧ Quiet f v (μ ⟪v, s⟫) s ∧ IsGuess f v (μ ⟪v, s⟫)

/-- The current guess about the numbers below `v` at stage `s`. -/
private noncomputable def guess (μ : 𝔐.N → 𝔐.N) (s v : 𝔐.N) : 𝔐.N := ⟪v, μ ⟪v, s⟫⟫

variable {μ : 𝔐.N → 𝔐.N}

/-- At each stage, the guesses for larger numbers are smaller. -/
private lemma IsStage.guess_lt (hμ : IsStage f μ) (hvw : v < w) (hw : w ≤ s) :
    OrdLT (guessOrd f) (guess μ s w) (guess μ s v) := by
  obtain ⟨hv₁, hv₂, hv₃⟩ := hμ v s (hvw.le.trans hw)
  obtain ⟨hw₁, hw₂, hw₃⟩ := hμ w s hw
  rw [ordLT_guessOrd]
  simpa only [guess, pi₁_pair, pi₂_pair] using
    ⟨hw₃, hv₃, GuessLT.of_lt hvw hv₂ hw₂ hv₁ hw₁⟩

/-- If `f s ≥ v`, the guess about the numbers below `v` does not change after stage `s`. -/
private lemma IsStage.guess_succ (hμ : IsStage f μ) (hv : v ≤ s) (hf : v ≤ f s) :
    guess μ (s + 1) v = guess μ s v := by
  obtain ⟨h₁, h₂, h₃⟩ := hμ v s hv
  obtain ⟨h₁', h₂', h₃'⟩ := hμ v (s + 1) (hv.trans (lt_add_one s).le)
  rw [guess, guess, h₃'.eq_of_quiet h₃ (fun r hr h ↦ ?_) fun r hr h ↦ ?_]
  · exact h₂' r (hr.trans_le (h₁.trans (lt_add_one s).le)) h
  · rcases (lt_succ_iff_le.1 (hr.trans_le h₁')).lt_or_eq with hr | rfl
    · exact h₂ r hr h
    · exact hf

/-- **The sequence of guesses descends at each stage**: let `σ` list the guesses for `bound f s i`,
`i < s + 2`, at stage `s`, and `τ` the same at stage `s + 1`. Then `τ` is lexicographically below
`σ`.

Proof: the first place where they differ is `f s` if `f s < s`. Otherwise it is `s` or `s + 1`,
depending on whether `s` is one of the values `f 0, …, f s`. At this place, `τ` has the guess for a
larger number, which is smaller. -/
private lemma IsStage.seqLT (hμ : IsStage f μ) (hinj : Function.Injective f) {σ τ : 𝔐.N}
    (hσ : lh σ = s + 2 ∧ ∀ i < s + 2, znth σ i = guess μ s (bound f s i))
    (hτ : lh τ = s + 1 + 2 ∧ ∀ i < s + 1 + 2, znth τ i = guess μ (s + 1) (bound f (s + 1) i)) :
    SeqLT (OrdLT (guessOrd f)) τ σ := by
  have h₀₁ : s < s + 1 := lt_add_one s
  have h₁₂ : s + 1 < s + 2 := by rw [← one_add_one_eq_two, ← add_assoc]; exact lt_add_one _
  have h₂₃ : s + 2 < s + 1 + 2 := by gcongr
  -- it is enough to find a first place `i` where the guess for `v` becomes one for a larger number
  have key {i v w : 𝔐.N} (hi : i ≤ s + 1) (hv : bound f s i = v) (hw : bound f (s + 1) i = w)
      (hvw : v < w) (hfv : v ≤ f s)
      (hag : ∀ j < i, bound f (s + 1) j = bound f s j ∧ bound f s j ≤ f s) :
      SeqLT (OrdLT (guessOrd f)) τ σ := by
    have hi₂ : i < s + 2 := hi.trans_lt h₁₂
    refine .inr ⟨i, hτ.1 ▸ hi₂.trans h₂₃, hσ.1 ▸ hi₂, fun j hj ↦ ?_, ?_⟩
    · have hj₂ : j < s + 2 := hj.trans hi₂
      rw [hτ.2 j (hj₂.trans h₂₃), hσ.2 j hj₂, (hag j hj).1,
        hμ.guess_succ (bound_le s j) (hag j hj).2]
    · rw [hτ.2 i (hi₂.trans h₂₃), hσ.2 i hi₂, hv, hw, ← hμ.guess_succ (hv ▸ bound_le s i) hfv]
      exact hμ.guess_lt hvw (hw ▸ bound_le (s + 1) i)
  have hnew : ¬∃ r < s, f r = f s := fun ⟨r, hr, h⟩ ↦ hr.ne (hinj h)
  rcases lt_trichotomy (f s) s with h | h | h
  · -- the value `f s < s` is new
    refine key (i := f s) (h.le.trans h₀₁.le) (bound_of_notMem h hnew)
      (bound_of_mem (h.trans h₀₁) ⟨s, h₀₁, rfl⟩) (lt_add_one _) le_rfl fun j hj ↦ ?_
    exact ⟨bound_succ (hj.trans h) hj.ne', (bound_le_succ s j).trans (succ_le_iff_lt.2 hj)⟩
  · refine key (i := s) h₀₁.le (bound_of_le le_rfl)
      (bound_of_mem h₀₁ ⟨s, h₀₁, h⟩) h₀₁ h.ge fun j hj ↦ ?_
    exact ⟨bound_succ hj (h.trans_ne hj.ne'), (bound_le s j).trans h.ge⟩
  · by_cases hs : ∃ r < s, f r = s
    · obtain ⟨r, hr, hrs⟩ := hs
      refine key (i := s) h₀₁.le (bound_of_le le_rfl)
        (bound_of_mem h₀₁ ⟨r, hr.trans h₀₁, hrs⟩) h₀₁ h.le fun j hj ↦ ?_
      exact ⟨bound_succ hj (hj.trans h).ne', (bound_le s j).trans h.le⟩
    · refine key (i := s + 1) le_rfl (bound_of_le h₀₁.le) (bound_of_le le_rfl) h₀₁ h.le
        fun j hj ↦ ⟨?_, (bound_le s j).trans h.le⟩
      rcases (lt_succ_iff_le.1 hj).lt_or_eq with hj | rfl
      · exact bound_succ hj (hj.trans h).ne'
      · rw [bound_of_le (le_refl j), bound_of_notMem h₀₁]
        rintro ⟨r, hr, hrs⟩
        rcases (lt_succ_iff_le.1 hr).lt_or_eq with hr | rfl
        · exact hs ⟨r, hr, hrs⟩
        · exact h.ne' hrs

/-- `bound f` is definable. -/
private lemma definableFn_bound (hf : f ∈ 𝔐.funs) :
    Model.DefinableFn (k := 2) fun v ↦ bound f (v 0) (v 1) := by
  have := Model.DefinableFn.of_mem_funs hf
  have h : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 3 → 𝔐.N ↦
      (v 2 < v 1 ∧ (∃ r < v 1, f r = v 2) ∧ v 0 = v 2 + 1) ∨
      (v 2 < v 1 ∧ (∀ r < v 1, f r ≠ v 2) ∧ v 0 = v 2) ∨ (v 1 ≤ v 2 ∧ v 0 = v 1) := by
    rm_definability
  refine h.of_iff fun v ↦ ?_
  change _ ↔ v 0 = bound f (v 1) (v 2)
  by_cases hi : v 2 < v 1
  · by_cases h : ∃ r < v 1, f r = v 2
    · have h' : ¬∀ r < v 1, f r ≠ v 2 := by push Not; exact h
      simp only [bound_of_mem hi h, hi, h, h', not_le.2 hi, true_and, false_and, or_false]
    · have h' : ∀ r < v 1, f r ≠ v 2 := by push Not at h; exact h
      simp only [bound_of_notMem hi h, hi, h, true_and, false_and, false_or, not_le.2 hi,
        or_false, iff_true_intro h']
  · simp only [bound_of_le (not_lt.1 hi), hi, not_lt.1 hi, false_and, false_or, true_and]

/-- **`ω^X` has a descending sequence**, for the ordering `X` of the guesses: the sequences of the
guesses for `bound f s i`, `i < s + 2`, at the stages `s`. -/
private lemma not_wf_omegaPow_guessOrd (hf : f ∈ 𝔐.funs) (hinj : Function.Injective f) :
    ¬WF (omegaPow (guessOrd f)) := by
  obtain ⟨μ, hμf, hμ⟩ := exists_stage hf
  have hμ : IsStage f μ := hμ
  have := Model.DefinableFn.of_mem_funs hμf
  have hb := definableFn_bound hf
  have hgd : Model.DefinableFn (k := 2) fun v ↦ guess μ (v 0) (bound f (v 0) (v 1)) := by
    unfold guess
    rm_definability
  have hex (s : 𝔐.N) : ∃ σ, Seq σ ∧ lh σ = s + 2 ∧
      ∀ i < s + 2, znth σ i = guess μ s (bound f s i) :=
    RCA₀.exists_seq (f := fun i ↦ guess μ s (bound f s i)) (s + 2)
  choose h hseq hlh hval using hex
  have hh : h ∈ 𝔐.funs := by
    refine RCA₀.fun_mem ?_
    have hd : 𝔐.DefinableRel (𝚺⁰ 1) fun σ s ↦ Seq σ ∧ lh σ = s + 2 ∧
        ∀ i < s + 2, znth σ i = guess μ s (bound f s i) := by
      rm_definability
    refine hd.of_iff fun v ↦ ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ?_, fun hv ↦ ?_⟩
    · exact h₁.ext_znth (hseq _) (h₂.trans (hlh _).symm) fun i hi ↦
        (h₃ i (h₂ ▸ hi)).trans (hval _ i (h₂ ▸ hi)).symm
    · change v 0 = h (v 1) at hv
      rw [hv]
      exact ⟨hseq _, hlh _, hval _⟩
  have hcantor (s : 𝔐.N) : IsCantorSeq (guessOrd f) (h s) := by
    have hfield (v : 𝔐.N) (hv : v ≤ s) : guess μ s v ∈ field (guessOrd f) := by
      rw [guessOrd, mem_field_ordOf]
      simpa only [guess, pi₁_pair, pi₂_pair] using (hμ v s hv).2.2
    refine ⟨hseq s, fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
    · rw [hval s i (hlh s ▸ hi)]
      exact hfield _ (bound_le s i)
    · rw [hval s i (hlh s ▸ hi), hval s j (hlh s ▸ hj.trans hi)]
      rcases (bound_mono (f := f) s hj).lt_or_eq with h | h
      · exact (hμ.guess_lt h (bound_le s i)).mem
      · rw [h]
        exact hfield _ (bound_le s i)
  exact fun hwf ↦ hwf ⟨h, hh, fun s ↦ ordLT_omegaPow.2
    ⟨hcantor _, hcantor _, hμ.seqLT hinj ⟨hlh s, hval s⟩ ⟨hlh _, hval _⟩⟩⟩

end Descending

namespace RCA₀

/-- If `ω^X` is a well-ordering for every well-ordering `X`, then `ACA`. If the range of an
injective function `f` did not exist, then the ordering `X` of the guesses would be a well-ordering
(`range_mem_of_not_wf`), but `ω^X` would not be one (`not_wf_omegaPow_guessOrd`). -/
theorem aca_of_omegaPowWO (h : OmegaPowWO 𝔐) : ACA 𝔐 := by
  refine aca_iff_rangeInj.2 fun f hf hinj ↦ ?_
  by_contra hr
  have hwf : WF (guessOrd f) := by
    by_contra hwf
    exact hr (range_mem_of_not_wf hf hwf)
  exact not_wf_omegaPow_guessOrd hf hinj (h _ (guessOrd_mem hf) ⟨lo_guessOrd, hwf⟩).wf

/-- **Over `RCA₀`, "`ω^X` is a well-ordering for every well-ordering `X`" is equivalent to `ACA`**
([Girard1987]; [Hirst1994]; [MarconeMontalban2011], Theorem 1.1). -/
theorem omegaPowWO_iff_aca : OmegaPowWO 𝔐 ↔ ACA 𝔐 := by
  refine ⟨aca_of_omegaPowWO, fun h X hX hwo ↦ ?_⟩
  have : ACA₀ 𝔐 := { arith_comprehension := h }
  exact ACA₀.wo_omegaPow hX hwo

end RCA₀

/-- `ACA₀` is `RCA₀` plus the statement that `ω^X` is a well-ordering for every well-ordering
`X`. -/
theorem aca₀_iff_omegaPowWO (𝔐 : Model.{u}) : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, OmegaPowWO 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.omegaPowWO_iff_aca.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.omegaPowWO_iff_aca.1 h⟩⟩

end ReverseMath
