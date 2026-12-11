module

public import ReverseMath.Principles.RamseyOrdering
public import ReverseMath.Principles.RamseyBounding

/-!
# Cohesive sets and the decomposition of Ramsey's theorem for pairs

Over [`RCA₀`](##ReverseMath.RCA₀), Ramsey's theorem for pairs and two colors splits into a stable
part and a cohesive part: `RT²₂ ↔ SRT²₂ + COH` ([CholakJockuschSlaman2001], Lemma 7.11;
[Hirschfeldt2014], §6.4).

* `SRT²₂` is `RT²₂` for *stable* colorings: for each `i`, the pairs `⟪i, j⟫` have the same color
  for all large `j`.
* `COH` says that every sequence of sets `R₀, R₁, …` has an infinite *cohesive* set `C`: for each
  `i`, all but finitely many elements of `C` are in `Rᵢ`, or all but finitely many are outside `Rᵢ`.

`COH` gives an infinite set on which a given coloring is stable, and `SRT²₂` applies to the coloring
there. Conversely, `RT²₂` implies `COH` through the principle `ADS`: every infinite linear ordering
has an infinite ascending or descending sequence.

## Main results

* `ADS.coh`: over `RCA₀`, `ADS` implies `COH`.
* `RT2.coh`: over `RCA₀`, `RT²₂` implies `COH`.
* `COH.exists_subset`: `COH` gives an infinite cohesive subset of every infinite set of the model.
* `SRT2.rt2_of_coh`: over `RCA₀`, `SRT²₂` and `COH` imply `RT²₂`.
* `RCA₀.rt2_iff_srt2_and_coh`: over `RCA₀`, `RT²₂ ↔ SRT²₂ ∧ COH`.
* `ads_entails_coh`, `rt2_entails_coh`: the implications as `⊨ₛ` statements.

## Implementation notes

* **`ADS → COH`** is the proof of [Hirschfeldt2014], Theorem 9.4. A number `x` stands for the
  string `(R₀(x), …, Rₓ(x))`, where `Rᵢ(x)` is `1` if `x ∈ Rᵢ` and `0` otherwise, and the strings
  are ordered lexicographically. An infinite ascending or descending sequence `H` of this ordering
  is cohesive: for each `k`, the first `k + 1` entries change only finitely often along `H`.
* **Strings without codes.** The ordering is defined through `stringVal R x i`, the `i`-th entry of
  the string of `x`. Its values are `2` and `1` in place of `1` and `0`, so that `0` marks the
  places beyond the end of the string.
* **Prefixes as numbers.** The first `k + 1` entries are read as a binary number
  (`exists_prefixCode`). The lexicographically largest prefix that occurs is then the largest number
  that occurs, and the `Σ⁰₁` least number principle finds it.
* **`RT²₂ → COH`** goes through `ADS`. The proof in [CholakJockuschSlaman2001] has an error, which
  the corrigendum [CholakJockuschSlaman2009] repairs with an argument of Mileti and of Jockusch and
  Lempp. The direct proof of [Hirschfeldt2014], Theorem 6.32, uses
  `Π⁰₁` induction to bound how often membership in `Rₖ` alternates along a homogeneous set.

## See also

* [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey): `RT2`, `SRT2` and `COH`.
* [`Principles.ADS`](##ReverseMath.Principles.ADS): `ADS`.
* [`Principles.StableOrdering`](##ReverseMath.Principles.StableOrdering): the stable and cohesive
  halves of `ADS` and `CAC`.
* [`Principles.RamseyOrdering`](##ReverseMath.Principles.RamseyOrdering): `RT²₂` implies `ADS`.

## References

* [CholakJockuschSlaman2001]
* [CholakJockuschSlaman2009]
* [Hirschfeldt2014]
* [HirschfeldtShore2007]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {𝔐 : Model.{u}}

/-! ## The lexicographic ordering of the strings -/

section Lex

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open Classical in
/-- The `i`-th entry of the string `(R₀(x), …, Rₓ(x))`: `2` if `x ∈ Rᵢ`, `1` if `x ∉ Rᵢ`, and `0`
beyond the end of the string, for `i > x`. -/
private noncomputable def stringVal (R : Set 𝔐.N) (x i : 𝔐.N) : 𝔐.N :=
  if x < i then 0 else if ⟪i, x⟫ ∈ R then 2 else 1

/-- The string of `x` is lexicographically smaller than that of `y`: at the first place where they
differ, the entry of `x` is smaller. -/
private def LexLT (R : Set 𝔐.N) (x y : 𝔐.N) : Prop :=
  ∃ i ≤ y, (∀ j < i, stringVal R x j = stringVal R y j) ∧ stringVal R x i < stringVal R y i

private lemma stringVal_of_lt {R : Set 𝔐.N} {x i : 𝔐.N} (h : x < i) : stringVal R x i = 0 := by
  simp [stringVal, h]

private lemma stringVal_pos {R : Set 𝔐.N} {x i : 𝔐.N} : 0 < stringVal R x i ↔ i ≤ x := by
  unfold stringVal
  split_ifs with h₁ h₂
  · simpa using h₁
  · simpa using h₁
  · simpa using h₁

private lemma LexLT.of_lt {R : Set 𝔐.N} {x y i : 𝔐.N}
    (h : ∀ j < i, stringVal R x j = stringVal R y j) (hi : stringVal R x i < stringVal R y i) :
    LexLT R x y :=
  ⟨i, stringVal_pos.1 (lt_of_le_of_lt zero_le hi), h, hi⟩

private lemma LexLT.irrefl {R : Set 𝔐.N} {x : 𝔐.N} : ¬LexLT R x x :=
  fun ⟨_, _, _, h⟩ ↦ h.ne rfl

private lemma LexLT.trans {R : Set 𝔐.N} {x y z : 𝔐.N} (hxy : LexLT R x y) (hyz : LexLT R y z) :
    LexLT R x z := by
  obtain ⟨i, -, hi, hi'⟩ := hxy
  obtain ⟨k, -, hk, hk'⟩ := hyz
  rcases lt_trichotomy i k with h | rfl | h
  · exact .of_lt (fun j hj ↦ (hi j hj).trans (hk j (hj.trans h))) (hk i h ▸ hi')
  · exact .of_lt (fun j hj ↦ (hi j hj).trans (hk j hj)) (hi'.trans hk')
  · exact .of_lt (fun j hj ↦ (hi j (hj.trans h)).trans (hk j hj)) (hi k h ▸ hk')

end Lex

variable [RCA₀ 𝔐]

private lemma definableFn_stringVal {R : Set 𝔐.N} (hR : R ∈ 𝔐.sets) :
    Model.DefinableFn (k := 2) fun v ↦ stringVal R (v 0) (v 1) := by
  classical
  unfold stringVal
  rm_definability

/-- Two different numbers have comparable strings: the strings have different lengths, so they
differ somewhere, and the first place where they differ decides. -/
private lemma LexLT.total {R : Set 𝔐.N} (hR : R ∈ 𝔐.sets) {x y : 𝔐.N} (hne : x ≠ y) :
    LexLT R x y ∨ LexLT R y x := by
  have hv := definableFn_stringVal hR
  have hdiff : ∃ i, stringVal R x i ≠ stringVal R y i := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨y, by rw [stringVal_of_lt h]; exact (stringVal_pos.2 le_rfl).ne⟩
    · exact ⟨x, by rw [stringVal_of_lt h]; exact (stringVal_pos.2 le_rfl).ne'⟩
  obtain ⟨a, ha⟩ := hdiff
  obtain ⟨i, hi, hmin⟩ := RCA₀.least_number (P := fun i ↦ stringVal R x i ≠ stringVal R y i) ha
  have hmin' : ∀ j < i, stringVal R x j = stringVal R y j := fun j hj ↦ not_not.1 (hmin j hj)
  rcases lt_or_gt_of_ne hi with h | h
  · exact .inl (.of_lt hmin' h)
  · exact .inr (.of_lt (fun j hj ↦ (hmin' j hj).symm) h)

/-- The lexicographic ordering of the strings is an infinite linear ordering of the model. -/
private lemma exists_lexOrder {R : Set 𝔐.N} (hR : R ∈ 𝔐.sets) :
    ∃ X ∈ 𝔐.sets, Model.LO X ∧ IsInfinite (Model.field X) ∧
      ∀ x y, Model.OrdLT X x y ↔ LexLT R x y := by
  have hv := definableFn_stringVal hR
  set X : Set 𝔐.N := {p | π₁ p = π₂ p ∨ LexLT R (π₁ p) (π₂ p)} with hXdef
  have hX : ∀ x y, ⟪x, y⟫ ∈ X ↔ x = y ∨ LexLT R x y := fun x y ↦ by simp [hXdef]
  have hfield : ∀ x, x ∈ Model.field X := fun x ↦ (hX x x).2 (.inl rfl)
  refine ⟨X, RCA₀.setOf_mem (by unfold LexLT; rm_definability) (by unfold LexLT; rm_definability),
    ?_, fun n ↦ ⟨n + 1, hfield _, lt_add_one n⟩, fun x y ↦ ?_⟩
  · refine { left_mem_field := fun _ ↦ hfield _, right_mem_field := fun _ ↦ hfield _,
             antisymm := fun hij hji ↦ ?_, trans := fun hij hjk ↦ ?_, total := fun {i j} _ _ ↦ ?_ }
    · rcases (hX _ _).1 hij with h | h
      · exact h
      · rcases (hX _ _).1 hji with h' | h'
        · exact h'.symm
        · exact absurd (h.trans h') LexLT.irrefl
    · rcases (hX _ _).1 hij with rfl | h
      · exact hjk
      · rcases (hX _ _).1 hjk with rfl | h'
        · exact hij
        · exact (hX _ _).2 (.inr (h.trans h'))
    · rcases eq_or_ne i j with rfl | hne
      · exact .inl (hfield i)
      · exact (LexLT.total hR hne).imp (fun h ↦ (hX _ _).2 (.inr h)) fun h ↦ (hX _ _).2 (.inr h)
  · constructor
    · exact fun ⟨h, hne⟩ ↦ ((hX _ _).1 h).resolve_left hne
    · exact fun h ↦ ⟨(hX _ _).2 (.inr h), fun he ↦ LexLT.irrefl (he ▸ h)⟩

/-! ## The first entries as a number -/

open Classical in
/-- The digit `1` if `x ∈ Rᵢ` and `0` otherwise, as a function of `p = ⟪i, x⟫`. -/
private noncomputable def digit (R : Set 𝔐.N) (p : 𝔐.N) : 𝔐.N := if p ∈ R then 1 else 0

/-- `S ⟪x, i⟫` is the number with the binary digits `R₀(x), …, Rᵢ(x)`. -/
private structure IsBinaryCode (R : Set 𝔐.N) (S : 𝔐.N → 𝔐.N) : Prop where
  mem_funs : S ∈ 𝔐.funs
  zero : ∀ x, S ⟪x, 0⟫ = digit R ⟪0, x⟫
  succ : ∀ x i, S ⟪x, i + 1⟫ = 2 * S ⟪x, i⟫ + digit R ⟪i + 1, x⟫

private lemma exists_isBinaryCode {R : Set 𝔐.N} (hR : R ∈ 𝔐.sets) : ∃ S, IsBinaryCode R S := by
  classical
  have hd : digit R ∈ 𝔐.funs := RCA₀.fun_mem (by unfold digit; rm_definability)
  obtain ⟨S, hS, hS0, hSs⟩ := RCA₀.exists_rec₂ (fun x ↦ digit R ⟪0, x⟫)
    (g := fun x i s ↦ 2 * s + digit R ⟪i + 1, x⟫)
  exact ⟨S, hS, hS0, hSs⟩

private lemma digit_le_one {R : Set 𝔐.N} (p : 𝔐.N) : digit R p ≤ 1 := by
  unfold digit
  split_ifs <;> simp

omit [RCA₀ 𝔐] in
private lemma digit_congr {R : Set 𝔐.N} {p q : 𝔐.N} (h : p ∈ R ↔ q ∈ R) :
    digit R p = digit R q := by
  by_cases hq : q ∈ R <;> simp [digit, h, hq]

namespace IsBinaryCode

variable {R : Set 𝔐.N} {S : 𝔐.N → 𝔐.N}

/-- If `a < b`, then appending any digit to `a` and to `b` keeps the strict inequality. -/
private lemma two_mul_add_digit_lt {a b : 𝔐.N} (h : a < b) (p : 𝔐.N) :
    2 * a + digit R p < 2 * b :=
  lt_iff_succ_le.2 <| calc
    2 * a + digit R p + 1 ≤ 2 * a + 1 + 1 := by gcongr; exact digit_le_one p
    _ = 2 * (a + 1) := by rw [mul_add, mul_one, _root_.add_assoc, one_add_one_eq_two]
    _ ≤ 2 * b := by gcongr; exact lt_iff_succ_le.1 h

/-- A number with `k + 1` binary digits is below `2 ^ (k + 1)`. -/
private lemma exists_bound (hS : IsBinaryCode R S) (k : 𝔐.N) : ∃ b, ∀ x, S ⟪x, k⟫ ≤ b := by
  have hSf := hS.mem_funs
  obtain ⟨e, he, he0, hes⟩ := RCA₀.primrec (2 : 𝔐.N) (g := fun _ s ↦ 2 * s)
  refine ⟨e k, fun x ↦ le_of_lt (RCA₀.induction (P := fun i ↦ S ⟪x, i⟫ < e i) ?_
    (fun i ih ↦ ?_) k)⟩
  · rw [hS.zero, he0]
    exact (digit_le_one _).trans_lt one_lt_two
  · rw [hS.succ, hes]
    exact two_mul_add_digit_lt ih _

/-- Numbers with the same digits are equal. -/
private lemma congr (hS : IsBinaryCode R S) {x y i : 𝔐.N}
    (h : ∀ j ≤ i, ⟪j, x⟫ ∈ R ↔ ⟪j, y⟫ ∈ R) : S ⟪x, i⟫ = S ⟪y, i⟫ := by
  have hSf := hS.mem_funs
  refine (RCA₀.induction (P := fun j ↦ j ≤ i → S ⟪x, j⟫ = S ⟪y, j⟫) (fun _ ↦ ?_)
    (fun j ih hj ↦ ?_) i) le_rfl
  · rw [hS.zero, hS.zero, digit_congr (h 0 zero_le)]
  · rw [hS.succ, hS.succ, ih (le_self_add.trans hj), digit_congr (h _ hj)]

/-- If the digits of `x` and `y` first differ at `i`, where `x` has `0` and `y` has `1`, then the
number of `x` is smaller, for every number `k + 1 > i` of digits. -/
private lemma lt (hS : IsBinaryCode R S) {x y i k : 𝔐.N} (hik : i ≤ k)
    (h : ∀ j < i, ⟪j, x⟫ ∈ R ↔ ⟪j, y⟫ ∈ R) (hx : ⟪i, x⟫ ∉ R) (hy : ⟪i, y⟫ ∈ R) :
    S ⟪x, k⟫ < S ⟪y, k⟫ := by
  have hSf := hS.mem_funs
  have hdi : digit R ⟪i, x⟫ < digit R ⟪i, y⟫ := by simp [digit, hx, hy]
  obtain ⟨d, rfl⟩ := le_iff_exists_add.1 hik
  refine RCA₀.induction (P := fun d ↦ S ⟪x, i + d⟫ < S ⟪y, i + d⟫) ?_ (fun d ih ↦ ?_) d
  · rw [_root_.add_zero]
    rcases eq_or_ne i 0 with rfl | h0
    · rwa [hS.zero, hS.zero]
    · obtain ⟨j, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.2 h0)
      rw [hS.succ, hS.succ, hS.congr fun l hl ↦ h l (lt_succ_iff_le.2 hl)]
      gcongr
  · rw [← _root_.add_assoc, hS.succ, hS.succ]
    exact (two_mul_add_digit_lt ih _).trans_le le_self_add

end IsBinaryCode

private lemma stringVal_of_le {R : Set 𝔐.N} {x i : 𝔐.N} (h : i ≤ x) :
    stringVal R x i = 1 + digit R ⟪i, x⟫ := by
  by_cases hR : ⟪i, x⟫ ∈ R <;> simp [stringVal, digit, not_lt.2 h, hR, one_add_one_eq_two]

private lemma digit_inj {R : Set 𝔐.N} {p q : 𝔐.N} (h : digit R p = digit R q) :
    p ∈ R ↔ q ∈ R := by
  by_cases hp : p ∈ R <;> by_cases hq : q ∈ R <;> simp_all [digit]

/-- **The first `k + 1` entries of a string as a number.** For each `k` there is a function `q` of
the model, bounded by some `b`, that respects the lexicographic ordering: if `x, y ≥ k` and the
string of `x` is smaller than that of `y`, then `q x < q y`, or `q x = q y` and `x`, `y` agree on
`Rₖ`. The number `q x` has the binary digits `R₀(x), …, Rₖ(x)`. -/
private lemma exists_prefixCode {R : Set 𝔐.N} (hR : R ∈ 𝔐.sets) (k : 𝔐.N) :
    ∃ q ∈ 𝔐.funs, ∃ b, (∀ x, q x ≤ b) ∧ ∀ x y, k ≤ x → k ≤ y → LexLT R x y →
      q x < q y ∨ q x = q y ∧ (⟪k, x⟫ ∈ R ↔ ⟪k, y⟫ ∈ R) := by
  obtain ⟨S, hS⟩ := exists_isBinaryCode hR
  have hSf := hS.mem_funs
  obtain ⟨b, hb⟩ := hS.exists_bound k
  refine ⟨fun x ↦ S ⟪x, k⟫, RCA₀.fun_mem, b, hb, ?_⟩
  rintro x y hkx hky ⟨i, -, hlt, hi⟩
  have hagree : ∀ j ≤ k, j < i → (⟪j, x⟫ ∈ R ↔ ⟪j, y⟫ ∈ R) := fun j hjk hji ↦ by
    have := hlt j hji
    rw [stringVal_of_le (hjk.trans hkx), stringVal_of_le (hjk.trans hky), add_right_inj] at this
    exact digit_inj this
  rcases le_or_gt i k with hik | hki
  · -- the strings first differ at `i ≤ k`
    rw [stringVal_of_le (hik.trans hkx), stringVal_of_le (hik.trans hky),
      add_lt_add_iff_left] at hi
    have hxy : ⟪i, x⟫ ∉ R ∧ ⟪i, y⟫ ∈ R := by
      by_cases hx : ⟪i, x⟫ ∈ R <;> by_cases hy : ⟪i, y⟫ ∈ R <;> simp_all [digit]
    exact .inl (hS.lt hik (fun j hj ↦ hagree j (hj.le.trans hik) hj) hxy.1 hxy.2)
  · -- the strings agree up to `k`
    exact .inr ⟨hS.congr fun j hj ↦ hagree j hj (hj.trans_lt hki), hagree k le_rfl hki⟩

/-! ## `ADS` implies `COH` -/

/-- **Largest value.** A function of the model that is bounded on an infinite set `H` attains a
largest value on the elements `≥ k` of `H`. -/
private lemma exists_max_value {H : Set 𝔐.N} (hH : H ∈ 𝔐.sets) (hinf : IsInfinite H)
    {q : 𝔐.N → 𝔐.N} (hq : q ∈ 𝔐.funs) {b : 𝔐.N} (hb : ∀ x, q x ≤ b) (k : 𝔐.N) :
    ∃ m ∈ H, k ≤ m ∧ ∀ x ∈ H, k ≤ x → q x ≤ q m := by
  obtain ⟨x₀, hx₀, hk₀⟩ := hinf k
  obtain ⟨d₀, hd₀⟩ := le_iff_exists_add.1 (hb x₀)
  obtain ⟨d, ⟨m, hm, hkm, hd⟩, hmin⟩ := RCA₀.least_number
    (P := fun d ↦ ∃ x, x ∈ H ∧ k ≤ x ∧ b = q x + d) ⟨x₀, hx₀, hk₀.le, hd₀⟩
  refine ⟨m, hm, hkm, fun x hx hkx ↦ not_lt.1 fun hlt ↦ ?_⟩
  obtain ⟨d', hd'⟩ := le_iff_exists_add.1 (hb x)
  refine hmin d' (lt_of_not_ge fun hdd ↦ ?_) ⟨x, hx, hkx, hd'⟩
  exact absurd (hd.symm.trans hd') (add_lt_add_of_lt_of_le hlt hdd).ne

/-- An infinite set on which the strings are lexicographically ascending or descending is
cohesive. Beyond the place where the number of the first `k + 1` entries is largest
(for a descending set: smallest), this number is constant, and so is membership in `Rₖ`. -/
private lemma isCohesive_of_lex {R H : Set 𝔐.N} (hR : R ∈ 𝔐.sets) (hH : H ∈ 𝔐.sets)
    (hinf : IsInfinite H) (h : (∀ x ∈ H, ∀ y ∈ H, x < y → LexLT R x y) ∨
      ∀ x ∈ H, ∀ y ∈ H, x < y → LexLT R y x) : Model.IsCohesive R H := by
  intro k
  obtain ⟨q, hq, b, hb, hlex⟩ := exists_prefixCode hR k
  obtain ⟨m, hkm, hm⟩ : ∃ m, k ≤ m ∧ ∀ x ∈ H, m < x → (⟪k, m⟫ ∈ R ↔ ⟪k, x⟫ ∈ R) := by
    rcases h with hasc | hdesc
    · obtain ⟨m, hmH, hkm, hmax⟩ := exists_max_value hH hinf hq hb k
      refine ⟨m, hkm, fun x hx hmx ↦ ?_⟩
      have hkx := hkm.trans hmx.le
      exact ((hlex m x hkm hkx (hasc m hmH x hx hmx)).resolve_left (not_lt.2 (hmax x hx hkx))).2
    · obtain ⟨x₀, hx₀, hk₀⟩ := hinf k
      obtain ⟨v, ⟨m, hmH, hkm, rfl⟩, hmin⟩ := RCA₀.least_number
        (P := fun v ↦ ∃ x, x ∈ H ∧ k ≤ x ∧ v = q x) ⟨x₀, hx₀, hk₀.le, rfl⟩
      refine ⟨m, hkm, fun x hx hmx ↦ ?_⟩
      have hkx := hkm.trans hmx.le
      exact ((hlex x m hkx hkm (hdesc m hmH x hx hmx)).resolve_left
        fun hlt ↦ hmin _ hlt ⟨x, hx, hkx, rfl⟩).2.symm
  by_cases hmR : ⟪k, m⟫ ∈ R
  · exact .inl ⟨m, fun x hx hmx ↦ (hm x hx hmx).1 hmR⟩
  · exact .inr ⟨m, fun x hx hmx hxR ↦ hmR ((hm x hx hmx).2 hxR)⟩

/-- **`ADS` implies `COH` over `RCA₀`** ([HirschfeldtShore2007]; [Hirschfeldt2014], Theorem 9.4):
order the numbers `x` by the lexicographic ordering of the strings `(R₀(x), …, Rₓ(x))`. An
infinite ascending or descending sequence is cohesive for `R` (`isCohesive_of_lex`). -/
theorem ADS.coh (h : ADS 𝔐) : COH 𝔐 := by
  intro R hR
  obtain ⟨X, hX, hlo, hXinf, hXR⟩ := exists_lexOrder hR
  obtain ⟨H, hH, hinf, -, hcase⟩ := h X hX hlo hXinf
  simp only [hXR] at hcase
  exact ⟨H, hH, hinf, isCohesive_of_lex hR hH hinf hcase⟩

/-- **`RT²₂` implies `COH` over `RCA₀`** (Mileti; Jockusch and Lempp; see [Hirschfeldt2014],
Theorem 6.32). The proof goes through `ADS`
([`RT2.ads`](##ReverseMath.RT2.ads), `ADS.coh`). -/
theorem RT2.coh (h : RT2 𝔐 2) : COH 𝔐 := h.ads.coh

/-- `COH` gives, for every sequence of sets `Rᵢ` and every infinite set `A`, an infinite cohesive
set that is a subset of `A` ([DzhafarovMummert2022], Exercise 8.10.5). Let `p` be an increasing
enumeration of `A`, and let `D` be infinite and cohesive for the sets `{n | p n ∈ Rᵢ}`. Then
`C = {p n | n ∈ D}` is cohesive for the sets `Rᵢ`. -/
theorem COH.exists_subset (h : COH 𝔐) {R A : Set 𝔐.N} (hR : R ∈ 𝔐.sets) (hA : A ∈ 𝔐.sets)
    (hinf : IsInfinite A) : ∃ C ∈ 𝔐.sets, IsInfinite C ∧ C ⊆ A ∧ Model.IsCohesive R C := by
  obtain ⟨p, hp, hmono, hpA⟩ := RCA₀.exists_increasing_enum hA hinf
  have hpd := Model.DefinableFn.of_mem_funs hp
  obtain ⟨D, hD, hDinf, hDR⟩ := h {q | ⟪π₁ q, p (π₂ q)⟫ ∈ R} RCA₀.setOf_mem
  obtain ⟨C, hC, hCinf, hmem⟩ := RCA₀.exists_image_set hp hmono hD hDinf
  refine ⟨C, hC, hCinf, fun n hn ↦ ?_, fun i ↦ (hDR i).imp ?_ ?_⟩
  · obtain ⟨k, -, rfl⟩ := (hmem n).1 hn
    exact hpA k
  all_goals
    rintro ⟨m, hm⟩
    refine ⟨p m, fun n hn hmn ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := (hmem n).1 hn
    simpa using hm k hk (hmono.lt_iff_lt.1 hmn)

/-! ## The decomposition of `RT²₂` -/

/-- **`SRT²₂` and `COH` imply `RT²₂` over `RCA₀`** ([CholakJockuschSlaman2001], Lemma 7.11;
[Hirschfeldt2014], Exercise 6.31). Given a coloring `c`, take an infinite set `C` cohesive for the
sets `Rᵢ = {j | c ⟪i, j⟫ = 0}` and an increasing enumeration `p` of elements of `C`. The coloring
`⟪i, j⟫ ↦ c ⟪p i, p j⟫` is stable; the image under `p` of a homogeneous set for it is homogeneous
for `c`. -/
theorem SRT2.rt2_of_coh (hs : SRT2 𝔐 2) (hcoh : COH 𝔐) : RT2 𝔐 2 := by
  intro c hc hc2
  obtain ⟨C, hC, hCinf, hCR⟩ := hcoh {p | c p = 0} RCA₀.setOf_mem
  obtain ⟨p, hp, hmono, hpC⟩ := RCA₀.exists_increasing_enum hC hCinf
  have hstable : Model.IsStable fun q ↦ c ⟪p (π₁ q), p (π₂ q)⟫ := by
    intro i
    simp only [pi₁_pair, pi₂_pair]
    -- beyond some `m`, the color of `⟪p i, p j⟫` is a fixed `a`
    obtain ⟨a, m, hm⟩ : ∃ a m, ∀ j, i < j → m < p j → c ⟪p i, p j⟫ = a := by
      rcases hCR (p i) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨0, m, fun j _ hj ↦ hm _ (hpC j) hj⟩
      · refine ⟨1, m, fun j hij hj ↦ ?_⟩
        have h0 : c ⟪p i, p j⟫ ≠ 0 := hm _ (hpC j) hj
        have h2 : c ⟪p i, p j⟫ < 1 + 1 := by
          simpa [one_add_one_eq_two] using hc2 _ _ (hmono hij)
        refine le_antisymm (lt_succ_iff_le.1 h2) ?_
        simpa using lt_iff_succ_le.1 (pos_iff_ne_zero.2 h0)
    have hlarge {j : 𝔐.N} (hj : i + m + 1 ≤ j) : i < j ∧ m < p j := by
      have hj' := lt_iff_succ_le.2 hj
      exact ⟨le_self_add.trans_lt hj',
        (le_add_self.trans_lt hj').trans_le (RCA₀.le_apply_of_strictMono hp hmono j)⟩
    refine ⟨i + m + 1, (hlarge le_rfl).1, fun j hj ↦ ?_⟩
    rw [hm j (hlarge hj.le).1 (hlarge hj.le).2, hm _ (hlarge le_rfl).1 (hlarge le_rfl).2]
  obtain ⟨G, hG, hGinf, a, ha⟩ := hs _ (RCA₀.fun_mem (f := fun q ↦ c ⟪p (π₁ q), p (π₂ q)⟫))
    (fun i j hij ↦ by simpa using hc2 _ _ (hmono hij)) hstable
  obtain ⟨H, hH, hHinf, hmem⟩ := RCA₀.exists_image_set hp hmono hG hGinf
  refine ⟨H, hH, hHinf, a, fun u hu v hv huv ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := (hmem u).1 hu
  obtain ⟨j, hj, rfl⟩ := (hmem v).1 hv
  simpa using ha i hi j hj (hmono.lt_iff_lt.1 huv)

namespace RCA₀

/-- **The decomposition of `RT²₂`** ([CholakJockuschSlaman2001], Lemma 7.11; the direction
`RT²₂ → COH` is due to Mileti and to Jockusch and Lempp, see [CholakJockuschSlaman2009];
[Hirschfeldt2014], §6.4): over `RCA₀`, `RT²₂` holds iff `SRT²₂` and `COH` do. -/
theorem rt2_iff_srt2_and_coh : RT2 𝔐 2 ↔ SRT2 𝔐 2 ∧ COH 𝔐 :=
  ⟨fun h ↦ ⟨h.srt2, h.coh⟩, fun ⟨hs, hc⟩ ↦ hs.rt2_of_coh hc⟩

end RCA₀

/-! ## Semantic consequence -/

omit [RCA₀ 𝔐]

/-- Over `RCA₀`, `ADS` implies `COH`. -/
theorem ads_entails_coh :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADS 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, COH 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.coh⟩

/-- Over `RCA₀`, `RT²₂` implies `COH`. -/
theorem rt2_entails_coh :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 2) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, COH 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.coh⟩

end ReverseMath
