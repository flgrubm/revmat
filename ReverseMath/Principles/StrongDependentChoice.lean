module

public import ReverseMath.Principles.Analytic
public import ReverseMath.Principles.AnalyticNormalForm
public import ReverseMath.Principles.Choice

/-!
# Strong `Σ¹₁` dependent choice is equivalent to `Π¹₁` comprehension

Strong `Σ¹₁` dependent choice builds a sequence of sets `Z₀, Z₁, …` step by step. At step `n` there
is a demand `η(n, Zⁿ, Y)` on a set `Y`, where `Zⁿ` consists of the sets chosen before. If some set
`Y` meets the demand, then the next set `Zₙ` must meet it; if no set does, then `Zₙ` is arbitrary.
The scheme says that such a sequence exists for every `Σ¹₁` relation `η`, that is, for every `η` of
the form "there is a set `W` with `θ(n, X, Y, W)`" with `θ` arithmetical. Over `ACA₀`, this scheme
is equivalent to `Π¹₁` comprehension.

Ordinary dependent choice applies only if every demand can be met. The strong form also decides
which demands can be met, and this is where `Π¹₁` comprehension is needed. For example, let
`T₀, T₁, …` be a sequence of trees, and let the demand at step `n` be that `Y` is a path through
`Tₙ`. Then `Tₙ` has a path iff `Zₙ` is one. The right-hand side is an arithmetical condition on `n`,
so the set of all `n` for which `Tₙ` has a path exists.

## Main definitions

* `StrongSigma1DC 𝔐 k`: the strong scheme of `Σ¹ₖ` dependent choice.

## Main results

* `ACA₀.pi11CA₀_iff_strongSigma1DC`: over `ACA₀`, `Π¹₁` comprehension is equivalent to strong `Σ¹₁`
  dependent choice ([Simpson2009], Theorem VII.6.9 (4)).
* `Pi11CA₀.exists_strongDC_arith`: the case of an arithmetical relation `η`, from which the general
  case follows.

## Implementation notes

**`Π¹₁` comprehension proves the scheme.** Let `η` be arithmetical. By the normal form theorem
([`ACA₀.exists_sectionTree`](##ReverseMath.ACA₀.exists_sectionTree)), some set meets the demand at
step `c` iff a tree `T_c`, computed from the sets chosen before, has a path, and every path gives
such a set. So it is enough to choose the paths. All of them are written into one function `g`,
whose column `c` is the path chosen at step `c`.

Each step also needs the decision whether `T_c` has a path. So the construction looks for a sequence
of pairs `⟪d_m, x_m⟫`: the numbers `x_m` are the values of `g`, and `d_c = 0` announces that column
`c` of `g` is a path through `T_c`.

1. A finite sequence of such pairs is *correct* if some function `g` of the model extends it and
   keeps all its announcements. The correct sequences form a set, by `Π¹₁` comprehension.
2. A correct sequence is *maximal* if it announces a path whenever a correct sequence with the same
   earlier entries can. The maximal sequences form a tree, and each of them has an extension by one
   entry. So this tree has a path `p`.
3. If `p` announces a path at `c`, then column `c` of `g` is a path through `T_c`: every finite part
   of this claim is confirmed by a correct sequence on `p`.
4. If `p` announces no path at `c`, then `T_c` has none: otherwise, replacing column `c` by a path
   would give a correct sequence that announces one.

A `Σ¹₁` relation `η(n, X, Y)` has the form `∃ W, θ(n, X, Y, W)` with `θ` arithmetical. The case
above applies to the demand `θ` on the pair of `Y` and `W`.

**The scheme proves `Π¹₁` comprehension.** This is the argument of the example above, with any
arithmetical demand. Let `φ(n)` be `∃ Y, θ(n, Y)` with `θ` arithmetical, and let `θ(n, Y)` be the
demand at step `n`. Then `φ(n)` holds iff `θ(n, Zₙ)` does, and this is an arithmetical condition on
`n`. So `{n | φ(n)}` exists. This is `Σ¹₁` comprehension, which is `Π¹₁` comprehension for the
complements.

## See also

* [`Principles.BetaModel`](##ReverseMath.Principles.BetaModel): every set belongs to a coded
  β-model, an application.
* [`Principles.Choice`](##ReverseMath.Principles.Choice): the schemes of `Σ¹ₖ` choice and dependent
  choice.

## References

* [Simpson2009], §VII.6
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

open Model

variable {𝔐 : Model.{u}}

/-! ## The scheme -/

/-- **Strong `Σ¹ₖ` dependent choice** ([Simpson2009], Definition VII.6.1): for every relation
`η(n, X, Y)` that is `Σ¹ₖ` with parameters there is a set `Z` such that, for every `n`, the `n`-th
column `Zₙ` satisfies `η(n, Zⁿ, Zₙ)` if any set `Y` satisfies `η(n, Zⁿ, Y)`. Here `Zⁿ` consists of
the columns of `Z` before the `n`-th. -/
def StrongSigma1DC (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k : ℕ) : Prop :=
  ∀ η : 𝔐.N → Set 𝔐.N → Set 𝔐.N → Prop,
    𝔐.DefinableFamily (𝚺¹ k) (m := 2) (k := 1) (fun V v ↦ η (v 0) (V 0) (V 1)) →
      ∃ Z ∈ 𝔐.sets, ∀ n, ∀ Y ∈ 𝔐.sets, η n (colsLT Z n) Y → η n (colsLT Z n) (column Z n)

/-! ## Correct sequences -/

section Sequences

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {A H : Set 𝔐.N} {g h : 𝔐.N → 𝔐.N} {c : 𝔐.N}

/-- The sets `Y₀, …, Y_{c-1}` described by the columns `0, …, c - 1` of the function `g`, as the
columns of one set: `Yᵢ = pathSet gᵢ` for `gᵢ(x) = g ⟪i, x⟫`. -/
private def hist (g : 𝔐.N → 𝔐.N) (c : 𝔐.N) : Set 𝔐.N :=
  {p | π₁ p < c ∧ g ⟪π₁ p, ⟪0, (π₂ p + π₂ p) + (π₂ p + π₂ p) + 1⟫⟫ ≠ 0}

private lemma hist_congr (hgh : ∀ m, π₁ m < c → g m = h m) : hist g c = hist h c := by
  ext p
  simp only [hist, Set.mem_ofPred_eq]
  exact and_congr_right fun hp ↦ by rw [hgh _ (by simpa using hp)]

/-- Column `c` of `g` is a path through the tree `T_A(X)_c`, where `X` consists of the sets
described by the earlier columns. -/
private def PathAt (A : Set 𝔐.N) (g : 𝔐.N → 𝔐.N) (c : 𝔐.N) : Prop :=
  IsFunPath (sectionTree A (hist g c) c) fun i ↦ g ⟪c, i⟫

private lemma pathAt_congr (hgh : ∀ m, π₁ m ≤ c → g m = h m) : PathAt A g c ↔ PathAt A h c := by
  have h1 : (fun i ↦ g ⟪c, i⟫) = fun i ↦ h ⟪c, i⟫ := funext fun i ↦ hgh _ (by simp)
  rw [PathAt, PathAt, hist_congr fun m hm ↦ hgh m hm.le, h1]

/-- The sequence `u` of pairs `⟪dₘ, xₘ⟫` is *correct* for `g`: the numbers `xₘ` are the values of
`g`, and for every `c` with `d_c = 0`, column `c` of `g` is a path through its tree. -/
private def Correct (A : Set 𝔐.N) (u : 𝔐.N) (g : 𝔐.N → 𝔐.N) : Prop :=
  (∀ m < lh u, g m = π₂ (znth u m)) ∧ ∀ c < lh u, π₁ (znth u c) = 0 → PathAt A g c

/-- The sequences that are correct for some function of the model. -/
private def correctSeqs (A : Set 𝔐.N) : Set 𝔐.N := {u | Seq u ∧ ∃ g ∈ 𝔐.funs, Correct A u g}

/-- `Correct`, in terms of the graph `H` of the function. -/
private def CorrectGraph (A : Set 𝔐.N) (u : 𝔐.N) (H : Set 𝔐.N) : Prop :=
  (∀ m, ∃ v, ⟪m, v⟫ ∈ H ∧ ∀ w, ⟪m, w⟫ ∈ H → w = v) ∧ (∀ m < lh u, ⟪m, π₂ (znth u m)⟫ ∈ H) ∧
    ∀ c < lh u, π₁ (znth u c) = 0 → ∀ n, ∃ t ∈ sectionTree A {p | π₁ p < c ∧
      ⟪⟪π₁ p, ⟪0, (π₂ p + π₂ p) + (π₂ p + π₂ p) + 1⟫⟫, 0⟫ ∉ H} c,
        lh t = n ∧ ∀ i < n, ⟪⟪c, i⟫, znth t i⟫ ∈ H

end Sequences

section Pi11CA

variable [Pi11CA₀ 𝔐] {A : Set 𝔐.N} {g h p : 𝔐.N → 𝔐.N} {c u : 𝔐.N}

private lemma exists_correct_iff :
    (∃ g ∈ 𝔐.funs, Correct A u g) ↔ ∃ H ∈ 𝔐.sets, CorrectGraph A u H := by
  have hiff {g : 𝔐.N → 𝔐.N} {H : Set 𝔐.N} (hg : ∀ m v, ⟪m, v⟫ ∈ H ↔ g m = v) :
      Correct A u g ↔ CorrectGraph A u H := by
    have h1 : ∀ m, ∃ v, ⟪m, v⟫ ∈ H ∧ ∀ w, ⟪m, w⟫ ∈ H → w = v := fun m ↦
      ⟨g m, (hg _ _).2 rfl, fun w hw ↦ ((hg _ _).1 hw).symm⟩
    refine Iff.trans ?_ (and_iff_right h1).symm
    simp only [Correct, PathAt, IsFunPath, hist, hg, ne_eq, @eq_comm _ (g _) (znth _ _)]
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨graph g, hg, (hiff fun m v ↦ by rw [pair_mem_graph, eq_comm]).1 h⟩
  · rintro ⟨H, hH, h⟩
    obtain ⟨g, hg, rfl⟩ := exists_mem_funs_of_isFunction hH (fun m ↦ (h.1 m).imp fun _ h ↦ h.1)
      (fun m v w hv hw ↦ by
        obtain ⟨_, -, huniq⟩ := h.1 m
        rw [huniq v hv, huniq w hw])
      fun q _ ↦ ⟨π₁ q, π₂ q, (pair_unpair q).symm⟩
    exact ⟨g, hg, (hiff fun m v ↦ by rw [pair_mem_graph, eq_comm]).2 h⟩

private lemma correctSeqs_mem (hA : A ∈ 𝔐.sets) : correctSeqs A ∈ 𝔐.sets := by
  simp only [correctSeqs, exists_correct_iff]
  simp only [CorrectGraph, sectionTree, IsInitialSegment, IsBinarySeq, AgreesWith,
    Set.mem_ofPred_eq]
  exact Pi11CA₀.sigma11_comprehension _ _ (by rm_definability)

/-- The correct sequences `u` that announce as many paths as possible: if `d_c ≠ 0`, then no correct
sequence that agrees with `u` below `c` has `d_c = 0`. -/
private def maximalSeqs (A : Set 𝔐.N) : Set 𝔐.N :=
  {u | u ∈ correctSeqs A ∧ ∀ c < lh u, π₁ (znth u c) ≠ 0 → ∀ t ∈ correctSeqs A, lh t = c + 1 →
    (∀ i < c, znth t i = znth u i) → π₁ (znth t c) ≠ 0}

private lemma empty_mem_maximalSeqs : ∅ ∈ maximalSeqs A :=
  ⟨⟨seq_empty, fun _ ↦ 0, RCA₀.fun_mem, by simp [Correct]⟩, by simp⟩

/-- Every sequence in `maximalSeqs A` has a child there. -/
private lemma exists_child (hu : u ∈ maximalSeqs A) : ∃ x, u ⁀' x ∈ maximalSeqs A := by
  obtain ⟨⟨hus, g, hg, hgu⟩, hmax⟩ := hu
  -- it is enough to check the condition of maximality at the new entry
  have key {x : 𝔐.N} (hx : u ⁀' x ∈ correctSeqs A)
      (h : π₁ x ≠ 0 → ∀ t ∈ correctSeqs A, lh t = lh u + 1 → (∀ i < lh u, znth t i = znth u i) →
        π₁ (znth t (lh u)) ≠ 0) : u ⁀' x ∈ maximalSeqs A := by
    refine ⟨hx, fun c hc hc0 t ht hl hag ↦ ?_⟩
    rw [hus.lh_seqCons] at hc
    rcases (lt_succ_iff_le.1 hc).lt_or_eq with hc | rfl
    · rw [hus.znth_seqCons_of_lt hc] at hc0
      exact hmax c hc hc0 t ht hl fun i hi ↦
        (hag i hi).trans (hus.znth_seqCons_of_lt (hi.trans hc))
    · rw [hus.znth_seqCons_lh] at hc0
      exact h hc0 t ht hl fun i hi ↦ (hag i hi).trans (hus.znth_seqCons_of_lt hi)
  by_cases hex : ∃ x, u ⁀' ⟪0, x⟫ ∈ correctSeqs A
  · obtain ⟨x, hx⟩ := hex
    exact ⟨_, key hx fun h ↦ absurd (by simp) h⟩
  · refine ⟨⟪1, g (lh u)⟫, key ⟨hus.seqCons _, g, hg, fun m hm ↦ ?_, fun c hc hc0 ↦ ?_⟩
      fun _ t ht hl hag ht0 ↦ hex ⟨π₂ (znth t (lh u)), ?_⟩⟩
    · rw [hus.lh_seqCons] at hm
      rcases (lt_succ_iff_le.1 hm).lt_or_eq with hm | rfl
      · rw [hus.znth_seqCons_of_lt hm, hgu.1 m hm]
      · rw [hus.znth_seqCons_lh, pi₂_pair]
    · rw [hus.lh_seqCons] at hc
      rcases (lt_succ_iff_le.1 hc).lt_or_eq with hc | rfl
      · rw [hus.znth_seqCons_of_lt hc] at hc0
        exact hgu.2 c hc hc0
      · simp [hus.znth_seqCons_lh] at hc0
    · have : u ⁀' ⟪0, π₂ (znth t (lh u))⟫ = t := by
        refine (hus.seqCons _).ext_znth ht.1 (by rw [hus.lh_seqCons, hl]) fun i hi ↦ ?_
        rw [hus.lh_seqCons] at hi
        rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
        · rw [hus.znth_seqCons_of_lt hi, hag i hi]
        · rw [hus.znth_seqCons_lh, ← ht0, pair_unpair]
      rwa [this]

/-- Let `p` be a path through `maximalSeqs A`, and write `p m = ⟪dₘ, xₘ⟫`. If `d_c = 0`, then column
`c` of the function `m ↦ xₘ` is a path through its tree.

Proof: a finite initial segment of column `c` and of the sets described by the earlier columns
depends only on finitely many numbers `xₘ`. These are values of a function `h` whose column `c` is a
path through its tree. -/
private lemma pathAt_of_eq_zero (hp : p ∈ 𝔐.funs) (hpath : IsFunPath (maximalSeqs A) p)
    (hc : π₁(p c) = 0) : PathAt A (fun m ↦ π₂ (p m)) c := by
  have hpd := Model.DefinableFn.of_mem_funs hp
  refine (isFunPath_sectionTree_iff (RCA₀.fun_mem)).2 fun t s ht htg hs hst ↦ ?_
  let k (x : 𝔐.N) : 𝔐.N := ⟪0, (x + x) + (x + x) + 1⟫
  let M : 𝔐.N := ⟪lh t, k (lh t)⟫ + ⟪c, lh t⟫ + c + 1
  have hk {x : 𝔐.N} (hx : x ≤ lh t) : k x ≤ k (lh t) := pair_le_pair le_rfl (by gcongr)
  obtain ⟨u, hu, hl, hup⟩ := hpath M
  obtain ⟨⟨hus, h, hh, hhu⟩, -⟩ := hu
  have hgh (m : 𝔐.N) (hm : m < M) : h m = π₂ (p m) := by rw [hhu.1 m (hl ▸ hm), hup m hm]
  have hcM : c < M := lt_succ_iff_le.2 le_add_self
  have hhd := Model.DefinableFn.of_mem_funs hh
  have := hhu.2 c (hl ▸ hcM) (by rw [hup c hcM, hc])
  refine (isFunPath_sectionTree_iff (RCA₀.fun_mem)).1 this t s ht (fun i hi ↦ ?_) ⟨hs.1, ?_⟩ hst
  · rw [htg i hi, hgh]
    refine lt_succ_iff_le.2 (le_trans ?_ le_self_add)
    exact (pair_lt_pair_right c hi).le.trans le_add_self
  · intro x hx
    rw [hs.2 x hx]
    simp only [hist, Set.mem_ofPred_eq]
    rw [hgh]
    rw [hst] at hx
    refine lt_succ_iff_le.2 (le_trans ?_ (le_self_add.trans le_self_add))
    exact pair_le_pair ((pi₁_le_self x).trans hx.le) (hk ((pi₂_le_self x).trans hx.le))

/-- Let `p` be a path through `maximalSeqs A`, and write `p m = ⟪dₘ, xₘ⟫`. If `d_c ≠ 0`, then the
tree of column `c` has no path.

Proof: replace column `c` of the function `m ↦ xₘ` by a path. The new function shows that `d_c = 0`
was possible, because the conditions on the earlier columns do not mention column `c`. -/
private lemma not_isFunPath_of_ne_zero (hp : p ∈ 𝔐.funs) (hpath : IsFunPath (maximalSeqs A) p)
    (hc : π₁(p c) ≠ 0) {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) :
    ¬IsFunPath (sectionTree A (hist (fun m ↦ π₂ (p m)) c) c) f := by
  classical
  intro hfp
  have hpd := Model.DefinableFn.of_mem_funs hp
  have hfd := Model.DefinableFn.of_mem_funs hf
  let g (m : 𝔐.N) : 𝔐.N := π₂ (p m)
  let h (m : 𝔐.N) : 𝔐.N := if π₁ m = c then f (π₂ m) else g m
  have hh : h ∈ 𝔐.funs := RCA₀.fun_mem (by simp only [h, g]; rm_definability)
  have hhg {m : 𝔐.N} (hm : π₁ m < c) : h m = g m := ite_eq_right hm.ne
  obtain ⟨u, ⟨-, hmax⟩, hl, hup⟩ := hpath (c + 1)
  obtain ⟨v, -, hlv, hvp⟩ := hpath c
  obtain ⟨t, ht, hlt, htz⟩ := RCA₀.exists_seq (𝔐 := 𝔐)
    (f := fun m ↦ if m = c then ⟪0, h c⟫ else p m) (c + 1)
  have htc : znth t c = ⟪0, h c⟫ := by rw [htz c (lt_add_one c)]; simp
  have htlt {m : 𝔐.N} (hm : m < c) : znth t m = p m := by
    rw [htz m (hm.trans (lt_add_one c))]; simp [hm.ne]
  refine hmax c (hl ▸ lt_add_one c) (by rwa [hup c (lt_add_one c)]) t
    ⟨ht, h, hh, fun m hm ↦ ?_, fun i hi hi0 ↦ ?_⟩ hlt
    (fun i hi ↦ by rw [htlt hi, hup i (hi.trans (lt_add_one c))]) (by rw [htc, pi₁_pair])
  · rcases (lt_succ_iff_le.1 (hlt ▸ hm)).lt_or_eq with hm | rfl
    · rw [htlt hm, hhg ((pi₁_le_self m).trans_lt hm)]
    · rw [htc, pi₂_pair]
  · rcases (lt_succ_iff_le.1 (hlt ▸ hi)).lt_or_eq with hi | rfl
    · rw [htlt hi] at hi0
      exact (pathAt_congr fun m hm ↦ hhg (hm.trans_lt hi)).2 (pathAt_of_eq_zero hp hpath hi0)
    · have h1 : (fun x ↦ h ⟪i, x⟫) = f := funext fun x ↦ by simp [h]
      rw [PathAt, hist_congr fun m hm ↦ hhg hm, h1]
      exact hfp

/-- For every code `A` there is a function `g` of the model such that for every `c`, column `c` of
`g` is a path through the tree `T_A(X)_c` if this tree has a path, where `X` consists of the sets
described by the earlier columns. -/
private lemma exists_paths (hA : A ∈ 𝔐.sets) : ∃ g ∈ 𝔐.funs, ∀ c,
    (∃ f ∈ 𝔐.funs, IsFunPath (sectionTree A (hist g c) c) f) → PathAt A g c := by
  have hK := correctSeqs_mem hA
  have hE : maximalSeqs A ∈ 𝔐.sets := by
    simp only [maximalSeqs]
    exact ACA₀.setOf_mem
  obtain ⟨p, hp, hpath⟩ := RCA₀.exists_isFunPath hE empty_mem_maximalSeqs fun _ ↦ exists_child
  have hpd := Model.DefinableFn.of_mem_funs hp
  refine ⟨fun m ↦ π₂ (p m), RCA₀.fun_mem, fun c ⟨f, hf, hfp⟩ ↦ ?_⟩
  by_contra h
  exact not_isFunPath_of_ne_zero hp hpath (fun h0 ↦ h (pathAt_of_eq_zero hp hpath h0)) hf hfp

/-- **Strong dependent choice for arithmetical relations**, in `Π¹₁-CA₀`.

Proof: by the normal form theorem, some `Y` satisfies `η(c, X, Y)` iff the tree `T_A(X)_c` has a
path, and every path gives such a `Y`. The function `g` of `exists_paths` has a path through this
tree in column `c` whenever there is one, where `X` consists of the sets given by the earlier
columns. Let `Z_c` be the set given by column `c` of `g`. -/
theorem Pi11CA₀.exists_strongDC_arith {η : 𝔐.N → Set 𝔐.N → Set 𝔐.N → Prop}
    (hη : 𝔐.DefinableFamily .arith (m := 2) (k := 1) (fun V v ↦ η (v 0) (V 0) (V 1)) :=
      by rm_definability) :
    ∃ Z ∈ 𝔐.sets, ∀ n, ∀ Y ∈ 𝔐.sets, η n (colsLT Z n) Y → η n (colsLT Z n) (column Z n) := by
  have : ACA₀ (𝔐.withSets 𝔐.sets) := (inferInstance : ACA₀ 𝔐)
  obtain ⟨A, hA, h⟩ := ACA₀.exists_sectionTree_of_arith (𝓢 := 𝔐.sets)
    (Θ := fun V v ↦ η (v 0) (V 1) (V 0)) (DefinableFamily.comp_family hη (p := 1) (m := 2)
      (F := fun i V _ ↦ ![V 1, V 0] i) (t := fun i v ↦ v i) (fun i ↦ match i with
        | 0 => .memVar_fn 1 trivial (.var 0)
        | 1 => .memVar_fn 0 trivial (.var 0)) fun i ↦ .var i)
  obtain ⟨g, hg, hgp⟩ := exists_paths hA
  have hgd := Model.DefinableFn.of_mem_funs hg
  let Z : Set 𝔐.N := {q | g ⟪π₁ q, ⟪0, (π₂ q + π₂ q) + (π₂ q + π₂ q) + 1⟫⟫ ≠ 0}
  have hcol (n : 𝔐.N) : column Z n = pathSet fun i ↦ g ⟪n, i⟫ := by
    ext x; simp [Z, pathSet]
  refine ⟨Z, RCA₀.setOf_mem, fun n Y hY hη ↦ ?_⟩
  have hX : hist g n ∈ 𝔐.sets := RCA₀.setOf_mem
  obtain ⟨h1, h2⟩ := h 𝔐.sets subset_rfl subset_rfl this (hist g n) hX n
  rw [hcol]
  exact (h2 _ (RCA₀.fun_mem) (hgp n (h1 ⟨Y, hY, hη⟩))).2

/-- **Strong `Σ¹₁` dependent choice** holds in `Π¹₁-CA₀` ([Simpson2009], Theorem VII.6.9 (4)).

Proof: write `η(n, X, Y)` as `∃ W, Θ(W, X, Y, n)` with `Θ` arithmetical, and choose `Y` and `W`
together, as the two halves of one set. -/
theorem Pi11CA₀.strongSigma1DC : StrongSigma1DC 𝔐 1 := by
  intro η hη
  obtain ⟨Θ, hΘ, hηΘ⟩ := hη.exists_one_set_quantifier
  -- `D` replaces each column of a set by its left half
  let D (X : Set 𝔐.N) : Set 𝔐.N := {p | ⟪π₁ p, π₂ p + π₂ p⟫ ∈ X}
  obtain ⟨Z, hZ, h⟩ := Pi11CA₀.exists_strongDC_arith (𝔐 := 𝔐)
    (η := fun n X Y ↦ Θ ({x | x + x + 1 ∈ Y} :> ![D X, {x | x + x ∈ Y}]) ![n]) (by
      refine DefinableFamily.comp_family hΘ (p := 1) (m := 2)
        (F := fun i V _ ↦ ({x | x + x + 1 ∈ V 1} :> ![D (V 0), {x | x + x ∈ V 1}] :
          Fin 3 → Set 𝔐.N) i) (t := fun i v ↦ ![v 0] i) (fun i ↦ ?_) fun i ↦ ?_
      · match i with
        | 0 => change 𝔐.DefinableFamily .arith fun V u ↦ u 0 + u 0 + 1 ∈ V 1; rm_definability
        | 1 =>
          change 𝔐.DefinableFamily .arith fun V u ↦ ⟪π₁ (u 0), π₂ (u 0) + π₂ (u 0)⟫ ∈ V 0
          rm_definability
        | 2 => change 𝔐.DefinableFamily .arith fun V u ↦ u 0 + u 0 ∈ V 1; rm_definability
      · obtain rfl := Subsingleton.elim i 0
        exact .var 0)
  have hlt (n : 𝔐.N) : D (colsLT Z n) = colsLT (D Z) n := by
    ext p; simp [D, mem_colsBelow]
  have hc (n : 𝔐.N) : {x | x + x ∈ column Z n} = column (D Z) n := by
    ext x; simp [D]
  refine ⟨D Z, RCA₀.setOf_mem, fun n Y hY hη ↦ ?_⟩
  obtain ⟨W, hW, hWΘ⟩ := (hηΘ ![colsLT (D Z) n, Y] ![n]).1 hη
  have := h n (RCA₀.join Y W) (RCA₀.join_mem hY hW) (by simpa [hlt] using hWΘ)
  rw [hlt, hc] at this
  exact (hηΘ ![colsLT (D Z) n, column (D Z) n] ![n]).2 ⟨_, RCA₀.setOf_mem, this⟩

end Pi11CA

/-- Strong `Σ¹₁` dependent choice implies `Π¹₁` comprehension over `ACA₀` ([Simpson2009], Lemma
VII.6.6 (3)).

Proof: let `P n` be `∃ Y, Θ(Y, n)` with `Θ` arithmetical. Strong dependent choice gives a set `Z`
such that `Θ(Zₙ, n)` holds whenever `P n` does. So `{n | P n} = {n | Θ(Zₙ, n)}`, and this set is
arithmetical in `Z`. -/
theorem StrongSigma1DC.pi11CA₀ [ACA₀ 𝔐] (h : StrongSigma1DC 𝔐 1) : Pi11CA₀ 𝔐 := by
  refine Pi11CA₀.of_sigma11_comprehension _ fun P hP ↦ ?_
  obtain ⟨Θ, hΘ, hPΘ⟩ := exists_one_set_quantifier (𝔐 := 𝔐) (Φ := fun _ n ↦ P n)
    (by rm_definability)
  have hη : 𝔐.DefinableFamily .arith (m := 2) (k := 1) fun V v ↦ Θ ![V 1, V 0] ![v 0] := by
    refine DefinableFamily.comp_family hΘ (p := 1) (m := 2) (F := fun i V _ ↦ ![V 1, V 0] i)
      (t := fun i v ↦ ![v 0] i) (fun i ↦ match i with
        | 0 => .memVar_fn 1 trivial (.var 0)
        | 1 => .memVar_fn 0 trivial (.var 0)) fun i ↦ ?_
    obtain rfl := Subsingleton.elim i 0
    exact .var 0
  obtain ⟨Z, hZ, hZΘ⟩ := h (fun n X Y ↦ Θ ![Y, X] ![n]) hη.analHier_of_arith
  have : {n | P n} = {n | Θ ![column Z n, colsLT Z n] ![n]} := by
    ext n
    refine ⟨fun hn ↦ ?_, fun hn ↦ (hPΘ (colsLT Z n) n).2 ⟨_, RCA₀.column_mem hZ n, hn⟩⟩
    obtain ⟨Y, hY, hΘY⟩ := (hPΘ (colsLT Z n) n).1 hn
    exact hZΘ n Y hY hΘY
  rw [this]
  refine ACA₀.arith_comprehension _ (Definable.of_family (DefinableFamily.comp_family hΘ (p := 1)
    (F := fun i _ v ↦ ![column Z (v 0), colsLT Z (v 0)] i) (t := fun i v ↦ ![v 0] i)
    (fun i ↦ ?_) fun i ↦ ?_))
  · match i with
    | 0 => change 𝔐.DefinableFamily .arith fun _ u ↦ ⟪u 1, u 0⟫ ∈ Z; rm_definability
    | 1 =>
      change 𝔐.DefinableFamily .arith fun _ u ↦ π₁ (u 0) < u 1 ∧ u 0 ∈ Z
      rm_definability
  · obtain rfl := Subsingleton.elim i 0
    exact .var 0

/-- **`Π¹₁` comprehension is equivalent to strong `Σ¹₁` dependent choice** over `ACA₀`
([Simpson2009], Theorem VII.6.9 (4)). -/
theorem ACA₀.pi11CA₀_iff_strongSigma1DC [ACA₀ 𝔐] : Pi11CA₀ 𝔐 ↔ StrongSigma1DC 𝔐 1 :=
  ⟨fun _ ↦ Pi11CA₀.strongSigma1DC, StrongSigma1DC.pi11CA₀⟩

end ReverseMath
