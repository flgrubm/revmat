module

public import ReverseMath.Metric.Compact
public import ReverseMath.Principles.Analysis
public import ReverseMath.Principles.BoundedKL
public import ReverseMath.Principles.KL
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sequential compactness, completeness and `ACA`

Over [`RCA₀`](##ReverseMath.RCA₀), arithmetical comprehension ([`ACA`](##ReverseMath.ACA)) is
equivalent to each of two theorems about complete separable metric spaces ([Simpson2009], Theorem
III.2.7):

* every sequence of points of a compact space has a convergent subsequence;
* every Cauchy sequence of points converges.

They generalize the Bolzano–Weierstrass theorem and the completeness of `ℝ`
([`Principles.Analysis`](##ReverseMath.Principles.Analysis)).

A space is *compact* if and only if it has a *net*: a sequence of finite lists of elements of its
dense set `A`, one list for every `i`, such that every point is within `2⁻ⁱ` of an element of the
`i`-th list ([`Metric.Compact`](##ReverseMath.Metric.Compact)). Classically, the existence of finite
subcovers and the existence of convergent subsequences are two forms of compactness. Over `RCA₀`
they differ in strength: finite subcovers need only weak König's lemma
([`Principles.MetricHeineBorel`](##ReverseMath.Principles.MetricHeineBorel)), which is weaker than
`ACA`.

## Main definitions

* `CompactSeqCompact`: every sequence of points of a compact space has a convergent subsequence.
* `MetricCauchyComplete`: every Cauchy sequence of points of a complete separable metric space
  converges.

## Main results

* `RCA₀.compactSeqCompact_iff_aca`, `RCA₀.metricCauchyComplete_iff_aca`: the equivalences with `ACA`
  over `RCA₀`.
* `aca₀_iff_compactSeqCompact`, `aca₀_iff_metricCauchyComplete`: `ACA₀` is `RCA₀` plus either
  principle.

## Implementation notes

* `ACA` proves `CompactSeqCompact` with the help of bounded König's lemma
  ([`Principles.BoundedKL`](##ReverseMath.Principles.BoundedKL)). A net gives each point `xₘ` of the
  sequence an *address*: the function whose value at `i` is the index, in the `i`-th list of the
  net, of an element within `2⁻ⁱ` of `xₘ`. The finite sequences `σ` that begin the address of `xₘ`
  for some `m ≥ |σ|` form an infinite bounded tree. The definition of the tree is arithmetical, so
  `ACA` shows that the tree is a set of the model. By bounded König's lemma it has a path. Every
  initial segment of the path begins the address of `xₘ` for arbitrarily large `m`; choosing such an
  `m` for each segment gives the convergent subsequence.
* `ACA` proves `MetricCauchyComplete` as it does for the reals
  ([`Principles.CauchyComplete`](##ReverseMath.Principles.CauchyComplete)). Let `g k` be the least
  number from which on the points of the sequence are within `2⁻ᵏ` of each other. By `ACA` the
  function `g` is in the model. The points `x_(g k)` converge so fast that `RCA₀` proves that they
  have a limit, and this is the limit of the whole sequence.
* For the reversals, `CompactSeqCompact` for the spaces `[-b, b]` gives the Bolzano–Weierstrass
  theorem, and `MetricCauchyComplete` for `ℝ` gives the completeness of `ℝ`. Both prove `ACA`.

## References

* [Simpson2009], §III.2
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open MetricCode

section Principles

variable (𝔐 : Model.{u}) [RCA₀ 𝔐]

/-- Sequential compactness of compact spaces: every sequence of points of a compact space has a
convergent subsequence, given by a strictly increasing function `g` of the model ([Simpson2009],
Theorem III.2.7 (2)). -/
def CompactSeqCompact : Prop :=
  ∀ X : MetricCode 𝔐, X.IsCompact → ∀ x : PointSeq X,
    ∃ (g : 𝔐.N → 𝔐.N) (hg : g ∈ 𝔐.funs), StrictMono g ∧ ∃ L, (x.comp g hg).Converges L

/-- Sequential completeness of complete separable metric spaces: every Cauchy sequence of points
converges ([Simpson2009], Theorem III.2.7 (3)). -/
def MetricCauchyComplete : Prop :=
  ∀ (X : MetricCode 𝔐) (x : PointSeq X), x.Cauchy → ∃ L, x.Converges L

end Principles

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : MetricCode 𝔐}

/-! ### Arithmetical comprehension proves sequential compactness -/

/-- The tree of the finite sequences `σ` that begin the address of `xₘ` for some `m ≥ |σ|`. The
entry with index `i` of the address of `xₘ` is `f ⟪m, i⟫`. -/
private def addressTree (f : 𝔐.N → 𝔐.N) : Set 𝔐.N :=
  {σ | Seq σ ∧ ∃ m, lh σ ≤ m ∧ ∀ i < lh σ, znth σ i = f ⟪m, i⟫}

private lemma isTree_addressTree (f : 𝔐.N → 𝔐.N) : IsTree (addressTree f) := by
  refine ⟨fun σ h ↦ h.1, fun σ ⟨hσ, m, hm, h⟩ τ hτ hsub ↦ ?_⟩
  obtain ⟨hl, hz⟩ := (hτ.subset_iff hσ).1 hsub
  exact ⟨hτ, m, hl.trans hm, fun i hi ↦ (hz i hi).trans (h i (hi.trans_le hl))⟩

/-- **A subsequence with converging addresses.** Let `f ⟪m, i⟫`, the entry with index `i` of the
address of `xₘ`, be at most `ν i` for all `m` and `i`. With `ACA` there are a function `h` and a
strictly increasing function `g` of the model such that the address of `x_(g k)` agrees with `h` up
to index `k`. Proof: by `ACA` the tree of addresses is a set of the model. It is infinite and
bounded by `ν`, so it has a path `h`. -/
private lemma exists_path_of_addresses (hA : ACA 𝔐) {f ν : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hν : ν ∈ 𝔐.funs) (hfν : ∀ m i, f ⟪m, i⟫ ≤ ν i) :
    ∃ h ∈ 𝔐.funs, ∃ g ∈ 𝔐.funs, StrictMono g ∧ ∀ k, ∀ i ≤ k, f ⟪g k, i⟫ = h i := by
  have hW : WKL 𝔐 := by
    have : ACA₀ 𝔐 := (aca₀_iff 𝔐).2 ⟨inferInstance, hA⟩
    exact ACA₀.wkl
  have := Model.DefinableFn.of_mem_funs hf
  have hT := isTree_addressTree f
  have hinf : IsInfinite (addressTree f) := fun n ↦ by
    obtain ⟨σ, hσ, hl, hz⟩ := exists_seq (f := fun i ↦ f ⟪2 * n + 1, i⟫) (2 * n + 1)
    refine ⟨σ, ⟨hσ, 2 * n + 1, hl.le, fun i hi ↦ hz i (hl ▸ hi)⟩, not_le.1 fun hle ↦ ?_⟩
    have h1 := (lh_bound σ).trans (show 2 * σ ≤ 2 * n by gcongr)
    rw [hl] at h1
    exact absurd h1 (by simp)
  obtain ⟨h, hh, hp⟩ := boundedKL_of_wkl hW _ (hA _ (by rm_definability)) hT ν
    hν (fun σ hσ i hi ↦ by obtain ⟨-, m, -, hz⟩ := hσ; rw [hz i hi]; exact hfν m i) hinf
  have hWs : {p | ∀ i ≤ π₁ p, f ⟪π₂ p, i⟫ = h i} ∈ 𝔐.sets := setOf_mem
  obtain ⟨g, hg, hmono, hgW⟩ := exists_strictMono_mem hWs fun k s ↦ by
    -- a node of the path longer than `k` and `s`
    obtain ⟨σ, ⟨-, m, hm, hz⟩, hl, hσh⟩ := hp (max k s + 1)
    rw [hl] at hm
    refine ⟨m, (lt_succ_iff_le.2 (le_max_right k s)).trans_le hm, ?_⟩
    simp only [Set.mem_ofPred_eq, pi₁_pair, pi₂_pair]
    intro i hi
    have hi' : i < max k s + 1 := lt_succ_iff_le.2 (hi.trans (le_max_left k s))
    rw [← hσh i hi', hz i (hl ▸ hi')]
  exact ⟨h, hh, g, hg, hmono, fun k ↦ by simpa using hgW k⟩

/-- **`ACA` proves that compact spaces are sequentially compact** ([Simpson2009], Theorem III.2.7,
(1) → (2)). Proof: the lemma `exists_path_of_addresses` gives a subsequence whose addresses agree
with a function `h` up to larger and larger indices. Two points whose addresses agree up to index
`k` are within `2 · 2⁻ᵏ` of each other, so the elements of the net chosen by `h` determine a point,
and the subsequence converges to it. -/
theorem compactSeqCompact_of_aca (hA : ACA 𝔐) : CompactSeqCompact 𝔐 := by
  intro X hX x
  obtain ⟨N⟩ := hX.exists_net
  obtain ⟨f, hf, hfx⟩ := N.exists_codes x
  obtain ⟨h, hh, g, hg, hmono, hgh⟩ := exists_path_of_addresses hA hf N.bound_mem_funs
    fun m i ↦ (hfx m i).1
  have hgx (k i : 𝔐.N) (hi : i ≤ k) : RealQuot.mk ((x.row (g k)).dist (N.pt (h i) i)) ≤
      RealQuot.ofQ (QCode.twoInvPow i) := by
    rw [← hgh k i hi]
    exact (hfx (g k) i).2.le
  obtain ⟨L, hL⟩ := N.exists_point hh fun i j hij ↦
    (mk_d_le_of_dist (x.row (g j)) _ _).trans (add_le_add (hgx j i hij.le) (hgx j j le_rfl))
  refine ⟨g, hg, hmono, L, PointSeq.converges_iff.2 fun k ↦ ⟨k + 1, fun n hn ↦ ?_⟩⟩
  have h1 := mk_dist_triangle (x.row (g n)) (N.pt (h n) n) L
  have h2 := hL n
  have h3 := RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) hn
  rw [RealQuot.ofQ_twoInvPow_succ] at h3
  rw [mk_dist_comm] at h2
  rw [PointSeq.row_comp]
  linarith [hgx n n le_rfl]

/-! ### Arithmetical comprehension proves completeness -/

/-- `N` is a modulus of Cauchy convergence of `x` for `2⁻ᵏ`: `d(xₙ, xₙ') ≤ 2⁻ᵏ` for `n, n' ≥ N`. -/
private def CauchyModulus (x : PointSeq X) (k N : 𝔐.N) : Prop :=
  ∀ n n', N ≤ n → N ≤ n' →
    RealQuot.mk ((x.row n).dist (x.row n')) ≤ RealQuot.ofQ (QCode.twoInvPow k)

/-- `CauchyModulus` is arithmetical in `x`. -/
private lemma cauchyModulus_iff_code (x : PointSeq X) (k N : 𝔐.N) : CauchyModulus x k N ↔
    ∀ n n', N ≤ n → N ≤ n' → ¬∃ m, qLt (qAdd (qInvPow2 k) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))
      (X.distSeq.seq ⟪⟪x.seq ⟪n, m + 1 + 1⟫, x.seq ⟪n', m + 1 + 1⟫⟫, m + 1 + 1⟫) :=
  forall_congr' fun n ↦ forall_congr' fun n' ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    not_lt.symm.trans (not_congr (RealQuot.mk_lt_mk.trans
      (lt_dist_iff_code (x.row n) (x.row n') (qValid_qInvPow2 k))))

/-- **`ACA` proves that complete separable metric spaces are sequentially complete**
([Simpson2009], Theorem III.2.7, (1) → (3)). Proof: let `g k` be the least `N` such that
`d(xₙ, xₙ') ≤ 2⁻ᵏ` for all `n, n' ≥ N`. By arithmetical comprehension `g` is a function of the
model. The sequence `k ↦ x_(g k)` converges fast, so it has a limit in `RCA₀`, and this is the limit
of `x`. -/
theorem metricCauchyComplete_of_aca (hA : ACA 𝔐) : MetricCauchyComplete 𝔐 := by
  intro X x hx
  have := x.mem_funs
  have := X.distSeq.mem_funs
  obtain ⟨Z, hZ, hZmem⟩ : ∃ Z ∈ 𝔐.sets, ∀ k N, ⟪k, N⟫ ∈ Z ↔ CauchyModulus x k N := by
    refine ⟨{p | CauchyModulus x (π₁ p) (π₂ p)}, hA _ ?_, fun k N ↦ by simp⟩
    simp only [cauchyModulus_iff_code]
    rm_definability
  have hleast (k : 𝔐.N) : ∃ N, ⟪k, N⟫ ∈ Z ∧ ∀ N' < N, ⟪k, N'⟫ ∉ Z := by
    obtain ⟨N, hN⟩ := PointSeq.cauchy_iff.1 hx k
    exact RCA₀.least_number (P := fun N ↦ ⟪k, N⟫ ∈ Z) ((hZmem k N).2 hN)
  choose g hg hgmin using hleast
  have hgf : g ∈ 𝔐.funs := fun_mem (hf := definableFn_of_least
    (P := fun k N ↦ ⟪k, N⟫ ∈ Z) hg hgmin)
  have hgMod (k : 𝔐.N) : CauchyModulus x k (g k) := (hZmem k (g k)).1 (hg k)
  have hgmono {k m : 𝔐.N} (hkm : k ≤ m) : g k ≤ g m := not_lt.1 fun hlt ↦
    hgmin k _ hlt ((hZmem _ _).2 fun n n' hn hn' ↦
      (hgMod m n n' hn hn').trans (RealQuot.ofQ_twoInvPow_antitone hkm))
  obtain ⟨L, hL⟩ := (x.comp g hgf).exists_lim_of_fast fun n m hnm ↦ by
    rw [PointSeq.row_comp, PointSeq.row_comp]
    exact hgMod n _ _ le_rfl (hgmono hnm)
  refine ⟨L, PointSeq.converges_iff.2 fun k ↦ ⟨g (k + 1), fun n hn ↦ ?_⟩⟩
  have h1 := hgMod (k + 1) n (g (k + 1)) hn le_rfl
  have h2 := hL (k + 1)
  have h3 := mk_dist_triangle (x.row n) (x.row (g (k + 1))) L
  rw [PointSeq.row_comp] at h2
  rw [RealQuot.ofQ_twoInvPow_succ] at h1 h2
  linarith

/-! ### The reversals -/

/-- Sequential compactness of compact spaces proves the Bolzano–Weierstrass theorem: a sequence of
reals bounded by `b` is a sequence of points of the compact space `[-b, b]`. -/
theorem bolzanoWeierstrass_of_compactSeqCompact (h : CompactSeqCompact 𝔐) :
    BolzanoWeierstrass 𝔐 := by
  rintro x ⟨b, hb⟩
  have hb0 : (0 : QCode 𝔐.N) ≤ QCode.ofV b := by
    rw [← map_zero QCode.ofV, QCode.ofV_le_ofV]; exact zero_le
  have hbb : -QCode.ofV b ≤ QCode.ofV b := by linarith
  have hx (n : 𝔐.N) : |RealQuot.mk (x.row n)| ≤ RealQuot.ofQ (QCode.ofV b) := by
    have := RealQuot.distLe_iff.1 (hb n)
    rwa [show RealQuot.mk (0 : ModelReal 𝔐) = 0 from rfl, _root_.sub_zero] at this
  have hxr (n : 𝔐.N) : RealQuot.mk (intervalReal (clampPt hbb (x.row n))) =
      RealQuot.mk (x.row n) := RealQuot.mk_eq_mk.2 (rEq_clampPt hbb
    (RealQuot.mk_le_mk.1 ((map_neg RealQuot.ofQ _).trans_le (abs_le.1 (hx n)).1))
    (RealQuot.mk_le_mk.1 (abs_le.1 (hx n)).2))
  obtain ⟨g, hg, hmono, L, hL⟩ := h _ (isCompact_interval _ _ hbb) (clampSeq hbb x)
  refine ⟨g, hg, hmono, intervalReal L, fun k ↦ ?_⟩
  obtain ⟨N, hN⟩ := PointSeq.converges_iff.1 hL k
  refine ⟨N, fun n hn ↦ ?_⟩
  have := hN n hn
  rw [PointSeq.row_comp, row_clampSeq, mk_dist_interval, hxr] at this
  exact (x.distLe_row_comp g hg n _ _).2 (RealQuot.distLe_iff.2 this)

/-- Completeness of all complete separable metric spaces gives completeness of `ℝ`. -/
theorem cauchyComplete_of_metricCauchyComplete (h : MetricCauchyComplete 𝔐) :
    CauchyComplete 𝔐 := by
  intro x hx
  obtain ⟨L, hL⟩ := h _ (PointSeq.ofRealSeq x) (PointSeq.cauchy_iff.2 fun k ↦ by
    obtain ⟨N, hN⟩ := hx k
    refine ⟨N, fun n n' hn hn' ↦ ?_⟩
    rw [mk_dist_real]
    exact RealQuot.distLe_iff.1 (hN n n' hn hn'))
  refine ⟨L.toReal, fun k ↦ ?_⟩
  obtain ⟨N, hN⟩ := PointSeq.converges_iff.1 hL k
  refine ⟨N, fun n hn ↦ RealQuot.distLe_iff.2 ?_⟩
  have := hN n hn
  rwa [mk_dist_real] at this

/-- Over `RCA₀`, sequential compactness of compact metric spaces is equivalent to arithmetical
comprehension ([Simpson2009], Theorem III.2.7, (1) ↔ (2)). -/
theorem compactSeqCompact_iff_aca : CompactSeqCompact 𝔐 ↔ ACA 𝔐 :=
  ⟨fun h ↦ bolzanoWeierstrass_iff_aca.1 (bolzanoWeierstrass_of_compactSeqCompact h),
    compactSeqCompact_of_aca⟩

/-- Over `RCA₀`, sequential completeness of complete separable metric spaces is equivalent to
arithmetical comprehension ([Simpson2009], Theorem III.2.7, (1) ↔ (3)). -/
theorem metricCauchyComplete_iff_aca : MetricCauchyComplete 𝔐 ↔ ACA 𝔐 :=
  ⟨fun h ↦ cauchyComplete_iff_aca.1 (cauchyComplete_of_metricCauchyComplete h),
    metricCauchyComplete_of_aca⟩

end RCA₀

/-- `ACA₀` is `RCA₀` plus sequential compactness of compact metric spaces ([Simpson2009], Theorem
III.2.7). -/
theorem aca₀_iff_compactSeqCompact (𝔐 : Model.{u}) :
    ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, CompactSeqCompact 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.compactSeqCompact_iff_aca.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.compactSeqCompact_iff_aca.1 h⟩⟩

/-- `ACA₀` is `RCA₀` plus sequential completeness of complete separable metric spaces
([Simpson2009], Theorem III.2.7). -/
theorem aca₀_iff_metricCauchyComplete (𝔐 : Model.{u}) :
    ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, MetricCauchyComplete 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.metricCauchyComplete_iff_aca.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.metricCauchyComplete_iff_aca.1 h⟩⟩

end ReverseMath
