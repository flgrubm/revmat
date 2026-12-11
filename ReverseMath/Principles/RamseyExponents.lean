module

public import ReverseMath.Principles.Cohesiveness
public import ReverseMath.Principles.RamseyACA
public import ReverseMath.Principles.RamseyTriples

/-!
# Ramsey's theorem for all standard exponents

`RTⁿ_k` is Ramsey's theorem for colorings of the `n`-element sets of numbers with `k` colors: every
such coloring has an infinite homogeneous set, that is, an infinite set whose `n`-element subsets
all have the same color. For every standard exponent `n ≥ 3`, both `RTⁿ₂` and `∀ k, RTⁿ_k` are
equivalent to arithmetical comprehension (`ACA`) over [`RCA₀`](##ReverseMath.RCA₀) ([Simpson2009],
Theorem III.7.6, due to Simpson after [Jockusch1972]).

*Standard* means that `n` is a natural number of the metatheory: the theorem is one statement about
`RCA₀` for each `n`. The number `k` of colors may be any number of the model.

## Main definitions

* `Model.HomogeneousForTuples n c H`: the coloring `c` is constant on the increasing `n`-tuples of
  elements of `H`.
* `RT 𝔐 n k`: `RTⁿ_k` holds in the model `𝔐`.

## Main results

* `RCA₀.rt_one_iff`, `RCA₀.rt_two_iff`, `RCA₀.rt_three_iff`: for `n = 1, 2, 3`, `RTⁿ_k` is the
  principle `RT1`, `RT2`, `RT3` of [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey).
* `RT.of_succ`, `RT.of_le`, `RT.mono`: over `RCA₀`, `RTⁿ_k` implies `RTᵐ_k` for `m ≤ n`, and
  `RTⁿ_j` for `j ≤ k`.
* `ACA₀.rt`: `ACA₀` proves `RTⁿ_k` for every standard `n` and every `k` of the model.
* `RCA₀.rt_iff_aca`, `RCA₀.rt_all_iff_aca`: over `RCA₀` and for `n ≥ 3`, `RTⁿ₂ ↔ ACA` and
  `(∀ k, RTⁿ_k) ↔ ACA`.
* `rt_entails_aca₀`, `aca₀_entails_rt`, `aca₀_entails_rt_all`: the same results as `⊨ₛ` statements.

## Implementation notes

* An `n`-tuple is a map `v : Fin n → 𝔐.N`, and a coloring is evaluated at its code `Model.tup v`.
  The increasing tuples (`StrictMono v`) stand for the `n`-element sets.
* **`ACA₀ → RTⁿ_k`**, by induction on `n`. Let `c` be a coloring of `(n + 1)`-tuples, written
  `(v, y)` with `v` an `n`-tuple and `y` the last entry.
  1. *Limit colors* (`ACA₀.exists_limit_color`). `ACA₀` proves `RT²₂`, hence `COH`
     ([`RT2.coh`](##ReverseMath.RT2.coh)): for every sequence of sets there is an infinite
     *cohesive* set `C`, which from some point on lies inside or outside each set of the sequence.
     For the sets `{y | c (v, y) = a}` this means that, for each `v`, the color of `(v, y)` is
     constant for all large `y ∈ C`. Call it the limit color of `v`.
  2. *Induction hypothesis.* The limit colors form a coloring of `n`-tuples, which has an infinite
     homogeneous set `H₀ ⊆ C`.
  3. *Sparse subset* (`ACA₀.exists_sparse_subset`). Choose an infinite `H ⊆ H₀` in which each
     element `y` is so large that `(v, y)` has the limit color of `v` for all `v` with entries in
     `H` below `y`. Then `H` is homogeneous for `c`.
* The induction hypothesis is applied inside `C`, so the statement proved by induction gives a
  homogeneous set inside any given infinite set `X`.
* The classical induction uses a *pre-homogeneous* set, on which the color of `(v, y)` depends only
  on `v`. For computable colorings such sets are studied in [Jockusch1972], Lemma 5.4 (see
  [CholakJockuschSlaman2001], Theorem 12.1). [Simpson2009], Lemma III.7.4, finds such a set with
  König's lemma for the Erdős–Radó tree; here `COH` and the passage to a sparse subset take its
  place.
* **`RTⁿ₂ → ACA`** for `n ≥ 3`: `RTⁿ₂` implies `RT³₂` by ignoring the first entries of a tuple, and
  `RT³₂` implies `ACA` ([`RCA₀.aca_of_rt3`](##ReverseMath.RCA₀.aca_of_rt3)).

## See also

* [`Principles.RamseyTriples`](##ReverseMath.Principles.RamseyTriples): `RT³₂ ↔ ACA`, with a direct
  proof of `RT³` in `ACA₀`.
* [`Principles.RamseyAll`](##ReverseMath.Principles.RamseyAll) and
  [`Principles.RamseyJump`](##ReverseMath.Principles.RamseyJump): Ramsey's theorem for all exponents
  of the model, standard or not, which is equivalent to `ACA₀′`.
* [`Principles.Cohesiveness`](##ReverseMath.Principles.Cohesiveness): `COH`.

## References

* [CholakJockuschSlaman2001]
* [Jockusch1972]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## Definitions -/

/-- `H` is homogeneous for the coloring `c` of `n`-tuples: for a color `a`, `c (tup v) = a` for all
increasing `n`-tuples `v` of elements of `H`. -/
def Model.HomogeneousForTuples {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : ℕ) (c : 𝔐.N → 𝔐.N)
    (H : Set 𝔐.N) : Prop :=
  ∃ a, ∀ v : Fin n → 𝔐.N, StrictMono v → (∀ i, v i ∈ H) → c (tup v) = a

/-- `RTⁿ_k` holds in `𝔐`, for a standard exponent `n`: every coloring `c ∈ 𝔐.funs` of the increasing
`n`-tuples with values below `k` has an infinite homogeneous set in `𝔐`. The coloring is evaluated
at the codes `tup v` of the tuples `v`. -/
def RT (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : ℕ) (k : 𝔐.N) : Prop :=
  ∀ c ∈ 𝔐.funs, (∀ v : Fin n → 𝔐.N, StrictMono v → c (Model.tup v) < k) →
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ Model.HomogeneousForTuples n c H

variable {𝔐 : Model.{u}}

/-! ## Tuples -/

section Tuples

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open Model

/-- The code of the tuple `(v, y)`, computed from the code `t` of the `n`-tuple `v` and `y`. -/
private noncomputable def snocCode : ℕ → 𝔐.N → 𝔐.N → 𝔐.N
  | 0, _, y => ⟪y, 0⟫
  | n + 1, t, y => ⟪π₁ t, snocCode n (π₂ t) y⟫

private lemma snocCode_tup {n : ℕ} (v : Fin n → 𝔐.N) (y : 𝔐.N) :
    snocCode n (tup v) y = tup (Fin.snoc v y : Fin (n + 1) → 𝔐.N) := by
  induction n with
  | zero => simp [snocCode, Fin.snoc]
  | succ n ih =>
    have h0 : (Fin.snoc v y : Fin (n + 2) → 𝔐.N) 0 = v 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ 𝔐.N) y v 0
    have hs : (fun i : Fin (n + 1) ↦ (Fin.snoc v y : Fin (n + 2) → 𝔐.N) i.succ) =
        Fin.snoc (fun i ↦ v i.succ) y := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [tup_succ (Fin.snoc v y), h0, hs, ← ih]
    simp [snocCode]

private lemma snocCode_definableFn (n : ℕ) {m : ℕ} {f g : (Fin m → 𝔐.N) → 𝔐.N}
    (hf : DefinableFn f) (hg : DefinableFn g) : DefinableFn fun v ↦ snocCode n (f v) (g v) := by
  induction n generalizing f with
  | zero => exact hg.pair (DefinableFn.const 0)
  | succ n ih => exact hf.pi₁.pair (ih hf.pi₂)

private lemma tup_le_tup {n : ℕ} {v w : Fin n → 𝔐.N} (h : ∀ i, v i ≤ w i) : tup v ≤ tup w := by
  induction n with
  | zero => simp
  | succ n ih => exact pair_le_pair (h 0) (ih fun i ↦ h i.succ)

/-- The code of an `(n + 1)`-tuple `w`, computed from the code of its first `n` entries and its last
entry. -/
private lemma tup_eq_snocCode {n : ℕ} (w : Fin (n + 1) → 𝔐.N) :
    tup w = snocCode n (tup fun i ↦ w i.castSucc) (w (Fin.last n)) := by
  rw [snocCode_tup]
  congr 1
  exact (Fin.snoc_init_self (α := fun _ ↦ 𝔐.N) w).symm

end Tuples

/-! ## `ACA₀` proves `RTⁿ` -/

namespace ACA₀

variable [ACA₀ 𝔐]

/-- **Limit colors on a cohesive set**, in `ACA₀`: let `e ⟪t, y⟫ < k` be a sequence of colorings of
numbers `y`, one for each `t`. Every infinite set `X` has an infinite subset `C` on which each of
them converges, and the limit color `d t` is a function of the model.

Proof: let `f` enumerate `X`, and let `C` be the image under `f` of a cohesive set for the sets
`{m | e ⟪t, f m⟫ = a}`. Fix `t`. By cohesiveness, from some point of `C` on, a color `a < k` is
either always taken or never taken. If every `a < k` were never taken from some point on, then by
bounding one point would serve for all `a < k`, and the elements of `C` beyond it would have no
color. So some color `a` is always taken from some point on, and it is the limit. -/
private lemma exists_limit_color {e : 𝔐.N → 𝔐.N} (he : e ∈ 𝔐.funs) {k : 𝔐.N} (hek : ∀ p, e p < k)
    {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hXinf : IsInfinite X) :
    ∃ C ∈ 𝔐.sets, C ⊆ X ∧ IsInfinite C ∧ ∃ d ∈ 𝔐.funs, (∀ t, d t < k) ∧
      ∀ t, ∃ s, ∀ y ∈ C, s < y → e ⟪t, y⟫ = d t := by
  have hed := Model.DefinableFn.of_mem_funs he
  obtain ⟨f, hf, hinc, hfX⟩ := RCA₀.exists_increasing_enum hX hXinf
  have hfd := Model.DefinableFn.of_mem_funs hf
  obtain ⟨C', hC', hC'inf, hcoh⟩ := (ACA₀.rt2 (𝔐 := 𝔐) 2).coh
    {p | e ⟪π₁ (π₁ p), f (π₂ p)⟫ = π₂ (π₁ p)} (RCA₀.setOf_mem (by rm_definability))
  obtain ⟨C, hC, hCinf, hCmem⟩ := RCA₀.exists_image_set hf hinc hC' hC'inf
  have hlim (t : 𝔐.N) : ∃ a, a < k ∧ ∃ s, ∀ y ∈ C, s < y → e ⟪t, y⟫ = a := by
    by_contra hne
    push Not at hne
    have havoid : ∀ a < k, ∃ m, ∀ n ∈ C', m < n → e ⟪t, f n⟫ ≠ a := fun a ha ↦ by
      rcases hcoh ⟪t, a⟫ with ⟨m, hm⟩ | ⟨m, hm⟩
      · obtain ⟨y, hy, hmy, hya⟩ := hne a ha (f m)
        obtain ⟨n, hn, rfl⟩ := (hCmem y).1 hy
        exact absurd (by simpa using hm n hn (hinc.lt_iff_lt.1 hmy)) hya
      · exact ⟨m, fun n hn hmn ↦ by simpa using hm n hn hmn⟩
    obtain ⟨b, hb⟩ := ACA₀.bounding havoid (R := fun a m ↦ ∀ n ∈ C', m < n → e ⟪t, f n⟫ ≠ a)
    obtain ⟨n, hn, hbn⟩ := hC'inf b
    obtain ⟨m, hmb, hm⟩ := hb _ (hek ⟪t, f n⟫)
    exact hm n hn (hmb.trans hbn) rfl
  choose d hdk hd using hlim
  have hgraph (t a : 𝔐.N) : a = d t ↔ ∃ s, ∀ y ∈ C, s < y → e ⟪t, y⟫ = a := by
    refine ⟨fun h ↦ h ▸ hd t, fun ⟨s, hs⟩ ↦ ?_⟩
    obtain ⟨s', hs'⟩ := hd t
    obtain ⟨y, hy, hsy⟩ := hCinf (max s s')
    exact (hs y hy ((le_max_left _ _).trans_lt hsy)).symm.trans
      (hs' y hy ((le_max_right _ _).trans_lt hsy))
  refine ⟨C, hC, fun y hy ↦ ?_, hCinf, d, RCA₀.fun_mem ?_, hdk, hd⟩
  · obtain ⟨n, -, rfl⟩ := (hCmem y).1 hy
    exact hfX n
  · exact (ACA₀.deltaDefinable (P := fun v : Fin 2 → 𝔐.N ↦
      ∃ s, ∀ y ∈ C, s < y → e ⟪v 1, y⟫ = v 0) (by rm_definability)).1.of_iff
      fun v ↦ (hgraph (v 1) (v 0)).symm

/-- **A sparse subset**, in `ACA₀`: let the colorings `y ↦ e ⟪t, y⟫` converge on `C` to `d t`, and
let `H₀ ⊆ C` be infinite. Then some infinite `H ⊆ H₀` is so sparse that for `y ∈ H` the color
`e ⟪t, y⟫` has reached its limit for all `t ≤ q 0`, and for all `t ≤ q x` with `x < y` in `H`.

Proof: let `G x` be the least `y > x` in `H₀` from which on the limits for all `t ≤ q x` are
reached; it exists by bounding. Then `H = {g 0 < g 1 < ⋯}` with `g 0 = G 0` and
`g (m + 1) = G (g m)`. -/
private lemma exists_sparse_subset {e d q : 𝔐.N → 𝔐.N} (he : e ∈ 𝔐.funs) (hd : d ∈ 𝔐.funs)
    (hq : q ∈ 𝔐.funs) {C H₀ : Set 𝔐.N} (hC : C ∈ 𝔐.sets) (hH₀ : H₀ ∈ 𝔐.sets) (hsub : H₀ ⊆ C)
    (hinf : IsInfinite H₀) (hlim : ∀ t, ∃ s, ∀ y ∈ C, s < y → e ⟪t, y⟫ = d t) :
    ∃ H ∈ 𝔐.sets, H ⊆ H₀ ∧ IsInfinite H ∧ (∀ y ∈ H, ∀ t ≤ q 0, e ⟪t, y⟫ = d t) ∧
      ∀ x ∈ H, ∀ y ∈ H, x < y → ∀ t ≤ q x, e ⟪t, y⟫ = d t := by
  have hed := Model.DefinableFn.of_mem_funs he
  have hdd := Model.DefinableFn.of_mem_funs hd
  have hqd := Model.DefinableFn.of_mem_funs hq
  let P (x y : 𝔐.N) : Prop := y ∈ H₀ ∧ x < y ∧ ∀ t ≤ q x, ∀ z ∈ C, y ≤ z → e ⟪t, z⟫ = d t
  have hPd : 𝔐.DefinableRel .arith P := by unfold P; rm_definability
  have hP (x : 𝔐.N) : ∃ y, P x y ∧ ∀ y' < y, ¬P x y' := by
    obtain ⟨b, hb⟩ := ACA₀.bounding (a := q x + 1) (fun t _ ↦ hlim t)
      (R := fun t s ↦ ∀ y ∈ C, s < y → e ⟪t, y⟫ = d t)
    obtain ⟨y, hy, hby⟩ := hinf (max b x)
    refine ACA₀.least_number (P := P x) (a := y) ⟨hy, (le_max_right _ _).trans_lt hby,
      fun t ht z hz hyz ↦ ?_⟩ (by unfold P; rm_definability)
    obtain ⟨s, hsb, hs⟩ := hb t (lt_succ_iff_le.2 ht)
    exact hs z hz (hsb.trans ((le_max_left _ _).trans_lt hby) |>.trans_le hyz)
  choose G hG hGmin using hP
  have hGd := RCA₀.definableFn_of_least (P := P) hG hGmin
    (ACA₀.deltaDefinable (by unfold P; rm_definability)).1
  obtain ⟨g, hg, hg0, hgS⟩ := RCA₀.primrec (G 0) (g := fun _ x ↦ G x)
  have hinc : StrictMono g := RCA₀.strictMono_of_lt_succ hg fun n ↦ hgS n ▸ (hG _).2.1
  have hval (n : 𝔐.N) : ∃ x, g n = G x := by
    rcases eq_zero_or_pos n with rfl | hn
    · exact ⟨0, hg0⟩
    · obtain ⟨m, rfl⟩ := eq_succ_of_pos hn
      exact ⟨g m, hgS m⟩
  have hgH (n : 𝔐.N) : g n ∈ H₀ := by
    obtain ⟨x, hx⟩ := hval n
    exact hx ▸ (hG x).1
  obtain ⟨H, hH, hHinf, hmem⟩ := RCA₀.exists_image_set hg hinc (G := Set.univ)
    RCA₀.univ_mem
    fun m ↦ ⟨m + 1, trivial, lt_add_one m⟩
  refine ⟨H, hH, fun y hy ↦ ?_, hHinf, fun y hy t ht ↦ ?_, fun x hx y hy hxy t ht ↦ ?_⟩
  · obtain ⟨n, -, rfl⟩ := (hmem y).1 hy
    exact hgH n
  · obtain ⟨n, -, rfl⟩ := (hmem y).1 hy
    exact (hG 0).2.2 t ht _ (hsub (hgH n)) (hg0 ▸ hinc.monotone zero_le)
  · obtain ⟨m, -, rfl⟩ := (hmem x).1 hx
    obtain ⟨n, -, rfl⟩ := (hmem y).1 hy
    exact (hG (g m)).2.2 t ht _ (hsub (hgH n))
      (hgS m ▸ hinc.monotone (succ_le_iff_lt.2 (hinc.lt_iff_lt.1 hxy)))

/-- The induction step: if every coloring of `n`-tuples has a homogeneous set inside any given
infinite set, then so does every coloring `c` of `(n + 1)`-tuples.

Proof: let `d` be the limit colors on a set `C ⊆ X` (`exists_limit_color`), and `H₀ ⊆ C` a
homogeneous set for `d`. Let `H ⊆ H₀` be its sparse subset (`exists_sparse_subset`) for
`q x`, the code of the `n`-tuple `(x, …, x)`. Let `(v, y)` be an increasing tuple in `H`, and
`x < y` the last entry of `v`. The code of `v` is at most `q x`, so `c (v, y) = d v`, which is the
same color for all `v`. For `n = 0` the tuple `v` is empty, and its code `0` is at most `q 0`. -/
private lemma exists_homogeneous_succ {n : ℕ}
    (ih : ∀ (k : 𝔐.N), ∀ X ∈ 𝔐.sets, IsInfinite X → ∀ c ∈ 𝔐.funs,
      (∀ v : Fin n → 𝔐.N, StrictMono v → (∀ i, v i ∈ X) → c (Model.tup v) < k) →
      ∃ H ∈ 𝔐.sets, H ⊆ X ∧ IsInfinite H ∧ Model.HomogeneousForTuples n c H)
    {k : 𝔐.N} {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hXinf : IsInfinite X) {c : 𝔐.N → 𝔐.N}
    (hc : c ∈ 𝔐.funs)
    (hck : ∀ v : Fin (n + 1) → 𝔐.N, StrictMono v → (∀ i, v i ∈ X) → c (Model.tup v) < k) :
    ∃ H ∈ 𝔐.sets, H ⊆ X ∧ IsInfinite H ∧ Model.HomogeneousForTuples (n + 1) c H := by
  have hcd := Model.DefinableFn.of_mem_funs hc
  -- `b ⟪t, y⟫` is the color of `(v, y)` for the code `t` of `v`, and `e` is `b` cut off at `k`
  obtain ⟨b, hb, hbc⟩ : ∃ b ∈ 𝔐.funs, ∀ t y, b ⟪t, y⟫ = c (snocCode n t y) :=
    ⟨fun p ↦ c (snocCode n (π₁ p) (π₂ p)), RCA₀.fun_mem (hcd.comp₁ (snocCode_definableFn n
      (by rm_definability) (by rm_definability))), fun t y ↦ by simp⟩
  have hbd := Model.DefinableFn.of_mem_funs hb
  let e (p : 𝔐.N) : 𝔐.N := min (b p) k
  have he : e ∈ 𝔐.funs := by
    classical
    refine RCA₀.fun_mem ?_
    simp only [e, min_def]
    rm_definability
  obtain ⟨C, hC, hCX, hCinf, d, hd, hdk, hlim⟩ := exists_limit_color he (k := k + 1)
    (fun p ↦ lt_succ_iff_le.2 (min_le_right _ _)) hX hXinf
  obtain ⟨H₀, hH₀, hH₀C, hH₀inf, a, ha⟩ := ih (k + 1) C hC hCinf d hd fun v _ _ ↦ hdk _
  obtain ⟨H, hH, hHH₀, hHinf, hz, hs⟩ := exists_sparse_subset he hd
    (q := fun x ↦ Model.tup fun _ : Fin n ↦ x)
    (RCA₀.fun_mem (Model.DefinableFn.tup fun _ ↦ Model.DefinableFn.var 0)) hC hH₀ hH₀C hH₀inf hlim
  refine ⟨H, hH, fun x hx ↦ hCX (hH₀C (hHH₀ hx)), hHinf, a, fun w hw hwH ↦ ?_⟩
  have hinit : StrictMono fun i : Fin n ↦ w i.castSucc := fun i j hij ↦
    hw (Fin.castSucc_lt_castSucc_iff.2 hij)
  -- the color of `w` has reached its limit
  have hlast : e ⟪Model.tup fun i : Fin n ↦ w i.castSucc, w (Fin.last n)⟫ =
      d (Model.tup fun i : Fin n ↦ w i.castSucc) := by
    cases n with
    | zero => exact hz _ (hwH _) _ (by simp)
    | succ n =>
      refine hs (w (Fin.last n).castSucc) (hwH _) _ (hwH _) (hw (Fin.castSucc_lt_last _)) _
        (tup_le_tup fun i ↦ ?_)
      exact hw.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))
  have hlt := hck w hw fun i ↦ hCX (hH₀C (hHH₀ (hwH i)))
  have heq : e ⟪Model.tup fun i : Fin n ↦ w i.castSucc, w (Fin.last n)⟫ = c (Model.tup w) := by
    simp only [e, hbc, ← tup_eq_snocCode, min_eq_left hlt.le]
  rw [← heq, hlast]
  exact ha _ hinit fun i ↦ hHH₀ (hwH _)

/-- `RTⁿ_k` with the homogeneous set inside a given infinite set `X`, by induction on `n`
(`exists_homogeneous_succ`). There is only one `0`-tuple, so `X` itself is homogeneous for
`n = 0`. -/
private lemma exists_homogeneous_subset (n : ℕ) : ∀ (k : 𝔐.N), ∀ X ∈ 𝔐.sets, IsInfinite X →
    ∀ c ∈ 𝔐.funs, (∀ v : Fin n → 𝔐.N, StrictMono v → (∀ i, v i ∈ X) → c (Model.tup v) < k) →
      ∃ H ∈ 𝔐.sets, H ⊆ X ∧ IsInfinite H ∧ Model.HomogeneousForTuples n c H := by
  induction n with
  | zero => exact fun _ X hX hXinf c _ _ ↦ ⟨X, hX, subset_rfl, hXinf, c 0, fun _ _ _ ↦ rfl⟩
  | succ n ih => exact fun _ _ hX hXinf _ hc hck ↦ exists_homogeneous_succ ih hX hXinf hc hck

/-- **`ACA₀` proves Ramsey's theorem for every standard exponent `n`** and every number `k` of
colors of the model ([Simpson2009], Lemma III.7.4). The proof is by induction on `n`: on a cohesive
set the color of a tuple converges as its last entry grows, and the limit colors form a coloring of
the tuples without their last entry. -/
theorem rt (n : ℕ) (k : 𝔐.N) : RT 𝔐 n k := fun c hc hck ↦
  have ⟨H, hH, _, hHinf, hhom⟩ := exists_homogeneous_subset n k Set.univ
    RCA₀.univ_mem
    (fun m ↦ ⟨m + 1, trivial, lt_add_one m⟩) c hc fun v hv _ ↦ hck v hv
  ⟨H, hH, hHinf, hhom⟩

end ACA₀

/-! ## Smaller exponents -/

section Exponents

variable [RCA₀ 𝔐] {n m : ℕ} {k : 𝔐.N}

/-- **`RTⁿ⁺¹_k` implies `RTⁿ_k` over `RCA₀`**: color an `(n + 1)`-tuple by the color of the tuple
without its first entry. If `H` is homogeneous for this coloring and `x ∈ H`, then
`{y ∈ H | x < y}` is homogeneous for the given one. -/
theorem RT.of_succ (h : RT 𝔐 (n + 1) k) : RT 𝔐 n k := by
  intro c hc hck
  have hcd := Model.DefinableFn.of_mem_funs hc
  obtain ⟨H, hH, hHinf, a, ha⟩ := h (fun p ↦ c (π₂ p)) (RCA₀.fun_mem (by rm_definability))
    fun v hv ↦ by simpa using hck _ fun i j hij ↦ hv (Fin.succ_lt_succ_iff.2 hij)
  obtain ⟨x, hx, -⟩ := hHinf 0
  refine ⟨{y | y ∈ H ∧ x < y}, RCA₀.setOf_mem, fun m ↦ ?_, a, fun v hv hvH ↦ ?_⟩
  · obtain ⟨y, hy, hmy⟩ := hHinf (max m x)
    exact ⟨y, ⟨hy, (le_max_right _ _).trans_lt hmy⟩, (le_max_left _ _).trans_lt hmy⟩
  · have hcons : StrictMono (Fin.cons x v : Fin (n + 1) → 𝔐.N) := by
      refine fun i j hij ↦ ?_
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j =>
        cases i using Fin.cases with
        | zero => simpa using (hvH j).2
        | succ i => simpa using hv (Fin.succ_lt_succ_iff.1 hij)
    simpa using ha (Fin.cons x v) hcons fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using (hvH i).1

/-- Over `RCA₀`, `RTⁿ_k` implies `RTᵐ_k` for `m ≤ n`. -/
theorem RT.of_le (hmn : m ≤ n) (h : RT 𝔐 n k) : RT 𝔐 m k := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih h.of_succ

/-- `RTⁿ_k` implies `RTⁿ_j` for `j ≤ k`. -/
lemma RT.mono {j : 𝔐.N} (hjk : j ≤ k) (h : RT 𝔐 n k) : RT 𝔐 n j :=
  fun c hc hcj ↦ h c hc fun v hv ↦ (hcj v hv).trans_le hjk

end Exponents

/-! ## Agreement with `RT¹`, `RT²` and `RT³` -/

section Agreement

variable [RCA₀ 𝔐] {k : 𝔐.N}

private lemma strictMono_one (x : 𝔐.N) : StrictMono ![x] := fun i j hij ↦
  absurd hij (by rw [Subsingleton.elim i j]; exact _root_.lt_irrefl j)

private lemma strictMono_two {x y : 𝔐.N} (h : x < y) : StrictMono ![x, y] :=
  Fin.strictMono_iff_lt_succ.2 fun i ↦ match i with | 0 => h

private lemma strictMono_three {x y z : 𝔐.N} (h : x < y) (h' : y < z) : StrictMono ![x, y, z] :=
  Fin.strictMono_iff_lt_succ.2 fun i ↦ match i with | 0 => h | 1 => h'

namespace RCA₀

/-- Over `RCA₀`, `RTⁿ_k` for `n = 1` is `RT¹_k`: the two codings `⟪x, 0⟫` and `x` of a number are
translated into each other. -/
theorem rt_one_iff : RT 𝔐 1 k ↔ RT1 𝔐 k := by
  constructor <;> intro h c hc hck <;> have hcd := Model.DefinableFn.of_mem_funs hc
  · obtain ⟨H, hH, hHinf, a, ha⟩ := h (fun p ↦ c (π₁ p)) (RCA₀.fun_mem (by rm_definability))
      fun v _ ↦ by simpa using hck (v 0)
    exact ⟨H, hH, hHinf, a, fun x hx ↦ by
      simpa using ha ![x] (strictMono_one x) fun i ↦ match i with | 0 => hx⟩
  · obtain ⟨H, hH, hHinf, a, ha⟩ := h (fun x ↦ c ⟪x, 0⟫) (RCA₀.fun_mem (by rm_definability))
      fun x ↦ by simpa using hck ![x] (strictMono_one x)
    exact ⟨H, hH, hHinf, a, fun v _ hvH ↦ by simpa using ha (v 0) (hvH 0)⟩

/-- Over `RCA₀`, `RTⁿ_k` for `n = 2` is `RT²_k`: the two codings `⟪x, ⟪y, 0⟫⟫` and `⟪x, y⟫` of a
pair are translated into each other. -/
theorem rt_two_iff : RT 𝔐 2 k ↔ RT2 𝔐 k := by
  constructor <;> intro h c hc hck <;> have hcd := Model.DefinableFn.of_mem_funs hc
  · obtain ⟨H, hH, hHinf, a, ha⟩ := h (fun p ↦ c ⟪π₁ p, π₁ (π₂ p)⟫)
      (RCA₀.fun_mem (by rm_definability))
      fun v hv ↦ by simpa using hck (v 0) (v 1) (hv (by simp))
    exact ⟨H, hH, hHinf, a, fun x hx y hy hxy ↦ by
      simpa using ha ![x, y] (strictMono_two hxy) fun i ↦ match i with
        | 0 => hx
        | 1 => hy⟩
  · obtain ⟨H, hH, hHinf, a, ha⟩ := h (fun p ↦ c ⟪π₁ p, ⟪π₂ p, 0⟫⟫)
      (RCA₀.fun_mem (by rm_definability))
      fun x y hxy ↦ by simpa using hck ![x, y] (strictMono_two hxy)
    exact ⟨H, hH, hHinf, a, fun v hv hvH ↦ by
      simpa using ha (v 0) (hvH 0) (v 1) (hvH 1) (hv (by simp))⟩

/-- Over `RCA₀`, `RTⁿ_k` for `n = 3` is `RT³_k`: the two codings `⟪x, ⟪y, ⟪z, 0⟫⟫⟫` and
`⟪⟪x, y⟫, z⟫` of a triple are translated into each other. -/
theorem rt_three_iff : RT 𝔐 3 k ↔ RT3 𝔐 k := by
  constructor <;> intro h c hc hck <;> have hcd := Model.DefinableFn.of_mem_funs hc
  · obtain ⟨H, hH, hHinf, a, ha⟩ := h (fun p ↦ c ⟪⟪π₁ p, π₁ (π₂ p)⟫, π₁ (π₂ (π₂ p))⟫)
      (RCA₀.fun_mem (by rm_definability))
      fun v hv ↦ by simpa using hck (v 0) (v 1) (v 2) (hv (by decide)) (hv (by decide))
    exact ⟨H, hH, hHinf, a, fun x hx y hy z hz hxy hyz ↦ by
      simpa using ha ![x, y, z] (strictMono_three hxy hyz) fun i ↦ match i with
        | 0 => hx
        | 1 => hy
        | 2 => hz⟩
  · obtain ⟨H, hH, hHinf, a, ha⟩ := h (fun p ↦ c ⟪π₁ (π₁ p), ⟪π₂ (π₁ p), ⟪π₂ p, 0⟫⟫⟫)
      (RCA₀.fun_mem (by rm_definability))
      fun x y z hxy hyz ↦ by simpa using hck ![x, y, z] (strictMono_three hxy hyz)
    exact ⟨H, hH, hHinf, a, fun v hv hvH ↦ by
      simpa using ha (v 0) (hvH 0) (v 1) (hvH 1) (v 2) (hvH 2) (hv (by decide)) (hv (by decide))⟩

end RCA₀

end Agreement

/-! ## Equivalence with `ACA` -/

namespace RCA₀

variable [RCA₀ 𝔐] {n : ℕ}

/-- **`RTⁿ₂ ↔ ACA` over `RCA₀`, for every standard exponent `n ≥ 3`** ([Simpson2009], Theorem
III.7.6, for two colors). `RTⁿ₂` implies `RT³₂` (`RT.of_le`), which implies `ACA`
([`RCA₀.aca_of_rt3`](##ReverseMath.RCA₀.aca_of_rt3)); the converse is `ACA₀.rt`. -/
theorem rt_iff_aca (hn : 3 ≤ n) : RT 𝔐 n 2 ↔ ACA 𝔐 :=
  ⟨fun h ↦ aca_of_rt3 (rt_three_iff.1 (h.of_le hn)), fun h ↦ haveI : ACA₀ 𝔐 := ⟨h⟩; ACA₀.rt n 2⟩

/-- **`(∀ k, RTⁿ_k) ↔ ACA` over `RCA₀`, for every standard exponent `n ≥ 3`** ([Simpson2009],
Theorem III.7.6). Simpson's `RT(n)` quantifies over the number `k` of colors inside the model. -/
theorem rt_all_iff_aca (hn : 3 ≤ n) : (∀ k, RT 𝔐 n k) ↔ ACA 𝔐 :=
  ⟨fun h ↦ (rt_iff_aca hn).1 (h 2), fun h ↦ haveI : ACA₀ 𝔐 := ⟨h⟩; ACA₀.rt n⟩

end RCA₀

/-! ## Semantic consequence

The same results as statements `T ⊨ₛ P`, with the model in the form `∃ _ : RCA₀ 𝔐, P 𝔐` as in
[`Principles.Ramsey`](##ReverseMath.Principles.Ramsey), and standard numbers `k : ℕ` cast into
`𝔐.N`. -/

/-- Over `RCA₀`, `RTⁿ₂` implies `ACA₀` for every standard `n ≥ 3`. -/
theorem rt_entails_aca₀ {n : ℕ} (hn : 3 ≤ n) : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT 𝔐 n 2) ⊨ₛ ACA₀ :=
  fun _ ⟨_, h⟩ ↦ ⟨(RCA₀.rt_iff_aca hn).1 h⟩

/-- `ACA₀` proves `RTⁿ_k` for all standard `n` and `k`. -/
theorem aca₀_entails_rt (n k : ℕ) : ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT 𝔐 n k :=
  fun _ _ ↦ ⟨inferInstance, ACA₀.rt n _⟩

/-- `ACA₀` proves `RTⁿ_k` for every standard `n` and every `k` of the model, that is
`RTⁿ_{<∞}`. -/
theorem aca₀_entails_rt_all (n : ℕ) : ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, RT 𝔐 n k :=
  fun _ _ ↦ ⟨inferInstance, fun k ↦ ACA₀.rt n k⟩

end ReverseMath
