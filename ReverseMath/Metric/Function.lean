module

public import ReverseMath.Metric.Space
public import ReverseMath.RCA0.NormalForm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous functions between complete separable metric spaces

A function between two complete separable metric spaces is not itself a set of numbers, since it
maps points to points, and points are infinite sequences. A continuous function can be coded by a
set of numbers, because countably many facts of the form "`φ` maps the ball `B(a, r)` into the
closed ball of radius `s` around `b`" determine it ([Simpson2009], Definition II.6.1). Here `a` and
`b` are in the dense sets of the two spaces, and `r` and `s` are positive rationals. Such a fact is
written `(a, r) Φ (b, s)`. For example, the function `x ↦ x²` on `ℝ` satisfies `(3, 1/10) Φ (9, 1)`,
because `|x² - 9| ≤ 1` if `|x - 3| < 1/10`. The facts with small `s` whose ball `B(a, r)` contains a
point `x` determine the value `φ(x)`.

This file defines codes, their domains and their values, and proves in
[`RCA₀`](##ReverseMath.RCA₀) that the values exist.

## Main definitions

* `ContCode X Y`: the codes of continuous partial functions `φ` from `X` to `Y`. For a code `F`, the
  relation `F.Rel a r b s` is the fact `(a, r) Φ (b, s)`.
* `ContCode.Defined F x`: `x` is in the domain of `φ`: there are facts `(a, r) Φ (b, s)` with `x` in
  `B(a, r)` and arbitrarily small `s`.
* `ContCode.HasValue F x y`: `φ(x) = y`.
* `ContCode.IsFact F p`: the number `p` is a quintuple of the code and gives a fact, whose parts are
  `IsFact.a`, `IsFact.r`, `IsFact.b` and `IsFact.s`.
* `ContFun X Y`: the total continuous functions, codes that are defined at every point. `F x` is the
  value of `F` at `x`.

## Main results

* `ContCode.HasValue.unique`: the value is unique up to equality of points.
* `ContCode.exists_values`: if `φ` is defined at every point of a sequence of points, the values
  form a sequence of points of the model. `ContCode.Defined.exists_hasValue` is the case of one
  point.
* `ContFun.eval_congr`: equal points have equal values.
* `ContFun.exists_delta`: `φ` is continuous in the usual sense.
* `MetricCode.exists_contCode`: a `Σ⁰₁` relation with the properties 1 to 3 of [Simpson2009],
  Definition II.6.1, which are stated in `ContCode`, is the relation of a code. This is how
  continuous functions are constructed.
* `ContCode.exists_comp`: the composition of `φ` with a map from `Y` to `Z` that increases no
  distance. The map is given by its values on the dense set of `Y`.

## Implementation notes

* `F x` is chosen by `Classical.choose` among the values at `x`, which are all equal as points.
* A code may contain numbers that are not quintuples of the right kind. They are ignored, where
  [Simpson2009] excludes them. The relation is about the rationals `r` and `s`, not their codes,
  since one rational has many codes.

## References

* [Simpson2009], §II.6
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

namespace MetricCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X Y : MetricCode 𝔐}

/-! ### Codes of continuous functions -/

/-- The relation `(a, r) Φ (b, s)` of a set `Φ` of quintuples: `r, s > 0` and
`(n, a, r, b, s) ∈ Φ` for some `n`. The number `n` is only an index. -/
def RelOf (X Y : MetricCode 𝔐) (Φ : Set 𝔐.N) (a : X.Dense) (r : QCode 𝔐.N) (b : Y.Dense)
    (s : QCode 𝔐.N) : Prop :=
  0 < r ∧ 0 < s ∧ ∃ n c e, ∃ (hc : qValid c) (he : qValid e),
    ⟪n, ⟪(a : 𝔐.N), ⟪c, ⟪(b : 𝔐.N), e⟫⟫⟫⟫ ∈ Φ ∧ QCode.mk c hc = r ∧ QCode.mk e he = s

/-- A code of a continuous partial function `φ` from `X` to `Y` ([Simpson2009], Definition II.6.1):
a set `Φ` of quintuples `(n, a, r, b, s)` whose relation `(a, r) Φ (b, s)` has the three properties
below. The fact `(a, r) Φ (b, s)` means that `d(φ(x), b) ≤ s` for all `x` in the domain of `φ` with
`d(x, a) < r`. -/
structure ContCode (X Y : MetricCode 𝔐) where
  /-- The set `Φ` of quintuples `⟪n, ⟪a, ⟪r, ⟪b, s⟫⟫⟫⟫`. -/
  code : Set 𝔐.N
  /-- The code is a set of the model. -/
  code_mem : code ∈ 𝔐.sets
  /-- Property 1: two facts `(a, r) Φ (b, s)` and `(a, r) Φ (b', s')` about the same ball are
  compatible: `d(b, b') ≤ s + s'`. -/
  consistent : ∀ {a r b s b' s'}, RelOf X Y code a r b s → RelOf X Y code a r b' s' →
    Y.d b b' ≤ ModelReal.ofQ (s + s')
  /-- Property 2: a fact about a ball holds for every ball inside it. -/
  shrink : ∀ {a r b s a' r'}, RelOf X Y code a r b s → 0 < r' →
    X.d a a' + ModelReal.ofQ r' < ModelReal.ofQ r → RelOf X Y code a' r' b s
  /-- Property 3: in a fact, the ball around `b` may be replaced by a larger ball that contains
  it. -/
  enlarge : ∀ {a r b s b' s'}, RelOf X Y code a r b s →
    Y.d b b' + ModelReal.ofQ s < ModelReal.ofQ s' → RelOf X Y code a r b' s'

namespace ContCode

/-- The relation `(a, r) Φ (b, s)` of the code of `F`. -/
abbrev Rel (F : ContCode X Y) (a : X.Dense) (r : QCode 𝔐.N) (b : Y.Dense) (s : QCode 𝔐.N) : Prop :=
  RelOf X Y F.code a r b s

/-- The point `x` is in the domain of `φ`: for every `ε > 0` there is a fact `(a, r) Φ (b, s)` with
`d(x, a) < r` and `s < ε` ([Simpson2009], Definition II.6.1). -/
def Defined (F : ContCode X Y) (x : X.Point) : Prop :=
  ∀ ε : QCode 𝔐.N, 0 < ε → ∃ a r b s, F.Rel a r b s ∧ x.dist a < ModelReal.ofQ r ∧ s < ε

/-- `φ(x) = y`: the point `x` is in the domain, and `d(y, b) ≤ s` for every fact `(a, r) Φ (b, s)`
with `d(x, a) < r` ([Simpson2009], Definition II.6.1). -/
def HasValue (F : ContCode X Y) (x : X.Point) (y : Y.Point) : Prop :=
  F.Defined x ∧ ∀ a r b s, F.Rel a r b s → x.dist a < ModelReal.ofQ r →
    y.dist b ≤ ModelReal.ofQ s

variable {F : ContCode X Y}

/-- Two facts `(a, r) Φ (b, s)` and `(a', r') Φ (b', s')` with `x` in both balls `B(a, r)` and
`B(a', r')` are compatible: `d(b, b') ≤ s + s'`. The reason is that some small ball around a term of
`x` is inside both balls, so property 2 gives two facts about this ball, and property 1 applies. -/
lemma mk_d_le_of_rel {x : X.Point} {a r b s a' r' b' s'} (h : F.Rel a r b s)
    (h' : F.Rel a' r' b' s') (hx : x.dist a < ModelReal.ofQ r)
    (hx' : x.dist a' < ModelReal.ofQ r') :
    RealQuot.mk (Y.d b b') ≤ RealQuot.ofQ s + RealQuot.ofQ s' := by
  rw [← RealQuot.mk_lt_mk] at hx hx'
  change _ < RealQuot.ofQ _ at hx hx'
  obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt (half_pos (sub_pos.2 hx))
  obtain ⟨k', hk'⟩ := RealQuot.exists_twoInvPow_lt (half_pos (sub_pos.2 hx'))
  -- `m` is so large that `B(x_m, 2⁻ᵐ)` is inside both balls
  set m := max k k'
  have hm := RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) (le_max_left k k')
  have hm' := RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) (le_max_right k k')
  have ht := mk_dist_term_le x m
  have key (c : X.Dense) (q : QCode 𝔐.N)
      (hq : 2 * RealQuot.ofQ (QCode.twoInvPow m) < RealQuot.ofQ q - RealQuot.mk (x.dist c)) :
      X.d c (x.term m) + ModelReal.ofQ (QCode.twoInvPow m) < ModelReal.ofQ q := by
    rw [← RealQuot.mk_lt_mk, RealQuot.mk_add]
    have h1 := mk_d_le_of_dist x c (x.term m)
    change _ + RealQuot.ofQ _ < RealQuot.ofQ _
    linarith
  have h1 := RealQuot.mk_le_mk.2 (F.consistent
    (F.shrink h (QCode.twoInvPow_pos m) (key a r (by linarith)))
    (F.shrink h' (QCode.twoInvPow_pos m) (key a' r' (by linarith))))
  rw [← map_add]
  exact h1

/-- If `x` and `x'` are both in the ball `B(a, r)` of a fact `(a, r) Φ (b, s)`, then their values
`y` and `y'` satisfy `d(y, y') ≤ 2 s`. -/
lemma HasValue.mk_dist_le {x x' : X.Point} {y y' : Y.Point} (h : F.HasValue x y)
    (h' : F.HasValue x' y') {a r b s} (hR : F.Rel a r b s) (hx : x.dist a < ModelReal.ofQ r)
    (hx' : x'.dist a < ModelReal.ofQ r) :
    RealQuot.mk (y.dist y') ≤ 2 * RealQuot.ofQ s := by
  have h1 := RealQuot.mk_le_mk.2 (h.2 a r b s hR hx)
  have h2 := RealQuot.mk_le_mk.2 (h'.2 a r b s hR hx')
  have h3 := mk_dist_triangle y b y'
  rw [mk_dist_comm (ofDense b)] at h3
  change _ ≤ RealQuot.ofQ _ at h1 h2
  linarith

/-- **Continuity**: for every `ε > 0` there is `δ > 0` such that `d(φ(x), φ(x')) < ε` for all `x'`
in the domain with `d(x, x') < δ`. -/
theorem HasValue.exists_delta {x : X.Point} {y : Y.Point} (h : F.HasValue x y)
    {ε : RealQuot 𝔐} (hε : 0 < ε) : ∃ δ : RealQuot 𝔐, 0 < δ ∧ ∀ x' y', F.HasValue x' y' →
      RealQuot.mk (x.dist x') < δ → RealQuot.mk (y.dist y') < ε := by
  obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt (half_pos hε)
  obtain ⟨a, r, b, s, hR, hx, hs⟩ := h.1 _ (QCode.twoInvPow_pos k)
  have hs' := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 hs
  have hx' := RealQuot.mk_lt_mk.2 hx
  refine ⟨_, sub_pos.2 hx', fun x' y' h' hd ↦ ?_⟩
  refine (h.mk_dist_le h' hR hx (RealQuot.mk_lt_mk.1 ?_)).trans_lt (by linarith)
  have := mk_dist_triangle x' x a
  rw [mk_dist_comm x' x] at this
  linarith

/-- The value is unique: two values at the same point are equal points. -/
theorem HasValue.unique {x : X.Point} {y y' : Y.Point} (h : F.HasValue x y)
    (h' : F.HasValue x y') : y ≈ y' := by
  refine equiv_iff_le.2 (not_lt.1 fun hlt ↦ ?_)
  obtain ⟨δ, hδ, H⟩ := h.exists_delta hlt
  exact lt_irrefl _ (H x y' h' (by rwa [mk_dist_self]))

/-- Equal points have the same values. -/
lemma HasValue.congr {x x' : X.Point} {y : Y.Point} (h : F.HasValue x y) (hx : x ≈ x') :
    F.HasValue x' y := by
  have e (a : X.Dense) (r : QCode 𝔐.N) :
      x'.dist a < ModelReal.ofQ r ↔ x.dist a < ModelReal.ofQ r := by
    rw [← RealQuot.mk_lt_mk, ← RealQuot.mk_lt_mk, mk_dist_congr_left hx]
  exact ⟨fun ε hε ↦ let ⟨a, r, b, s, h1, h2, h3⟩ := h.1 ε hε; ⟨a, r, b, s, h1, (e a r).2 h2, h3⟩,
    fun a r b s hR hlt ↦ h.2 a r b s hR ((e a r).1 hlt)⟩

/-- A point equal to a value is a value. -/
lemma HasValue.congr_value {x : X.Point} {y y' : Y.Point} (h : F.HasValue x y) (hy : y ≈ y') :
    F.HasValue x y' :=
  ⟨h.1, fun a r b s hR hlt ↦ by
    rw [← RealQuot.mk_le_mk, ← mk_dist_congr_left hy]
    exact RealQuot.mk_le_mk.2 (h.2 a r b s hR hlt)⟩

/-! ### The quintuples of a code

A fact `(a, r) Φ (b, s)` is given by a quintuple `p = ⟪n, ⟪a, ⟪r, ⟪b, s⟫⟫⟫⟫` of the code, in which
`r` and `s` are codes of rationals. Conditions on facts thus become conditions on the number `p`,
the form that comprehension and `Σ⁰₁` selection need. -/

/-- The entry `a` of a quintuple `(n, a, r, b, s)`. -/
noncomputable def factA (p : 𝔐.N) : 𝔐.N := π₁ (π₂ p)

/-- The entry `r` of a quintuple `(n, a, r, b, s)`. -/
noncomputable def factR (p : 𝔐.N) : 𝔐.N := π₁ (π₂ (π₂ p))

/-- The entry `b` of a quintuple `(n, a, r, b, s)`. -/
noncomputable def factB (p : 𝔐.N) : 𝔐.N := π₁ (π₂ (π₂ (π₂ p)))

/-- The entry `s` of a quintuple `(n, a, r, b, s)`. -/
noncomputable def factS (p : 𝔐.N) : 𝔐.N := π₂ (π₂ (π₂ (π₂ p)))

/-- The number `p` is a quintuple `(n, a, r, b, s)` in the code of `F` with `a` and `b` in the dense
sets and rationals `r, s > 0`. -/
def IsFact (F : ContCode X Y) (p : 𝔐.N) : Prop :=
  p ∈ F.code ∧ factA p ∈ X.carrier ∧ qValid (factR p) ∧ factB p ∈ Y.carrier ∧ qValid (factS p) ∧
    qLt (qOfZ (zNat 0)) (factR p) ∧ qLt (qOfZ (zNat 0)) (factS p)

namespace IsFact

variable {p : 𝔐.N}

/-- The element `a` of a fact. -/
noncomputable def a (h : F.IsFact p) : X.Dense := ⟨factA p, h.2.1⟩

/-- The rational `r` of a fact. -/
noncomputable def r (h : F.IsFact p) : QCode 𝔐.N := QCode.mk (factR p) h.2.2.1

/-- The element `b` of a fact. -/
noncomputable def b (h : F.IsFact p) : Y.Dense := ⟨factB p, h.2.2.2.1⟩

/-- The rational `s` of a fact. -/
noncomputable def s (h : F.IsFact p) : QCode 𝔐.N := QCode.mk (factS p) h.2.2.2.2.1

/-- A fact is an instance of the relation of `F`. -/
lemma rel (h : F.IsFact p) : F.Rel h.a h.r h.b h.s :=
  ⟨QCode.mk_lt_mk.2 h.2.2.2.2.2.1, QCode.mk_lt_mk.2 h.2.2.2.2.2.2, π₁ p, _, _, h.2.2.1,
    h.2.2.2.2.1, by simpa [a, b, factA, factR, factB, factS] using h.1, rfl, rfl⟩

end IsFact

/-- Every instance of the relation of `F` is given by a quintuple of the code. -/
lemma exists_isFact_of_rel {a : X.Dense} {r : QCode 𝔐.N} {b : Y.Dense} {s : QCode 𝔐.N}
    (h : F.Rel a r b s) : ∃ p, ∃ hp : F.IsFact p, hp.a = a ∧ hp.r = r ∧ hp.b = b ∧ hp.s = s := by
  obtain ⟨hr, hs, n, c, e, hc, he, hp, rfl, rfl⟩ := h
  generalize hq : ⟪n, ⟪(a : 𝔐.N), ⟪c, ⟪(b : 𝔐.N), e⟫⟫⟫⟫ = q at hp
  have e1 : (a : 𝔐.N) = factA q := by simp [← hq, factA]
  have e2 : c = factR q := by simp [← hq, factR]
  have e3 : (b : 𝔐.N) = factB q := by simp [← hq, factB]
  have e4 : e = factS q := by simp [← hq, factS]
  subst e2 e4
  exact ⟨q, ⟨hp, e1 ▸ a.2, hc, e3 ▸ b.2, he, QCode.mk_lt_mk.1 hr, QCode.mk_lt_mk.1 hs⟩,
    Subtype.ext e1.symm, rfl, Subtype.ext e3.symm, rfl⟩

/-! ### Existence of values -/

/-- The quintuple `p = (n, a, r, b, s)` is a fact of `F` with `d(x, a) < r` and `s < 2⁻ᵏ`: it
determines `φ(x)` up to `2⁻ᵏ`. The condition is stated at the level of codes. -/
private def Evaluates (F : ContCode X Y) (x : 𝔐.N → 𝔐.N) (k p : 𝔐.N) : Prop :=
  F.IsFact p ∧ (∃ m, qLt (qAdd (X.distSeq.seq ⟪⟪x (m + 1 + 1), factA p⟫, m + 1 + 1⟫)
    (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (factR p)) ∧ qLt (factS p) (qInvPow2 k)

/-- `Evaluates` with the relation of `F`. -/
private lemma Evaluates.exists_rel {x : X.Point} {k p : 𝔐.N} (h : Evaluates F x.seq k p) :
    ∃ (a : X.Dense) (r : QCode 𝔐.N) (b : Y.Dense) (s : QCode 𝔐.N),
      (b : 𝔐.N) = factB p ∧ F.Rel a r b s ∧ x.dist a < ModelReal.ofQ r ∧
        s < QCode.twoInvPow k :=
  let ⟨hp, hlt, hs⟩ := h
  ⟨hp.a, hp.r, hp.b, hp.s, rfl, hp.rel, (dist_dense_lt_iff_code x hp.a.2 hp.2.2.1).2 hlt,
    QCode.mk_lt_mk.2 hs⟩

/-- At a point of the domain, quintuples as in `Evaluates` exist. -/
private lemma Defined.exists_evaluates {x : X.Point} (h : F.Defined x) (k : 𝔐.N) :
    ∃ p, Evaluates F x.seq k p := by
  obtain ⟨a, r, b, s, hR, hlt, hs⟩ := h _ (QCode.twoInvPow_pos k)
  obtain ⟨p, hp, rfl, rfl, rfl, rfl⟩ := exists_isFact_of_rel hR
  exact ⟨p, hp, (dist_dense_lt_iff_code x hp.a.2 hp.2.2.1).1 hlt, QCode.mk_lt_mk.1 hs⟩

/-- **Values exist in `RCA₀`**: if `φ` is defined at every point of a sequence `x₀, x₁, …`, then the
values `φ(x₀), φ(x₁), …` form a sequence of points of the model.

By `Σ⁰₁` selection ([`RCA₀.exists_fun_of_sigma01`](##ReverseMath.RCA₀.exists_fun_of_sigma01)), a
function of the model finds for each `n` and `k` a fact `(a, r) Φ (b, s)` with `d(xₙ, a) < r` and
`s < 2⁻⁽ᵏ⁺²⁾`. Its `b` is taken as the `k`-th term of `φ(xₙ)`. These terms converge fast because two
facts whose balls contain the same point are compatible (`mk_d_le_of_rel`). -/
theorem exists_values (F : ContCode X Y) (x : PointSeq X) (h : ∀ n, F.Defined (x.row n)) :
    ∃ y : PointSeq Y, ∀ n, F.HasValue (x.row n) (y.row n) := by
  have hx := x.mem_funs
  have hd := X.distSeq.mem_funs
  have hΦ := F.code_mem
  have hA := X.carrier_mem
  have hB := Y.carrier_mem
  obtain ⟨g, hg, hgR⟩ := RCA₀.exists_fun_of_sigma01
    (R := fun q p ↦ Evaluates F (fun k ↦ x.seq ⟪π₁ q, k⟫) (π₂ q + 1 + 1) p)
    (fun q ↦ (h (π₁ q)).exists_evaluates _)
    (by unfold Evaluates IsFact factA factR factB factS; rm_definability)
  have hgR' (n k : 𝔐.N) : Evaluates F (x.row n).seq (k + 1 + 1) (g ⟪n, k⟫) := by
    have := hgR ⟪n, k⟫
    simp only [pi₁_pair, pi₂_pair] at this
    exact this
  have hquarter (k : 𝔐.N) : (RealQuot.ofQ (QCode.twoInvPow (k + 1 + 1)) : RealQuot 𝔐) =
      RealQuot.ofQ (QCode.twoInvPow k) / 4 := by
    rw [RealQuot.ofQ_twoInvPow_succ, RealQuot.ofQ_twoInvPow_succ]; ring
  let y : PointSeq Y :=
    { seq := fun q ↦ factB (g q)
      mem := fun n k ↦ (hgR' n k).1.2.2.2.1
      mem_funs := by unfold factB; exact RCA₀.fun_mem
      cauchy := fun n i j hij ↦ by
        obtain ⟨a, r, b, s, hb, hr, hlt, hs⟩ := (hgR' n i).exists_rel
        obtain ⟨a', r', b', s', hb', hr', hlt', hs'⟩ := (hgR' n j).exists_rel
        have h1 := mk_d_le_of_rel hr hr' hlt hlt'
        have h2 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 hs
        have h3 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 hs'
        have h4 := RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) hij.le
        have h5 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) i
        rw [hquarter] at h2 h3
        have e : b = ⟨factB (g ⟪n, i⟫), (hgR' n i).1.2.2.2.1⟩ := Subtype.ext hb
        have e' : b' = ⟨factB (g ⟪n, j⟫), (hgR' n j).1.2.2.2.1⟩ := Subtype.ext hb'
        rw [← e, ← e', ← RealQuot.mk_le_mk]
        change _ ≤ RealQuot.ofQ _
        linarith }
  refine ⟨y, fun n ↦ ⟨h n, fun a r b s hr hlt ↦ RealQuot.mk_le_mk.1 ?_⟩⟩
  refine RealQuot.le_of_forall_mul_twoInvPow (c := 2) (by norm_num) 0 fun k _ ↦ ?_
  obtain ⟨a', r', b', s', hb', hr', hlt', hs'⟩ := (hgR' n k).exists_rel
  have e' : b' = (y.row n).term k := Subtype.ext hb'
  have h1 := mk_d_le_of_rel hr' hr hlt' hlt
  have h2 := mk_dist_triangle (y.row n) ((y.row n).term k) b
  have h3 := mk_dist_term_le (y.row n) k
  have h4 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 hs'
  have h5 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) k
  rw [hquarter] at h4
  rw [mk_dist_ofDense, ← e'] at h2
  rw [← e'] at h3
  change _ ≤ RealQuot.ofQ s + _
  linarith

/-- **The value exists in `RCA₀`**: if `x` is in the domain of `φ`, then `φ(x) = y` for a point `y`
of the model. -/
theorem Defined.exists_hasValue {x : X.Point} (h : F.Defined x) : ∃ y, F.HasValue x y := by
  obtain ⟨y, hy⟩ := F.exists_values (PointSeq.const x) fun n ↦ by rwa [PointSeq.row_const]
  exact ⟨y.row 0, by simpa using hy 0⟩

end ContCode

/-! ### Construction of codes -/

/-- The relation `P a r b s`, read as a relation of the numbers that code `a`, `r`, `b` and `s`. -/
def OnCodes (P : X.Dense → QCode 𝔐.N → Y.Dense → QCode 𝔐.N → Prop) (a r b s : 𝔐.N) : Prop :=
  ∃ (ha : a ∈ X.carrier) (hr : qValid r) (hb : b ∈ Y.carrier) (hs : qValid s),
    P ⟨a, ha⟩ (QCode.mk r hr) ⟨b, hb⟩ (QCode.mk s hs)

/-- **Construction of codes**: a `Σ⁰₁` relation `P a r b s` with the properties 1 to 3 of
[Simpson2009], Definition II.6.1, is the relation of a code. The code consists of the quintuples
`(n, a, r, b, s)` for which `n` witnesses the `Σ⁰₁` condition `P a r b s`; this is the method of
[Simpson2009], Lemma II.6.2. The hypothesis `hP` says that `P` is `Σ⁰₁` as a relation of the four
codes. -/
theorem exists_contCode {P : X.Dense → QCode 𝔐.N → Y.Dense → QCode 𝔐.N → Prop}
    (hP : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 4 → 𝔐.N ↦ OnCodes P (v 0) (v 1) (v 2) (v 3))
    (pos : ∀ {a r b s}, P a r b s → 0 < r ∧ 0 < s)
    (consistent : ∀ {a r b s b' s'}, P a r b s → P a r b' s' →
      RealQuot.mk (Y.d b b') ≤ RealQuot.ofQ s + RealQuot.ofQ s')
    (shrink : ∀ {a r b s a' r'}, P a r b s → 0 < r' →
      RealQuot.mk (X.d a a') + RealQuot.ofQ r' < RealQuot.ofQ r → P a' r' b s)
    (enlarge : ∀ {a r b s b' s'}, P a r b s →
      RealQuot.mk (Y.d b b') + RealQuot.ofQ s < RealQuot.ofQ s' → P a r b' s') :
    ∃ F : ContCode X Y, ∀ a r b s, F.Rel a r b s ↔ P a r b s := by
  obtain ⟨A, hA, hPA⟩ := RCA₀.exists_set_proj
    (P := fun p ↦ OnCodes P (π₁ p) (π₁ (π₂ p)) (π₁ (π₂ (π₂ p))) (π₂ (π₂ (π₂ p))))
  have hΦ : {q | ⟪π₂ q, π₁ q⟫ ∈ A} ∈ 𝔐.sets := RCA₀.setOf_mem
  have key (a r b s) : RelOf X Y {q | ⟪π₂ q, π₁ q⟫ ∈ A} a r b s ↔ P a r b s := by
    constructor
    · rintro ⟨-, -, n, c, e, hc, he, hp, rfl, rfl⟩
      have := (hPA ⟪(a : 𝔐.N), ⟪c, ⟪(b : 𝔐.N), e⟫⟫⟫).2 ⟨n, by simpa using hp⟩
      simp only [pi₁_pair, pi₂_pair] at this
      exact this.2.2.2.2
    · intro h
      have h' : P ⟨(a : 𝔐.N), a.2⟩ (QCode.mk r.rep r.valid_rep) ⟨(b : 𝔐.N), b.2⟩
          (QCode.mk s.rep s.valid_rep) := by
        rwa [QCode.mk_rep, QCode.mk_rep]
      obtain ⟨n, hn⟩ := (hPA ⟪(a : 𝔐.N), ⟪r.rep, ⟪(b : 𝔐.N), s.rep⟫⟫⟫).1 (by
        simp only [pi₁_pair, pi₂_pair]
        exact ⟨a.2, r.valid_rep, b.2, s.valid_rep, h'⟩)
      exact ⟨(pos h).1, (pos h).2, n, r.rep, s.rep, r.valid_rep, s.valid_rep, by simpa using hn,
        QCode.mk_rep r, QCode.mk_rep s⟩
  refine ⟨{ code := _
            code_mem := hΦ
            consistent := fun h h' ↦ ?_
            shrink := fun h h' h'' ↦ (key _ _ _ _).2 (shrink ((key _ _ _ _).1 h) h' ?_)
            enlarge := fun h h' ↦ (key _ _ _ _).2 (enlarge ((key _ _ _ _).1 h) ?_) }, key⟩
  · rw [← RealQuot.mk_le_mk]
    exact (consistent ((key _ _ _ _).1 h) ((key _ _ _ _).1 h')).trans_eq (map_add _ _ _).symm
  · exact RealQuot.mk_lt_mk.2 h''
  · exact RealQuot.mk_lt_mk.2 h'

/-! ### Composition with a map that increases no distance -/

section Comp

open ContCode

variable {Z : MetricCode 𝔐} {F : ContCode X Y} {g : 𝔐.N → 𝔐.N}
  {hgZ : ∀ b ∈ Y.carrier, g b ∈ Z.carrier}

/-- The relation `(a, r) Ψ (c, s)` of the composition of `φ` with `g`: there is a fact
`(a, r) Φ (b, t)` with `d(g(b), c) + t < s`. -/
private def CompRel (F : ContCode X Y) (hgZ : ∀ b ∈ Y.carrier, g b ∈ Z.carrier) (a : X.Dense)
    (r : QCode 𝔐.N) (c : Z.Dense) (s : QCode 𝔐.N) : Prop :=
  0 < s ∧ ∃ b t, F.Rel a r b t ∧
    RealQuot.mk (Z.d ⟨g b, hgZ b b.2⟩ c) + RealQuot.ofQ t < RealQuot.ofQ s

/-- `CompRel` is `Σ⁰₁`. -/
private lemma compRel_definable (hg : g ∈ 𝔐.funs) : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 4 → 𝔐.N ↦
    OnCodes (CompRel F hgZ) (v 0) (v 1) (v 2) (v 3) := by
  have hΦ := F.code_mem
  have hd := Z.distSeq.mem_funs
  have hA := X.carrier_mem
  have hB := Y.carrier_mem
  have hC := Z.carrier_mem
  have h : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 4 → 𝔐.N ↦
      (v 0 ∈ X.carrier ∧ qValid (v 1) ∧ v 2 ∈ Z.carrier ∧ qValid (v 3)) ∧
      qLt (qOfZ (zNat 0)) (v 3) ∧ ∃ p, F.IsFact p ∧ factA p = v 0 ∧
        (qLe (factR p) (v 1) ∧ qLe (v 1) (factR p)) ∧
        ∃ m, qLt (qAdd (Z.distSeq.seq ⟪⟪g (factB p), v 2⟫, m⟫)
          (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (qSub (v 3) (factS p)) := by
    unfold ContCode.IsFact factA factR factB factS
    rm_definability
  refine h.of_iff fun v ↦ ?_
  have key {p : 𝔐.N} (hp : F.IsFact p) (hc : v 2 ∈ Z.carrier) (hs : qValid (v 3)) :
      RealQuot.mk (Z.d ⟨g hp.b, hgZ hp.b hp.b.2⟩ ⟨_, hc⟩) + RealQuot.ofQ hp.s <
        RealQuot.ofQ (QCode.mk _ hs) ↔ ∃ m, qLt (qAdd (Z.distSeq.seq ⟪⟪g (factB p), v 2⟫, m⟫)
          (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (qSub (v 3) (factS p)) := by
    have hv := hp.2.2.2.2.1
    refine Iff.trans ?_ (ModelReal.lt_ofQ_mk_iff_code (x := Z.distSeq.row ⟪g (factB p), v 2⟫)
      (qValid_qSub hs hv))
    rw [← lt_sub_iff_add_lt, ← map_sub, ← RealQuot.mk_lt_mk, QCode.mk_qSub hs hv]
    rfl
  constructor
  · rintro ⟨⟨ha, hr, hc, hs⟩, h0, p, hp, e1, ⟨e2, e3⟩, h⟩
    refine ⟨ha, hr, hc, hs, ?_, hp.b, hp.s, ?_, (key hp hc hs).2 h⟩
    · rw [← map_zero QCode.ofV, ← QCode.mk_qOfZ_zNat]
      exact QCode.mk_lt_mk.2 h0
    · have e4 : hp.a = ⟨_, ha⟩ := Subtype.ext e1
      have e5 : hp.r = QCode.mk _ hr :=
        le_antisymm (QCode.mk_le_mk.2 e2) (QCode.mk_le_mk.2 e3)
      rw [← e4, ← e5]
      exact hp.rel
  · rintro ⟨ha, hr, hc, hs, h0, b, t, hR, h⟩
    obtain ⟨p, hp, e1, e2, rfl, rfl⟩ := ContCode.exists_isFact_of_rel hR
    refine ⟨⟨ha, hr, hc, hs⟩, ?_, p, hp, congrArg Subtype.val e1,
      ⟨QCode.mk_le_mk.1 e2.le, QCode.mk_le_mk.1 e2.ge⟩, (key hp hc hs).1 h⟩
    rw [← map_zero QCode.ofV, ← QCode.mk_qOfZ_zNat] at h0
    exact QCode.mk_lt_mk.1 h0

/-- The relation `CompRel` has property 1 of a code: two facts about the same ball are
compatible. -/
private lemma CompRel.consistent (hgd : ∀ b b' : Y.Dense,
      RealQuot.mk (Z.d ⟨g b, hgZ b b.2⟩ ⟨g b', hgZ b' b'.2⟩) ≤ RealQuot.mk (Y.d b b'))
    {a r c s c' s'} (h : CompRel F hgZ a r c s) (h' : CompRel F hgZ a r c' s') :
    RealQuot.mk (Z.d c c') ≤ RealQuot.ofQ s + RealQuot.ofQ s' := by
  obtain ⟨-, b, t, hR, h1⟩ := h
  obtain ⟨-, b', t', hR', h2⟩ := h'
  have h3 := (RealQuot.mk_le_mk.2 (F.consistent hR hR')).trans_eq (map_add RealQuot.ofQ _ _)
  have h4 := mk_d_triangle c ⟨g b, hgZ b b.2⟩ c'
  have h5 := mk_d_triangle ⟨g b, hgZ b b.2⟩ ⟨g b', hgZ b' b'.2⟩ c'
  rw [mk_d_comm c ⟨g b, _⟩] at h4
  linarith [hgd b b']

/-- **Composition with a map that increases no distance**: let `φ` be a continuous partial function
from `X` to `Y`, and let `g` be a function of the model that maps the dense set of `Y` to the dense
set of `Z` with `d(g(b), g(b')) ≤ d(b, b')`. Then some continuous partial function `ψ` from `X` to
`Z` is the composition of `φ` with the extension of `g` to `Y`: if `φ(x) = y`, and `z` is the image
of `y`, then `ψ(x) = z`. Here "`z` is the image of `y`" is expressed by the condition
`d(z, g(b)) ≤ d(y, b)` for all `b`. It determines `z`, since `b` can be chosen close to `y`.

Proof: the relation `CompRel` has the properties 1 to 3 of a code. -/
theorem ContCode.exists_comp (F : ContCode X Y) (hg : g ∈ 𝔐.funs)
    (hgZ : ∀ b ∈ Y.carrier, g b ∈ Z.carrier) (hgd : ∀ b b' : Y.Dense,
      RealQuot.mk (Z.d ⟨g b, hgZ b b.2⟩ ⟨g b', hgZ b' b'.2⟩) ≤ RealQuot.mk (Y.d b b')) :
    ∃ G : ContCode X Z, ∀ x y (z : Z.Point), F.HasValue x y →
      (∀ b : Y.Dense, RealQuot.mk (z.dist (ofDense ⟨g b, hgZ b b.2⟩)) ≤ RealQuot.mk (y.dist b)) →
        G.HasValue x z := by
  obtain ⟨G, hG⟩ := exists_contCode (compRel_definable (F := F) (hgZ := hgZ) hg)
    (fun ⟨h0, _, _, hR, _⟩ ↦ ⟨hR.1, h0⟩) (CompRel.consistent hgd)
    (fun ⟨h0, b, t, hR, h⟩ hr' ha ↦ ⟨h0, b, t, F.shrink hR hr' (RealQuot.mk_lt_mk.1 ha), h⟩)
    (fun {a r c s c' s'} ⟨h0, b, t, hR, h⟩ hc ↦ by
      have h1 := mk_d_triangle ⟨g b, hgZ b b.2⟩ c c'
      have h2 := mk_d_nonneg c c'
      have h3 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 h0
      exact ⟨RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.1 (by linarith), b, t, hR, by linarith⟩)
  refine ⟨G, fun x y z hx hz ↦ ⟨fun ε hε ↦ ?_, fun a r c s hR hlt ↦ ?_⟩⟩
  · obtain ⟨a, r, b, t, hR, hlt, ht⟩ := hx.1 ε hε
    obtain ⟨s, h1, h2⟩ := exists_between ht
    refine ⟨a, r, ⟨g b, hgZ b b.2⟩, s, (hG _ _ _ _).2 ⟨hR.2.1.trans h1, b, t, hR, ?_⟩, hlt, h2⟩
    rw [mk_d_self, _root_.zero_add]
    exact RealQuot.ofQ_lt_ofQ.2 h1
  · obtain ⟨-, b, t, hR, h⟩ := (hG _ _ _ _).1 hR
    have h1 := RealQuot.mk_le_mk.2 (hx.2 a r b t hR hlt)
    have h2 := mk_dist_triangle z (ofDense ⟨g b, hgZ b b.2⟩) c
    rw [mk_dist_ofDense] at h2
    change _ ≤ RealQuot.ofQ t at h1
    rw [← RealQuot.mk_le_mk]
    change _ ≤ RealQuot.ofQ s
    linarith [hz b]

end Comp

end MetricCode

open MetricCode

/-- A (total) continuous function from `X` to `Y`: a code that is defined at every point. -/
structure ContFun {𝔐 : Model.{u}} [RCA₀ 𝔐] (X Y : MetricCode 𝔐) extends ContCode X Y where
  /-- The function is defined at every point. -/
  total : ∀ x, toContCode.Defined x

namespace ContFun

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X Y : MetricCode 𝔐}

/-- The value `φ(x)`: a point `y` with `φ(x) = y`, which exists by `Defined.exists_hasValue`. Any
two such points are equal (`ContCode.HasValue.unique`). -/
noncomputable def eval (F : ContFun X Y) (x : X.Point) : Y.Point :=
  (F.total x).exists_hasValue.choose

noncomputable instance : CoeFun (ContFun X Y) fun _ ↦ X.Point → Y.Point := ⟨eval⟩

/-- `F x` is the value of `F` at `x`. -/
lemma hasValue (F : ContFun X Y) (x : X.Point) : F.HasValue x (F x) :=
  (F.total x).exists_hasValue.choose_spec

/-- Equal points have equal values. -/
theorem eval_congr (F : ContFun X Y) {x x' : X.Point} (h : x ≈ x') : F x ≈ F x' :=
  ((F.hasValue x).congr h).unique (F.hasValue x')

/-- The values of `F` along a sequence of points form a sequence of points of the model. -/
theorem exists_evalSeq (F : ContFun X Y) (x : PointSeq X) :
    ∃ y : PointSeq Y, ∀ n, y.row n ≈ F (x.row n) := by
  obtain ⟨y, hy⟩ := F.exists_values x fun n ↦ F.total _
  exact ⟨y, fun n ↦ (hy n).unique (F.hasValue _)⟩

/-- **Continuity** in the usual sense: for every `ε > 0` there is `δ > 0` such that
`d(F x, F x') < ε` for all `x'` with `d(x, x') < δ`. -/
theorem exists_delta (F : ContFun X Y) (x : X.Point) {ε : RealQuot 𝔐} (hε : 0 < ε) :
    ∃ δ : RealQuot 𝔐, 0 < δ ∧
      ∀ x', RealQuot.mk (x.dist x') < δ → RealQuot.mk ((F x).dist (F x')) < ε :=
  let ⟨δ, hδ, H⟩ := (F.hasValue x).exists_delta hε
  ⟨δ, hδ, fun x' ↦ H x' _ (F.hasValue x')⟩

end ContFun

end ReverseMath
