module

public import ReverseMath.Principles.Trees
public import ReverseMath.Theories.Collection
public import ReverseMath.Theories.RCA0Star

/-!
# Increasing enumerations of infinite sets and `Σ⁰₁` induction

In `RCA₀`, every infinite set of numbers is the range of a strictly increasing function
([Simpson2009], Lemma II.3.6). The function is defined by primitive recursion: the next value is the
least element of the set above the last one. This file shows that the theorem needs the induction
axiom of `RCA₀`. Over the weaker system [`RCA₀*`](##ReverseMath.RCA₀Star), which has only bounded
(`Σ⁰₀`) induction and the axiom that `2ˣ` exists for every `x`, the theorem is equivalent to `Σ⁰₁`
induction, and so to `RCA₀`.

## Main definitions

* `IncreasingEnumeration`: every infinite set of the model is the range of a strictly increasing
  function of the model.

## Main results

* `RCA₀.increasingEnumeration`: `RCA₀` proves the principle.
* `RCA₀Star.increasingEnumeration_iff_iSigma0_one`: over `RCA₀*`, the principle is equivalent to
  `Σ⁰₁` induction.
* `RCA₀Star.increasingEnumeration_iff_rca₀`: a model of `RCA₀*` satisfies the principle iff it is a
  model of `RCA₀`.
* `RCA₀Star.iSigma0_one_of_exists_strictMono`: for the reversal it is enough that the values of the
  increasing function are elements of the set.

## Implementation notes

**The reversal.** Let `P x` be `∃ y, θ x y` with `θ` bounded, and assume `P 0` and that `P x`
implies `P (x + 1)`. `Σ⁰₁` induction is the conclusion that `P a` holds for every `a`.

1. Let `X` be the set of pairs `⟪x, y⟫` where `y` is the least number such that each of `0, …, x`
   has a witness for `θ` that is at most `y`. This is a bounded condition, so `X` exists. The codes
   of the pairs in `X` increase with `x`.
2. `X` is infinite. If some `m` were at least every code in `X`, then "each of `0, …, x` has a
   witness that is at most `m`" would hold for every `x` by *bounded* induction. So `X` would
   contain a pair with first component `m + 1`, and the code of this pair is greater than `m`.
3. Let `f` be a strictly increasing function with range `X`. By bounded induction, the first
   component of `f a` is at least `a`. So its second component bounds a witness for `a`, and `P a`
   holds.

In short, the enumeration does the recursion that `RCA₀*` cannot do.

**`Σ⁰₁` formulas.** A `Σ⁰₁` formula of the library may have bounded quantifiers in front of
unbounded ones. It has the form `∃ y, θ x y` only with `Σ⁰₁` bounding
(`Model.SigmaNormalForm.of_definable`). The argument above (`exists_bound_of_exists_strictMono`) is
therefore applied twice: it first gives the bounding and then the induction.

**Functions.** The functions `𝔐.funs` of a model are defined for models of `𝗜𝚺₁` only.
`IncreasingEnumeration` is a statement about models of `𝗜𝚺₀`, so it says explicitly that the set of
pairs `⟪n, f n⟫` is a set of the model. In a model of `RCA₀` this is `f ∈ 𝔐.funs`.

## See also

* [`Theories.RCA0Star`](##ReverseMath.Theories.RCA0Star): the system `RCA₀*`.
* [`NonstandardModel.ExponentialCut`](##ReverseMath.NonstandardModel.ExponentialCut): `RCA₀*` does
  not prove `Σ⁰₁` induction.
* [`Principles.InfinitelyManyPrimes`](##ReverseMath.Principles.InfinitelyManyPrimes): a theorem that
  `RCA₀*` proves.

## References

* [Simpson2009], §II.3 and §X.4
* [SimpsonSmith1986]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- `IncreasingEnumeration` holds in `𝔐`: every infinite set `X ∈ 𝔐.sets` is the range of a strictly
increasing function `f` of the model, that is, one whose graph `{⟪n, f n⟫ | n}` is in `𝔐.sets`. This
is [Simpson2009], Lemma II.3.6, as a property of models. -/
def IncreasingEnumeration (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : Prop :=
  ∀ X ∈ 𝔐.sets, IsInfinite X →
    ∃ f : 𝔐.N → 𝔐.N, {p | ∃ n, p = ⟪n, f n⟫} ∈ 𝔐.sets ∧ StrictMono f ∧ Set.range f = X

variable {𝔐 : Model.{u}}

/-! ### `RCA₀` proves the principle -/

/-- **`RCA₀` proves that every infinite set has a strictly increasing enumeration**
([Simpson2009], Lemma II.3.6).

Proof: let `G x` be the least element of `X` above `x`. By primitive recursion let `f 0` be the
least element of `X`, and `f (n + 1) = G (f n)`. For `x ∈ X` let `n` be least with `x ≤ f n`. Then
`f n = x`, because `f n` is the least element of `X`, or the least one above `f (n - 1) < x`. -/
theorem RCA₀.increasingEnumeration [RCA₀ 𝔐] : IncreasingEnumeration 𝔐 := by
  intro X hX hinf
  obtain ⟨a, ha, hamin⟩ : ∃ a ∈ X, ∀ y < a, y ∉ X :=
    let ⟨x, hx, _⟩ := hinf 0
    RCA₀.least_number (P := fun x ↦ x ∈ X) hx
  have hex (x : 𝔐.N) : ∃ y, (y ∈ X ∧ x < y) ∧ ∀ z < y, ¬(z ∈ X ∧ x < z) :=
    let ⟨_, hy⟩ := hinf x
    RCA₀.least_number (P := fun y ↦ y ∈ X ∧ x < y) hy
  choose G hG hGmin using hex
  have hGfn : Model.DefinableFn (k := 1) fun v ↦ G (v 0) :=
    RCA₀.definableFn_of_least (P := fun x y ↦ y ∈ X ∧ x < y) hG hGmin
  obtain ⟨f, hf, hf0, hfS⟩ := RCA₀.primrec a (g := fun _ x ↦ G x)
  have hmono : StrictMono f :=
    RCA₀.strictMono_of_lt_succ hf fun n ↦ by rw [hfS]; exact (hG _).2
  refine ⟨f, hf, hmono, Set.Subset.antisymm ?_ fun x hx ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact RCA₀.induction (P := fun n ↦ f n ∈ X) (hf0 ▸ ha)
      (fun n _ ↦ by rw [hfS]; exact (hG _).1) n
  · obtain ⟨n, hn, hmin⟩ := RCA₀.least_number (P := fun n ↦ x ≤ f n)
      (RCA₀.le_apply_of_strictMono hf hmono x)
    refine ⟨n, le_antisymm (not_lt.1 fun hlt ↦ ?_) hn⟩
    rcases zero_or_succ n with rfl | ⟨m, rfl⟩
    · exact hamin x (hf0 ▸ hlt) hx
    · exact hGmin (f m) x (hfS m ▸ hlt) ⟨hx, not_le.1 (hmin m (lt_add_one m))⟩

/-! ### The reversal -/

namespace RCA₀Star

/-- `p` is the pair `⟪x, y⟫`. -/
private def IsPair [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] (p x y : 𝔐.N) : Prop := p = ⟪x, y⟫

/-- The relation `p = ⟪x, y⟫` is bounded. -/
private lemma definable_isPair [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] :
    𝔐.Definable (𝚺⁰ 0) fun v : Fin 3 → 𝔐.N ↦ IsPair (v 0) (v 1) (v 2) :=
  .of_firstOrder (by unfold IsPair; definability)

variable [RCA₀Star 𝔐]

/-- Let `X` be a set of pairs whose codes increase with the first component. If `f` is a strictly
increasing function of the model with values in `X`, then the first component of `f a` is at least
`a`.

Proof: by induction on `k ≤ a`, the first component of `f k` is at least `k`. All pairs `f k` are at
most `f a`, so the induction is bounded. -/
private lemma le_pi₁_of_strictMono {X : Set 𝔐.N} {f : 𝔐.N → 𝔐.N}
    (hX : ∀ p ∈ X, ∀ q ∈ X, p < q → π₁ p < π₁ q) (hf : {p | ∃ n, p = ⟪n, f n⟫} ∈ 𝔐.sets)
    (hmono : StrictMono f) (hfX : ∀ n, f n ∈ X) (a : 𝔐.N) : a ≤ π₁ (f a) := by
  set F : Set 𝔐.N := {p | ∃ n, p = ⟪n, f n⟫}
  have hF (k q : 𝔐.N) : ⟪k, q⟫ ∈ F ↔ q = f k := by simp [F]
  have hpair := definable_isPair (𝔐 := 𝔐)
  -- the bounded formula for `k ≤ π₁ (f k)`
  have hiff {k : 𝔐.N} (hk : k ≤ a) : (∃ q ≤ f a, ∃ r ≤ ⟪a, f a⟫, IsPair r k q ∧ r ∈ F ∧
      ∃ x ≤ q, ∃ y ≤ q, IsPair q x y ∧ k ≤ x) ↔ k ≤ π₁ (f k) := by
    constructor
    · rintro ⟨q, -, r, -, rfl, hr, x, -, y, -, hq, hkx⟩
      obtain rfl := (hF k q).1 hr
      rw [hq]
      simpa using hkx
    · intro h
      exact ⟨f k, hmono.monotone hk, _, pair_le_pair hk (hmono.monotone hk), rfl, (hF k _).2 rfl,
        π₁ (f k), pi₁_le_self _, π₂ (f k), pi₂_le_self _, (pair_unpair _).symm, h⟩
  refine (hiff le_rfl).1 (induction (P := fun k ↦ k ≤ a → ∃ q ≤ f a, ∃ r ≤ ⟪a, f a⟫,
    IsPair r k q ∧ r ∈ F ∧ ∃ x ≤ q, ∃ y ≤ q, IsPair q x y ∧ k ≤ x)
    (fun h ↦ (hiff h).2 zero_le) (fun k ih hk ↦ (hiff hk).2 ?_) a (by rm_definability) le_rfl)
  have hk' : k ≤ a := le_self_add.trans hk
  exact succ_le_iff_lt.2 (((hiff hk').1 (ih hk')).trans_lt
    (hX _ (hfX k) _ (hfX (k + 1)) (hmono (lt_add_one k))))

/-- **The core of the reversal.** Assume that every infinite set contains the values of a strictly
increasing function. Let `θ` be a bounded relation such that `∃ y, θ x y` holds for `x = 0`, and for
`x + 1` whenever it holds for `x`. Then for every `a` some `b` bounds witnesses for all `x ≤ a`.

Proof: say that `y` is a bound for `x` if every `x' ≤ x` has some `y' ≤ y` with `θ x' y'`. Let `X`
be the set of pairs `⟪x, y⟫` where `y` is the least bound for `x`. The number `0` has a bound, and
if `x` has one, so has `x + 1`.

`X` is infinite: otherwise some `m` is at least every element of `X`. Then `m` is a bound for every
number that has one. By bounded induction on `x`, `m` is a bound for every `x`, so `X` has an
element with first component `m + 1`. Its code is greater than `m`, a contradiction.

Let `f` be a strictly increasing function with values in `X`. The least bound for `x` does not
decrease with `x`, so the codes of the pairs in `X` increase with `x`. Hence the first
component of `f a` is at least `a` (`le_pi₁_of_strictMono`), and a bound for it is a bound for
`a`. -/
private lemma exists_bound_of_exists_strictMono
    (h : ∀ X ∈ 𝔐.sets, IsInfinite X → ∃ f : 𝔐.N → 𝔐.N,
      {p | ∃ n, p = ⟪n, f n⟫} ∈ 𝔐.sets ∧ StrictMono f ∧ ∀ n, f n ∈ X)
    {θ : 𝔐.N → 𝔐.N → Prop} (hθ : 𝔐.DefinableRel (𝚺⁰ 0) θ) (zero : ∃ y, θ 0 y)
    (succ : ∀ x, (∃ y, θ x y) → ∃ y, θ (x + 1) y) (a : 𝔐.N) :
    ∃ b, ∀ x ≤ a, ∃ y ≤ b, θ x y := by
  have hpair := definable_isPair (𝔐 := 𝔐)
  set W : 𝔐.N → 𝔐.N → Prop := fun x b ↦ ∀ x' ≤ x, ∃ y ≤ b, θ x' y with hWdef
  have hW : 𝔐.DefinableRel (𝚺⁰ 0) W := by simp only [hWdef]; rm_definability
  have hWanti {x x' b : 𝔐.N} (hx : x' ≤ x) (hb : W x b) : W x' b := fun z hz ↦ hb z (hz.trans hx)
  have hWsucc {x b : 𝔐.N} (hb : W x b) : ∃ c, W (x + 1) c := by
    obtain ⟨y, -, hy⟩ := hb x le_rfl
    obtain ⟨z, hz⟩ := succ x ⟨y, hy⟩
    refine ⟨b + z, fun x' hx' ↦ ?_⟩
    rcases hx'.eq_or_lt with rfl | hx'
    · exact ⟨z, le_add_self, hz⟩
    · obtain ⟨y', hy', hθy'⟩ := hb x' (lt_succ_iff_le.1 hx')
      exact ⟨y', hy'.trans le_self_add, hθy'⟩
  -- the set of pairs `⟪x, y⟫` where `y` is the least bound for `x`
  set X : Set 𝔐.N := {p | ∃ x ≤ p, ∃ y ≤ p, IsPair p x y ∧ W x y ∧ ∀ z < y, ¬W x z} with hXdef
  have hXmem {x y : 𝔐.N} (hy : W x y) (hmin : ∀ z < y, ¬W x z) : ⟪x, y⟫ ∈ X :=
    ⟨x, le_pair_left _ _, y, le_pair_right _ _, rfl, hy, hmin⟩
  have hXsets : X ∈ 𝔐.sets := setOf_mem
  have hXinf : IsInfinite X := by
    intro m
    by_contra! hm
    have hleast {x b : 𝔐.N} (hb : W x b) : x ≤ m ∧ W x m := by
      obtain ⟨y, hy, hmin⟩ := least_number (P := fun y ↦ W x y) hb
      have hle := hm _ (hXmem hy hmin)
      refine ⟨(le_pair_left _ _).trans hle, fun x' hx' ↦ ?_⟩
      obtain ⟨z, hz, hθz⟩ := hy x' hx'
      exact ⟨z, hz.trans ((le_pair_right _ _).trans hle), hθz⟩
    have hall (x : 𝔐.N) : W x m := by
      refine induction (P := fun x ↦ W x m) ?_ (fun x hx ↦ ?_) x
      · obtain ⟨y, hy⟩ := zero
        refine (hleast (b := y) fun x' hx' ↦ ⟨y, le_rfl, ?_⟩).2
        rwa [nonpos_iff_eq_zero.1 hx']
      · obtain ⟨c, hc⟩ := hWsucc hx
        exact (hleast hc).2
    exact (lt_add_one m).not_ge (hleast (hall (m + 1))).1
  have hXmono : ∀ p ∈ X, ∀ q ∈ X, p < q → π₁ p < π₁ q := by
    rintro _ ⟨x, -, y, -, rfl, hy, hymin⟩ _ ⟨x', -, y', -, rfl, hy', hymin'⟩ hlt
    simp only [pi₁_pair]
    by_contra! hx
    exact hlt.not_ge (pair_le_pair hx (not_lt.1 fun hyy ↦ hymin' y hyy (hWanti hx hy)))
  obtain ⟨f, hf, hmono, hfX⟩ := h X hXsets hXinf
  obtain ⟨x, -, b, -, hfa, hb, -⟩ := hfX a
  have hax : a ≤ x := by
    have := le_pi₁_of_strictMono hXmono hf hmono hfX a
    rw [hfa] at this
    simpa using this
  exact ⟨b, hWanti hax hb⟩

/-- If every infinite set of a model of `RCA₀*` contains the values of a strictly increasing
function of the model, then the model satisfies `Σ⁰₁` induction.

Proof: by `exists_bound_of_exists_strictMono`, the model satisfies bounding for bounded relations:
apply it to the relation `x < a → R x y`. So every `Σ⁰₁` formula has the form `∃ y, θ x y` with `θ`
bounded, and for such formulas the same lemma gives induction. -/
theorem iSigma0_one_of_exists_strictMono
    (h : ∀ X ∈ 𝔐.sets, IsInfinite X → ∃ f : 𝔐.N → 𝔐.N,
      {p | ∃ n, p = ⟪n, f n⟫} ∈ 𝔐.sets ∧ StrictMono f ∧ ∀ n, f n ∈ X) : ISigma0 1 𝔐 := by
  have hB : BPi0 0 𝔐 := by
    intro R hR a hRa
    have hR₀ : 𝔐.DefinableRel (𝚺⁰ 0) R := hR.arithHier_zero
    have htotal (x : 𝔐.N) : ∃ y, x < a → R x y := by
      by_cases hx : x < a
      · obtain ⟨y, hy⟩ := hRa x hx
        exact ⟨y, fun _ ↦ hy⟩
      · exact ⟨0, fun hx' ↦ absurd hx' hx⟩
    obtain ⟨b, hb⟩ := exists_bound_of_exists_strictMono h (θ := fun x y ↦ x < a → R x y)
      (by rm_definability) (htotal 0) (fun x _ ↦ htotal (x + 1)) a
    refine ⟨b + 1, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hRy⟩ := hb x hx.le
    exact ⟨y, lt_succ_iff_le.2 hy, hRy hx⟩
  intro P hP zero succ a
  obtain ⟨θ, hθ, hPθ⟩ := Model.SigmaNormalForm.of_definable hB hP
  have hPθ' (x : 𝔐.N) : P x ↔ ∃ y, θ (y :> fun _ ↦ x) := hPθ fun _ ↦ x
  have hθ' : 𝔐.DefinableRel (𝚺⁰ 0) fun x y ↦ θ (y :> fun _ ↦ x) :=
    (hθ.comp (.cons (.var 1) fun _ ↦ .var 0)).arithHier_zero
  obtain ⟨b, hb⟩ := exists_bound_of_exists_strictMono h hθ' ((hPθ' 0).1 zero)
    (fun x hx ↦ (hPθ' (x + 1)).1 (succ x ((hPθ' x).2 hx))) a
  obtain ⟨y, -, hy⟩ := hb a le_rfl
  exact (hPθ' a).2 ⟨y, hy⟩

/-- **Over `RCA₀*`, "every infinite set has a strictly increasing enumeration" is equivalent to
`Σ⁰₁` induction.** The direction from right to left is `RCA₀.increasingEnumeration`, and the other
one is `RCA₀Star.iSigma0_one_of_exists_strictMono`. -/
theorem increasingEnumeration_iff_iSigma0_one : IncreasingEnumeration 𝔐 ↔ ISigma0 1 𝔐 := by
  refine ⟨fun h ↦ iSigma0_one_of_exists_strictMono fun X hX hinf ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨f, hf, hmono, rfl⟩ := h X hX hinf
    exact ⟨f, hf, hmono, Set.mem_range_self⟩
  · have : RCA₀ 𝔐 := (rca₀_iff_rca₀Star 𝔐).2 ⟨inferInstance, h⟩
    exact RCA₀.increasingEnumeration

/-- **Over `RCA₀*`, "every infinite set has a strictly increasing enumeration" is equivalent to
`RCA₀`**: a model of `RCA₀*` satisfies the principle iff it is a model of `RCA₀`. -/
theorem increasingEnumeration_iff_rca₀ : IncreasingEnumeration 𝔐 ↔ RCA₀ 𝔐 := by
  rw [increasingEnumeration_iff_iSigma0_one, rca₀_iff_rca₀Star]
  exact ⟨fun h ↦ ⟨inferInstance, h⟩, And.right⟩

end RCA₀Star

end ReverseMath
