module

public import ReverseMath.Principles.ATR

/-!
# Comparability of countable well-orderings

Two countable well-orderings are comparable if one of them is isomorphic to an initial segment of
the other. This file proves in [`ATR₀`](##ReverseMath.ATR₀) that any two countable well-orderings
are comparable ([Simpson2009], Lemma V.2.9).

Conversely, over [`RCA₀`](##ReverseMath.RCA₀) comparability implies arithmetical transfinite
recursion, so the two are equivalent ([Simpson2009], Theorem V.6.8, after earlier versions of
[Steel1976] and [Friedman1975]). The converse is proved in
[`Principles.ComparabilityReversal`](##ReverseMath.Principles.ComparabilityReversal).

## Main definitions

* `CWO`: comparability of countable well-orderings.
* `Model.IsInitIso`, `Model.IsIsoSeg`: isomorphisms of a countable ordering onto an initial
  segment of another, in [`Principles.Ordering`](##ReverseMath.Principles.Ordering).

## Main results

* `ATR₀.cwo`: `ATR₀` proves `CWO` ([Simpson2009], Lemma V.2.9).

## Implementation notes

An isomorphism is a set `F` of pairs `⟪i, k⟫`, its graph. `CWO` says that for well-orderings `X`
and `Y` of the model there is a set `F` of the model that is an isomorphism of `X` onto an
initial segment of `Y`, or of `Y` onto an initial segment of `X`. Simpson states comparability
with the same two alternatives, an isomorphism being a function that is a set.

Proof: by arithmetical transfinite recursion along `X`, build the hierarchy `H` whose column `j` is
`{n | n` is the `Y`-least element of the field of `Y` outside the image of the columns `i <_X j}`
(empty if there is none). Directly from this definition, `H` is an order-preserving map from an
initial segment of `X` onto an initial segment of `Y` (`ACA₀.isIsoSeg_cmpStep`). If every `j` in the
field of `X` has a nonempty column, the domain is all of `X`. Otherwise some column `j₀` is empty,
so the image of the columns below `j₀` is all of the field of `Y`, and the converse of `H` maps `Y`
onto an initial segment of `X`.

This is the proof of [Simpson2009], Lemma V.2.9, with a different step of the recursion: Simpson
puts `n` in column `j` if the columns below `j` form an isomorphism of the initial segment of `Y`
below `n` onto an initial segment of `X`.

## See also

* [`Principles.ATR`](##ReverseMath.Principles.ATR): arithmetical transfinite recursion.
* [`Principles.Ordering`](##ReverseMath.Principles.Ordering): countable orderings.

## References

* [Friedman1975]
* [Simpson2009]
* [Steel1976]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

open Model

variable (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- **Comparability of countable well-orderings** ([Simpson2009], Theorem V.6.8 (2)): for any two
countable well-orderings `X` and `Y` of the model, there is an isomorphism of `X` onto an initial
segment of `Y`, or of `Y` onto an initial segment of `X`, that is a set of the model. -/
def CWO : Prop :=
  ∀ X ∈ 𝔐.sets, ∀ Y ∈ 𝔐.sets, WO X → WO Y →
    (∃ F ∈ 𝔐.sets, IsInitIso X Y F) ∨ ∃ F ∈ 𝔐.sets, IsInitIso Y X F

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X Y H : Set 𝔐.N} {i i' j k a b m n : 𝔐.N}

/-- The recursion step of the comparison map: `n` is the `Y`-least element of the field of `Y` that
is not in the image `{k | ∃ i, ⟪i, k⟫ ∈ Z}` of the columns of `Z`. -/
def cmpStep (Y Z : Set 𝔐.N) (n : 𝔐.N) : Prop :=
  n ∈ field Y ∧ (∀ i, ⟪i, n⟫ ∉ Z) ∧ ∀ m ∈ field Y, (∀ i, ⟪i, m⟫ ∉ Z) → ⟪n, m⟫ ∈ Y

/-- The recursion step is uniformly arithmetical. -/
lemma udefinablePred_cmpStep (hY : Y ∈ 𝔐.sets) : 𝔐.UDefinablePred .arith (cmpStep Y) := by
  unfold cmpStep
  rm_definability

/-- The hierarchy of `cmpStep Y` along `X`: `⟪j, n⟫ ∈ H` iff `n` is the `Y`-least element of the
field of `Y` outside the image of the columns `i <_X j`. -/
lemma mem_iff_of_isHierarchy_cmpStep (h : IsHierarchy (cmpStep Y) X H) :
    ⟪j, n⟫ ∈ H ↔ j ∈ field X ∧ n ∈ field Y ∧ (∀ i, OrdLT X i j → ⟪i, n⟫ ∉ H) ∧
      ∀ m ∈ field Y, (∀ i, OrdLT X i j → ⟪i, m⟫ ∉ H) → ⟪n, m⟫ ∈ Y := by
  simp only [h j n, cmpStep, pair_mem_colsBelow, not_and]


variable (h : IsHierarchy (cmpStep Y) X H)
include h

/-- Column `j` of the comparison hierarchy has at most one element, if `Y` is a partial
ordering: two least elements of the same set are equal. -/
lemma cmpStep_functional (hY : PO Y) (ha : ⟪j, a⟫ ∈ H) (hb : ⟪j, b⟫ ∈ H) : a = b := by
  obtain ⟨-, hb₀, hb₁, hb₂⟩ := (mem_iff_of_isHierarchy_cmpStep h).1 hb
  obtain ⟨-, ha₀, ha₁, ha₂⟩ := (mem_iff_of_isHierarchy_cmpStep h).1 ha
  exact hY.antisymm (ha₂ b hb₀ hb₁) (hb₂ a ha₀ ha₁)

/-- The comparison hierarchy is strictly increasing: if `i <_X j`, the element of column `i` is
`Y`-below the element of column `j`. The latter is outside the image of the columns below `j`,
hence of those below `i`, so the former is `Y`-below it, and the two differ as the former is in
the image below `j`. -/
lemma cmpStep_strictMono (hX : LO X) (hij : OrdLT X i j) (ha : ⟪i, a⟫ ∈ H) (hb : ⟪j, b⟫ ∈ H) :
    OrdLT Y a b := by
  obtain ⟨-, hb₀, hb₁, -⟩ := (mem_iff_of_isHierarchy_cmpStep h).1 hb
  obtain ⟨-, -, -, ha₂⟩ := (mem_iff_of_isHierarchy_cmpStep h).1 ha
  refine ⟨ha₂ b hb₀ fun i' hi' ↦ hb₁ i' (hX.ordLT_trans hi' hij), fun hab ↦ hb₁ i hij ?_⟩
  rwa [← hab]

end Model

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {X Y H : Set 𝔐.N} {i i' j k a b m n : 𝔐.N}

/-- If some `m` in the field of `Y` is outside the image of the columns `i <_X j` of the
comparison hierarchy, then column `j` is nonempty: the set of such `m` has a `Y`-least element. -/
lemma exists_of_cmpStep (hY : Y ∈ 𝔐.sets) (hYo : WO Y) (hH : H ∈ 𝔐.sets) (hX : X ∈ 𝔐.sets)
    (h : IsHierarchy (cmpStep Y) X H) (hj : j ∈ field X) (hm : m ∈ field Y)
    (hmH : ∀ i, OrdLT X i j → ⟪i, m⟫ ∉ H) : ∃ n, ⟪j, n⟫ ∈ H := by
  obtain ⟨n, ⟨hn, hnH⟩, hleast⟩ := RCA₀.exists_least hY hYo
    (Y := {m | m ∈ field Y ∧ ∀ i, OrdLT X i j → ⟪i, m⟫ ∉ H})
    (setOf_mem (P := fun m ↦ m ∈ field Y ∧ ∀ i, OrdLT X i j → ⟪i, m⟫ ∉ H))
    (fun _ hm ↦ hm.1) ⟨m, hm, hmH⟩
  exact ⟨n, (mem_iff_of_isHierarchy_cmpStep h).2 ⟨hj, hn, hnH, fun m hm hmH ↦ hleast m ⟨hm, hmH⟩⟩⟩

/-- The domain of the comparison hierarchy is downward closed: if column `j` is nonempty and
`i' <_X j`, then column `i'` is nonempty, because the element of column `j` is outside the image
of the columns below `i'`. -/
lemma cmpStep_left_initial (hY : Y ∈ 𝔐.sets) (hYo : WO Y) (hH : H ∈ 𝔐.sets) (hX : X ∈ 𝔐.sets)
    (hXl : LO X) (h : IsHierarchy (cmpStep Y) X H) (hb : ⟪j, b⟫ ∈ H) (hij : OrdLT X i j) :
    ∃ a, ⟪i, a⟫ ∈ H := by
  obtain ⟨-, hb₀, hb₁, -⟩ := (mem_iff_of_isHierarchy_cmpStep h).1 hb
  exact exists_of_cmpStep hY hYo hH hX h (hXl.ordLT_left_mem_field hij) hb₀
    fun i' hi' ↦ hb₁ i' (hXl.ordLT_trans hi' hij)

/-- The range of the comparison hierarchy is downward closed: if `k <_Y b` and `b` is in column
`j`, then `k` is in the image of the columns below `j`, since `b` is `Y`-least outside it. -/
lemma cmpStep_right_initial (hYl : LO Y) (h : IsHierarchy (cmpStep Y) X H) (hb : ⟪j, b⟫ ∈ H)
    (hk : OrdLT Y k b) : ∃ i, ⟪i, k⟫ ∈ H := by
  by_contra! hno
  obtain ⟨-, -, -, hb₂⟩ := (mem_iff_of_isHierarchy_cmpStep h).1 hb
  exact hk.ne (hYl.antisymm hk.mem (hb₂ k (hYl.ordLT_left_mem_field hk) fun i _ ↦ hno i))

/-- **The comparison hierarchy is an isomorphism of initial segments**: its graph `H` maps an
initial segment of `X` onto an initial segment of `Y`. -/
lemma isIsoSeg_cmpStep (hY : Y ∈ 𝔐.sets) (hYo : WO Y) (hH : H ∈ 𝔐.sets) (hX : X ∈ 𝔐.sets)
    (hXl : LO X) (h : IsHierarchy (cmpStep Y) X H) : IsIsoSeg X Y H where
  left_mem_field hp := ((mem_iff_of_isHierarchy_cmpStep h).1 hp).1
  right_mem_field hp := ((mem_iff_of_isHierarchy_cmpStep h).1 hp).2.1
  order {i k i' k'} hik hik' := by
    constructor
    · intro hii'
      by_cases he : i = i'
      · subst he
        rw [cmpStep_functional h hYo.lo.toPO hik hik']
        exact ((mem_iff_of_isHierarchy_cmpStep h).1 hik').2.1
      · exact (cmpStep_strictMono h hXl ⟨hii', he⟩ hik hik').mem
    · intro hkk'
      by_contra hn
      have hi := ((mem_iff_of_isHierarchy_cmpStep h).1 hik).1
      have hi' := ((mem_iff_of_isHierarchy_cmpStep h).1 hik').1
      have hlt : OrdLT X i' i := by
        refine ⟨(hXl.total hi hi').resolve_left hn, fun he ↦ hn ?_⟩
        rw [he]
        exact hi
      have hlt' := cmpStep_strictMono h hXl hlt hik' hik
      exact hlt'.ne (hYo.lo.antisymm hlt'.mem hkk')
  left_initial hik hlt := cmpStep_left_initial hY hYo hH hX hXl h hik hlt
  right_initial hik hlt := cmpStep_right_initial hYo.lo h hik hlt

end ACA₀

namespace ATR₀

variable {𝔐 : Model.{u}} [ATR₀ 𝔐]

/-- **`ATR₀` proves the comparability of countable well-orderings** ([Simpson2009], Lemma V.2.9; one
direction of Theorem V.6.8 there). Let `H` be the hierarchy along `X` of the step `cmpStep Y`, which
exists by `ATR`. It is an isomorphism of initial segments (`ACA₀.isIsoSeg_cmpStep`). If every `j` in
the field of `X` has a nonempty column, `H` maps `X` onto an initial segment of `Y`. Otherwise
column `j₀` is empty, so every element of the field of `Y` lies in a column below `j₀`
(`ACA₀.exists_of_cmpStep`) and the converse of `H` maps `Y` onto an initial segment of `X`. -/
theorem cwo : CWO 𝔐 := by
  intro X hX Y hY hXo hYo
  obtain ⟨H, hH, h⟩ := exists_isHierarchy (Θ := cmpStep Y) hX hXo (udefinablePred_cmpStep hY)
  have hiso := ACA₀.isIsoSeg_cmpStep hY hYo hH hX hXo.lo h
  by_cases hall : ∀ j ∈ field X, ∃ n, ⟪j, n⟫ ∈ H
  · exact .inl ⟨H, hH, hiso, hall⟩
  · push Not at hall
    obtain ⟨j, hj, hempty⟩ := hall
    refine .inr ⟨revOrd H, RCA₀.revOrd_mem hH, hiso.isInitIso_revOrd fun m hm ↦ ?_⟩
    by_contra! hno
    obtain ⟨n, hn⟩ := ACA₀.exists_of_cmpStep hY hYo hH hX h hj hm fun i _ ↦ hno i
    exact hempty n hn

end ATR₀

end ReverseMath
