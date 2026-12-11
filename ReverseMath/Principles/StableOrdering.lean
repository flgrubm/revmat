module

public import ReverseMath.Principles.Cohesiveness
public import ReverseMath.Principles.LinearExtension

/-!
# Stable orderings and the decompositions of `ADS` and `CAC`

Ramsey's theorem for pairs splits into a stable and a cohesive half: over
[`RCA₀`](##ReverseMath.RCA₀), `RT²₂` is equivalent to `SRT²₂ + COH`
([`RCA₀.rt2_iff_srt2_and_coh`](##ReverseMath.RCA₀.rt2_iff_srt2_and_coh)). The principles `ADS`
(every infinite linear ordering has an infinite ascending or descending sequence) and `CAC` (every
infinite partial ordering has an infinite chain or antichain) split in the same way
([HirschfeldtShore2007]). The stable half is the principle for *stable* orderings only. The cohesive
half says that every infinite ordering is stable on some infinite set of its elements.

Let `X` be an infinite ordering of natural numbers. An element `x` of `X` is *small* if `x ≤_X y`
for all but finitely many elements `y`, *large* if `y ≤_X x` for all but finitely many `y`, and
*isolated* if `x` and `y` are incomparable for all but finitely many `y`.

* A linear ordering is *stable* if every element is small or large. For example, let `X` be the
  ordering `0 < 2 < 4 < ⋯ < 5 < 3 < 1` of `ℕ`, a copy of `ℕ` followed by a reversed copy of `ℕ`. The
  even numbers are small, and the odd numbers are large.
* A partial ordering is *stable* if every element is small or isolated, or every element is large or
  isolated. For example, keep from `X` only the relations `i ≤_X j` with `i ≤ j`. Then
  `0 < 2 < 4 < ⋯` is still a chain, and the odd number `2k + 1` is above `0, 2, …, 2k` and
  incomparable to all other numbers. The even numbers are small, and the odd numbers are isolated.

## Main definitions

* `Model.IsSmall`, `Model.IsLarge`, `Model.IsIsolated`: small, large and isolated elements.
* `Model.IsStableLO`, `Model.IsStablePO`: stability of a linear and of a partial ordering.
* `Model.restrict X S`: the ordering `X`, restricted to the elements of `S`.
* `SADS`, `SCAC`: the stable halves, `ADS` for stable linear orderings and `CAC` for stable partial
  orderings.
* `CADS`, `CCAC`: the cohesive halves, "every infinite linear ordering is stable on some infinite
  set of its elements" and the same for partial orderings.

## Main results

All of them hold over `RCA₀`.

* `RCA₀.ads_iff_sads_and_cads`: `ADS ↔ SADS + CADS`.
* `RCA₀.cac_iff_scac_and_ccac`: `CAC ↔ SCAC + CCAC`.
* `RCA₀.ads_iff_ccac`: `ADS ↔ CCAC`, hence `RCA₀.cac_iff_scac_and_ads`: `CAC ↔ SCAC + ADS`.
* `COH.cads`: `COH → CADS`.
* `SRT2.scac`, `SCAC.sads`: `SRT²₂ → SCAC → SADS`.
* `srt2_entails_scac`, `scac_entails_sads`, `coh_entails_cads`, `ads_entails_ccac`,
  `ccac_entails_ads`: the implications as `⊨ₛ` statements.

## Implementation notes

**`ADS → CCAC`.** Let `X` be an infinite partial ordering, and let the linear ordering `L` extend it
([`RCA₀.exists_linearExtension`](##ReverseMath.RCA₀.exists_linearExtension)). By `ADS` there is an
infinite ascending or descending sequence `S` for `L`. By `COH`, which follows from `ADS`, there is
an infinite subset `C` of `S` such that each `x` in `C` is comparable in `X` with almost all
elements of `C` (all but finitely many) or with almost none. Then `X` is stable on `C`:

* If `x` is comparable with almost no element of `C`, then `x` is isolated in `C`.
* Otherwise, suppose that `S` is ascending. Then almost all `y` in `C` satisfy `x <_L y` and are
  comparable with `x` in `X`. Since `L` extends `X`, this gives `x <_X y`. So `x` is small in `C`.
* If `S` is descending, then `x` is large in `C` in the same way.

**`CCAC → ADS`.** In an infinite linear ordering no element is isolated. So if it is stable as a
partial ordering, then all elements are small, or all are large. If all elements are small, then
each has a larger one, and going from element to element gives an ascending sequence. If all are
large, the reversed ordering gives a descending sequence.

**Stability of linear orderings.** A stable linear ordering need not be stable as a partial
ordering, because it can have both small and large elements, as in the example above. This is the
terminology of the literature. `CADS` asks only for stability as a linear ordering. The definition
here is that of [DzhafarovMummert2022]. [Hirschfeldt2014], Definition 9.15, also requires that every
element has an immediate predecessor and an immediate successor, except for the first and the last
element.

**Not formalized.** `SADS` implies `BΣ⁰₂` ([DzhafarovMummert2022], Proposition 9.2.12 (3)).

## See also

* [`Principles.ADS`](##ReverseMath.Principles.ADS): `ADS` and `CAC`.
* [`Principles.Cohesiveness`](##ReverseMath.Principles.Cohesiveness): `ADS → COH`.

## References

* [DzhafarovMummert2022], §9.2.2
* [Hirschfeldt2014], §9.1 and §9.2
* [HirschfeldtShore2007]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## Definitions -/

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `x` is *small* in the ordering `X`: `x ≤_X y` for all but finitely many elements `y` of `X`
([DzhafarovMummert2022], Definition 9.2.9). -/
def IsSmall (X : Set 𝔐.N) (x : 𝔐.N) : Prop := ∃ m, ∀ y ∈ field X, m < y → ⟪x, y⟫ ∈ X

/-- `x` is *large* in the ordering `X`: `y ≤_X x` for all but finitely many elements `y` of `X`. -/
def IsLarge (X : Set 𝔐.N) (x : 𝔐.N) : Prop := ∃ m, ∀ y ∈ field X, m < y → ⟪y, x⟫ ∈ X

/-- `x` is *isolated* in the ordering `X`: `x` and `y` are incomparable for all but finitely many
elements `y` of `X`. -/
def IsIsolated (X : Set 𝔐.N) (x : 𝔐.N) : Prop :=
  ∃ m, ∀ y ∈ field X, m < y → ⟪x, y⟫ ∉ X ∧ ⟪y, x⟫ ∉ X

/-- The linear ordering `X` is *stable*: every element is small or large ([DzhafarovMummert2022],
Definition 9.2.10). An example is the ordering `0 < 2 < 4 < ⋯ < 5 < 3 < 1` of `ℕ`. -/
def IsStableLO (X : Set 𝔐.N) : Prop := ∀ x ∈ field X, IsSmall X x ∨ IsLarge X x

/-- The partial ordering `X` is *stable*: every element is small or isolated, or every element is
large or isolated ([DzhafarovMummert2022], Definition 9.2.10). -/
def IsStablePO (X : Set 𝔐.N) : Prop :=
  (∀ x ∈ field X, IsSmall X x ∨ IsIsolated X x) ∨ ∀ x ∈ field X, IsLarge X x ∨ IsIsolated X x

/-- The ordering `X`, restricted to the elements of `S`. -/
def restrict (X S : Set 𝔐.N) : Set 𝔐.N := {p | p ∈ X ∧ π₁ p ∈ S ∧ π₂ p ∈ S}

variable {X S H : Set 𝔐.N} {i j x : 𝔐.N}

/-- The definition of `restrict X S`. -/
lemma pair_mem_restrict : ⟪i, j⟫ ∈ restrict X S ↔ ⟪i, j⟫ ∈ X ∧ i ∈ S ∧ j ∈ S := by
  rw [restrict, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair]

/-- If `S` consists of elements of `X`, then it is the field of the restriction of `X` to `S`. -/
lemma field_restrict (hS : S ⊆ field X) : field (restrict X S) = S := by
  ext i
  rw [mem_field, pair_mem_restrict]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hS h, h, h⟩⟩

/-- A restriction of a partial ordering is a partial ordering. -/
theorem PO.restrict (hX : PO X) : PO (restrict X S) where
  left_mem_field h := by
    have h := pair_mem_restrict.1 h
    exact pair_mem_restrict.2 ⟨hX.left_mem_field h.1, h.2.1, h.2.1⟩
  right_mem_field h := by
    have h := pair_mem_restrict.1 h
    exact pair_mem_restrict.2 ⟨hX.right_mem_field h.1, h.2.2, h.2.2⟩
  antisymm h h' := hX.antisymm (pair_mem_restrict.1 h).1 (pair_mem_restrict.1 h').1
  trans h h' := pair_mem_restrict.2 ⟨hX.trans (pair_mem_restrict.1 h).1 (pair_mem_restrict.1 h').1,
    (pair_mem_restrict.1 h).2.1, (pair_mem_restrict.1 h').2.2⟩

/-- A restriction of a linear ordering is a linear ordering. -/
theorem LO.restrict (hX : LO X) : LO (restrict X S) where
  toPO := hX.toPO.restrict
  total hi hj := by
    have hi := pair_mem_restrict.1 hi
    have hj := pair_mem_restrict.1 hj
    simp only [pair_mem_restrict, hi.2.1, hj.2.1, and_true]
    exact hX.total hi.1 hj.1

/-- An element `x` of `S` is small in the restriction of `X` to `S` if `x ≤_X y` for almost all `y`
in `S`. -/
private lemma isSmall_restrict (hS : S ⊆ field X) (hx : x ∈ S)
    (h : ∃ m, ∀ y ∈ S, m < y → ⟪x, y⟫ ∈ X) : IsSmall (restrict X S) x := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun y hy hmy ↦ ?_⟩
  rw [field_restrict hS] at hy
  exact pair_mem_restrict.2 ⟨hm y hy hmy, hx, hy⟩

/-- An element `x` of `S` is large in the restriction of `X` to `S` if `y ≤_X x` for almost all `y`
in `S`. -/
private lemma isLarge_restrict (hS : S ⊆ field X) (hx : x ∈ S)
    (h : ∃ m, ∀ y ∈ S, m < y → ⟪y, x⟫ ∈ X) : IsLarge (restrict X S) x := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun y hy hmy ↦ ?_⟩
  rw [field_restrict hS] at hy
  exact pair_mem_restrict.2 ⟨hm y hy hmy, hy, hx⟩

end Model

open Model

variable (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- **Stable `ADS`**: every infinite stable linear ordering has an infinite ascending or descending
sequence, given as a set ([DzhafarovMummert2022], Definition 9.2.10; [HirschfeldtShore2007]). -/
def SADS : Prop :=
  ∀ X ∈ 𝔐.sets, LO X → IsInfinite (field X) → IsStableLO X →
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ H ⊆ field X ∧
      ((∀ i ∈ H, ∀ j ∈ H, i < j → OrdLT X i j) ∨ (∀ i ∈ H, ∀ j ∈ H, i < j → OrdLT X j i))

/-- **Cohesive `ADS`**: every infinite linear ordering `X` has an infinite set `S` of elements such
that `X` is stable on `S` ([DzhafarovMummert2022], Definition 9.2.14; [HirschfeldtShore2007]). -/
def CADS : Prop :=
  ∀ X ∈ 𝔐.sets, LO X → IsInfinite (field X) →
    ∃ S ∈ 𝔐.sets, IsInfinite S ∧ S ⊆ field X ∧ IsStableLO (restrict X S)

/-- **Stable `CAC`**: every infinite stable partial ordering has an infinite chain or antichain
([DzhafarovMummert2022], Definition 9.2.10; [Hirschfeldt2014], Definition 9.24). -/
def SCAC : Prop :=
  ∀ X ∈ 𝔐.sets, PO X → IsInfinite (field X) → IsStablePO X →
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ H ⊆ field X ∧
      ((∀ i ∈ H, ∀ j ∈ H, ⟪i, j⟫ ∈ X ∨ ⟪j, i⟫ ∈ X) ∨ (∀ i ∈ H, ∀ j ∈ H, i ≠ j → ⟪i, j⟫ ∉ X))

/-- **Cohesive `CAC`**: every infinite partial ordering `X` has an infinite set `S` of elements such
that `X` is stable on `S` ([Hirschfeldt2014], Definition 9.24). -/
def CCAC : Prop :=
  ∀ X ∈ 𝔐.sets, PO X → IsInfinite (field X) →
    ∃ S ∈ 𝔐.sets, IsInfinite S ∧ S ⊆ field X ∧ IsStablePO (restrict X S)

variable {𝔐} [RCA₀ 𝔐]

/-- In `RCA₀`, the restriction of an ordering to a set is a set. -/
theorem RCA₀.restrict_mem {X S : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hS : S ∈ 𝔐.sets) :
    restrict X S ∈ 𝔐.sets := RCA₀.setOf_mem

/-! ## The stable halves -/

omit [RCA₀ 𝔐] in
/-- `ADS` implies `SADS`, which is a special case. -/
theorem ADS.sads (h : ADS 𝔐) : SADS 𝔐 := fun X hX hlo hinf _ ↦ h X hX hlo hinf

omit [RCA₀ 𝔐] in
/-- `CAC` implies `SCAC`, which is a special case. -/
theorem CAC.scac (h : CAC 𝔐) : SCAC 𝔐 := fun X hX hpo hinf _ ↦ h X hX hpo hinf

/-- **`SRT²₂` implies `SCAC` over `RCA₀`** ([DzhafarovMummert2022], Proposition 9.2.12). For an
increasing enumeration `f` of a stable partial ordering `X`, color the pair `⟪i, j⟫` by whether
`f i` and `f j` are comparable. This coloring is stable: for large `j`, they are incomparable if
`f i` is isolated, and comparable if `f i` is small or large. An infinite homogeneous set for it
gives an infinite chain or antichain
([`RCA₀.exists_chain_or_antichain`](##ReverseMath.RCA₀.exists_chain_or_antichain)). -/
theorem SRT2.scac (h : SRT2 𝔐 2) : SCAC 𝔐 := by
  intro X hX _ hinf hst
  obtain ⟨f, hf, hmono, hfF⟩ := RCA₀.exists_increasing_enum
    (RCA₀.setOf_mem (P := fun i ↦ ⟪i, i⟫ ∈ X)) hinf
  have hfF : ∀ n, f n ∈ field X := hfF
  have hstable : IsStable (compColor X f) := by
    intro i
    -- beyond some `m`, all elements are comparable with `f i`, or all are incomparable
    obtain ⟨m, hm⟩ : ∃ m, (∀ y ∈ field X, m < y → ⟪f i, y⟫ ∈ X ∨ ⟪y, f i⟫ ∈ X) ∨
        ∀ y ∈ field X, m < y → ¬(⟪f i, y⟫ ∈ X ∨ ⟪y, f i⟫ ∈ X) := by
      rcases hst with hst | hst <;> rcases hst _ (hfF i) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m, .inl fun y hy h ↦ .inl (hm y hy h)⟩
      · exact ⟨m, .inr fun y hy h ↦ not_or.2 (hm y hy h)⟩
      · exact ⟨m, .inl fun y hy h ↦ .inr (hm y hy h)⟩
      · exact ⟨m, .inr fun y hy h ↦ not_or.2 (hm y hy h)⟩
    have hlarge (j : 𝔐.N) (hj : i + m < j) : m < f j :=
      (le_add_self.trans_lt hj).trans_le (RCA₀.le_apply_of_strictMono hf hmono j)
    have hs : i + m < i + m + 1 := lt_add_one _
    refine ⟨i + m + 1, le_self_add.trans_lt hs, fun j hj ↦ ?_⟩
    have hiff : compColor X f ⟪i, j⟫ = 1 ↔ compColor X f ⟪i, i + m + 1⟫ = 1 := by
      rw [compColor_pair, compColor_pair]
      rcases hm with hm | hm
      · exact iff_of_true (hm _ (hfF _) (hlarge _ (hs.trans hj))) (hm _ (hfF _) (hlarge _ hs))
      · exact iff_of_false (hm _ (hfF _) (hlarge _ (hs.trans hj))) (hm _ (hfF _) (hlarge _ hs))
    simp only [compColor] at hiff ⊢
    split_ifs at hiff ⊢ <;> simp_all
  obtain ⟨G, hG, hGinf, hhom⟩ := h _ (RCA₀.compColor_mem_funs hX hf)
    (fun i j _ ↦ compColor_lt_two X f _) hstable
  exact RCA₀.exists_chain_or_antichain hf hmono hfF hG hGinf hhom

/-- **`SCAC` implies `SADS` over `RCA₀`** ([DzhafarovMummert2022], Proposition 9.2.12). The proof is
that of `CAC → ADS` ([`CAC.ads`](##ReverseMath.CAC.ads)): apply `SCAC` to the partial ordering
"`i ≤ j` and `i ≤_X j`" ([`Model.incPart X`](##ReverseMath.Model.incPart)). If `X` is stable, then
so is this ordering, because a small element of `X` is small in it, and a large element of `X` is
isolated in it. -/
theorem SCAC.sads (h : SCAC 𝔐) : SADS 𝔐 := by
  intro X hX hlo hinf hst
  have hstable : IsStablePO (incPart X) := by
    refine .inl fun x hx ↦ ?_
    rw [field_incPart] at hx
    rcases hst x hx with ⟨m, hm⟩ | ⟨m, hm⟩ <;> refine Or.imp (fun h ↦ ⟨x + m, h⟩)
      (fun h ↦ ⟨x + m, h⟩) ?_ <;> simp only [field_incPart, pair_mem_incPart]
    · exact .inl fun y hy hxy ↦ ⟨(le_self_add.trans_lt hxy).le, hm y hy (le_add_self.trans_lt hxy)⟩
    · refine .inr fun y hy hxy ↦ ?_
      have hlt : x < y := le_self_add.trans_lt hxy
      exact ⟨fun h' ↦ hlt.ne (hlo.antisymm h'.2 (hm y hy (le_add_self.trans_lt hxy))),
        fun h' ↦ h'.1.not_gt hlt⟩
  obtain ⟨H, hH, hHinf, hHf, hcase⟩ := h _ (RCA₀.incPart_mem hX) hlo.toPO.incPart
    (field_incPart (X := X) ▸ hinf) hstable
  have hHf := hHf.trans field_incPart.subset
  exact ⟨H, hH, hHinf, hHf, hlo.ascending_or_descending hHf hcase⟩

/-! ## The cohesive halves -/

/-- **`COH` implies `CADS` over `RCA₀`** ([HirschfeldtShore2007]; [DzhafarovMummert2022],
Proposition 9.2.15). Let `S` be an infinite set of elements of `X` that is cohesive for the sets
`{y | x ≤_X y}`: for each `x`, almost all of `S` is in this set, or almost all of `S` is outside. In
the first case, `x` is small in `S`. In the second case, it is large, because `X` is linear. -/
theorem COH.cads (h : COH 𝔐) : CADS 𝔐 := by
  intro X hX hlo hinf
  obtain ⟨S, hS, hSinf, hSX, hcoh⟩ := h.exists_subset hX
    (RCA₀.setOf_mem (P := fun i ↦ ⟪i, i⟫ ∈ X)) hinf
  refine ⟨S, hS, hSinf, hSX, fun x hx ↦ ?_⟩
  rw [field_restrict hSX] at hx
  refine (hcoh x).imp (isSmall_restrict hSX hx) fun ⟨m, hm⟩ ↦ isLarge_restrict hSX hx ⟨m, ?_⟩
  exact fun y hy hmy ↦ (hlo.total (hSX hx) (hSX hy)).resolve_left (hm y hy hmy)

/-- **`ADS` implies `CADS` over `RCA₀`**, because `ADS` implies `COH`. -/
theorem ADS.cads (h : ADS 𝔐) : CADS 𝔐 := h.coh.cads

/-- **`ADS` implies `CCAC` over `RCA₀`** ([HirschfeldtShore2007]; [DzhafarovMummert2022],
Proposition 9.2.13). Let `L` be a linear extension of the partial ordering `X`, and let `S` be an
infinite ascending or descending sequence for `L`. Let `C ⊆ S` be infinite and cohesive for the sets
`{y | x and y are comparable in X}`. An element `x` of `C` that is comparable with almost no element
of `C` is isolated in `C`. Every other `x` in `C` is comparable with almost all elements of `C`. It
is small in `C` if `S` is ascending, and large if `S` is descending. -/
theorem ADS.ccac (h : ADS 𝔐) : CCAC 𝔐 := by
  intro X hX hpo hinf
  obtain ⟨L, hL, hlo, hfield, hXL⟩ := RCA₀.exists_linearExtension hX hpo
  obtain ⟨S, hS, hSinf, hSL, hcase⟩ := h L hL hlo (hfield ▸ hinf)
  obtain ⟨C, hC, hCinf, hCS, hcoh⟩ := h.coh.exists_subset
    (R := {p | p ∈ X ∨ ⟪π₂ p, π₁ p⟫ ∈ X}) RCA₀.setOf_mem hS hSinf
  have hCX : C ⊆ field X := fun x hx ↦ hfield ▸ hSL (hCS hx)
  have hiso (x : 𝔐.N) (hx : x ∈ C)
      (h : AlmostSubset C (column {p | p ∈ X ∨ ⟪π₂ p, π₁ p⟫ ∈ X} x)ᶜ) :
      IsIsolated (restrict X C) x := by
    obtain ⟨m, hm⟩ := h
    refine ⟨m, fun y hy hmy ↦ ?_⟩
    rw [field_restrict hCX] at hy
    have := hm y hy hmy
    simp only [Set.mem_compl_iff, mem_column, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair, not_or] at this
    exact ⟨fun h ↦ this.1 (pair_mem_restrict.1 h).1, fun h ↦ this.2 (pair_mem_restrict.1 h).1⟩
  refine ⟨C, hC, hCinf, hCX, hcase.imp (fun hasc x hx ↦ ?_) fun hdesc x hx ↦ ?_⟩ <;>
    rw [field_restrict hCX] at hx <;>
    refine (hcoh x).imp (fun ⟨m, hm⟩ ↦ ?_) (hiso x hx)
  · refine isSmall_restrict hCX hx ⟨x + m, fun y hy hxy ↦ ?_⟩
    have hlt := hasc x (hCS hx) y (hCS hy) (le_self_add.trans_lt hxy)
    have hc : ⟪x, y⟫ ∈ X ∨ ⟪y, x⟫ ∈ X := by simpa using hm y hy (le_add_self.trans_lt hxy)
    exact hc.resolve_right fun h ↦ hlt.2 (hlo.antisymm hlt.1 (hXL h))
  · refine isLarge_restrict hCX hx ⟨x + m, fun y hy hxy ↦ ?_⟩
    have hlt := hdesc x (hCS hx) y (hCS hy) (le_self_add.trans_lt hxy)
    have hc : ⟪x, y⟫ ∈ X ∨ ⟪y, x⟫ ∈ X := by simpa using hm y hy (le_add_self.trans_lt hxy)
    exact hc.resolve_left fun h ↦ hlt.2 (hlo.antisymm hlt.1 (hXL h))

/-- An infinite linear ordering in which every element is small has an infinite ascending sequence:
each element has a larger one, and going from element to element gives the sequence. -/
private lemma exists_ascending_of_isSmall {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hlo : LO X)
    (hinf : IsInfinite (field X)) (h : ∀ x ∈ field X, IsSmall X x) :
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ H ⊆ field X ∧ ∀ i ∈ H, ∀ j ∈ H, i < j → OrdLT X i j := by
  obtain ⟨g, hg, hgX⟩ := RCA₀.exists_fun_of_sigma01 (𝔐 := 𝔐)
    (R := fun x y ↦ ⟪x, x⟫ ∈ X → ⟪x, y⟫ ∈ X ∧ x ≠ y) fun x ↦ by
      by_cases hx : ⟪x, x⟫ ∈ X
      · obtain ⟨m, hm⟩ := h x hx
        obtain ⟨y, hy, hxy⟩ := hinf (x + m)
        exact ⟨y, fun _ ↦ ⟨hm y hy (le_add_self.trans_lt hxy), (le_self_add.trans_lt hxy).ne⟩⟩
      · exact ⟨0, fun h ↦ absurd h hx⟩
  obtain ⟨a, ha, -⟩ := hinf 0
  obtain ⟨f, hf, hf0, hfS⟩ := RCA₀.primrec a (g := fun _ x ↦ g x)
  have hfX (n : 𝔐.N) : ⟪f n, f n⟫ ∈ X := by
    refine RCA₀.induction (P := fun n ↦ ⟪f n, f n⟫ ∈ X) (hf0 ▸ ha) (fun n ih ↦ ?_) n
    rw [hfS]
    exact hlo.right_mem_field (hgX _ ih).1
  exact RCA₀.exists_ascending_set hX hlo hf fun n ↦ by rw [hfS]; exact hgX _ (hfX n)

omit [RCA₀ 𝔐] in
/-- An ascending or descending sequence for a restriction of `X` is one for `X`. -/
private lemma exists_of_restrict {X S : Set 𝔐.N}
    (h : ∃ H ∈ 𝔐.sets, IsInfinite H ∧ H ⊆ field (restrict X S) ∧
      ((∀ i ∈ H, ∀ j ∈ H, i < j → OrdLT (restrict X S) i j) ∨
        ∀ i ∈ H, ∀ j ∈ H, i < j → OrdLT (restrict X S) j i)) :
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ H ⊆ field X ∧
      ((∀ i ∈ H, ∀ j ∈ H, i < j → OrdLT X i j) ∨ ∀ i ∈ H, ∀ j ∈ H, i < j → OrdLT X j i) := by
  obtain ⟨H, hH, hHinf, hHf, hcase⟩ := h
  refine ⟨H, hH, hHinf, fun x hx ↦ (pair_mem_restrict.1 (hHf hx)).1, hcase.imp ?_ ?_⟩ <;>
    exact fun h i hi j hj hij ↦ ⟨(pair_mem_restrict.1 (h i hi j hj hij).1).1, (h i hi j hj hij).2⟩

/-- **`CCAC` implies `ADS` over `RCA₀`** ([HirschfeldtShore2007]; [Hirschfeldt2014], Exercise 9.25).
Apply `CCAC` to an infinite linear ordering. No element is isolated in the resulting infinite set
`S`, so all elements are small in `S`, or all are large in `S`. In the first case there is an
ascending sequence, and in the second case a descending one. -/
theorem CCAC.ads (h : CCAC 𝔐) : ADS 𝔐 := by
  intro X hX hlo hinf
  obtain ⟨S, hS, hSinf, hSX, hst⟩ := h X hX hlo.toPO hinf
  have hYlo : LO (restrict X S) := hlo.restrict
  have hYinf : IsInfinite (field (restrict X S)) := (field_restrict hSX).symm ▸ hSinf
  have hY := RCA₀.restrict_mem hX hS
  refine exists_of_restrict (S := S) ?_
  generalize restrict X S = Y at hst hYlo hYinf hY
  have hiso (x : 𝔐.N) (hx : x ∈ field Y) : ¬IsIsolated Y x := fun ⟨m, hm⟩ ↦
    let ⟨y, hy, hmy⟩ := hYinf m
    (hYlo.total hx hy).elim (hm y hy hmy).1 (hm y hy hmy).2
  rcases hst with hst | hst
  · obtain ⟨H, hH, hHinf, hHf, hasc⟩ := exists_ascending_of_isSmall hY hYlo hYinf
      fun x hx ↦ (hst x hx).resolve_right (hiso x hx)
    exact ⟨H, hH, hHinf, hHf, .inl hasc⟩
  · obtain ⟨H, hH, hHinf, hHf, hasc⟩ := exists_ascending_of_isSmall (RCA₀.revOrd_mem hY) hYlo.revOrd
      ((field_revOrd (X := Y)).symm ▸ hYinf) fun x hx ↦ by
        rw [field_revOrd] at hx
        obtain ⟨m, hm⟩ := (hst x hx).resolve_right (hiso x hx)
        exact ⟨m, fun y hy hmy ↦ pair_mem_revOrd.2 (hm y (field_revOrd (X := Y) ▸ hy) hmy)⟩
    exact ⟨H, hH, hHinf, field_revOrd (X := Y) ▸ hHf,
      .inr fun i hi j hj hij ↦ ordLT_revOrd.1 (hasc i hi j hj hij)⟩

/-! ## The decompositions -/

/-- `SADS` and `CADS` imply `ADS` over `RCA₀`: `CADS` gives an infinite set on which the ordering is
stable, and `SADS` an ascending or descending sequence in this set. -/
theorem SADS.ads_of_cads (hs : SADS 𝔐) (hc : CADS 𝔐) : ADS 𝔐 := by
  intro X hX hlo hinf
  obtain ⟨S, hS, hSinf, hSX, hst⟩ := hc X hX hlo hinf
  exact exists_of_restrict (hs _ (RCA₀.restrict_mem hX hS) hlo.restrict
    ((field_restrict hSX).symm ▸ hSinf) hst)

/-- `SCAC` and `CCAC` imply `CAC` over `RCA₀`: `CCAC` gives an infinite set on which the ordering is
stable, and `SCAC` a chain or an antichain in this set. -/
theorem SCAC.cac_of_ccac (hs : SCAC 𝔐) (hc : CCAC 𝔐) : CAC 𝔐 := by
  intro X hX hpo hinf
  obtain ⟨S, hS, hSinf, hSX, hst⟩ := hc X hX hpo hinf
  obtain ⟨H, hH, hHinf, hHf, hcase⟩ := hs _ (RCA₀.restrict_mem hX hS) hpo.restrict
    ((field_restrict hSX).symm ▸ hSinf) hst
  rw [field_restrict hSX] at hHf
  refine ⟨H, hH, hHinf, hHf.trans hSX, hcase.imp (fun h i hi j hj ↦ ?_) fun h i hi j hj hij h' ↦ ?_⟩
  · exact (h i hi j hj).imp (fun h ↦ (pair_mem_restrict.1 h).1) fun h ↦ (pair_mem_restrict.1 h).1
  · exact h i hi j hj hij (pair_mem_restrict.2 ⟨h', hHf hi, hHf hj⟩)

namespace RCA₀

/-- **The decomposition of `ADS`** over `RCA₀` ([HirschfeldtShore2007]; [DzhafarovMummert2022],
Proposition 9.2.15): `ADS` is equivalent to `SADS + CADS`. -/
theorem ads_iff_sads_and_cads : ADS 𝔐 ↔ SADS 𝔐 ∧ CADS 𝔐 :=
  ⟨fun h ↦ ⟨h.sads, h.cads⟩, fun ⟨hs, hc⟩ ↦ hs.ads_of_cads hc⟩

/-- **Cohesive `CAC` is equivalent to `ADS`** over `RCA₀` ([HirschfeldtShore2007];
[DzhafarovMummert2022], Proposition 9.2.13; [Hirschfeldt2014], Exercise 9.25). -/
theorem ads_iff_ccac : ADS 𝔐 ↔ CCAC 𝔐 := ⟨ADS.ccac, CCAC.ads⟩

/-- **The decomposition of `CAC`** over `RCA₀`: `CAC` is equivalent to `SCAC + CCAC`. -/
theorem cac_iff_scac_and_ccac : CAC 𝔐 ↔ SCAC 𝔐 ∧ CCAC 𝔐 :=
  ⟨fun h ↦ ⟨h.scac, h.ads.ccac⟩, fun ⟨hs, hc⟩ ↦ hs.cac_of_ccac hc⟩

/-- Over `RCA₀`, `CAC` is equivalent to `SCAC + ADS` ([HirschfeldtShore2007];
[DzhafarovMummert2022], Proposition 9.2.15). -/
theorem cac_iff_scac_and_ads : CAC 𝔐 ↔ SCAC 𝔐 ∧ ADS 𝔐 := by
  rw [cac_iff_scac_and_ccac, ads_iff_ccac]

end RCA₀

/-! ## Semantic consequence -/

omit [RCA₀ 𝔐]

/-- Over `RCA₀`, `SRT²₂` implies `SCAC`. -/
theorem srt2_entails_scac :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SRT2 𝔐 2) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SCAC 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.scac⟩

/-- Over `RCA₀`, `SCAC` implies `SADS`. -/
theorem scac_entails_sads :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SCAC 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SADS 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.sads⟩

/-- Over `RCA₀`, `COH` implies `CADS`. -/
theorem coh_entails_cads :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, COH 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CADS 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.cads⟩

/-- Over `RCA₀`, `ADS` implies `CCAC`. -/
theorem ads_entails_ccac :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADS 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CCAC 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.ccac⟩

/-- Over `RCA₀`, `CCAC` implies `ADS`. -/
theorem ccac_entails_ads :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CCAC 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADS 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.ads⟩

end ReverseMath
