module

public import ReverseMath.Principles.Ordering
public import ReverseMath.Principles.Trees

/-!
# Ascending and descending sequences, chains and antichains

The ordering principles of reverse mathematics ([HirschfeldtShore2007]; [Hirschfeldt2014], §9.1):
every infinite linear ordering has an infinite ascending or descending sequence (`ADS`), and every
infinite partial ordering has an infinite chain or antichain (`CAC`). Orderings are the countable
orderings of [`Principles.Ordering`](##ReverseMath.Principles.Ordering). Like `RT²`
([`Principles.Ramsey`](##ReverseMath.Principles.Ramsey)), both are properties of a model `𝔐` of
second-order arithmetic. A set is infinite if it is unbounded
([`IsInfinite`](##ReverseMath.IsInfinite)).

## Main definitions

* `ADS 𝔐`: every infinite linear ordering has an infinite ascending or descending sequence, given
  as a set.
* `ADSFun 𝔐`: the same with the sequence given as a function `f` of the model, with
  `f n <_X f (n + 1)` for all `n`, or `f (n + 1) <_X f n` for all `n`.
* `CAC 𝔐`: every infinite partial ordering has an infinite chain or antichain.
* `Model.incPart X`: the partial ordering "`i ≤ j` and `i ≤_X j`", for an ordering `X` of numbers.

## Main results

* `CAC.ads`: over `RCA₀`, `CAC` implies `ADS`.
* `ADS.adsFun`, `ADSFun.ads`, `RCA₀.ads_iff_adsFun`: over `RCA₀`, `ADS` and `ADSFun` are
  equivalent.
* `RCA₀.exists_increasing_enum`: an infinite set has an increasing enumeration in the model.
* `RCA₀.exists_max_of_bounded`, `RCA₀.exists_ascending_set`: a bounded nonempty set of the field
  of a linear ordering has a greatest element, and an `X`-ascending function gives an
  `X`-ascending set.
* `cac_entails_ads`, `ads_entails_adsFun`, `adsFun_entails_ads`: the same results as `⊨ₛ`
  statements.

## Implementation notes

* An ascending sequence is an infinite set `H` of the field such that `i < j` in `H` implies
  `i <_X j`, and a descending sequence likewise.
* `CAC → ADS`. Apply `CAC` to the partial ordering `i ≼ j ↔ i ≤ j ∧ i ≤_X j` (`Model.incPart X`). A
  chain is an ascending sequence of `X`. An antichain is a descending sequence of `X`, because in it
  `i < j` implies `j <_X i`, by linearity of `X` (`Model.LO.ascending_or_descending`).
* `ADS → ADSFun`. From an infinite ascending or descending set, primitive recursion gives the
  increasing enumeration `f` (`RCA₀.exists_increasing_enum`), whose consecutive values are
  `X`-ordered.
* `ADSFun → ADS`. If `f` is `X`-ascending, either its range is bounded, which is impossible
  because a bounded range is a finite linear ordering with a greatest element
  (`RCA₀.exists_max_of_bounded`), or the record values of `f` (the `f n` above all earlier values,
  [`RCA₀.exists_records`](##ReverseMath.RCA₀.exists_records)) form an infinite `Δ⁰₁` set that is
  `X`-ascending by transitivity. The descending case is the ascending case for
  [`Model.revOrd X`](##ReverseMath.Model.revOrd).
* The `⊨ₛ` statements are written with the model in the form `∃ _ : RCA₀ 𝔐, P 𝔐`, as in
  [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey).

## See also

* [`Principles.Ordering`](##ReverseMath.Principles.Ordering): `LO`, `PO`, `field` and `OrdLT`.
* [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey): `RT¹`, `RT²` and related principles.
* [`Principles.StableOrdering`](##ReverseMath.Principles.StableOrdering): the stable and cohesive
  halves of `ADS` and `CAC`.

## References

* [Hirschfeldt2014]
* [HirschfeldtShore2007]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## Definitions -/

variable (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `ADS` holds in `𝔐`: every infinite linear ordering `X ∈ 𝔐.sets` has an infinite set `H ∈ 𝔐.sets`
in its field that is ascending (`i < j` in `H` implies `i <_X j`) or descending (`i < j` in `H`
implies `j <_X i`). See [Hirschfeldt2014], Definition 9.1. -/
def ADS : Prop :=
  ∀ X ∈ 𝔐.sets, Model.LO X → IsInfinite (Model.field X) →
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ H ⊆ Model.field X ∧
      ((∀ i ∈ H, ∀ j ∈ H, i < j → Model.OrdLT X i j) ∨
        (∀ i ∈ H, ∀ j ∈ H, i < j → Model.OrdLT X j i))

/-- `CAC` holds in `𝔐`: every infinite partial ordering `X ∈ 𝔐.sets` has an infinite set
`H ∈ 𝔐.sets` in its field that is a chain (any two elements are comparable) or an antichain (no two
distinct elements are comparable). See [Hirschfeldt2014], Definition 9.2. -/
def CAC : Prop :=
  ∀ X ∈ 𝔐.sets, Model.PO X → IsInfinite (Model.field X) →
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ H ⊆ Model.field X ∧
      ((∀ i ∈ H, ∀ j ∈ H, ⟪i, j⟫ ∈ X ∨ ⟪j, i⟫ ∈ X) ∨
        (∀ i ∈ H, ∀ j ∈ H, i ≠ j → ⟪i, j⟫ ∉ X))

/-- `ADSFun` holds in `𝔐`: every infinite linear ordering `X ∈ 𝔐.sets` has a function `f ∈ 𝔐.funs`
that is ascending (`f n <_X f (n + 1)`) or descending (`f (n + 1) <_X f n`). This is `ADS` with
sequences as functions rather than sets ([`ADS`](##ReverseMath.ADS)). -/
def ADSFun : Prop :=
  ∀ X ∈ 𝔐.sets, Model.LO X → IsInfinite (Model.field X) →
    ∃ f ∈ 𝔐.funs, (∀ n, Model.OrdLT X (f n) (f (n + 1))) ∨ (∀ n, Model.OrdLT X (f (n + 1)) (f n))

variable {𝔐}

/-! ## `CAC` implies `ADS` -/

namespace Model

variable {X : Set 𝔐.N} {i j : 𝔐.N}

/-- The part of the ordering `X` that agrees with the ordering of the numbers: `i` is below or equal
to `j` iff `i ≤ j` and `i ≤_X j`. -/
def incPart (X : Set 𝔐.N) : Set 𝔐.N := {p | π₁ p ≤ π₂ p ∧ p ∈ X}

/-- The definition of `incPart X`. -/
lemma pair_mem_incPart : ⟪i, j⟫ ∈ incPart X ↔ i ≤ j ∧ ⟪i, j⟫ ∈ X := by simp [incPart]

/-- `incPart X` has the same elements as `X`. -/
lemma field_incPart : field (incPart X) = field X := by
  ext i
  simp only [mem_field, pair_mem_incPart, le_refl, true_and]

/-- If `X` is a partial ordering, then so is `incPart X`. -/
theorem PO.incPart (hX : PO X) : PO (incPart X) where
  left_mem_field h := field_incPart (X := X) ▸ hX.left_mem_field (pair_mem_incPart.1 h).2
  right_mem_field h := field_incPart (X := X) ▸ hX.right_mem_field (pair_mem_incPart.1 h).2
  antisymm h h' := le_antisymm (pair_mem_incPart.1 h).1 (pair_mem_incPart.1 h').1
  trans h h' := pair_mem_incPart.2 ⟨(pair_mem_incPart.1 h).1.trans (pair_mem_incPart.1 h').1,
    hX.trans (pair_mem_incPart.1 h).2 (pair_mem_incPart.1 h').2⟩

/-- Let `X` be a linear ordering. A chain of `incPart X` is an ascending sequence of `X`. An
antichain of `incPart X` is a descending sequence of `X`: if `i < j` are in the antichain, then not
`i ≤_X j`, so `j <_X i`. -/
theorem LO.ascending_or_descending (hX : LO X) {H : Set 𝔐.N} (hH : H ⊆ field X)
    (h : (∀ i ∈ H, ∀ j ∈ H, ⟪i, j⟫ ∈ Model.incPart X ∨ ⟪j, i⟫ ∈ Model.incPart X) ∨
      ∀ i ∈ H, ∀ j ∈ H, i ≠ j → ⟪i, j⟫ ∉ Model.incPart X) :
    (∀ i ∈ H, ∀ j ∈ H, i < j → OrdLT X i j) ∨ ∀ i ∈ H, ∀ j ∈ H, i < j → OrdLT X j i := by
  rcases h with hchain | hanti
  · refine .inl fun i hi j hj hij ↦ ?_
    rcases hchain i hi j hj with h | h
    · exact ⟨(pair_mem_incPart.1 h).2, hij.ne⟩
    · exact absurd (pair_mem_incPart.1 h).1 (not_le.2 hij)
  · refine .inr fun i hi j hj hij ↦ ?_
    have hn : ⟪i, j⟫ ∉ X := fun h ↦ hanti i hi j hj hij.ne (pair_mem_incPart.2 ⟨hij.le, h⟩)
    exact ⟨(hX.total (hH hi) (hH hj)).resolve_left hn, hij.ne'⟩

end Model

/-- In `RCA₀`, `incPart X` is a set of the model if `X` is. -/
theorem RCA₀.incPart_mem [RCA₀ 𝔐] {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) : Model.incPart X ∈ 𝔐.sets :=
  RCA₀.setOf_mem

/-- **`CAC` implies `ADS` over `RCA₀`** ([HirschfeldtShore2007]; [Hirschfeldt2014], Exercise 9.3
(a)): apply `CAC` to the partial ordering `i ≼ j ↔ i ≤ j ∧ i ≤_X j` (`Model.incPart X`). A chain is
an ascending sequence; in an antichain `i < j` implies `j <_X i`, by linearity of `X`. -/
theorem CAC.ads [RCA₀ 𝔐] (h : CAC 𝔐) : ADS 𝔐 := by
  intro X hX hLO hinf
  obtain ⟨H, hH, hHinf, hHf, hcase⟩ := h _ (RCA₀.incPart_mem hX) hLO.toPO.incPart
    (Model.field_incPart (X := X) ▸ hinf)
  have hHf := hHf.trans Model.field_incPart.subset
  exact ⟨H, hH, hHinf, hHf, hLO.ascending_or_descending hHf hcase⟩

/-! ## `ADS` with sequences as functions -/

namespace RCA₀

open Model

variable [RCA₀ 𝔐] {X R : Set 𝔐.N}

/-- **A bounded nonempty set of the field of a linear ordering has a greatest element.** By
induction on the bound `b`, over the bounded statement "if `R` has an element below `c`, it has an
`X`-greatest one among its elements below `c`". -/
theorem exists_max_of_bounded (hX : X ∈ 𝔐.sets) (hR : R ∈ 𝔐.sets) (hlo : LO X)
    (hRX : R ⊆ field X) (b : 𝔐.N) (hb : ∃ x < b, x ∈ R) :
    ∃ y < b, y ∈ R ∧ ∀ z < b, z ∈ R → ⟪z, y⟫ ∈ X := by
  refine (induction (P := fun c ↦ (∃ x < c, x ∈ R) → ∃ y < c, y ∈ R ∧ ∀ z < c, z ∈ R → ⟪z, y⟫ ∈ X)
    (fun ⟨x, hx, _⟩ ↦ absurd hx (by simp)) (fun c ih hex ↦ ?_) b) hb
  have hcl : ∀ z < c + 1, z ≠ c → z < c := fun z hz hne ↦
    ((lt_succ_iff_le.1 hz).lt_or_eq).resolve_right hne
  by_cases hc : c ∈ R
  · by_cases hex' : ∃ x < c, x ∈ R
    · obtain ⟨y, hy, hyR, hy'⟩ := ih hex'
      rcases hlo.total (hRX hyR) (hRX hc) with h | h
      · refine ⟨c, lt_add_one c, hc, fun z hz hzR ↦ ?_⟩
        by_cases hzc : z = c
        · rw [hzc]; exact (show ⟪c, c⟫ ∈ X from hRX hc)
        · exact hlo.trans (hy' z (hcl z hz hzc) hzR) h
      · exact ⟨y, hy.trans (lt_add_one c), hyR, fun z hz hzR ↦ by
          by_cases hzc : z = c
          · exact hzc ▸ h
          · exact hy' z (hcl z hz hzc) hzR⟩
    · refine ⟨c, lt_add_one c, hc, fun z hz hzR ↦ ?_⟩
      by_cases hzc : z = c
      · rw [hzc]; exact (show ⟪c, c⟫ ∈ X from hRX hc)
      · exact absurd ⟨z, hcl z hz hzc, hzR⟩ hex'
  · obtain ⟨x, hx, hxR⟩ := hex
    have hxc : x < c := hcl x hx (fun h ↦ hc (h ▸ hxR))
    obtain ⟨y, hy, hyR, hy'⟩ := ih ⟨x, hxc, hxR⟩
    exact ⟨y, hy.trans (lt_add_one c), hyR, fun z hz hzR ↦
      hy' z (hcl z hz (fun h ↦ hc (h ▸ hzR))) hzR⟩


/-- **An `X`-ascending function gives an `X`-ascending set** in `RCA₀`: if `f n <_X f (n + 1)` for
all `n`, there is an infinite set `H ∈ 𝔐.sets` in the field of `X` with `i <_X j` for all `i < j`
in `H`. A bounded range of `f` would be a finite set with a greatest element
(`exists_max_of_bounded`), which is impossible. Otherwise `H` is the `Δ⁰₁` set of record values
`f n`, larger than all `f m` with `m < n`. -/
theorem exists_ascending_set (hX : X ∈ 𝔐.sets) (hlo : LO X) {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hasc : ∀ n, OrdLT X (f n) (f (n + 1))) :
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ H ⊆ field X ∧ ∀ i ∈ H, ∀ j ∈ H, i < j → OrdLT X i j := by
  have hfield (n : 𝔐.N) : f n ∈ field X := hlo.ordLT_left_mem_field (hasc n)
  have hlt (n k : 𝔐.N) (hnk : n < k) : OrdLT X (f n) (f k) := by
    refine (induction (P := fun k ↦ n < k → OrdLT X (f n) (f k)) (fun h ↦ absurd h (by simp))
      (fun k ih h ↦ ?_) k) hnk
    rcases lt_or_eq_of_le (le_iff_lt_succ.2 h) with h | rfl
    · exact hlo.ordLT_trans (ih h) (hasc k)
    · exact hasc n
  by_cases hb : ∃ b, ∀ n, f n < b
  · exfalso
    obtain ⟨b, hb⟩ := hb
    have hRs := bounded_sigma01_comprehension (φ := fun i ↦ ∃ n, f n = i) b
    obtain ⟨y, -, ⟨-, n, rfl⟩, hmax⟩ := exists_max_of_bounded hX hRs hlo
      (fun _ ⟨_, n, hn⟩ ↦ hn ▸ hfield n) b ⟨f 0, hb 0, hb 0, 0, rfl⟩
    have h1 := hmax (f (n + 1)) (hb _) ⟨hb _, n + 1, rfl⟩
    exact (hasc n).2 (hlo.antisymm (hasc n).1 h1)
  · push Not at hb
    obtain ⟨R, hRs, hR, hnext⟩ := exists_records hf hb
    refine ⟨R, hRs, fun b ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · obtain ⟨k, hk, hbk, -⟩ := hnext b
      exact ⟨f k, hk, hbk⟩
    · obtain ⟨n, rfl, -⟩ := (hR i).1 hi
      exact hfield n
    · intro i hi j hj hij
      obtain ⟨n, rfl, hn⟩ := (hR i).1 hi
      obtain ⟨k, rfl, -⟩ := (hR j).1 hj
      refine hlt n k ?_
      rcases lt_trichotomy n k with h | rfl | h
      · exact h
      · exact absurd hij (_root_.lt_irrefl _)
      · exact absurd (hn k h) (not_lt.2 hij.le)

end RCA₀

/-- **`ADSFun` implies `ADS` over `RCA₀`**: an ascending function gives an ascending set
(`RCA₀.exists_ascending_set`); a descending function is ascending for the reversed ordering. -/
theorem ADSFun.ads [RCA₀ 𝔐] (h : ADSFun 𝔐) : ADS 𝔐 := by
  intro X hX hlo hinf
  obtain ⟨f, hf, hasc | hdesc⟩ := h X hX hlo hinf
  · obtain ⟨H, hH, hHinf, hHf, hH'⟩ := RCA₀.exists_ascending_set hX hlo hf hasc
    exact ⟨H, hH, hHinf, hHf, .inl hH'⟩
  · have hX' := RCA₀.revOrd_mem hX
    obtain ⟨H, hH, hHinf, hHf, hH'⟩ := RCA₀.exists_ascending_set hX' hlo.revOrd hf
      (fun n ↦ Model.ordLT_revOrd.2 (hdesc n))
    refine ⟨H, hH, hHinf, Model.field_revOrd (X := X) ▸ hHf, .inr fun i hi j hj hij ↦ ?_⟩
    exact Model.ordLT_revOrd.1 (hH' i hi j hj hij)

namespace RCA₀

/-- **Increasing enumeration** of an infinite set in `RCA₀`: an infinite set `H ∈ 𝔐.sets` contains
the values of a strictly increasing function `f` of the model. By primitive recursion, `f (n + 1)`
is the least element of `H` above `f n`. -/
theorem exists_increasing_enum [RCA₀ 𝔐] {H : Set 𝔐.N} (hH : H ∈ 𝔐.sets) (hHinf : IsInfinite H) :
    ∃ f ∈ 𝔐.funs, StrictMono f ∧ ∀ n, f n ∈ H := by
  obtain ⟨a, ha, -⟩ := hHinf 0
  obtain ⟨G, hG, hGmin⟩ : ∃ G : 𝔐.N → 𝔐.N, (∀ x, G x ∈ H ∧ x < G x) ∧
      ∀ x, ∀ y < G x, ¬(y ∈ H ∧ x < y) := by
    have hex (x : 𝔐.N) : ∃ y, (y ∈ H ∧ x < y) ∧ ∀ z < y, ¬(z ∈ H ∧ x < z) := by
      obtain ⟨y, hy, hxy⟩ := hHinf x
      exact RCA₀.least_number (P := fun y ↦ y ∈ H ∧ x < y) (a := y) ⟨hy, hxy⟩
    choose G hG hGmin using hex
    exact ⟨G, hG, hGmin⟩
  have hGfn : Model.DefinableFn (k := 1) fun v ↦ G (v 0) :=
    RCA₀.definableFn_of_least (P := fun x y ↦ y ∈ H ∧ x < y) hG hGmin
  obtain ⟨f, hf, hf0, hfS⟩ := RCA₀.primrec a (g := fun _ x ↦ G x)
  have hfH (n : 𝔐.N) : f n ∈ H :=
    RCA₀.induction (P := fun n ↦ f n ∈ H) (hf0 ▸ ha) (fun n hn ↦ by rw [hfS]; exact (hG _).1) n
  exact ⟨f, hf, strictMono_of_lt_succ hf fun n ↦ by rw [hfS]; exact (hG _).2, hfH⟩

end RCA₀

/-- **`ADS` implies `ADSFun` over `RCA₀`**: the increasing enumeration of an ascending or
descending set `H` (`RCA₀.exists_increasing_enum`) is an ascending or descending function. -/
theorem ADS.adsFun [RCA₀ 𝔐] (h : ADS 𝔐) : ADSFun 𝔐 := by
  intro X hX hlo hinf
  obtain ⟨H, hH, hHinf, hHf, hcase⟩ := h X hX hlo hinf
  obtain ⟨f, hf, hmono, hfH⟩ := RCA₀.exists_increasing_enum hH hHinf
  refine ⟨f, hf, ?_⟩
  rcases hcase with hasc | hdesc
  · exact .inl fun n ↦ hasc _ (hfH n) _ (hfH _) (hmono (lt_add_one n))
  · exact .inr fun n ↦ hdesc _ (hfH n) _ (hfH _) (hmono (lt_add_one n))

namespace RCA₀

/-- **`ADS` and `ADSFun` are equivalent over `RCA₀`** ([HirschfeldtShore2007]; [Hirschfeldt2014],
Exercise 9.3 (b)). -/
theorem ads_iff_adsFun [RCA₀ 𝔐] : ADS 𝔐 ↔ ADSFun 𝔐 := ⟨ADS.adsFun, ADSFun.ads⟩

end RCA₀

/-- Over `RCA₀`, `ADS` implies `ADSFun`. -/
theorem ads_entails_adsFun :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADS 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADSFun 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.adsFun⟩

/-- Over `RCA₀`, `ADSFun` implies `ADS`. -/
theorem adsFun_entails_ads :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADSFun 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADS 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.ads⟩

/-! ## Semantic consequence -/

/-- Over `RCA₀`, `CAC` implies `ADS`. -/
theorem cac_entails_ads :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CAC 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADS 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.ads⟩

end ReverseMath
