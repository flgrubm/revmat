module

public import ReverseMath.OmegaModel.Arith
public import ReverseMath.Principles.Choice

/-!
# `ARITH` does not satisfy arithmetical choice

`ARITH`, the ω-model of the arithmetical sets, fails `Σ¹₀` choice (arithmetical choice) and hence
`Σ¹ₖ` choice for every `k`. Hence `ACA₀` proves no `Σ¹ₖ-AC₀`. In [Simpson2009] this follows from
Corollary VIII.4.17: the minimum ω-model of `Σ¹₁-AC₀` consists of the hyperarithmetical sets. The
proof here is direct and needs no hyperarithmetical theory.

## Main definitions

* `Model.IsFinHierarchy`: `H` is the hierarchy of `Model.satOp` along the finite ordering
  `{i | i < n}`.

## Main results

* `Model.exists_isFinHierarchy`: in an ω-model of `ACA₀`, the finite hierarchies exist.
* `Model.exists_not_arithSets_of_sigma1AC`: an ω-model of `ACA₀` that satisfies arithmetical
  choice has a non-arithmetical set.
* `Model.not_sigma1AC_arith`: `¬Sigma1AC ARITH 0`.
* `Model.not_sigma1AC₀_arith`: `ARITH` is not a model of `Σ¹ₖ-AC₀`, for every `k`.
* `not_aca₀_entails_sigma1AC₀`: `¬(ACA₀ ⊨ₛ Sigma1AC₀ k)`
  ([`Entails`](##ReverseMath.Entails)).

## Implementation notes

For each `n`, the hierarchy of `satOp` along `{i | i < n}` exists in every ω-model of `ACA₀`: it is
obtained from the one for `n - 1` by one application of the arithmetical operator `satOp`. That
`H` is such a hierarchy is arithmetical in `H` and `n`, so arithmetical choice yields one set `Y`
whose column `n` is such a hierarchy for each `n`. Two finite hierarchies agree on their common
columns, so the diagonal `{⟪j, m⟫ | ⟪j + 1, ⟪j, m⟫⟫ ∈ Y}`, which is arithmetical in `Y`, is the
hierarchy of `satOp` along `(ℕ, ≤)`. That hierarchy is not arithmetical
([`Model.not_definable_of_isHierarchy_sat`](##ReverseMath.Model.not_definable_of_isHierarchy_sat)),
a contradiction.

## See also

* [`OmegaModel.Arith`](##ReverseMath.OmegaModel.Arith): `ARITH` and the diagonal argument.
* [`Principles.Choice`](##ReverseMath.Principles.Choice): the choice schemes.

## References

* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
  FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Model

section Finite

variable {𝔐 : Model.{0}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `H` is the hierarchy of `satOp` along the finite ordering `{i | i < n}`: its column `j` is
`{m | satOp Hʲ m}` for `j < n` and empty otherwise, where `Hʲ` is the part of `H` below `j`. -/
def IsFinHierarchy (n : 𝔐.N) (H : Set 𝔐.N) : Prop :=
  ∀ j m, ⟪j, m⟫ ∈ H ↔ j < n ∧ satOp (colsLT H j) m

/-- The condition `IsFinHierarchy n H` is arithmetical in `n` and `H`. -/
private lemma udefinable_isFinHierarchy :
    𝔐.UDefinablePred .arith fun (H : Set 𝔐.N) n ↦ IsFinHierarchy n H := by
  have := satOp_udefinable (𝔐 := 𝔐)
  unfold IsFinHierarchy colsLT
  rm_definability

end Finite

variable {𝓢 : Set (Set ℕ)}

/-- The order of `omega 𝓢` is that of `ℕ` (a type-changing restatement, for `.1`). -/
@[nolint synTaut] private lemma omega_lt_iff {a b : ℕ} : (a : (omega 𝓢).N) < b ↔ a < b := Iff.rfl

/-- Two finite hierarchies agree on the columns below both lengths. -/
private lemma IsFinHierarchy.mem_iff {a b : ℕ} {H H' : Set ℕ}
    (h : IsFinHierarchy (𝔐 := omega 𝓢) a H) (h' : IsFinHierarchy (𝔐 := omega 𝓢) b H')
    {j : ℕ} (ha : j < a) (hb : j < b) (m : ℕ) : ⟪j, m⟫ ∈ H ↔ ⟪j, m⟫ ∈ H' := by
  induction j using Nat.strong_induction_on generalizing m with
  | _ j ih =>
    have hc : colsLT (𝔐 := omega 𝓢) H j = colsLT H' j := by
      ext p
      rw [← pair_unpair p, pair_mem_colsLT, pair_mem_colsLT]
      exact and_congr_right fun hij ↦ ih _ hij (hij.trans ha) (hij.trans hb) _
    rw [h, h', hc]
    simp [ha, hb]

/-- Adjoining the column `c` (the `satOp` of `H`) to `H` does not change the columns of `H`
below `j ≤ c`. -/
private lemma colsLT_insertCol {H : Set ℕ} {c j : ℕ} (hj : j ≤ c) :
    colsLT (𝔐 := omega 𝓢) {p | p ∈ H ∨ (π₁ p = c ∧ satOp (𝔐 := omega 𝓢) H (π₂ p))} j =
      colsLT H j := by
  ext p
  rw [← pair_unpair p, pair_mem_colsLT, pair_mem_colsLT]
  refine and_congr_right fun hij ↦ ?_
  have : π₁ p ≠ c := by
    have := omega_lt_iff.1 hij
    exact (show (π₁ p : ℕ) ≠ c by omega)
  simp [this]

/-- If `H` has no entries in columns `i ≥ n`, its columns below `n` are all of `H`. -/
private lemma colsLT_eq_self {H : Set ℕ} {n : ℕ} (hH : ∀ i k : ℕ, n ≤ i → ⟪i, k⟫ ∉ H) :
    colsLT (𝔐 := omega 𝓢) H n = H := by
  ext p
  rw [← pair_unpair p, pair_mem_colsLT]
  refine ⟨fun h ↦ h.2, fun hp ↦ ⟨?_, hp⟩⟩
  by_contra hge
  exact hH _ _ (not_lt.1 hge) hp

/-- In an ω-model of `ACA₀`, the hierarchy of `satOp` along `{i | i < n}` exists, for every `n`.

Proof: induction on `n`. Given the hierarchy `H` for `n`, adjoin the column `n`, the `satOp` of
`H` (arithmetical comprehension). Its columns below `n` are those of `H`, and its column `n` is
`satOp (colsLT _ n)` with `colsLT _ n = H`. -/
lemma exists_isFinHierarchy [ACA₀ (omega 𝓢)] (n : ℕ) :
    ∃ H ∈ 𝓢, IsFinHierarchy (𝔐 := omega 𝓢) n H := by
  have hΘ := satOp_udefinable (𝔐 := omega 𝓢)
  induction n with
  | zero =>
    refine ⟨∅, ?_, fun j m ↦ ?_⟩
    · have := ACA₀.setOf_mem (𝔐 := omega 𝓢) (P := fun _ ↦ False)
      simpa using this
    · simp
  | succ n ih =>
    obtain ⟨H, hH, h⟩ := ih
    have hH' : H ∈ (omega 𝓢).sets := hH
    have key : ∀ c : (omega 𝓢).N,
        {p | p ∈ H ∨ (π₁ p = c ∧ satOp (𝔐 := omega 𝓢) H (π₂ p))} ∈ 𝓢 := fun c ↦
      ACA₀.setOf_mem (𝔐 := omega 𝓢) (P := fun p ↦ p ∈ H ∨ (π₁ p = c ∧ satOp H (π₂ p)))
    refine ⟨_, key n, fun j m ↦ ?_⟩
    have hHj {i k : ℕ} (hk : n ≤ i) : ⟪i, k⟫ ∉ H := fun hm ↦ by
      have := omega_lt_iff.1 ((h i k).1 hm).1
      omega
    rcases lt_trichotomy (α := ℕ) j n with hj | rfl | hj
    · rw [Set.mem_ofPred_eq, pi₁_pair, colsLT_insertCol hj.le, h]
      simp [hj.ne, hj, hj.trans (Nat.lt_succ_self n)]
    · rw [Set.mem_ofPred_eq, pi₁_pair, pi₂_pair, colsLT_insertCol le_rfl,
        colsLT_eq_self fun i k hik ↦ hHj hik]
      simp [hHj le_rfl]
    · have h1 : ⟪j, m⟫ ∉ {p | p ∈ H ∨ (π₁ p = n ∧ satOp (𝔐 := omega 𝓢) H (π₂ p))} := by
        simp [hHj hj.le, hj.ne']
      have h2 : ¬ j < n + 1 := fun h ↦ absurd (omega_lt_iff.1 h) (by omega)
      simp only [h1, h2, false_and]

/-! ## Arithmetical choice fails in `ARITH` -/

/-- **An ω-model of `ACA₀` with arithmetical choice has a non-arithmetical set.** Choice applied to
"`H` is the hierarchy of `satOp` along `{i | i < n}`" gives a set `Y` whose columns are finite
hierarchies. The set `{⟪j, m⟫ | ⟪j + 1, ⟪j, m⟫⟫ ∈ Y}` is then the hierarchy of `satOp` along `≤`,
which is not arithmetical. [Simpson2009], Corollary VIII.4.17, proves more: such a model contains
every hyperarithmetical set. -/
theorem exists_not_arithSets_of_sigma1AC {𝓢 : Set (Set ℕ)} [ACA₀ (omega 𝓢)]
    (h : Sigma1AC (omega 𝓢) 0) : ∃ Y ∈ 𝓢, Y ∉ arithSets ℕ := by
  obtain ⟨Y, hY, hYc⟩ := h (fun H n ↦ IsFinHierarchy n H)
    (Model.DefinableFamily.analHier_of_arith udefinable_isFinHierarchy) exists_isFinHierarchy
  have hY' : Y ∈ (omega 𝓢).sets := hY
  have key : ∀ k : (omega 𝓢).N, IsFinHierarchy (𝔐 := omega 𝓢) k (column Y k) := hYc
  have hW : {p | ⟪π₁ p + 1, p⟫ ∈ Y} ∈ 𝓢 :=
    ACA₀.setOf_mem (𝔐 := omega 𝓢) (P := fun p ↦ ⟪π₁ p + 1, p⟫ ∈ Y)
  have hmem (j m : ℕ) : ⟪j, m⟫ ∈ {p | ⟪π₁ p + 1, p⟫ ∈ Y} ↔ ⟪j, m⟫ ∈ column Y (j + 1) := by
    simp [column]
  have hH : IsHierarchy (𝔐 := omega 𝓢) satOp leSet {p | ⟪π₁ p + 1, p⟫ ∈ Y} := by
    intro j m
    have hbelow :
        colsBelow (OrdLT leSet) {p | ⟪π₁ p + 1, p⟫ ∈ Y} j = colsLT (column Y (j + 1)) j := by
      ext p
      rw [← pair_unpair p, pair_mem_colsBelow, pair_mem_colsLT, ordLT_leSet (𝔐 := omega 𝓢)]
      refine and_congr_right fun hij ↦ ?_
      rw [hmem]
      exact (key (π₁ p + 1)).mem_iff (key (j + 1)) (Nat.lt_succ_self _)
        (Nat.lt_succ_of_lt hij) _
    rw [hmem, key (j + 1) j m, hbelow]
    have hf : j ∈ field (𝔐 := omega 𝓢) leSet :=
      mem_field_leSet (𝔐 := omega 𝓢) j
    simp [hf]
  refine ⟨_, hW, fun ⟨t, hWt⟩ ↦ ?_⟩
  exact not_definable_of_isHierarchy_sat t hH
    (Bounding.HierarchySymbol.Definable.of_lt hWt (by simp))

/-- **`ARITH` does not satisfy arithmetical choice**: `Σ¹₀` choice fails in the ω-model of the
arithmetical sets. This also follows from [Simpson2009], Corollary VIII.4.17: the minimum ω-model of
`Σ¹₁` choice consists of the hyperarithmetical sets, a larger class. -/
theorem not_sigma1AC_arith : ¬Sigma1AC ARITH 0 := fun h ↦
  let ⟨_, hY, hYn⟩ := exists_not_arithSets_of_sigma1AC (𝓢 := arithSets ℕ) h
  hYn hY

/-- `ARITH` is not a model of `Σ¹ₖ-AC₀`, for every `k`: `Σ¹ₖ` choice implies arithmetical
choice. -/
theorem not_sigma1AC₀_arith (k : ℕ) : ¬Sigma1AC₀ k ARITH := fun h ↦
  not_sigma1AC_arith (h.sigma1_ac.mono (Nat.zero_le k))

end Model

/-- **`ACA₀` proves no `Σ¹ₖ-AC₀`**: for every `k`, some model of `ACA₀` fails `Σ¹ₖ` choice. -/
theorem not_aca₀_entails_sigma1AC₀ (k : ℕ) : ¬(ACA₀ ⊨ₛ Sigma1AC₀ k) :=
  not_entails_of_model Model.ARITH inferInstance (Model.not_sigma1AC₀_arith k)

end ReverseMath
