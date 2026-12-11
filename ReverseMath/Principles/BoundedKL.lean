module

public import ReverseMath.Principles.TreePaths

/-!
# Bounded König's lemma

Bounded König's lemma: every infinite tree of finite sequences that is bounded by a function of the
model has a path. Over [`RCA₀`](##ReverseMath.RCA₀) it is equivalent to [`WKL`](##ReverseMath.WKL)
([Simpson2009], Lemma IV.1.4).

## Main definitions

* `IsBoundedBy T g`: every node `σ` of `T` has `σ i ≤ g i` for all `i < lh σ`.
* `BoundedKL`: bounded König's lemma holds in the model.

## Main results

* `RCA₀.boundedKL_iff_wkl`: over `RCA₀`, `BoundedKL ↔ WKL`.
* `wkl₀_iff_boundedKL`: `WKL₀` is `RCA₀` plus bounded König's lemma.

## Implementation notes

* `BoundedKL → WKL`: a binary tree is bounded by the constant function `1`, and
  [`WKLFun`](##ReverseMath.WKLFun) gives function paths.
* `WKL → BoundedKL`: the `g`-bounded tree `T` is coded by a binary tree. A binary sequence `τ`
  of length `n` codes a node `σ` of length `n` if, for all `i, j` with `⟪i, j⟫ < n`,
  `τ ⟪i, j⟫ = 1` iff `σ i = j`. The set of codes of nodes of `T` is a binary tree, in the model
  by `Δ⁰₁` comprehension (a node of length `n` lies below the bound `2 ^ ⟪n, b⟫` if `g i < b` for
  `i < n`), and it is infinite. A path `X` through it gives `f i = ` the least `j` with
  `⟪i, j⟫ ∈ X`, a path through `T`.

## See also

* [`Principles.WKL`](##ReverseMath.Principles.WKL): Weak König's lemma.
* [`Principles.KL`](##ReverseMath.Principles.KL): König's lemma for finitely branching trees.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

section Definitions

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `g` bounds the tree `T`: every node `σ` of `T` has entries `σ i ≤ g i`. -/
def IsBoundedBy (T : Set V) (g : V → V) : Prop := ∀ σ ∈ T, ∀ i < lh σ, znth σ i ≤ g i

end Definitions

/-- Bounded König's lemma holds in `𝔐`: every infinite tree of `𝔐` bounded by a function of `𝔐` has
a path that is a function of `𝔐` ([Simpson2009], Definition IV.1.3). -/
def BoundedKL (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ T ∈ 𝔐.sets, IsTree T → ∀ g ∈ 𝔐.funs, IsBoundedBy T g → IsInfinite T →
    ∃ f ∈ 𝔐.funs, IsFunPath T f

variable {𝔐 : Model.{u}}

/-! ### Bounds on sequences -/

section Bounds

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {T : Set V} {σ : V}

/-- A sequence of length at most `n` with entries below `b` is below `2 ^ ⟪n, b⟫`. -/
lemma lt_exp_pair_of_seq {n b : V} (hσ : Seq σ) (hn : lh σ ≤ n) (hb : ∀ i < lh σ, znth σ i < b) :
    σ < Exp.exp ⟪n, b⟫ := by
  refine lt_exp_iff.2 fun u hu ↦ ?_
  rw [← pair_unpair u] at hu ⊢
  obtain ⟨hi, hx⟩ := hσ.pair_mem_iff.1 hu
  exact pair_lt_pair (hi.trans_le hn) (hx ▸ hb _ hi)

end Bounds

namespace RCA₀

variable [RCA₀ 𝔐] {T : Set 𝔐.N} {g : 𝔐.N → 𝔐.N}

/-- In `RCA₀`, a function of the model is bounded on `[0, n)`. -/
lemma exists_forall_lt_apply (hg : g ∈ 𝔐.funs) (n : 𝔐.N) : ∃ b, ∀ i < n, g i < b := by
  have := Model.DefinableFn.of_mem_funs hg
  obtain ⟨b, hb⟩ := RCA₀.bounding (a := n) (R := fun x y ↦ y = g x) fun x _ ↦ ⟨_, rfl⟩
  exact ⟨b, fun i hi ↦ by obtain ⟨y, hy, rfl⟩ := hb i hi; exact hy⟩

/-- In `RCA₀`, an infinite tree bounded by a function of the model has nodes of every length. -/
lemma exists_le_lh_of_isBoundedBy (hT : IsTree T) (hg : g ∈ 𝔐.funs) (hb : IsBoundedBy T g)
    (hinf : IsInfinite T) (n : 𝔐.N) : ∃ s ∈ T, n ≤ lh s := by
  by_contra! hn
  obtain ⟨b, hbd⟩ := exists_forall_lt_apply hg n
  obtain ⟨s, hs, hlt⟩ := hinf (Exp.exp ⟪n, b⟫)
  exact lt_asymm hlt (lt_exp_pair_of_seq (hT.seq hs) (hn s hs).le fun i hi ↦
    (hb s hs i hi).trans_lt (hbd i (hi.trans (hn s hs))))

end RCA₀

/-! ### Coding a bounded tree by a binary tree -/

section CodeTree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {T : Set V} {σ τ τ' : V}

/-- The binary sequence `τ` codes the sequence `σ` of the same length: for `⟪i, j⟫ < lh τ`, the
entry `τ ⟪i, j⟫` is `1` iff `σ i = j`. -/
private def Codes (σ τ : V) : Prop :=
  lh τ = lh σ ∧ ∀ i < lh τ, ∀ j < lh τ, ⟪i, j⟫ < lh τ → (znth τ ⟪i, j⟫ = 1 ↔ znth σ i = j)

/-- The binary codes of the nodes of `T`. -/
private def codeTree (T : Set V) : Set V := {τ | IsBinarySeq τ ∧ ∃ σ ∈ T, Codes σ τ}

private lemma Codes.iff {i j : V} (h : Codes σ τ) (hk : ⟪i, j⟫ < lh τ) :
    znth τ ⟪i, j⟫ = 1 ↔ znth σ i = j :=
  h.2 i ((le_pair_left i j).trans_lt hk) j ((le_pair_right i j).trans_lt hk) hk

/-- An initial segment of a code codes the initial segment of the same length. -/
private lemma Codes.restr (hσ : Seq σ) (hτ : Seq τ) (hτ' : Seq τ') (h : Codes σ τ)
    (hsub : τ' ⊆ τ) : Codes (σ ↾ under (lh τ')) τ' := by
  obtain ⟨hl, hz⟩ := (hτ'.subset_iff hτ).1 hsub
  have hl' : lh τ' ≤ lh σ := h.1 ▸ hl
  refine ⟨(hσ.restr_lh hl').symm, fun i hi j _ hk ↦ ?_⟩
  rw [hσ.znth_restr hl' hi, hz _ hk]
  exact h.iff (hk.trans_le hl)

/-- The codes of the nodes of a tree form a binary tree. -/
private lemma isBinaryTree_codeTree (hT : IsTree T) : IsBinaryTree (codeTree T) := by
  refine ⟨⟨fun τ hτ ↦ hτ.1.1, fun τ ⟨hb, σ, hσ, hc⟩ τ' hτ' hsub ↦ ?_⟩, fun τ hτ ↦ hτ.1⟩
  obtain ⟨hl, hz⟩ := (hτ'.subset_iff hb.1).1 hsub
  have hσs := hT.seq hσ
  refine ⟨⟨hτ', fun i hi ↦ ?_⟩, σ ↾ under (lh τ'),
    hT.mem_of_subset hσ (hσs.restr (hc.1 ▸ hl)) (restr_subset_self _ _),
    hc.restr hσs hb.1 hτ' hsub⟩
  rw [hz i hi]
  exact hb.2 i (hi.trans_le hl)

end CodeTree

namespace RCA₀

variable [RCA₀ 𝔐] {T : Set 𝔐.N} {g : 𝔐.N → 𝔐.N}

open Classical in
/-- In `RCA₀`, every sequence `σ` has a binary code: `τ k = 1` iff `k = ⟪i, σ i⟫` for some
`i < lh σ`. -/
private lemma exists_codes (σ : 𝔐.N) : ∃ τ, IsBinarySeq τ ∧ Codes σ τ := by
  let w (k : 𝔐.N) : 𝔐.N := if ∃ i < lh σ, k = ⟪i, znth σ i⟫ then 1 else 0
  have hR : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 2 → 𝔐.N ↦
      ((∃ i < lh σ, v 1 = ⟪i, znth σ i⟫) ∧ v 0 = 1) ∨
        ((∀ i < lh σ, v 1 ≠ ⟪i, znth σ i⟫) ∧ v 0 = 0) := by
    rm_definability
  have hw (k y : 𝔐.N) : y = w k ↔ ((∃ i < lh σ, k = ⟪i, znth σ i⟫) ∧ y = 1) ∨
      ((∀ i < lh σ, k ≠ ⟪i, znth σ i⟫) ∧ y = 0) := by
    by_cases h : ∃ i < lh σ, k = ⟪i, znth σ i⟫
    · rw [show w k = 1 from ite_eq_left h]
      exact ⟨fun e ↦ .inl ⟨h, e⟩, fun
        | .inl ⟨_, e⟩ => e
        | .inr ⟨h₂, _⟩ => let ⟨i, hi, hk⟩ := h; absurd hk (h₂ i hi)⟩
    · rw [show w k = 0 from ite_eq_right h]
      exact ⟨fun e ↦ .inr ⟨fun i hi hk ↦ h ⟨i, hi, hk⟩, e⟩, fun
        | .inl ⟨h₁, _⟩ => absurd h₁ h
        | .inr ⟨_, e⟩ => e⟩
  obtain ⟨τ, hτ, hl, hz⟩ := RCA₀.exists_seq (f := w) (lh σ)
    (hR.of_iff fun v ↦ (hw _ _).symm)
  refine ⟨τ, ⟨hτ, fun k hk ↦ ?_⟩, hl, fun i hi j _ hk ↦ ?_⟩
  · rw [hz k (hl ▸ hk)]
    simp only [w]
    split_ifs <;> simp
  · rw [hz _ (hl ▸ hk)]
    simp only [w]
    constructor
    · intro h
      by_contra hne
      have : ¬∃ i' < lh σ, ⟪i, j⟫ = ⟪i', znth σ i'⟫ := by
        rintro ⟨i', -, h'⟩
        rw [pair_ext_iff] at h'
        exact hne (h'.1 ▸ h'.2.symm)
      rw [ite_eq_right this] at h
      exact zero_ne_one h
    · intro h
      simp [hl ▸ hi, h]

/-- In `RCA₀`, the codes of the nodes of a bounded tree form a set of the model: by `Σ⁰₁`
comprehension they are those `τ` with a node `σ ∈ T` that `τ` codes, and by `Π⁰₁` those for which
every `b` bounding `g` below `lh τ` has such a `σ` below `2 ^ ⟪lh τ, b⟫`. -/
private lemma codeTree_mem (hTs : T ∈ 𝔐.sets) (hT : IsTree T) (hg : g ∈ 𝔐.funs)
    (hb : IsBoundedBy T g) : codeTree T ∈ 𝔐.sets := by
  have hσ : 𝔐.DefinablePred (𝚺⁰ 1) fun τ ↦ IsBinarySeq τ ∧ ∃ σ, σ ∈ T ∧ Codes σ τ := by
    unfold IsBinarySeq Codes
    rm_definability
  have hπ : 𝔐.DefinablePred (𝚷⁰ 1) fun τ ↦ IsBinarySeq τ ∧ ∀ b, (∀ i < lh τ, g i < b) →
      ∃ σ < Exp.exp ⟪lh τ, b⟫, σ ∈ T ∧ Codes σ τ := by
    unfold IsBinarySeq Codes
    rm_definability
  have hiff (τ : 𝔐.N) : τ ∈ codeTree T ↔ IsBinarySeq τ ∧ ∀ b, (∀ i < lh τ, g i < b) →
      ∃ σ < Exp.exp ⟪lh τ, b⟫, σ ∈ T ∧ Codes σ τ := by
    refine and_congr_right fun hτ ↦ ⟨fun ⟨σ, hσT, hc⟩ b hbd ↦ ⟨σ, ?_, hσT, hc⟩, fun h ↦ ?_⟩
    · exact lt_exp_pair_of_seq (hT.seq hσT) hc.1.ge fun i hi ↦
        (hb σ hσT i hi).trans_lt (hbd i (hc.1 ▸ hi))
    · obtain ⟨b, hbd⟩ := exists_forall_lt_apply hg (lh τ)
      obtain ⟨σ, -, hσT, hc⟩ := h b hbd
      exact ⟨σ, hσT, hc⟩
  exact RCA₀.setOf_mem (P := fun τ ↦ τ ∈ codeTree T) hσ (hπ.of_iff fun v ↦ (hiff _).symm)

/-- In `RCA₀`, the binary tree of codes of an infinite bounded tree has nodes of every length. -/
private lemma exists_lh_codeTree (hT : IsTree T) (hg : g ∈ 𝔐.funs) (hb : IsBoundedBy T g)
    (hinf : IsInfinite T) (n : 𝔐.N) : ∃ τ ∈ codeTree T, lh τ = n := by
  obtain ⟨s, hs, hn⟩ := exists_le_lh_of_isBoundedBy hT hg hb hinf n
  have hsr := (hT.seq hs).restr hn
  obtain ⟨τ, hτ, hc⟩ := exists_codes (s ↾ under n)
  exact ⟨τ, ⟨hτ, _, hT.mem_of_subset hs hsr (restr_subset_self _ _), hc⟩,
    hc.1.trans ((hT.seq hs).restr_lh hn)⟩

/-- A path `X` through the codes of the nodes of `T` determines, for each `i`, a `j` with
`⟪i, j⟫ ∈ X`: the entry `σ i` of a node `σ` coded by the initial segment of length `⟪i, g i⟫ + 1`
of `X`. -/
private lemma exists_pair_mem (hb : IsBoundedBy T g) {X : Set 𝔐.N}
    (hp : IsPath (codeTree T) X) (i : 𝔐.N) : ∃ j, ⟪i, j⟫ ∈ X := by
  obtain ⟨τ, ⟨-, σ, hσ, hc⟩, hl, hX⟩ := hp.exists_agreesWith (⟪i, g i⟫ + 1)
  have hik : ⟪i, g i⟫ < lh τ := hl ▸ lt_add_one _
  have hi : i < lh σ := hc.1 ▸ (le_pair_left i _).trans_lt hik
  have hj : ⟪i, znth σ i⟫ < lh τ :=
    (pair_le_pair_right i (hb σ hσ i hi)).trans_lt hik
  exact ⟨znth σ i, (hX _ hj).1 ((hc.iff hj).2 rfl)⟩

/-- In `RCA₀`, `f i`, the least `j` with `⟪i, j⟫ ∈ X`, is a path through `T` when `X` is a
path through the codes of the nodes of `T`: an initial segment of `X` long enough to contain
all `⟪i, f i⟫` for `i < n` codes a node that starts with `f 0, …, f (n - 1)`. -/
private lemma exists_isFunPath_of_isPath_codeTree (hT : IsTree T) (hb : IsBoundedBy T g)
    {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hp : IsPath (codeTree T) X) :
    ∃ f ∈ 𝔐.funs, IsFunPath T f := by
  have hex (i : 𝔐.N) : ∃ j, ⟪i, j⟫ ∈ X ∧ ∀ y < j, ⟪i, y⟫ ∉ X :=
    RCA₀.least_number (P := fun j ↦ ⟪i, j⟫ ∈ X) (exists_pair_mem hb hp i).choose_spec
  choose f hfX hfmin using hex
  have hf : f ∈ 𝔐.funs :=
    RCA₀.fun_mem (RCA₀.definableFn_of_least (P := fun i j ↦ ⟪i, j⟫ ∈ X) hfX hfmin)
  refine ⟨f, hf, fun n ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_forall_lt_apply (g := fun i ↦ ⟪i, f i⟫) RCA₀.fun_mem n
  obtain ⟨τ, ⟨-, σ, hσ, hcd⟩, hl, hXτ⟩ := hp.exists_agreesWith (c + n)
  have hσl : lh σ = c + n := hcd.1.symm.trans hl
  have hnl : n ≤ lh σ := hσl ▸ le_add_self
  have hent (i : 𝔐.N) (hi : i < n) : znth σ i = f i := by
    have hk : ⟪i, f i⟫ < lh τ := hl ▸ (hc i hi).trans_le le_self_add
    exact (hcd.iff hk).1 ((hXτ _ hk).2 (hfX i))
  have hsr := (hT.seq hσ).restr hnl
  refine ⟨σ ↾ under n, hT.mem_of_subset hσ hsr (restr_subset_self _ _),
    (hT.seq hσ).restr_lh hnl, fun i hi ↦ ?_⟩
  rw [(hT.seq hσ).znth_restr hnl hi, hent i hi]

end RCA₀

/-- **Weak König's lemma gives bounded König's lemma** ([Simpson2009], Lemma IV.1.4). Over `RCA₀`,
the codes of the nodes of a bounded tree form an infinite binary tree, and a path through it gives a
path through the tree. -/
theorem RCA₀.boundedKL_of_wkl [RCA₀ 𝔐] (h : WKL 𝔐) : BoundedKL 𝔐 := by
  intro T hTs hT g hg hb hinf
  have hBT := isBinaryTree_codeTree hT
  obtain ⟨X, hX, hp⟩ := h _ (codeTree_mem hTs hT hg hb) hBT
    (hBT.isInfinite_iff.2 (exists_lh_codeTree hT hg hb hinf))
  exact exists_isFunPath_of_isPath_codeTree hT hb hX hp

/-- **Bounded König's lemma gives Weak König's lemma**: a binary tree is bounded by the constant
function `1`. -/
theorem RCA₀.wkl_of_boundedKL [RCA₀ 𝔐] (h : BoundedKL 𝔐) : WKL 𝔐 := by
  refine RCA₀.wkl_iff_wklFun.2 fun T hTs hT hinf ↦ ?_
  exact h T hTs hT.1 (fun _ ↦ 1) RCA₀.fun_mem
    (fun σ hσ i hi ↦ ((hT.isBinarySeq hσ).2 i hi).elim (fun h ↦ h ▸ zero_le) le_of_eq) hinf

/-- **Bounded König's lemma is equivalent to Weak König's lemma** over `RCA₀` ([Simpson2009], Lemma
IV.1.4). -/
theorem RCA₀.boundedKL_iff_wkl [RCA₀ 𝔐] : BoundedKL 𝔐 ↔ WKL 𝔐 :=
  ⟨wkl_of_boundedKL, boundedKL_of_wkl⟩

/-- `WKL₀` is `RCA₀` plus bounded König's lemma ([Simpson2009], Lemma IV.1.4). -/
theorem wkl₀_iff_boundedKL (𝔐 : Model.{u}) : WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, BoundedKL 𝔐 := by
  rw [wkl₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.boundedKL_iff_wkl.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.boundedKL_iff_wkl.1 h⟩⟩

end ReverseMath
