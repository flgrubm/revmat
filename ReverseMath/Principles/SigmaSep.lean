module

public import ReverseMath.Principles.WKL
public import ReverseMath.RCA0.NormalForm

/-!
# `Σ⁰₁` separation

`Σ⁰₁` separation: for disjoint `Σ⁰₁` predicates `P` and `Q`, some set contains every `n` with
`P n` and no `n` with `Q n`. Simpson's Lemma IV.4.4 shows that over `RCA₀` it is equivalent to
weak König's lemma.

* `WKL → Σ⁰₁-Sep`. Write `P n ↔ ∃ m, θ n m` and `Q n ↔ ∃ m, θ' n m` with `θ`, `θ'` bounded (the
  normal form). The binary sequences `σ` with `σ n = 1` whenever `θ n m`, and `σ n = 0` whenever
  `θ' n m`, for `n, m < lh σ`, form an infinite binary tree, and any path separates `P` from `Q`.
* `Σ⁰₁-Sep → WKL`. Fix an infinite binary tree `T`. Say `σ` dies at `n` if no extension of `σ` of
  length `n` is in `T`. Let `A` be the nodes `σ` at which `σ ⁀' 1` dies before `σ ⁀' 0`, and `B`
  the reverse. These are disjoint `Σ⁰₁` sets. Separate them by `X`, and follow `0` at nodes in
  `X` and `1` elsewhere. This path never steps onto a dying node.

## Main definitions and results

* `Sigma01Sep 𝔐`: `Σ⁰₁` separation holds in `𝔐`.
* `WKL₀.sigma01Sep`, `RCA₀.wkl_of_sigma01Sep`, `RCA₀.wkl_iff_sigma01Sep`.
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- `Σ⁰₁` separation holds in `𝔐`: disjoint `Σ⁰₁` predicates (with parameters) are separated by a
set of `𝔐`. -/
def Sigma01Sep (𝔐 : Model.{u}) : Prop :=
  ∀ P Q : 𝔐.N → Prop, 𝔐.DefinablePred (𝚺⁰ 1) P → 𝔐.DefinablePred (𝚺⁰ 1) Q →
    (∀ n, P n → ¬Q n) → ∃ X ∈ 𝔐.sets, (∀ n, P n → n ∈ X) ∧ ∀ n, Q n → n ∉ X

/-! ### Sequences and binary trees -/

section Trees

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {T : Set V} {s t : V}

private lemma lh_le_of_subset (hs : Seq s) (ht : Seq t) (h : s ⊆ t) : lh s ≤ lh t :=
  not_lt.1 fun hlt ↦ _root_.lt_irrefl _ (ht.lt_lh_of_mem (h (hs.znth hlt)))

private lemma znth_eq_of_subset (hs : Seq s) (ht : Seq t) (h : s ⊆ t) {i : V} (hi : i < lh s) :
    znth t i = znth s i :=
  ht.znth_eq_of_mem (h (hs.znth hi))

private lemma znth_seqCons_of_lt (hs : Seq s) {x i : V} (hi : i < lh s) :
    znth (s ⁀' x) i = znth s i :=
  znth_eq_of_subset hs (hs.seqCons x) (Seq.subset_seqCons s x) hi

private lemma znth_seqCons_lh (hs : Seq s) (x : V) : znth (s ⁀' x) (lh s) = x :=
  (hs.seqCons x).znth_eq_of_mem (Seq.mem_seqCons s x)

/-- Binary sequences of length at most `n` are bounded. -/
private lemma lt_exp_of_isBinarySeq (hs : IsBinarySeq s) {n : V} (hn : lh s ≤ n) :
    s < Exp.exp ⟪n, 1⟫ := by
  refine lt_exp_iff.2 fun u hu ↦ ?_
  rw [← pair_unpair u] at hu ⊢
  have hi := hs.1.lt_lh_of_mem hu
  have hx := hs.1.znth_eq_of_mem hu
  calc ⟪π₁ u, π₂ u⟫ ≤ ⟪π₁ u, 1⟫ :=
        pair_le_pair_right _ (by rcases hs.2 _ hi with h | h <;> simp [← hx, h])
    _ < ⟪n, 1⟫ := pair_lt_pair_left (lt_of_lt_of_le hi hn) 1

/-! #### The tree of the forward direction -/

/-- The tree separating the first coordinates of `A` from those of `B`: the binary sequences
`s` with `s n = 1` whenever `⟪n, m⟫ ∈ A` and `s n = 0` whenever `⟪n, m⟫ ∈ B`, for
`n, m < lh s`. -/
private def sepTree (A B : Set V) : Set V :=
  {s | Seq s ∧ (∀ i < lh s, znth s i = 0 ∨ znth s i = 1) ∧
    ∀ n < lh s, ∀ m < lh s, (⟪n, m⟫ ∈ A → znth s n = 1) ∧ (⟪n, m⟫ ∈ B → znth s n = 0)}

private lemma isBinaryTree_sepTree (A B : Set V) : IsBinaryTree (sepTree A B) := by
  refine ⟨fun s hs ↦ ⟨hs.1, hs.2.1⟩, fun s ⟨hs, hb, hAB⟩ t ht hts ↦ ?_⟩
  have hl := lh_le_of_subset ht hs hts
  have hz := fun i (hi : i < lh t) ↦ znth_eq_of_subset ht hs hts hi
  refine ⟨ht, fun i hi ↦ hz i hi ▸ hb i (lt_of_lt_of_le hi hl), fun n hn m hm ↦ ?_⟩
  rw [← hz n hn]
  exact hAB n (lt_of_lt_of_le hn hl) m (lt_of_lt_of_le hm hl)

/-! #### Extensions of nodes, for the reversal -/

/-- `s` has an extension in `T` of length `n`. -/
private def HasExt (T : Set V) (s n : V) : Prop := ∃ t ∈ T, s ⊆ t ∧ lh t = n

/-- In a binary tree, the extensions of length `n` are bounded. -/
private lemma hasExt_iff (hT : IsBinaryTree T) {n : V} :
    HasExt T s n ↔ ∃ t < Exp.exp ⟪n, 1⟫, t ∈ T ∧ s ⊆ t ∧ lh t = n :=
  ⟨fun ⟨t, ht, hst, hl⟩ ↦ ⟨t, lt_exp_of_isBinarySeq (hT.isBinarySeq ht) hl.le, ht, hst, hl⟩,
    fun ⟨t, _, ht, hst, hl⟩ ↦ ⟨t, ht, hst, hl⟩⟩

private lemma HasExt.lh_le (hT : IsBinaryTree T) (hs : Seq s) {n : V} (h : HasExt T s n) :
    lh s ≤ n := by
  obtain ⟨t, ht, hst, rfl⟩ := h
  exact lh_le_of_subset hs (hT.seq ht) hst

/-- A node with an extension of length `n` has extensions of every length between its own and
`n`. -/
private lemma HasExt.mono (hT : IsBinaryTree T) (hs : Seq s) {n m : V} (h : HasExt T s n)
    (hm : lh s ≤ m) (hmn : m ≤ n) : HasExt T s m := by
  obtain ⟨t, ht, hst, rfl⟩ := h
  have htseq := hT.seq ht
  refine ⟨t ↾ under m, hT.mem_of_subset ht (htseq.restr hmn) (restr_subset_self _ _),
    subset_pair fun i x hix ↦ ?_, htseq.restr_lh hmn⟩
  exact pair_mem_restr_iff.2
    ⟨hst hix, mem_under_iff.2 (lt_of_lt_of_le (hs.lt_lh_of_mem hix) hm)⟩

/-- An extension of `s` longer than `s` extends one of its children. -/
private lemma HasExt.seqCons (hT : IsBinaryTree T) {n : V} (h : HasExt T s n) (hn : lh s < n) :
    HasExt T (s ⁀' 0) n ∨ HasExt T (s ⁀' 1) n := by
  obtain ⟨t, ht, hst, rfl⟩ := h
  have hsub : s ⁀' znth t (lh s) ⊆ t := subset_pair fun i x hix ↦ by
    rcases mem_seqCons_iff.1 hix with ⟨rfl, rfl⟩ | hix
    · exact (hT.seq ht).znth hn
    · exact hst hix
  rcases (hT.isBinarySeq ht).2 _ hn with hb | hb <;> rw [hb] at hsub
  · exact .inl ⟨t, ht, hsub, rfl⟩
  · exact .inr ⟨t, ht, hsub, rfl⟩

/-- In an infinite binary tree, the root has extensions of every length. -/
private lemma hasExt_empty (hT : IsBinaryTree T) (hinf : IsInfinite T) (n : V) :
    HasExt T ∅ n := by
  obtain ⟨t, ht, hn⟩ := hT.exists_le_lh hinf n
  exact HasExt.mono hT seq_empty ⟨t, ht, empty_subset t, rfl⟩ (by simp) hn

/-- The child `s ⁀' c` of `s` dies before its sibling `s ⁀' b`: at some length, `s ⁀' b` has an
extension in `T` and `s ⁀' c` has none. -/
private def DiesBefore (T : Set V) (s c b : V) : Prop :=
  ∃ m, HasExt T (s ⁀' b) m ∧ ¬HasExt T (s ⁀' c) m

/-- Of two children of a node, at most one dies before the other. -/
private lemma DiesBefore.not_diesBefore (hT : IsBinaryTree T) (hs : Seq s) {b c : V}
    (h : DiesBefore T s c b) : ¬DiesBefore T s b c := by
  rintro ⟨m', h₃, h₄⟩
  obtain ⟨m, h₁, h₂⟩ := h
  have hl : lh (s ⁀' b) = lh (s ⁀' c) := by rw [hs.lh_seqCons, hs.lh_seqCons]
  rcases le_total m m' with hmm | hmm
  · exact h₂ (h₃.mono hT (hs.seqCons c) (hl ▸ h₁.lh_le hT (hs.seqCons b)) hmm)
  · exact h₄ (h₁.mono hT (hs.seqCons b) (hl ▸ h₃.lh_le hT (hs.seqCons c)) hmm)

end Trees

variable {𝔐 : Model.{u}}

/-! ### `WKL₀` proves `Σ⁰₁` separation -/

section Forward

variable [RCA₀ 𝔐]

/-- A bounded relation, coded as a set of pairs. -/
private lemma exists_pairSet {θ : 𝔐.N → 𝔐.N → Prop} (hθ : 𝔐.DefinableRel (𝚺⁰ 0) θ) :
    ∃ A ∈ 𝔐.sets, ∀ n m, ⟪n, m⟫ ∈ A ↔ θ n m := by
  have h (Γ) : 𝔐.DefinablePred (.arithHier Γ 1) fun p ↦ θ (π₁ p) (π₂ p) :=
    Model.Definable.compFn (R := fun w : Fin 2 → 𝔐.N ↦ θ (w 0) (w 1)) Nat.one_pos
      (Model.Definable.arithHier_zero hθ) (t := ![fun v ↦ π₁ (v 0), fun v ↦ π₂ (v 0)])
      fun | 0 => .pi₁ (.var 0) | 1 => .pi₂ (.var 0)
  exact ⟨_, RCA₀.setOf_mem (h 𝚺) (h 𝚷), fun n m ↦ by simp⟩

/-- `sepTree A B` is `Δ⁰₁` in `A` and `B`. -/
private lemma sepTree_mem {A B : Set 𝔐.N} (hA : A ∈ 𝔐.sets) (hB : B ∈ 𝔐.sets) :
    sepTree A B ∈ 𝔐.sets :=
  RCA₀.setOf_mem

/-- `sepTree A B` has elements of every length, if no `n` has `⟪n, m⟫ ∈ A` and `⟪n, m'⟫ ∈ B`. -/
private lemma exists_mem_sepTree {A B : Set 𝔐.N} (hA : A ∈ 𝔐.sets)
    (hAB : ∀ n m m', ⟪n, m⟫ ∈ A → ⟪n, m'⟫ ∉ B) (l : 𝔐.N) :
    ∃ s ∈ sepTree A B, lh s = l := by
  classical
  obtain ⟨s, hs, rfl, hz⟩ :=
    RCA₀.exists_seq (f := fun i ↦ if ∃ m < l, ⟪i, m⟫ ∈ A then 1 else 0) l
  refine ⟨s, ⟨hs, fun i hi ↦ ?_, fun n hn m hm ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩, rfl⟩
  · rw [hz i hi]
    split_ifs <;> simp
  · rw [hz n hn]
    exact ite_eq_left ⟨m, hm, h⟩
  · rw [hz n hn]
    exact ite_eq_right fun ⟨m', _, h'⟩ ↦ hAB n m' m h' h

end Forward

/-- `WKL₀` proves `Σ⁰₁` separation. -/
theorem WKL₀.sigma01Sep [WKL₀ 𝔐] : Sigma01Sep 𝔐 := by
  intro P Q hP hQ hPQ
  obtain ⟨θ, hθ, hPθ⟩ := RCA₀.sigma01_normalForm₁ hP
  obtain ⟨θ', hθ', hQθ'⟩ := RCA₀.sigma01_normalForm₁ hQ
  obtain ⟨A, hA, hmemA⟩ := exists_pairSet hθ
  obtain ⟨B, hB, hmemB⟩ := exists_pairSet hθ'
  have hAB : ∀ n m m', ⟪n, m⟫ ∈ A → ⟪n, m'⟫ ∉ B := fun n m m' h h' ↦
    hPQ n ((hPθ n).2 ⟨m, (hmemA n m).1 h⟩) ((hQθ' n).2 ⟨m', (hmemB n m').1 h'⟩)
  have hinf : IsInfinite (sepTree A B) := fun n ↦ by
    obtain ⟨s, hs, hl⟩ := exists_mem_sepTree hA hAB (2 * n + 1)
    have h2 : 2 * n < 2 * s := (lt_add_one _).trans_le (hl ▸ lh_bound s)
    exact ⟨s, hs, lt_of_mul_lt_mul_of_nonneg_left h2 (by simp)⟩
  obtain ⟨X, hX, hpath⟩ :=
    WKL₀.wkl _ (sepTree_mem hA hB) (isBinaryTree_sepTree A B) hinf
  -- Along the path, the first `n + m + 1` entries decide `n` correctly when `m` witnesses it.
  have key (n m : 𝔐.N) : ∃ s ∈ sepTree A B, n < lh s ∧ m < lh s ∧ (znth s n = 1 ↔ n ∈ X) := by
    obtain ⟨s, hs, hl, hsX⟩ := hpath (n + m + 1)
    have hn : n < n + m + 1 := le_self_add.trans_lt (lt_add_one _)
    exact ⟨s, hs, hl ▸ hn, hl ▸ le_add_self.trans_lt (lt_add_one _), hsX n hn⟩
  refine ⟨X, hX, fun n hn ↦ ?_, fun n hn hnX ↦ ?_⟩
  · obtain ⟨m, hm⟩ := (hPθ n).1 hn
    obtain ⟨s, hs, hns, hms, hsX⟩ := key n m
    exact hsX.1 ((hs.2.2 n hns m hms).1 ((hmemA n m).2 hm))
  · obtain ⟨m, hm⟩ := (hQθ' n).1 hn
    obtain ⟨s, hs, hns, hms, hsX⟩ := key n m
    have h0 := (hs.2.2 n hns m hms).2 ((hmemB n m).2 hm)
    exact zero_ne_one (h0.symm.trans (hsX.2 hnX))

/-! ### `Σ⁰₁` separation implies `WKL` -/

section Reversal

variable [RCA₀ 𝔐] {T : Set 𝔐.N}

/-- The nodes `s` at which the child `s ⁀' c` dies before `s ⁀' b` form a `Σ⁰₁` set. -/
private lemma definable_diesBefore (hT : T ∈ 𝔐.sets) (hBT : IsBinaryTree T) (c b : 𝔐.N) :
    𝔐.DefinablePred (𝚺⁰ 1) fun s ↦ Seq s ∧ DiesBefore T s c b := by
  simp only [DiesBefore, hasExt_iff hBT]
  clear hBT
  rm_definability

/-- The nodes `f n` that have extensions in `T` of every length `≥ n` form a `Π⁰₁` set. -/
private lemma definable_forall_hasExt (hT : T ∈ 𝔐.sets) (hBT : IsBinaryTree T) {f : 𝔐.N → 𝔐.N}
    (hf : f ∈ 𝔐.funs) : 𝔐.DefinablePred (𝚷⁰ 1) fun n ↦ ∀ m, n ≤ m → HasExt T (f n) m := by
  simp only [hasExt_iff hBT]
  clear hBT
  rm_definability

open scoped Classical in
/-- The path that follows `0` at the nodes in `X` and `1` elsewhere, as the function sending
`n` to its initial segment of length `n`. -/
private lemma exists_pathFn {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) :
    ∃ f ∈ 𝔐.funs, f 0 = ∅ ∧ (∀ n, f (n + 1) = f n ⁀' if f n ∈ X then 0 else 1) ∧
      ∀ n, Seq (f n) ∧ lh (f n) = n ∧ ∀ i < n, znth (f n) i = if f i ∈ X then 0 else 1 := by
  obtain ⟨f, hf, hf0, hfs⟩ :=
    RCA₀.primrec (∅ : 𝔐.N) (g := fun _ s ↦ s ⁀' if s ∈ X then 0 else 1)
  have hseq (n : 𝔐.N) : Seq (f n) ∧ lh (f n) = n := by
    refine RCA₀.induction (P := fun n ↦ Seq (f n) ∧ lh (f n) = n) ?_ (fun n ⟨hs, hl⟩ ↦ ?_) n
    · simp [hf0]
    · rw [hfs]
      exact ⟨hs.seqCons _, by rw [hs.lh_seqCons, hl]⟩
  refine ⟨f, hf, hf0, hfs, fun n ↦ ⟨(hseq n).1, (hseq n).2, ?_⟩⟩
  refine RCA₀.induction (P := fun n ↦ ∀ i < n, znth (f n) i = if f i ∈ X then 0 else 1)
    (by simp) (fun n ih i hi ↦ ?_) n
  obtain ⟨hs, hl⟩ := hseq n
  rw [hfs]
  rcases lt_or_eq_of_le (lt_succ_iff_le.1 hi) with hi | rfl
  · rw [znth_seqCons_of_lt hs (hi.trans_eq hl.symm), ih i hi]
  · exact (congrArg (znth _) hl.symm).trans (znth_seqCons_lh hs _)

end Reversal

/-- Over `RCA₀`, `Σ⁰₁` separation implies weak König's lemma. -/
theorem RCA₀.wkl_of_sigma01Sep [RCA₀ 𝔐] (h : Sigma01Sep 𝔐) : WKL 𝔐 := by
  intro T hT hBT hinf
  -- Separate the nodes where the right child dies first from those where the left one does.
  obtain ⟨X, hX, hA, hB⟩ :=
    h _ _ (definable_diesBefore hT hBT 1 0) (definable_diesBefore hT hBT 0 1)
      fun s ⟨hs, h₁⟩ ⟨_, h₂⟩ ↦ h₁.not_diesBefore hBT hs h₂
  obtain ⟨f, hf, hf0, hfs, hseq⟩ := exists_pathFn hX
  -- Every node on the path has extensions in `T` of every length, by `Π⁰₁` induction: a step
  -- onto a child without extensions of length `m` would put the node on the wrong side of `X`.
  have hext (n : 𝔐.N) : ∀ m, n ≤ m → HasExt T (f n) m := by
    refine RCA₀.pi01_induction (fun m _ ↦ hf0 ▸ hasExt_empty hBT hinf m)
      (fun n ih m hm ↦ ?_) n (definable_forall_hasExt hT hBT hf)
    obtain ⟨hs, hl, -⟩ := hseq n
    have hnm : n < m := (lt_add_one n).trans_le hm
    have hc := (ih m hnm.le).seqCons hBT (hl.trans_lt hnm)
    rw [hfs]
    split_ifs with hnX
    · by_contra hne
      exact hB _ ⟨hs, m, hc.resolve_left hne, hne⟩ hnX
    · by_contra hne
      exact hnX (hA _ ⟨hs, m, hc.resolve_right hne, hne⟩)
  refine ⟨{i | f i ∉ X}, RCA₀.setOf_mem, fun n ↦ ⟨f n, ?_, (hseq n).2.1, fun i hi ↦ ?_⟩⟩
  · obtain ⟨t, ht, hst, -⟩ := hext n n le_rfl
    exact hBT.mem_of_subset ht (hseq n).1 hst
  · rw [(hseq n).2.2 i hi]
    by_cases hiX : f i ∈ X <;> simp [hiX]

/-- **Simpson, Lemma IV.4.4**: over `RCA₀`, weak König's lemma is equivalent to `Σ⁰₁`
separation. -/
theorem RCA₀.wkl_iff_sigma01Sep [RCA₀ 𝔐] : WKL 𝔐 ↔ Sigma01Sep 𝔐 :=
  ⟨fun h ↦ haveI := (wkl₀_iff_of_rca₀ 𝔐).2 h; WKL₀.sigma01Sep, wkl_of_sigma01Sep⟩

end ReverseMath
