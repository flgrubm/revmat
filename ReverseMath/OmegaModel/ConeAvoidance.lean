module

public import ReverseMath.OmegaModel.DeltaClosure
public import ReverseMath.Principles.WKL

/-!
# The cone-avoidance basis theorem

**Theorem** ([JockuschSoare1972]). Let `C` be a set that is not computable from the countable
family `𝓐`. Every infinite binary tree computable from `𝓐` has a path `P` such that `C` is not
computable from `𝓐` and `P` together.

Here "computable from" is `Δ⁰₁`-definability with parameters (`Model.deltaClosure`), so no oracle
machines are needed. This is the basis theorem behind the ω-model of
[`WKL₀`](##ReverseMath.WKL₀) that omits the halting set
([`OmegaModel.ScottIdeal`](##ReverseMath.OmegaModel.ScottIdeal); [Simpson2009], §VIII.2, where the
low basis theorem plays the same role).

## Main definitions

* `Model.PiTree`: the forcing conditions, binary trees with nodes of every length that are `Π⁰₁`
  in `𝓐`.
* `Model.Forces`: a finite binary sequence forces a `Σ⁰₁` formula about the generic set.

## Main results

* `IsBinaryTree.exists_isPath`: a binary tree in `ℕ` with nodes of every length has a path.
* `Model.exists_isPath_not_mem_deltaClosure`: the cone-avoidance basis theorem
  ([JockuschSoare1972]).

## Implementation notes

Forcing with trees. The conditions are binary trees with nodes of every length that are `Π⁰₁`
in `𝓐` (`PiTree`). A requirement is a pair `(φ, ψ)` of `Σ⁰₁` formulas over `𝓐` and a new set
variable `G`; it asks that `φ` and `ψ`, read with `P` for `G`, do not define `C` and its
complement. There are countably many requirements. A finite binary sequence `s` *forces* `φ` at
`n` if `φ` holds at `n` with the atoms `t ∈ G` read as "`s` has a `1` at `t`" and the atoms
`t ∉ G` as "`s` has a `0` at `t`" (`Forces`). This is `Σ⁰₁` in `𝓐` uniformly in `s` and `n`
(`definable_evalPN`), monotone along extensions, sound for every set extending `s`, and complete
by the use principle (`EvalPN.exists_of_iUnion`). Given a condition `T` and a requirement:

1. if for some `n ∈ C` the nodes of `T` not forcing `φ` at `n` have every length, they form a
   condition all of whose paths make `φ` false at `n`;
2. symmetrically for `ψ` and some `n ∉ C`;
3. if some node `σ` with nodes of every length above it forces both `φ` and `ψ` at some `n`,
   the nodes comparable with `σ` form a condition all of whose paths make both true at `n`;
4. otherwise `n ∈ C` iff all nodes of some length force `φ` at `n`, and `n ∉ C` iff all nodes of
   some length force `ψ` at `n`. Both conditions are `Σ⁰₁` in `𝓐`, so `C` is `Δ⁰₁` in `𝓐`,
   which is excluded.

Meeting the requirements one after another gives a decreasing sequence of conditions. Their
intersection still has nodes of every length (there are finitely many binary sequences of each
length), so it has a path (König's lemma in the real world), and that path meets every
requirement.

## See also

* [`OmegaModel.DeltaClosure`](##ReverseMath.OmegaModel.DeltaClosure): the `Δ⁰₁` closure and the
  split evaluation used here.
* [`OmegaModel.ScottIdeal`](##ReverseMath.OmegaModel.ScottIdeal): the ω-model of `WKL₀` built from
  this theorem.

## References

* [JockuschSoare1972]
* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## Binary sequences and paths in `ℕ` -/

section Paths

/-- The entries of `s` are the bits of `P`: a binary `s` is an initial segment of the
characteristic function of `P`. -/
def AgreesWith (s : ℕ) (P : Set ℕ) : Prop := ∀ i < lh s, znth s i = 1 ↔ i ∈ P

/-- A path `P` through `T` has, for every length `n`, an initial segment in `T` of length `n` that
agrees with `P`. -/
lemma IsPath.exists_agreesWith {T P : Set ℕ} (h : IsPath T P) (n : ℕ) :
    ∃ s ∈ T, lh s = n ∧ AgreesWith s P := by
  obtain ⟨s, hs, hl, hP⟩ := h n
  exact ⟨s, hs, hl, fun i hi ↦ hP i (hl ▸ hi)⟩

/-- A path through `T` is a path through every tree `T'` containing `T`. -/
lemma IsPath.mono {T T' P : Set ℕ} (h : IsPath T P) (hT : T ⊆ T') : IsPath T' P := fun n ↦
  let ⟨s, hs, h⟩ := h n
  ⟨s, hT hs, h⟩

/-- Binary sequences agreeing with the same set are initial segments of each other. -/
lemma AgreesWith.subset {s t : ℕ} {P : Set ℕ} (hs : IsBinarySeq s) (ht : IsBinarySeq t)
    (hsP : AgreesWith s P) (htP : AgreesWith t P) (hl : lh s ≤ lh t) : s ⊆ t := by
  refine (hs.1.subset_iff ht.1).2 ⟨le_def.2 hl.eq_or_lt, fun i hi ↦ ?_⟩
  have hit := hi.trans_le hl
  have key : znth s i = 1 ↔ znth t i = 1 := (hsP i hi).trans (htP i hit).symm
  rcases hs.2 i hi with h | h <;> rcases ht.2 i hit with h' | h' <;> simp_all

/-- Initial segments of the same sequence are comparable. -/
private lemma subset_of_subset_of_lh_le {s t u : ℕ} (hs : Seq s) (ht : Seq t) (hu : Seq u)
    (hsu : s ⊆ u) (htu : t ⊆ u) (hl : lh s ≤ lh t) : s ⊆ t :=
  (hs.subset_iff ht).2 ⟨le_def.2 hl.eq_or_lt, fun _ hi ↦
    (hs.znth_eq_of_subset hu hsu hi).trans (ht.znth_eq_of_subset hu htu (hi.trans_le hl)).symm⟩

/-- **König's lemma** in the real world: a binary tree with nodes of every length has a path,
the leftmost one. -/
theorem IsBinaryTree.exists_isPath {T : Set ℕ} (hT : IsBinaryTree T)
    (h : ∀ L : ℕ, ∃ s ∈ T, lh s = L) : ∃ P, IsPath T P := by
  have hE : WKL.Extendible T ∅ :=
    ⟨seq_empty, fun m ↦ let ⟨t, ht, hl⟩ := h m; ⟨t, ht, empty_subset t, le_def.2 (.inl hl.symm)⟩⟩
  refine ⟨WKL.leftmostPath T, WKL.isPath_leftmostPath hT fun n ↦ ?_⟩
  induction n with
  | zero => exact ⟨∅, hE, lh_empty, WKL.isLeftmost_empty⟩
  | succ n ih =>
    obtain ⟨s, hs, hsl, hsL⟩ := ih
    obtain ⟨s', hs', hsl', hsL'⟩ := WKL.exists_leftmost_succ hT hs hsL
    exact ⟨s', hs', hsl'.trans (congrArg (· + 1) hsl), hsL'⟩

/-- The intersection of a decreasing sequence of binary trees with nodes of every length has
nodes of every length: there are finitely many binary sequences of each length. -/
theorem exists_mem_iInter_of_antitone {T : ℕ → Set ℕ} (hT : Antitone T)
    (hbin : ∀ e, IsBinaryTree (T e)) (hlen : ∀ e (L : ℕ), ∃ s ∈ T e, lh s = L) (L : ℕ) :
    ∃ s ∈ ⋂ e, T e, lh s = L := by
  by_contra hne
  push Not at hne
  have hex : ∀ s < Exp.exp ⟪L, 1⟫, ∃ e, lh s = L → s ∉ T e := fun s _ ↦ by
    by_cases hl : lh s = L
    · obtain ⟨e, he⟩ : ∃ e, s ∉ T e := by
        by_contra h
        push Not at h
        exact hne s (Set.mem_iInter.2 h) hl
      exact ⟨e, fun _ ↦ he⟩
    · exact ⟨0, fun h ↦ absurd h hl⟩
  obtain ⟨E, hE⟩ := exists_forall_lt_of_monotone
    (fun s e e' hee' h hl hs ↦ h hl (hT hee' hs)) _ hex
  obtain ⟨s, hs, hl⟩ := hlen E L
  exact hE s (((hbin E).isBinarySeq hs).lt_exp (le_def.2 (.inl hl))) hl hs

end Paths

namespace Model

variable {𝓐 : Set (Set ℕ)}

/-! ## Conditions: `Π⁰₁` trees -/

/-- A forcing condition: a binary tree with nodes of every length, `Π⁰₁` with parameters from
`𝓐`. -/
structure PiTree (𝓐 : Set (Set ℕ)) where
  /-- The nodes of the tree. -/
  carrier : Set ℕ
  /-- The set of nodes is `Π⁰₁` with parameters from `𝓐`. -/
  definable : (omega 𝓐).DefinablePred (𝚷⁰ 1) (· ∈ carrier)
  /-- The nodes form a binary tree. -/
  isBinaryTree : IsBinaryTree carrier
  /-- The tree has nodes of every length. -/
  lengths : ∀ L : ℕ, ∃ s ∈ carrier, lh s = L

namespace PiTree

/-- An infinite binary tree `Δ⁰₁` in `𝓐` is a condition. -/
def ofMem {T : Set ℕ} (hT : T ∈ deltaClosure 𝓐) (hBT : IsBinaryTree T) (hinf : IsInfinite T) :
    PiTree 𝓐 where
  carrier := T
  definable := hT.2
  isBinaryTree := hBT
  lengths L := by
    obtain ⟨s, hs, hL⟩ := hBT.exists_le_lh hinf L
    have hr := (hBT.seq hs).restr hL
    exact ⟨_, hBT.mem_of_subset hs hr (restr_subset_self _ _), (hBT.seq hs).restr_lh hL⟩

/-- Every node of a condition lies on a path through it: a node agreeing with a path has nodes
of every length comparable with it. -/
lemma lengths_cone (T : PiTree 𝓐) {P : Set ℕ} (hP : IsPath T.carrier P) {σ : ℕ}
    (hσ : σ ∈ T.carrier) (hσP : AgreesWith σ P) (L : ℕ) :
    ∃ s ∈ {s ∈ T.carrier | s ⊆ σ ∨ σ ⊆ s}, lh s = L := by
  obtain ⟨s, hs, hl, hsP⟩ := hP.exists_agreesWith L
  have hsb := T.isBinaryTree.isBinarySeq hs
  have hσb := T.isBinaryTree.isBinarySeq hσ
  refine ⟨s, ⟨hs, ?_⟩, hl⟩
  rcases le_total (lh s) (lh σ) with h | h
  · exact .inl (hsP.subset hsb hσb hσP h)
  · exact .inr (hσP.subset hσb hsb hsP h)

/-- The nodes of `T` comparable with `σ`, a condition when they have every length. -/
def cone (T : PiTree 𝓐) (σ : ℕ) (hσ : σ ∈ T.carrier)
    (hlen : ∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | s ⊆ σ ∨ σ ⊆ s}, lh s = L) : PiTree 𝓐 where
  carrier := {s ∈ T.carrier | s ⊆ σ ∨ σ ⊆ s}
  definable := T.definable.and <|
    (Definable.hfsSubset (𝔐 := omega 𝓐) (c := 𝚷⁰ 1) Nat.one_pos (.var 0) (.const σ)).or
      (Definable.hfsSubset (𝔐 := omega 𝓐) Nat.one_pos (.const σ) (.var 0))
  isBinaryTree := by
    refine ⟨fun s hs ↦ T.isBinaryTree.isBinarySeq hs.1, fun s hs t ht hts ↦
      ⟨T.isBinaryTree.mem_of_subset hs.1 ht hts, ?_⟩⟩
    have hσs := T.isBinaryTree.seq hσ
    have hss := T.isBinaryTree.seq hs.1
    rcases hs.2 with h | h
    · exact .inl (subset_trans hts h)
    · rcases le_total (lh t) (lh σ) with hl | hl
      · exact .inl (subset_of_subset_of_lh_le ht hσs hss hts h hl)
      · exact .inr (subset_of_subset_of_lh_le hσs ht hss h hts hl)
  lengths := hlen

/-- The nodes of the cone of `T` at `σ` are the nodes of `T` comparable with `σ`. -/
@[simp] lemma mem_cone {T : PiTree 𝓐} {σ : ℕ} {hσ hlen} {s : ℕ} :
    s ∈ (T.cone σ hσ hlen).carrier ↔ s ∈ T.carrier ∧ (s ⊆ σ ∨ σ ⊆ s) := Iff.rfl

end PiTree

/-! ## Forcing -/

/-- Formulas with parameters from `𝓐`, a new set variable `none` (for the path being built) and
one number variable. -/
abbrev GFormula (𝓐 : Set (Set ℕ)) := SecondOrder.Semiformula ℒₒᵣ (Option 𝓐) ℕ 0 1

/-- The truth of `φ` at `n` when the new set variable is `P`. -/
def GEval (φ : GFormula 𝓐) (P : Set ℕ) (n : ℕ) : Prop :=
  EvalPN (fun X x ↦ x ∈ X.elim P Subtype.val) (fun X x ↦ x ∉ X.elim P Subtype.val) id φ ![n]

/-- The finite sequence `s` forces `φ` at `n`: `φ` holds at `n` when the atoms `t ∈ G` of the
new set variable are read as "`s` has a `1` at `t`" and the atoms `t ∉ G` as "`s` has a `0` at
`t`". -/
def Forces (φ : GFormula 𝓐) (s n : ℕ) : Prop :=
  EvalPN (fun X x ↦ X.elim (x < lh s ∧ znth s x = 1) fun Y ↦ x ∈ Y.1)
    (fun X x ↦ X.elim (x < lh s ∧ znth s x = 0) fun Y ↦ x ∉ Y.1) id φ ![n]

/-- Forcing a `Σ⁰₁` formula is `Σ⁰₁` in `𝓐`. -/
lemma definable_forces {φ : GFormula 𝓐} (hφ : IsArithHier 𝚺 1 φ) :
    (omega 𝓐).DefinableRel (𝚺⁰ 1) fun n s ↦ Forces φ s n := by
  have hP : ∀ X : Option 𝓐, (omega 𝓐).DefinableRel (𝚺⁰ 1)
      fun s x ↦ X.elim (x < lh s ∧ znth s x = 1) fun Y ↦ x ∈ Y.1 := fun X ↦ by
    cases X with
    | none =>
      change (omega 𝓐).Definable _ fun v ↦ v 1 < lh (v 0) ∧ znth (v 0) (v 1) = 1
      rm_definability
    | some Y => exact Definable.mem (𝔐 := omega 𝓐) Y.2 (.var 1)
  have hN : ∀ X : Option 𝓐, (omega 𝓐).DefinableRel (𝚺⁰ 1)
      fun s x ↦ X.elim (x < lh s ∧ znth s x = 0) fun Y ↦ x ∉ Y.1 := fun X ↦ by
    cases X with
    | none =>
      change (omega 𝓐).Definable _ fun v ↦ v 1 < lh (v 0) ∧ znth (v 0) (v 1) = 0
      rm_definability
    | some Y => exact Definable.not_mem (𝔐 := omega 𝓐) Y.2 (.var 1)
  refine (definable_evalPN hP hN hφ (.inr ⟨rfl, rfl⟩)).of_iff fun u ↦ ?_
  have : Fin.init u = ![u 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  rw [this]
  rfl

/-- Forcing is preserved by extending the sequence. -/
lemma Forces.mono {φ : GFormula 𝓐} {s t n : ℕ} (hs : Seq s) (ht : Seq t) (hst : s ⊆ t)
    (h : Forces φ s n) : Forces φ t n := by
  refine EvalPN.mono (fun X x hx ↦ ?_) (fun X x hx ↦ ?_) h <;> cases X with
  | none =>
    obtain ⟨hx, he⟩ := hx
    have hl := le_def.1 (hs.lh_le_of_subset ht hst)
    exact ⟨hl.elim (· ▸ hx) hx.trans, (hs.znth_eq_of_subset ht hst hx).symm.trans he⟩
  | some Y => exact hx

/-- Forcing is sound: what `s` forces holds of every set `s` agrees with. -/
lemma Forces.gEval {φ : GFormula 𝓐} {s n : ℕ} {P : Set ℕ} (hsP : AgreesWith s P)
    (h : Forces φ s n) : GEval φ P n := by
  refine EvalPN.mono (fun X x hx ↦ ?_) (fun X x hx ↦ ?_) h <;> cases X with
  | none =>
    · obtain ⟨hx, he⟩ := hx
      first
      | exact (hsP x hx).1 he
      | exact fun hxP ↦ zero_ne_one (he.symm.trans ((hsP x hx).2 hxP))
  | some Y => exact hx

/-- Forcing is complete for `Σ⁰₁` formulas (the use principle): what holds of `P` is forced by
all binary sequences of some length agreeing with `P`. -/
lemma GEval.exists_forces {φ : GFormula 𝓐} (hφ : IsArithHier 𝚺 1 φ) {P : Set ℕ} {n : ℕ}
    (h : GEval φ P n) :
    ∃ m, ∀ s, IsBinarySeq s → lh s = m → AgreesWith s P → Forces φ s n := by
  obtain ⟨m, hm⟩ := EvalPN.exists_of_iUnion
    (Pm := fun m X x ↦ X.elim (x < m ∧ x ∈ P) fun Y ↦ x ∈ Y.1)
    (Nm := fun m X x ↦ X.elim (x < m ∧ x ∉ P) fun Y ↦ x ∉ Y.1)
    (fun m m' hmm X x hx ↦ by cases X with
      | none => exact ⟨hx.1.trans_le hmm, hx.2⟩
      | some Y => exact hx)
    (fun m m' hmm X x hx ↦ by cases X with
      | none => exact ⟨hx.1.trans_le hmm, hx.2⟩
      | some Y => exact hx)
    (fun X x hx ↦ by cases X with
      | none => exact ⟨x + 1, Nat.lt_succ_self x, hx⟩
      | some Y => exact ⟨0, hx⟩)
    (fun X x hx ↦ by cases X with
      | none => exact ⟨x + 1, Nat.lt_succ_self x, hx⟩
      | some Y => exact ⟨0, hx⟩)
    hφ (.inr ⟨rfl, rfl⟩) h
  refine ⟨m, fun s hs hl hsP ↦ EvalPN.mono (fun X x hx ↦ ?_) (fun X x hx ↦ ?_) hm⟩ <;>
    cases X with
  | none =>
    · obtain ⟨hx, hxP⟩ := hx
      subst hl
      first
      | exact ⟨hx, (hsP x hx).2 hxP⟩
      | exact ⟨hx, (hs.2 x hx).resolve_right fun h1 ↦ hxP ((hsP x hx).1 h1)⟩
  | some Y => exact hx

/-! ## Meeting one requirement -/

/-- The requirement for `(φ, ψ)`: read with `P` for the new set variable, `φ` and `ψ` do not
define `C` and its complement. -/
def Req (C : Set ℕ) (φ ψ : GFormula 𝓐) (P : Set ℕ) : Prop :=
  ¬∀ n, (n ∈ C ↔ GEval φ P n) ∧ (n ∉ C ↔ GEval ψ P n)

namespace PiTree

/-- The nodes of `T` not forcing `φ` at `n`, a condition when they have every length. -/
def avoid (T : PiTree 𝓐) {φ : GFormula 𝓐} (hφ : IsArithHier 𝚺 1 φ) (n : ℕ)
    (hlen : ∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | ¬Forces φ s n}, lh s = L) : PiTree 𝓐 where
  carrier := {s ∈ T.carrier | ¬Forces φ s n}
  definable := T.definable.and <| Definable.not_pi <|
    (definable_forces hφ).comp (t := ![fun _ ↦ n, fun v ↦ v 0])
      (Fin.forall_fin_two.mpr ⟨TermFn.const (𝔐 := omega 𝓐) (k := 1) n, .var 0⟩)
  isBinaryTree :=
    ⟨fun _ hs ↦ T.isBinaryTree.isBinarySeq hs.1, fun _ hs _ ht hts ↦
      ⟨T.isBinaryTree.mem_of_subset hs.1 ht hts,
        fun h ↦ hs.2 (h.mono ht (T.isBinaryTree.seq hs.1) hts)⟩⟩
  lengths := hlen

/-- The nodes of `avoid` are the nodes of `T` that do not force `φ` at `n`. -/
@[simp] lemma mem_avoid {T : PiTree 𝓐} {φ : GFormula 𝓐} {hφ : IsArithHier 𝚺 1 φ} {n : ℕ}
    {hlen} {s : ℕ} : s ∈ (T.avoid hφ n hlen).carrier ↔ s ∈ T.carrier ∧ ¬Forces φ s n := Iff.rfl

/-- "All nodes of some length force `F n`" is `Σ⁰₁` in `𝓐` when `F` is: the nodes of a given
length are bounded. -/
lemma definable_forall_lh (T : PiTree 𝓐) {F : ℕ → ℕ → Prop}
    (hF : (omega 𝓐).DefinableRel (𝚺⁰ 1) F) :
    (omega 𝓐).DefinablePred (𝚺⁰ 1) fun n ↦ ∃ L, ∀ s ∈ T.carrier, lh s = L → F n s := by
  have h₁ : (omega 𝓐).Definable (𝚺⁰ 1) fun w : Fin 3 → ℕ ↦ w 0 ∉ T.carrier :=
    (Definable.not_sigma T.definable).comp_var ![0]
  have h₂ : (omega 𝓐).Definable (𝚺⁰ 1) fun w : Fin 3 → ℕ ↦ lh (w 0) ≠ w 1 := by
    rm_definability
  have h₃ : (omega 𝓐).Definable (𝚺⁰ 1) fun w : Fin 3 → ℕ ↦ F (w 2) (w 0) := hF.comp_var ![2, 0]
  have hb : (omega 𝓐).Definable (𝚺⁰ 1) fun v : Fin 2 → ℕ ↦
      ∀ s < Exp.exp ⟪v 0, 1⟫, s ∉ T.carrier ∨ lh s ≠ v 0 ∨ F (v 1) s :=
    Definable.ball_fn (𝔐 := omega 𝓐) (P' := fun s v ↦ s ∉ T.carrier ∨ lh s ≠ v 0 ∨ F (v 1) s)
      Nat.one_pos
      (.exponential (.pair (.var 0) (.const 1)))
      ((h₁.or (h₂.or h₃)).of_iff fun w ↦ Iff.rfl)
  refine (Definable.exs (𝔐 := omega 𝓐) Nat.one_pos
    (P' := fun L v ↦ ∀ s < Exp.exp ⟪L, 1⟫, s ∉ T.carrier ∨ lh s ≠ L ∨ F (v 0) s)
    (hb.of_iff fun w ↦ Iff.rfl)).of_iff fun v ↦ ?_
  refine exists_congr fun L ↦ ⟨fun h s hs hl ↦ ?_, fun h s _ ↦ ?_⟩
  · rcases h s ((T.isBinaryTree.isBinarySeq hs).lt_exp (le_def.2 (.inl hl))) with h | h | h
    exacts [absurd hs h, absurd hl h, h]
  · by_cases hs : s ∈ T.carrier
    · by_cases hl : lh s = L
      · exact .inr (.inr (h s hs hl))
      · exact .inr (.inl hl)
    · exact .inl hs

/-- If all nodes of `T` of some length force `φ` at `n` and all nodes of some length force `ψ`
at `n`, some node with nodes of every length above it forces both. -/
lemma exists_forces_both (T : PiTree 𝓐) {φ ψ : GFormula 𝓐} {n L₁ L₂ : ℕ}
    (h₁ : ∀ s ∈ T.carrier, lh s = L₁ → Forces φ s n)
    (h₂ : ∀ s ∈ T.carrier, lh s = L₂ → Forces ψ s n) :
    ∃ σ ∈ T.carrier, (∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | s ⊆ σ ∨ σ ⊆ s}, lh s = L) ∧
      Forces φ σ n ∧ Forces ψ σ n := by
  obtain ⟨P, hP⟩ := T.isBinaryTree.exists_isPath T.lengths
  obtain ⟨σ, hσ, hl, hσP⟩ := hP.exists_agreesWith (max L₁ L₂)
  have hσs := T.isBinaryTree.seq hσ
  -- A node of length `max L₁ L₂` extends a node of length `L₁` and one of length `L₂`.
  have key {F : ℕ → Prop} {L : ℕ} (hL : L ≤ max L₁ L₂)
      (hF : ∀ s ∈ T.carrier, lh s = L → F s) (hmono : ∀ t : ℕ, Seq t → t ⊆ σ → F t → F σ) :
      F σ := by
    have hL' := le_def.2 (show L ≤ lh σ from hl ▸ hL).eq_or_lt
    exact hmono _ (hσs.restr hL') (restr_subset_self _ _)
      (hF _ (T.isBinaryTree.mem_of_subset hσ (hσs.restr hL') (restr_subset_self _ _))
        (hσs.restr_lh hL'))
  exact ⟨σ, hσ, T.lengths_cone hP hσ hσP,
    key (le_max_left _ _) h₁ fun t ht hts h ↦ h.mono ht hσs hts,
    key (le_max_right _ _) h₂ fun t ht hts h ↦ h.mono ht hσs hts⟩

/-- **One step of the construction**: every condition has a subcondition all of whose paths
meet the requirement of a given pair of `Σ⁰₁` formulas, unless `C` is `Δ⁰₁` in `𝓐`. -/
theorem exists_req {C : Set ℕ} (hC : C ∉ deltaClosure 𝓐) (T : PiTree 𝓐) {φ ψ : GFormula 𝓐}
    (hφ : IsArithHier 𝚺 1 φ) (hψ : IsArithHier 𝚺 1 ψ) :
    ∃ T' : PiTree 𝓐, T'.carrier ⊆ T.carrier ∧ ∀ P, IsPath T'.carrier P → Req C φ ψ P := by
  -- 1. Some `n ∈ C` has every length among the nodes not forcing `φ` at `n`.
  by_cases h₁ : ∃ n ∈ C, ∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | ¬Forces φ s n}, lh s = L
  · obtain ⟨n, hn, hlen⟩ := h₁
    refine ⟨T.avoid hφ n hlen, fun _ hs ↦ (mem_avoid.1 hs).1, fun P hP hreq ↦ ?_⟩
    obtain ⟨m, hm⟩ := ((hreq n).1.1 hn).exists_forces hφ
    obtain ⟨s, hs, hl, hsP⟩ := hP.exists_agreesWith m
    obtain ⟨hs, hsF⟩ := mem_avoid.1 hs
    exact hsF (hm s (T.isBinaryTree.isBinarySeq hs) hl hsP)
  -- 2. Some `n ∉ C` has every length among the nodes not forcing `ψ` at `n`.
  by_cases h₂ : ∃ n ∉ C, ∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | ¬Forces ψ s n}, lh s = L
  · obtain ⟨n, hn, hlen⟩ := h₂
    refine ⟨T.avoid hψ n hlen, fun _ hs ↦ (mem_avoid.1 hs).1, fun P hP hreq ↦ ?_⟩
    obtain ⟨m, hm⟩ := ((hreq n).2.1 hn).exists_forces hψ
    obtain ⟨s, hs, hl, hsP⟩ := hP.exists_agreesWith m
    obtain ⟨hs, hsF⟩ := mem_avoid.1 hs
    exact hsF (hm s (T.isBinaryTree.isBinarySeq hs) hl hsP)
  -- 3. Some extendible node forces both `φ` and `ψ` at some `n`.
  by_cases h₃ : ∃ σ ∈ T.carrier, (∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | s ⊆ σ ∨ σ ⊆ s}, lh s = L) ∧
      ∃ n, Forces φ σ n ∧ Forces ψ σ n
  · obtain ⟨σ, hσ, hlen, n, hφσ, hψσ⟩ := h₃
    refine ⟨T.cone σ hσ hlen, fun _ hs ↦ (mem_cone.1 hs).1, fun P hP hreq ↦ ?_⟩
    obtain ⟨s, hs, hl, hsP⟩ := hP.exists_agreesWith (lh σ)
    obtain ⟨hs, hsσ⟩ := mem_cone.1 hs
    have hss := T.isBinaryTree.seq hs
    have hσs := T.isBinaryTree.seq hσ
    have hseq : s = σ := by
      rcases hsσ with h | h
      · exact hss.eq_of_eq_of_subset hσs hl h
      · exact (hσs.eq_of_eq_of_subset hss hl.symm h).symm
    subst hseq
    by_cases hn : n ∈ C
    · exact (hreq n).2.2 (hψσ.gEval hsP) hn
    · exact hn ((hreq n).1.2 (hφσ.gEval hsP))
  -- 4. Otherwise `C` is `Δ⁰₁` in `𝓐`.
  exfalso
  push Not at h₁ h₂ h₃
  have hboth : ∀ n L₁ L₂, (∀ s ∈ T.carrier, lh s = L₁ → Forces φ s n) →
      (∀ s ∈ T.carrier, lh s = L₂ → Forces ψ s n) → False := fun n L₁ L₂ hφn hψn ↦ by
    obtain ⟨σ, hσ, hlen, hφσ, hψσ⟩ := T.exists_forces_both hφn hψn
    exact h₃ σ hσ hlen n hφσ hψσ
  have hφC : ∀ n, n ∈ C ↔ ∃ L, ∀ s ∈ T.carrier, lh s = L → Forces φ s n := fun n ↦ by
    refine ⟨fun hn ↦ ?_, fun ⟨L₁, hL₁⟩ ↦ by_contra fun hn ↦ ?_⟩
    · obtain ⟨L, hL⟩ := h₁ n hn
      exact ⟨L, fun s hs hl ↦ by_contra fun h ↦ hL s ⟨hs, h⟩ hl⟩
    · obtain ⟨L₂, hL₂⟩ := h₂ n hn
      exact hboth n L₁ L₂ hL₁ fun s hs hl ↦ by_contra fun h ↦ hL₂ s ⟨hs, h⟩ hl
  have hψC : ∀ n, n ∉ C ↔ ∃ L, ∀ s ∈ T.carrier, lh s = L → Forces ψ s n := fun n ↦ by
    refine ⟨fun hn ↦ ?_, fun ⟨L₂, hL₂⟩ hn ↦ ?_⟩
    · obtain ⟨L, hL⟩ := h₂ n hn
      exact ⟨L, fun s hs hl ↦ by_contra fun h ↦ hL s ⟨hs, h⟩ hl⟩
    · obtain ⟨L₁, hL₁⟩ := h₁ n hn
      exact hboth n L₁ L₂ (fun s hs hl ↦ by_contra fun h ↦ hL₁ s ⟨hs, h⟩ hl) hL₂
  exact hC ⟨(T.definable_forall_lh (definable_forces hφ)).of_iff fun v ↦ (hφC (v 0)).symm,
    (Definable.not_pi (T.definable_forall_lh (definable_forces hψ))).of_iff fun v ↦
      not_iff_comm.1 (hψC (v 0))⟩

end PiTree

/-! ## The basis theorem -/

/-- **The cone-avoidance basis theorem** ([JockuschSoare1972]). If `C` is not `Δ⁰₁` in the countable
family `𝓐`, every condition has a path `P` such that `C` is not `Δ⁰₁` in `𝓐` and `P`. -/
theorem PiTree.exists_isPath_not_mem_deltaClosure (h𝓐 : 𝓐.Countable) {C : Set ℕ}
    (hC : C ∉ deltaClosure 𝓐) (T : PiTree 𝓐) :
    ∃ P, IsPath T.carrier P ∧ C ∉ deltaClosure (insert P 𝓐) := by
  classical
  have := h𝓐.to_subtype
  -- Enumerate the requirements.
  obtain ⟨req, hreq⟩ := exists_surjective_nat (GFormula 𝓐 × GFormula 𝓐)
  let step (T : PiTree 𝓐) (p : GFormula 𝓐 × GFormula 𝓐) : PiTree 𝓐 :=
    if h : IsArithHier 𝚺 1 p.1 ∧ IsArithHier 𝚺 1 p.2 then (T.exists_req hC h.1 h.2).choose
    else T
  let seq : ℕ → PiTree 𝓐 := fun e ↦ Nat.rec T (fun e T' ↦ step T' (req e)) e
  have hstep (T : PiTree 𝓐) (p) : (step T p).carrier ⊆ T.carrier := by
    simp only [step]
    split_ifs with h
    exacts [(T.exists_req hC h.1 h.2).choose_spec.1, subset_rfl]
  have hanti : Antitone fun e ↦ (seq e).carrier :=
    antitone_nat_of_succ_le fun e ↦ hstep (seq e) (req e)
  -- The intersection of the conditions has a path.
  obtain ⟨P, hP⟩ := IsBinaryTree.exists_isPath (T := ⋂ e, (seq e).carrier)
    ⟨fun s hs ↦ (seq 0).isBinaryTree.isBinarySeq (Set.mem_iInter.1 hs 0),
      fun s hs t ht hts ↦ Set.mem_iInter.2 fun e ↦
        (seq e).isBinaryTree.mem_of_subset (Set.mem_iInter.1 hs e) ht hts⟩
    (exists_mem_iInter_of_antitone hanti (fun e ↦ (seq e).isBinaryTree) fun e ↦ (seq e).lengths)
  have hPe (e : ℕ) : IsPath (seq e).carrier P := hP.mono (Set.iInter_subset _ e)
  refine ⟨P, hPe 0, fun hCP ↦ ?_⟩
  -- A definition of `C` and its complement from `𝓐` and `P`, as formulas over `Option 𝓐`.
  obtain ⟨φ₀, hφ₀, hCφ₀⟩ := hCP.1
  obtain ⟨ψ₀, hψ₀, hCψ₀⟩ := Definable.not_sigma hCP.2
  let g : ↥(insert P 𝓐) → Option 𝓐 := fun X ↦ if h : X.1 ∈ 𝓐 then some ⟨X.1, h⟩ else none
  have hg (X : ↥(insert P 𝓐)) : (g X).elim P Subtype.val = X.1 := by
    by_cases h : X.1 ∈ 𝓐
    · simp [g, h]
    · simp only [g, h, dite_false, Option.elim_none]
      exact ((Set.mem_insert_iff.1 X.2).resolve_right h).symm
  have hgeval {χ : (omega (insert P 𝓐)).Formula 1} (hχ : IsArith χ) (n : ℕ) :
      GEval (mapSets g χ) P n ↔ (omega (insert P 𝓐)).Realize χ ![n] := by
    simp only [GEval, evalPN_mapSets, hg]
    exact (realize_iff_evalPN hχ _).symm
  obtain ⟨e, he⟩ := hreq (mapSets g φ₀, mapSets g ψ₀)
  have hσ : IsArithHier 𝚺 1 (mapSets g φ₀) ∧ IsArithHier 𝚺 1 (mapSets g ψ₀) :=
    ⟨hφ₀.mapSets, hψ₀.mapSets⟩
  have hseq : (seq (e + 1)).carrier = (step (seq e) (mapSets g φ₀, mapSets g ψ₀)).carrier := by
    simp only [seq, he]
  have hmeet : Req C (mapSets g φ₀) (mapSets g ψ₀) P := by
    have h := hPe (e + 1)
    rw [hseq] at h
    simp only [step, hσ, and_self, dite_true] at h
    exact ((seq e).exists_req hC hσ.1 hσ.2).choose_spec.2 P h
  refine hmeet fun n ↦ ⟨?_, ?_⟩
  · rw [hgeval hφ₀.isArith]
    exact hCφ₀ ![n]
  · rw [hgeval hψ₀.isArith]
    exact hCψ₀ ![n]

/-- The cone-avoidance basis theorem for trees `Δ⁰₁` in `𝓐`. -/
theorem exists_isPath_not_mem_deltaClosure (h𝓐 : 𝓐.Countable) {C : Set ℕ}
    (hC : C ∉ deltaClosure 𝓐) {T : Set ℕ} (hT : T ∈ deltaClosure 𝓐) (hBT : IsBinaryTree T)
    (hinf : IsInfinite T) : ∃ P, IsPath T P ∧ C ∉ deltaClosure (insert P 𝓐) :=
  (PiTree.ofMem hT hBT hinf).exists_isPath_not_mem_deltaClosure h𝓐 hC

end Model

end ReverseMath
