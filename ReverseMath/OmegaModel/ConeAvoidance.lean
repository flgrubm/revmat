module

public import ReverseMath.OmegaModel.Forcing
public import ReverseMath.Principles.Trees

/-!
# The cone-avoidance basis theorem

**Theorem** ([JockuschSoare1972]; [Hirschfeldt2014], Theorem 3.14). Let `C` be a set that is not
computable from the countable family `𝓐`. Every infinite binary tree computable from `𝓐` has a path
`P` such that `C` is not computable from `𝓐` and `P` together.

Here "computable from" is `Δ⁰₁`-definability with parameters (`Model.deltaClosure`), so no oracle
machines are needed. This is the basis theorem behind the ω-model of [`WKL₀`](##ReverseMath.WKL₀)
that omits the halting set ([`OmegaModel.ScottIdeal`](##ReverseMath.OmegaModel.ScottIdeal)).
For the same purpose [Simpson2009], Lemma VIII.2.23, uses the basis theorem of
[GandyKreiselTait1960]: it gives a path `P` none of whose columns is `C`, rather than one that does
not compute `C`.

## Main definitions

* `Model.PiTree`: the forcing conditions, binary trees with nodes of every length that are `Π⁰₁`
  in `𝓐`.
* `Model.Forces`: a finite binary sequence forces a `Σ⁰₁` formula about the generic set.

## Main results

* `Model.exists_isPath_not_mem_deltaClosure`: the cone-avoidance basis theorem ([JockuschSoare1972];
  [Hirschfeldt2014], Theorem 3.14).

## Implementation notes

Forcing with trees. The conditions are binary trees with nodes of every length that are `Π⁰₁`
in `𝓐` (`PiTree`). A requirement is a pair `(φ, ψ)` of `Σ⁰₁` formulas over `𝓐` and a new set
variable `G`; it asks that `φ` and `ψ`, read with `P` for `G`, do not define `C` and its
complement. There are countably many requirements. A finite binary sequence `s` *forces* `φ` at
`n` if `φ` holds at `n` with the atoms `t ∈ G` read as "`s` has a `1` at `t`" and the atoms
`t ∉ G` as "`s` has a `0` at `t`" (`Forces`). This is `Σ⁰₁` in `𝓐` uniformly in `s` and `n`
(`definable_evalPN`), monotone along extensions, sound for every set extending `s`, and complete
by the use principle (`GEval.exists_truncated`). Given a condition `T` and a requirement:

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

* [`OmegaModel.Forcing`](##ReverseMath.OmegaModel.Forcing): formulas about a generic set, with
  transfer and compactness.
* [`OmegaModel.DeltaClosure`](##ReverseMath.OmegaModel.DeltaClosure): the `Δ⁰₁` closure and the
  split evaluation used here.
* [`OmegaModel.ScottIdeal`](##ReverseMath.OmegaModel.ScottIdeal): the ω-model of `WKL₀` built from
  this theorem.

## References

* [GandyKreiselTait1960]
* [Hirschfeldt2014]
* [JockuschSoare1972]
* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- Initial segments of the same sequence are comparable. -/
private lemma subset_of_subset_of_lh_le {s t u : ℕ} (hs : Seq s) (ht : Seq t) (hu : Seq u)
    (hsu : s ⊆ u) (htu : t ⊆ u) (hl : lh s ≤ lh t) : s ⊆ t :=
  (hs.subset_iff ht).2 ⟨le_def.2 hl.eq_or_lt, fun _ hi ↦
    (hs.znth_eq_of_subset hu hsu hi).trans (ht.znth_eq_of_subset hu htu (hi.trans_le hl)).symm⟩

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
private lemma lengths_cone (T : PiTree 𝓐) {P : Set ℕ} (hP : IsPath T.carrier P) {σ : ℕ}
    (hσ : σ ∈ T.carrier) (hσP : AgreesWith σ P) (L : ℕ) :
    ∃ s ∈ {s ∈ T.carrier | s ⊆ σ ∨ σ ⊆ s}, lh s = L := by
  obtain ⟨s, hs, hl, hsP⟩ := hP.exists_agreesWith L
  have hsb := T.isBinaryTree.isBinarySeq hs
  have hσb := T.isBinaryTree.isBinarySeq hσ
  refine ⟨s, ⟨hs, ?_⟩, hl⟩
  rcases le_total (lh s) (lh σ) with h | h
  · exact .inl (hsP.subset hsb hσb hσP (le_def.2 h.eq_or_lt))
  · exact .inr (hσP.subset hσb hsb hsP (le_def.2 h.eq_or_lt))

/-- The nodes of `T` comparable with `σ`, a condition when they have every length. -/
def cone (T : PiTree 𝓐) (σ : ℕ) (hσ : σ ∈ T.carrier)
    (hlen : ∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | s ⊆ σ ∨ σ ⊆ s}, lh s = L) : PiTree 𝓐 where
  carrier := {s ∈ T.carrier | s ⊆ σ ∨ σ ⊆ s}
  definable := T.definable.and <|
    (Definable.hfsSubset (𝔐 := omega 𝓐) (c := 𝚷⁰ 1) Nat.one_pos (.var 0) (.const σ)).or
      (Definable.hfsSubset (𝔐 := omega 𝓐) Nat.one_pos (.const σ) (.var 0))
  isBinaryTree := by
    refine ⟨⟨fun s hs ↦ T.isBinaryTree.seq hs.1, fun s hs t ht hts ↦
      ⟨T.isBinaryTree.mem_of_subset hs.1 ht hts, ?_⟩⟩,
      fun s hs ↦ T.isBinaryTree.isBinarySeq hs.1⟩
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

/-- The finite sequence `s` forces `φ` at `n`: `φ` holds at `n` when the atoms `t ∈ G` of the
new set variable are read as "`s` has a `1` at `t`" and the atoms `t ∉ G` as "`s` has a `0` at
`t`". -/
def Forces (φ : GFormula 𝓐) (s n : ℕ) : Prop :=
  EvalPN (fun X x ↦ X.elim (x < lh s ∧ znth s x = 1) fun Y ↦ x ∈ Y.1)
    (fun X x ↦ X.elim (x < lh s ∧ znth s x = 0) fun Y ↦ x ∉ Y.1) id φ ![n]

/-- Forcing a `Σ⁰₁` formula is `Σ⁰₁` in `𝓐`.

Proof: substitute the definitions of the readings of the atoms into the `Σ⁰₁` formula
(`definable_evalPN₁`). -/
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
  exact definable_evalPN₁ hP hN hφ (.inr ⟨rfl, rfl⟩)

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
all binary sequences of some length agreeing with `P`.

Proof: by compactness (`GEval.exists_truncated`) the formula holds with `P` and the parameters cut
off at some `m`; a binary sequence of length `m` agreeing with `P` reads every atom at least as
truly. -/
private lemma GEval.exists_forces {φ : GFormula 𝓐} (hφ : IsArithHier 𝚺 1 φ) {P : Set ℕ} {n : ℕ}
    (h : GEval φ P n) :
    ∃ m, ∀ s, IsBinarySeq s → lh s = m → AgreesWith s P → Forces φ s n := by
  obtain ⟨m, hm⟩ := h.exists_truncated hφ
  refine ⟨m, fun s hs hl hsP ↦ EvalPN.mono (fun X x hx ↦ ?_) (fun X x hx ↦ ?_) hm⟩ <;>
    cases X with
  | none =>
    · obtain ⟨hx, hxP⟩ := hx
      subst hl
      first
      | exact ⟨hx, (hsP x hx).2 hxP⟩
      | exact ⟨hx, (hs.2 x hx).resolve_right fun h1 ↦ hxP ((hsP x hx).1 h1)⟩
  | some Y => exact hx.2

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
    ⟨⟨fun _ hs ↦ T.isBinaryTree.seq hs.1, fun _ hs _ ht hts ↦
      ⟨T.isBinaryTree.mem_of_subset hs.1 ht hts,
        fun h ↦ hs.2 (h.mono ht (T.isBinaryTree.seq hs.1) hts)⟩⟩,
      fun _ hs ↦ T.isBinaryTree.isBinarySeq hs.1⟩
  lengths := hlen

/-- The nodes of `avoid` are the nodes of `T` that do not force `φ` at `n`. -/
@[simp] lemma mem_avoid {T : PiTree 𝓐} {φ : GFormula 𝓐} {hφ : IsArithHier 𝚺 1 φ} {n : ℕ}
    {hlen} {s : ℕ} : s ∈ (T.avoid hφ n hlen).carrier ↔ s ∈ T.carrier ∧ ¬Forces φ s n := Iff.rfl

/-- "All nodes of some length force `F n`" is `Σ⁰₁` in `𝓐` when `F` is: the nodes of a given
length are bounded.

Proof: the nodes of length `L` are bounded by `exp ⟪L, 1⟫`, so the quantifier over them is
bounded. -/
private lemma definable_forall_lh (T : PiTree 𝓐) {F : ℕ → ℕ → Prop}
    (hF : (omega 𝓐).DefinableRel (𝚺⁰ 1) F) :
    (omega 𝓐).DefinablePred (𝚺⁰ 1) fun n ↦ ∃ L, ∀ s ∈ T.carrier, lh s = L → F n s := by
  have h₁ : (omega 𝓐).Definable (𝚺⁰ 1) fun w : Fin 3 → ℕ ↦ w 0 ∉ T.carrier :=
    (Definable.not_sigma T.definable).comp_var ![0]
  have h₂ : (omega 𝓐).Definable (𝚺⁰ 1) fun w : Fin 3 → ℕ ↦ lh (w 0) ≠ w 1 := by
    rm_definability
  have h₃ : (omega 𝓐).Definable (𝚺⁰ 1) fun w : Fin 3 → ℕ ↦ F (w 2) (w 0) := hF.comp_var ![2, 0]
  have hb : (omega 𝓐).Definable (𝚺⁰ 1) fun v : Fin 2 → ℕ ↦
      ∀ s < Exp.exp ⟪v 0, 1⟫, s ∉ T.carrier ∨ lh s ≠ v 0 ∨ F (v 1) s :=
    .of_family (DefinableFamily.ball_fn (𝔐 := omega 𝓐)
      (P' := fun _ s v ↦ s ∉ T.carrier ∨ lh s ≠ v 0 ∨ F (v 1) s) Nat.one_pos
      (.exponential (.pair (.var 0) (.const 1)))
      ((h₁.or (h₂.or h₃)).of_iff fun w ↦ Iff.rfl).to_family)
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
at `n`, some node with nodes of every length above it forces both.

Proof: take a path `P` of `T` and its node `σ` of length `max L₁ L₂`. It extends a node of length
`L₁` forcing `φ` and a node of length `L₂` forcing `ψ`, so by monotonicity of forcing it forces
both. The nodes comparable with `σ` have every length, as `σ` lies on a path. -/
private lemma exists_forces_both (T : PiTree 𝓐) {φ ψ : GFormula 𝓐} {n L₁ L₂ : ℕ}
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

/-- If the nodes of `T` not forcing `φ` at `n` have every length, they form a subcondition all of
whose paths make `φ` false at `n`. -/
private lemma exists_not_gEval (T : PiTree 𝓐) {φ : GFormula 𝓐} (hφ : IsArithHier 𝚺 1 φ) (n : ℕ)
    (hlen : ∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | ¬Forces φ s n}, lh s = L) :
    ∃ T' : PiTree 𝓐, T'.carrier ⊆ T.carrier ∧ ∀ P, IsPath T'.carrier P → ¬GEval φ P n := by
  refine ⟨T.avoid hφ n hlen, fun _ hs ↦ (mem_avoid.1 hs).1, fun P hP h ↦ ?_⟩
  obtain ⟨m, hm⟩ := h.exists_forces hφ
  obtain ⟨s, hs, hl, hsP⟩ := hP.exists_agreesWith m
  obtain ⟨hs, hsF⟩ := mem_avoid.1 hs
  exact hsF (hm s (T.isBinaryTree.isBinarySeq hs) hl hsP)

/-- If a node `σ` with nodes of every length above it forces `φ` and `ψ` at `n`, the nodes
comparable with `σ` form a subcondition all of whose paths make both true at `n`.

Proof: every path of the cone passes through `σ`, which forces both formulas, and forcing is sound
(`Forces.gEval`). -/
private lemma exists_gEval_both (T : PiTree 𝓐) {φ ψ : GFormula 𝓐} {σ n : ℕ} (hσ : σ ∈ T.carrier)
    (hlen : ∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | s ⊆ σ ∨ σ ⊆ s}, lh s = L)
    (hφσ : Forces φ σ n) (hψσ : Forces ψ σ n) :
    ∃ T' : PiTree 𝓐, T'.carrier ⊆ T.carrier ∧
      ∀ P, IsPath T'.carrier P → GEval φ P n ∧ GEval ψ P n := by
  refine ⟨T.cone σ hσ hlen, fun _ hs ↦ (mem_cone.1 hs).1, fun P hP ↦ ?_⟩
  obtain ⟨s, hs, hl, hsP⟩ := hP.exists_agreesWith (lh σ)
  obtain ⟨hs, hsσ⟩ := mem_cone.1 hs
  have hss := T.isBinaryTree.seq hs
  have hσs := T.isBinaryTree.seq hσ
  have hseq : s = σ := by
    rcases hsσ with h | h
    · exact hss.eq_of_eq_of_subset hσs hl h
    · exact (hσs.eq_of_eq_of_subset hss hl.symm h).symm
  subst hseq
  exact ⟨hφσ.gEval hsP, hψσ.gEval hsP⟩

/-- If none of the three cases of `exists_req` applies, `C` is `Δ⁰₁` in `𝓐`: `n ∈ C` iff all
nodes of some length force `φ` at `n`, and `n ∉ C` iff all nodes of some length force `ψ` at
`n`; both conditions are `Σ⁰₁` in `𝓐`. -/
private lemma mem_deltaClosure_of_no_extension {C : Set ℕ} (T : PiTree 𝓐) {φ ψ : GFormula 𝓐}
    (hφ : IsArithHier 𝚺 1 φ) (hψ : IsArithHier 𝚺 1 ψ)
    (h₁ : ¬∃ n ∈ C, ∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | ¬Forces φ s n}, lh s = L)
    (h₂ : ¬∃ n ∉ C, ∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | ¬Forces ψ s n}, lh s = L)
    (h₃ : ¬∃ σ ∈ T.carrier, (∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | s ⊆ σ ∨ σ ⊆ s}, lh s = L) ∧
      ∃ n, Forces φ σ n ∧ Forces ψ σ n) :
    C ∈ deltaClosure 𝓐 := by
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
  exact ⟨(T.definable_forall_lh (definable_forces hφ)).of_iff fun v ↦ (hφC (v 0)).symm,
    (Definable.not_pi (T.definable_forall_lh (definable_forces hψ))).of_iff fun v ↦
      not_iff_comm.1 (hψC (v 0))⟩

/-- **One step of the construction**: every condition has a subcondition all of whose paths
meet the requirement of a given pair of `Σ⁰₁` formulas, unless `C` is `Δ⁰₁` in `𝓐`.

Proof, by cases (the cases of the implementation notes): `C` is not `Δ⁰₁`, so one of
`exists_not_gEval` (for `φ` and some `n ∈ C`, or for `ψ` and some `n ∉ C`) and
`exists_gEval_both` applies, and each defeats the requirement at some `n`; otherwise
`mem_deltaClosure_of_no_extension` shows that `C` is `Δ⁰₁`. -/
private theorem exists_req {C : Set ℕ} (hC : C ∉ deltaClosure 𝓐) (T : PiTree 𝓐) {φ ψ : GFormula 𝓐}
    (hφ : IsArithHier 𝚺 1 φ) (hψ : IsArithHier 𝚺 1 ψ) :
    ∃ T' : PiTree 𝓐, T'.carrier ⊆ T.carrier ∧ ∀ P, IsPath T'.carrier P → Req C φ ψ P := by
  by_cases h₁ : ∃ n ∈ C, ∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | ¬Forces φ s n}, lh s = L
  · obtain ⟨n, hn, hlen⟩ := h₁
    obtain ⟨T', hsub, hT'⟩ := T.exists_not_gEval hφ n hlen
    exact ⟨T', hsub, fun P hP hreq ↦ hT' P hP ((hreq n).1.1 hn)⟩
  by_cases h₂ : ∃ n ∉ C, ∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | ¬Forces ψ s n}, lh s = L
  · obtain ⟨n, hn, hlen⟩ := h₂
    obtain ⟨T', hsub, hT'⟩ := T.exists_not_gEval hψ n hlen
    exact ⟨T', hsub, fun P hP hreq ↦ hT' P hP ((hreq n).2.1 hn)⟩
  by_cases h₃ : ∃ σ ∈ T.carrier, (∀ L : ℕ, ∃ s ∈ {s ∈ T.carrier | s ⊆ σ ∨ σ ⊆ s}, lh s = L) ∧
      ∃ n, Forces φ σ n ∧ Forces ψ σ n
  · obtain ⟨σ, hσ, hlen, n, hφσ, hψσ⟩ := h₃
    obtain ⟨T', hsub, hT'⟩ := T.exists_gEval_both hσ hlen hφσ hψσ
    refine ⟨T', hsub, fun P hP hreq ↦ ?_⟩
    obtain ⟨hφP, hψP⟩ := hT' P hP
    by_cases hn : n ∈ C
    · exact (hreq n).2.2 hψP hn
    · exact hn ((hreq n).1.2 hφP)
  exact absurd (T.mem_deltaClosure_of_no_extension hφ hψ h₁ h₂ h₃) hC

end PiTree

/-! ## The basis theorem -/

/-- **A decreasing sequence of conditions meeting every requirement.** If `C` is not `Δ⁰₁` in the
countable family `𝓐`, every condition `T` starts a decreasing sequence of conditions such that for
every pair of `Σ⁰₁` formulas some term of the sequence has only paths meeting its requirement.

Proof: enumerate the pairs of formulas (countably many) and apply `exists_req` to each in turn. -/
private lemma PiTree.exists_chain (h𝓐 : 𝓐.Countable) {C : Set ℕ} (hC : C ∉ deltaClosure 𝓐)
    (T : PiTree 𝓐) :
    ∃ S : ℕ → PiTree 𝓐, S 0 = T ∧ Antitone (fun e ↦ (S e).carrier) ∧
      ∀ φ ψ : GFormula 𝓐, IsArithHier 𝚺 1 φ → IsArithHier 𝚺 1 ψ →
        ∃ e, ∀ P, IsPath (S e).carrier P → Req C φ ψ P := by
  classical
  have := h𝓐.to_subtype
  obtain ⟨req, hreq⟩ := exists_surjective_nat (GFormula 𝓐 × GFormula 𝓐)
  let step (T : PiTree 𝓐) (p : GFormula 𝓐 × GFormula 𝓐) : PiTree 𝓐 :=
    if h : IsArithHier 𝚺 1 p.1 ∧ IsArithHier 𝚺 1 p.2 then (T.exists_req hC h.1 h.2).choose
    else T
  let S : ℕ → PiTree 𝓐 := fun e ↦ Nat.rec T (fun e T' ↦ step T' (req e)) e
  have hstep (T : PiTree 𝓐) (p) : (step T p).carrier ⊆ T.carrier := by
    simp only [step]
    split_ifs with h
    exacts [(T.exists_req hC h.1 h.2).choose_spec.1, subset_rfl]
  refine ⟨S, rfl, antitone_nat_of_succ_le fun e ↦ hstep (S e) (req e), fun φ ψ hφ hψ ↦ ?_⟩
  obtain ⟨e, he⟩ := hreq (φ, ψ)
  refine ⟨e + 1, fun P hP ↦ ?_⟩
  have hσ : IsArithHier 𝚺 1 (φ, ψ).1 ∧ IsArithHier 𝚺 1 (φ, ψ).2 := ⟨hφ, hψ⟩
  have h : IsPath (step (S e) (φ, ψ)).carrier P := by
    have := hP
    simp only [S, he] at this ⊢
    exact this
  simp only [step, hσ, and_self, dite_true] at h
  exact ((S e).exists_req hC hφ hψ).choose_spec.2 P h

/-- **The cone-avoidance basis theorem** for `Π⁰₁` trees ([JockuschSoare1972]; [Hirschfeldt2014],
Theorem 3.14). If `C` is not `Δ⁰₁` in the countable family `𝓐`, every condition has a path `P` such
that `C` is not `Δ⁰₁` in `𝓐` and `P`.

Proof: take a decreasing sequence of conditions meeting every requirement
(`PiTree.exists_chain`) and a path `P` through all of them. A definition of `C` and its complement
from `𝓐` and `P` is a pair of `Σ⁰₁` formulas over `𝓐` and the new variable
(`exists_gFormula_of_realize`), a requirement that some condition of the sequence meets. -/
theorem PiTree.exists_isPath_not_mem_deltaClosure (h𝓐 : 𝓐.Countable) {C : Set ℕ}
    (hC : C ∉ deltaClosure 𝓐) (T : PiTree 𝓐) :
    ∃ P, IsPath T.carrier P ∧ C ∉ deltaClosure (insert P 𝓐) := by
  obtain ⟨S, hS0, hanti, hmeet⟩ := T.exists_chain h𝓐 hC
  obtain ⟨P, hPe⟩ := exists_isPath_of_antitone hanti (fun e ↦ (S e).isBinaryTree)
    fun e ↦ (S e).lengths
  refine ⟨P, hS0 ▸ hPe 0, fun hCP ↦ ?_⟩
  obtain ⟨φ₀, hφ₀, hCφ₀⟩ := hCP.1
  obtain ⟨ψ₀, hψ₀, hCψ₀⟩ := Definable.not_sigma hCP.2
  obtain ⟨φ, hφ, hφC⟩ := exists_gFormula_of_realize hφ₀
  obtain ⟨ψ, hψ, hψC⟩ := exists_gFormula_of_realize hψ₀
  obtain ⟨e, he⟩ := hmeet φ ψ hφ hψ
  refine he P (hPe e) fun n ↦ ⟨?_, ?_⟩
  · rw [hφC]
    exact hCφ₀ ![n]
  · rw [hψC]
    exact hCψ₀ ![n]

/-- The cone-avoidance basis theorem for trees `Δ⁰₁` in `𝓐`. -/
theorem exists_isPath_not_mem_deltaClosure (h𝓐 : 𝓐.Countable) {C : Set ℕ}
    (hC : C ∉ deltaClosure 𝓐) {T : Set ℕ} (hT : T ∈ deltaClosure 𝓐) (hBT : IsBinaryTree T)
    (hinf : IsInfinite T) : ∃ P, IsPath T P ∧ C ∉ deltaClosure (insert P 𝓐) :=
  (PiTree.ofMem hT hBT hinf).exists_isPath_not_mem_deltaClosure h𝓐 hC

end Model

end ReverseMath
