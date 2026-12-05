module

public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.WKL

/-!
# König's lemma

König's lemma: every infinite, finitely branching tree has a path. Simpson's Theorem III.7.2
shows that over `RCA₀` it is equivalent to arithmetical comprehension.

* `ACA₀ ⊢ KL`. Arithmetical comprehension gives the set of nodes with infinitely many
  extensions. Every such node has such a child, because the tree is finitely branching
  (arithmetical bounding). The leftmost path through these nodes is built by primitive
  recursion.
* `KL → ACA`, through the ranges of injections (`Principles/ACA.lean`). Given an injective `f`,
  take the tree of sequences `σ` such that, for each `i < lh σ`, either `σ i = 0` and no `j < lh σ`
  has `f j = i`, or `σ i = j + 1` with `f j = i`. It is infinite and finitely branching (by
  injectivity, at most two values at each node). Along a path `g`, `i ∈ range f ↔ g i ≠ 0`.

Trees consist of finite sequences coded by Foundation's `Seq`. Paths are functions of the
model.

## Main definitions and results

* `IsTree`, `IsFinitelyBranching`, `IsPathFn`.
* `KL 𝔐`: König's lemma holds in `𝔐`.
* `RCA₀.exists_isPathFn`: a set of sequences in which every node has a child has a path, built
  by primitive recursion.
* `IsTree.exists_le_lh`, `IsTree.exists_extendible_seqCons`: in `ACA₀`, an infinite, finitely
  branching tree has nodes of every length, and its extendible nodes have extendible children.
* `ACA₀.kl`, `RCA₀.rangeInj_of_kl`, `RCA₀.kl_iff_aca`.
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ### Facts about Foundation's sequences -/

section SeqLemmas

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The last entry of `s ⁀' x` is `x`. -/
private lemma znth_seqCons_lh {s x : V} (hs : Seq s) : znth (s ⁀' x) (lh s) = x :=
  (hs.seqCons x).znth_eq_of_mem (Seq.mem_seqCons s x)

/-- For sequences, `s ⊆ t` makes `s` an initial segment of `t`. -/
private lemma lh_le_and_znth_eq_of_subset {s t : V} (hs : Seq s) (ht : Seq t) (h : s ⊆ t) :
    lh s ≤ lh t ∧ ∀ i < lh s, znth s i = znth t i := by
  refine ⟨not_lt.1 fun hlt ↦ ?_, fun i hi ↦ (ht.znth_eq_of_mem (h (hs.znth hi))).symm⟩
  exact _root_.lt_irrefl _ (ht.lt_lh_of_mem (h (hs.znth hlt)))

/-- The initial segment of `t` of length `lh s + 1`, for an initial segment `s` of `t`. -/
private lemma seqCons_znth_subset {s t : V} (ht : Seq t) (hst : s ⊆ t) (hl : lh s < lh t) :
    s ⁀' znth t (lh s) ⊆ t :=
  subset_pair fun i x hx ↦ by
    rcases mem_seqCons_iff.1 hx with ⟨rfl, rfl⟩ | hx
    exacts [ht.znth hl, hst hx]

end SeqLemmas

section Trees

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `T` is a tree: a set of finite sequences closed under initial segments. -/
def IsTree (T : Set V) : Prop :=
  (∀ s ∈ T, Seq s) ∧ ∀ s ∈ T, ∀ t : V, Seq t → t ⊆ s → t ∈ T

/-- Each node of `T` has only finitely many immediate successors: their last entries are
bounded. -/
def IsFinitelyBranching (T : Set V) : Prop :=
  ∀ s ∈ T, ∃ b, ∀ x, s ⁀' x ∈ T → x < b

/-- The function `f` is a path through `T`: every finite initial segment of `f` is in `T`. -/
def IsPathFn (T : Set V) (f : V → V) : Prop :=
  ∀ n, ∃ s ∈ T, lh s = n ∧ ∀ i < n, znth s i = f i

variable {E T : Set V} {s t : V}

namespace IsTree

/-- The elements of a tree are sequences. -/
lemma seq (hT : IsTree T) (hs : s ∈ T) : Seq s := hT.1 s hs

/-- A tree is closed under initial segments. -/
lemma mem_of_subset (hT : IsTree T) (hs : s ∈ T) (ht : Seq t) (hts : t ⊆ s) : t ∈ T :=
  hT.2 s hs t ht hts

/-- The extendible nodes of a tree are in the tree. -/
lemma mem_of_extendible (hT : IsTree T) (h : WKL.Extendible T s) : s ∈ T := by
  obtain ⟨t, ht, hst, -⟩ := h.2 0
  exact hT.mem_of_subset ht h.1 hst

end IsTree

/-- A path through a subset of `T` is a path through `T`. -/
lemma IsPathFn.mono {f : V → V} (h : IsPathFn E f) (hET : E ⊆ T) : IsPathFn T f :=
  fun n ↦ (h n).imp fun _ hs ↦ ⟨hET hs.1, hs.2⟩

end Trees

/-- König's lemma holds in `𝔐`: every infinite, finitely branching tree of `𝔐` has a path that
is a function of `𝔐`. -/
def KL (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ T ∈ 𝔐.sets, IsTree T → IsFinitelyBranching T → IsInfinite T → ∃ f ∈ 𝔐.funs, IsPathFn T f

variable {𝔐 : Model.{u}}

/-! ### Paths built by primitive recursion -/

/-- A definable relation with its first argument fixed is definable. (`rm_definability` misses
this: it reads `fun v ↦ F s (v 0)` as the function `F s` of the model applied to `v 0`.) -/
private lemma definablePred_apply {c : FormulaClass} {R : 𝔐.N → 𝔐.N → Prop}
    (hR : 𝔐.DefinableRel c R) (s : 𝔐.N) : 𝔐.DefinablePred c (R s) :=
  Model.Definable.comp (R := fun v : Fin 2 → 𝔐.N ↦ R (v 0) (v 1)) hR
    (t := ![fun _ ↦ s, fun v ↦ v 0]) (Fin.forall_fin_two.2 ⟨.const s, .var 0⟩)

/-- A function picking the least witness of a relation `P` is a definable function, provided
that "`x` is the least witness for `s`" is `Σ⁰₁`. -/
private lemma definableFn_of_least [RCA₀ 𝔐] {P : 𝔐.N → 𝔐.N → Prop} {μ : 𝔐.N → 𝔐.N}
    (hμ : ∀ s, P s (μ s)) (hμmin : ∀ s, ∀ y < μ s, ¬P s y)
    (hP : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 2 → 𝔐.N ↦ P (v 1) (v 0) ∧ ∀ y < v 0, ¬P (v 1) y) :
    Model.DefinableFn (k := 1) fun v ↦ μ (v 0) := by
  refine hP.of_iff fun v ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact le_antisymm (not_lt.1 fun h ↦ h₂ _ h (hμ _)) (not_lt.1 fun h ↦ hμmin _ _ h h₁)
  · rw [h]
    exact ⟨hμ _, hμmin _⟩

/-- In `RCA₀`, if every node of a set `E` of the model has a child in `E`, a definable function
picks one: the least. -/
private lemma exists_child_fn [RCA₀ 𝔐] {E : Set 𝔐.N} (hE : E ∈ 𝔐.sets)
    (hchild : ∀ s ∈ E, ∃ x, s ⁀' x ∈ E) :
    ∃ μ : 𝔐.N → 𝔐.N, Model.DefinableFn (k := 1) (fun v ↦ μ (v 0)) ∧ ∀ s ∈ E, s ⁀' μ s ∈ E := by
  -- the least `x` with `s ⁀' x ∈ E` if `s ∈ E`, and `0` otherwise
  let P (s x : 𝔐.N) : Prop := s ⁀' x ∈ E ∨ s ∉ E
  have hP : 𝔐.DefinableRel (𝚺⁰ 1) P := by rm_definability
  have hleast : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 2 → 𝔐.N ↦
      P (v 1) (v 0) ∧ ∀ y < v 0, ¬P (v 1) y := by
    rm_definability
  have hex (s : 𝔐.N) : ∃ x, P s x ∧ ∀ y < x, ¬P s y := by
    by_cases hs : s ∈ E
    · obtain ⟨x, hx⟩ := hchild s hs
      exact RCA₀.least_number (.inl hx) (definablePred_apply hP s)
    · exact RCA₀.least_number (a := 0) (.inr hs) (definablePred_apply hP s)
  choose μ hμ hμmin using hex
  exact ⟨μ, definableFn_of_least hμ hμmin hleast, fun s hs ↦ (hμ s).resolve_right (not_not.2 hs)⟩

/-- In `RCA₀`, a function of the model listing nodes `p n` of length `n` of `E`, each an initial
segment of the next, gives a path through `E`: `i ↦ znth (p (i + 1)) i`. -/
private lemma exists_isPathFn_of_subset [RCA₀ 𝔐] {E : Set 𝔐.N} {p : 𝔐.N → 𝔐.N}
    (hp : p ∈ 𝔐.funs) (hpE : ∀ n, p n ∈ E) (hseq : ∀ n, Seq (p n)) (hlh : ∀ n, lh (p n) = n)
    (hsub : ∀ n, p n ⊆ p (n + 1)) : ∃ f ∈ 𝔐.funs, IsPathFn E f := by
  refine ⟨fun i ↦ znth (p (i + 1)) i, RCA₀.fun_mem, fun n ↦ ⟨p n, hpE n, hlh n, ?_⟩⟩
  refine RCA₀.induction (P := fun n ↦ ∀ i < n, znth (p n) i = znth (p (i + 1)) i)
    (fun i hi ↦ absurd hi (not_neg i)) (fun n ih i hi ↦ ?_) n
  rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
  · rw [← ih i hi]
    exact ((lh_le_and_znth_eq_of_subset (hseq n) (hseq _) (hsub n)).2 i (by rwa [hlh])).symm
  · rfl

/-- In `RCA₀`, a set `E` of sequences that contains the root and in which every node has a child
has a path: the leftmost one, built by primitive recursion, appending to each node its least
child. -/
theorem RCA₀.exists_isPathFn [RCA₀ 𝔐] {E : Set 𝔐.N} (hE : E ∈ 𝔐.sets) (hseq : ∀ s ∈ E, Seq s)
    (hroot : ∅ ∈ E) (hchild : ∀ s ∈ E, ∃ x, s ⁀' x ∈ E) : ∃ f ∈ 𝔐.funs, IsPathFn E f := by
  obtain ⟨μ, hμfn, hμ⟩ := exists_child_fn hE hchild
  obtain ⟨p, hp, hp0, hpS⟩ := RCA₀.primrec (∅ : 𝔐.N) (g := fun _ s ↦ s ⁀' μ s)
  have hpE (n : 𝔐.N) : p n ∈ E ∧ lh (p n) = n := by
    refine RCA₀.induction (P := fun n ↦ p n ∈ E ∧ lh (p n) = n) ?_ (fun n ⟨h₁, h₂⟩ ↦ ?_) n
    · rw [hp0, lh_empty]
      exact ⟨hroot, rfl⟩
    · rw [hpS, (hseq _ h₁).lh_seqCons, h₂]
      exact ⟨hμ _ h₁, rfl⟩
  refine exists_isPathFn_of_subset hp (fun n ↦ (hpE n).1) (fun n ↦ hseq _ (hpE n).1)
    (fun n ↦ (hpE n).2) fun n ↦ ?_
  rw [hpS]
  exact Seq.subset_seqCons _ _

/-! ### `ACA₀` proves König's lemma -/

namespace IsTree

variable [ACA₀ 𝔐] {T : Set 𝔐.N}

/-- In `ACA₀`, an infinite, finitely branching tree has elements of every length. Otherwise all
its elements are shorter than some `n`, and arithmetical induction on `l ≤ n`, with arithmetical
bounding over the finitely many children of each node, bounds the elements shorter than `l`. -/
theorem exists_le_lh (hT : IsTree T) (hTs : T ∈ 𝔐.sets) (hfb : IsFinitelyBranching T)
    (hinf : IsInfinite T) (n : 𝔐.N) : ∃ s ∈ T, n ≤ lh s := by
  by_contra! hn
  have key (l : 𝔐.N) : ∃ b, ∀ t ∈ T, lh t < l → t < b := by
    refine ACA₀.induction (P := fun l ↦ ∃ b, ∀ t ∈ T, lh t < l → t < b)
      ⟨0, fun t _ h ↦ absurd h (not_neg _)⟩ (fun l ⟨b, hb⟩ ↦ ?_) l
    have hc (s : 𝔐.N) (_ : s < b) : ∃ c, s ∈ T → ∀ x, s ⁀' x ∈ T → x < c := by
      by_cases hs : s ∈ T
      · exact (hfb s hs).imp fun c hc _ ↦ hc
      · exact ⟨0, fun h ↦ absurd h hs⟩
    obtain ⟨C, hC⟩ := ACA₀.bounding hc
    -- the elements of a node of length `≤ l` are below `b + ⟪l, C⟫`
    refine ⟨Exp.exp (b + ⟪l, C⟫), fun t ht hlt ↦ lt_exp_iff.2 fun u hu ↦ ?_⟩
    rcases (hT.seq ht).cases with rfl | ⟨x, s, hs, rfl⟩
    · exact absurd hu (not_mem_empty u)
    have hsl : lh s < l := by rwa [hs.lh_seqCons, lt_succ_iff_le, succ_le_iff_lt] at hlt
    have hsT : s ∈ T := hT.mem_of_subset ht hs (Seq.subset_seqCons s x)
    obtain ⟨c, hcC, hc⟩ := hC s (hb s hsT hsl)
    obtain ⟨i, y, rfl⟩ : ∃ i y, u = ⟪i, y⟫ := ⟨π₁ u, π₂ u, (pair_unpair u).symm⟩
    rcases mem_seqCons_iff.1 hu with ⟨rfl, rfl⟩ | hu
    · exact (pair_lt_pair hsl ((hc hsT y ht).trans hcC)).trans_le le_add_self
    · exact ((lt_of_mem hu).trans (hb s hsT hsl)).trans_le le_self_add
  obtain ⟨b, hb⟩ := key n
  obtain ⟨t, ht, hbt⟩ := hinf b
  exact lt_asymm hbt (hb t ht (hn t ht))

/-- In `ACA₀`, the root of an infinite, finitely branching tree is extendible. -/
theorem extendible_empty (hT : IsTree T) (hTs : T ∈ 𝔐.sets) (hfb : IsFinitelyBranching T)
    (hinf : IsInfinite T) : WKL.Extendible T ∅ :=
  ⟨seq_empty, fun m ↦
    let ⟨t, ht, hm⟩ := hT.exists_le_lh hTs hfb hinf m; ⟨t, ht, empty_subset t, hm⟩⟩

/-- In `ACA₀`, every extendible node of a finitely branching tree has an extendible child:
otherwise arithmetical bounding over its finitely many children bounds the lengths of its
extensions. -/
theorem exists_extendible_seqCons (hT : IsTree T) (hTs : T ∈ 𝔐.sets)
    (hfb : IsFinitelyBranching T) {s : 𝔐.N} (hs : WKL.Extendible T s) :
    ∃ x, WKL.Extendible T (s ⁀' x) := by
  by_contra! hne
  obtain ⟨c, hc⟩ := hfb s (hT.mem_of_extendible hs)
  have hm (x : 𝔐.N) (_ : x < c) : ∃ m, ∀ t ∈ T, s ⁀' x ⊆ t → lh t < m := by
    simpa [WKL.Extendible, hs.1.seqCons x] using hne x
  obtain ⟨M, hM⟩ := ACA₀.bounding hm
  obtain ⟨t, ht, hst, hlt⟩ := hs.2 (M + (lh s + 1))
  have hl : lh s < lh t := (lt_add_one _).trans_le (le_add_self.trans hlt)
  have hsub := seqCons_znth_subset (hT.seq ht) hst hl
  obtain ⟨m, hmM, hm⟩ := hM _ (hc _ (hT.mem_of_subset ht (hs.1.seqCons _) hsub))
  exact absurd ((hm t ht hsub).trans hmM) (not_lt.2 (le_self_add.trans hlt))

end IsTree

/-- `ACA₀` proves König's lemma: the extendible nodes form a set by arithmetical comprehension,
and the leftmost path through them is a path through the tree. -/
theorem ACA₀.kl [ACA₀ 𝔐] : KL 𝔐 := by
  intro T hTs hT hfb hinf
  obtain ⟨f, hf, hpath⟩ := RCA₀.exists_isPathFn (E := {s | WKL.Extendible T s})
    (ACA₀.setOf_mem (P := fun s ↦ Seq s ∧ ∀ m, ∃ t ∈ T, s ⊆ t ∧ m ≤ lh t)) (fun _ hs ↦ hs.1)
    (hT.extendible_empty hTs hfb hinf) fun _ hs ↦ hT.exists_extendible_seqCons hTs hfb hs
  exact ⟨f, hf, hpath.mono fun _ ↦ hT.mem_of_extendible⟩

/-! ### König's lemma implies arithmetical comprehension -/

section RangeTree

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {f : V → V}

/-- The tree of the reversal `KL → ACA` for `f`: the sequences `σ` whose entry `σ i` is `j + 1`
for some `j` with `f j = i`, or `0` if no `j < lh σ` has `f j = i`. -/
private def rangeTree (f : V → V) : Set V :=
  {σ | Seq σ ∧ ∀ i < lh σ,
    (znth σ i = 0 ∧ ∀ j < lh σ, f j ≠ i) ∨ ∃ j < znth σ i, znth σ i = j + 1 ∧ f j = i}

/-- `rangeTree f` is a tree: an initial segment satisfies the conditions on fewer entries, with
fewer `j < lh σ` to rule out. -/
private lemma isTree_rangeTree : IsTree (rangeTree f) := by
  refine ⟨fun σ hσ ↦ hσ.1, fun σ ⟨hσ, h⟩ t ht hts ↦ ⟨ht, fun i hi ↦ ?_⟩⟩
  obtain ⟨hl, hz⟩ := lh_le_and_znth_eq_of_subset ht hσ hts
  rw [hz i hi]
  exact (h i (hi.trans_le hl)).imp (fun ⟨h₀, hj⟩ ↦ ⟨h₀, fun j hj' ↦ hj j (hj'.trans_le hl)⟩) id

/-- By injectivity, a node of `rangeTree f` has at most two children. -/
private lemma isFinitelyBranching_rangeTree (hf : Function.Injective f) :
    IsFinitelyBranching (rangeTree f) := by
  rintro s ⟨hs, -⟩
  have key (x : V) (hx : s ⁀' x ∈ rangeTree f) : x = 0 ∨ ∃ j, x = j + 1 ∧ f j = lh s := by
    have := hx.2 (lh s) (by rw [hs.lh_seqCons]; exact lt_add_one _)
    rw [znth_seqCons_lh hs] at this
    exact this.imp And.left fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩
  by_cases hex : ∃ j, f j = lh s
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j + 1 + 1, fun x hx ↦ ?_⟩
    rcases key x hx with rfl | ⟨j', rfl, hj'⟩
    · simp
    · rw [hf (hj'.trans hj.symm)]
      exact lt_add_one _
  · refine ⟨1, fun x hx ↦ ?_⟩
    rcases key x hx with rfl | ⟨j, -, hj⟩
    · exact one_pos
    · exact absurd ⟨j, hj⟩ hex

end RangeTree

/-- The sequences all of whose entries satisfy a `Σ⁰₁` (`Π⁰₁`) condition form a `Σ⁰₁` (`Π⁰₁`)
set. (`rm_definability` proves this too, but slowly.) -/
private lemma definable_seq_forall [RCA₀ 𝔐] {Γ : Polarity} {B : 𝔐.N → 𝔐.N → Prop}
    (hB : 𝔐.DefinableRel (.arithHier Γ 1) B) :
    𝔐.DefinablePred (.arithHier Γ 1) fun σ ↦ Seq σ ∧ ∀ i < lh σ, B i σ :=
  .and (.seq (by simp) (.var 0)) (.ball_fn one_pos (.lh (.var 0)) hB)

/-- `rangeTree f` is `Δ⁰₁` in `f`. -/
private lemma rangeTree_mem [RCA₀ 𝔐] {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) :
    rangeTree f ∈ 𝔐.sets := by
  have hB (Γ : Polarity) : 𝔐.DefinableRel (.arithHier Γ 1) fun i σ ↦
      (znth σ i = 0 ∧ ∀ j < lh σ, f j ≠ i) ∨ ∃ j < znth σ i, znth σ i = j + 1 ∧ f j = i := by
    rm_definability
  exact RCA₀.setOf_mem (definable_seq_forall (hB 𝚺)) (definable_seq_forall (hB 𝚷))

/-- Over `RCA₀`, `rangeTree f` has nodes of every length `l`: entry `i` is `j + 1` if `f j = i`
for some `j < l`, and `0` otherwise. -/
private lemma exists_mem_rangeTree [RCA₀ 𝔐] {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hinj : Function.Injective f) (l : 𝔐.N) : ∃ σ ∈ rangeTree f, lh σ = l := by
  -- the graph of the entries
  let R (i y : 𝔐.N) : Prop := (∃ j < l, f j = i ∧ y = j + 1) ∨ (∀ j < l, f j ≠ i) ∧ y = 0
  have hR : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 2 → 𝔐.N ↦ R (v 1) (v 0) := by rm_definability
  classical
  let w (i : 𝔐.N) : 𝔐.N := if ∃ j < l, f j = i then Function.invFun f i + 1 else 0
  have hw (i y : 𝔐.N) : y = w i ↔ R i y := by
    by_cases h : ∃ j < l, f j = i
    · obtain ⟨j, hj, rfl⟩ := h
      simp only [w, R, ite_eq_left (⟨j, hj, rfl⟩ : ∃ j' < l, f j' = f j),
        Function.leftInverse_invFun hinj j]
      constructor
      · rintro rfl
        exact .inl ⟨j, hj, rfl, rfl⟩
      · rintro (⟨j', -, hj', rfl⟩ | ⟨h', -⟩)
        · rw [hinj hj']
        · exact absurd rfl (h' j hj)
    · simp only [w, R, ite_eq_right h]
      push Not at h
      constructor
      · exact fun hy ↦ .inr ⟨h, hy⟩
      · rintro (⟨j, hj, hfj, -⟩ | ⟨-, hy⟩)
        · exact absurd hfj (h j hj)
        · exact hy
  obtain ⟨σ, hσ, hl, hz⟩ := RCA₀.exists_seq (f := w) l (hR.of_iff fun v ↦ (hw _ _).symm)
  refine ⟨σ, ⟨hσ, fun i hi ↦ ?_⟩, hl⟩
  rw [hl] at hi ⊢
  rcases (hw i (znth σ i)).1 (hz i hi) with ⟨j, -, hfj, h⟩ | ⟨h, h0⟩
  · exact .inr ⟨j, h ▸ lt_add_one j, h, hfj⟩
  · exact .inl ⟨h0, h⟩

/-- Over `RCA₀`, `rangeTree f` is infinite: it has nodes of every length. -/
private lemma isInfinite_rangeTree [RCA₀ 𝔐] {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hinj : Function.Injective f) : IsInfinite (rangeTree f) := by
  intro n
  obtain ⟨σ, hσ, hl⟩ := exists_mem_rangeTree hf hinj (2 * n + 1)
  refine ⟨σ, hσ, not_le.1 fun h ↦ ?_⟩
  have hlh : 2 * n + 1 ≤ 2 * σ := hl ▸ lh_bound σ
  exact (lt_add_one (2 * n)).not_ge (hlh.trans (by gcongr))

/-- Over `RCA₀`, König's lemma gives the ranges of injective functions. -/
theorem RCA₀.rangeInj_of_kl [RCA₀ 𝔐] (h : KL 𝔐) : RangeInj 𝔐 := by
  intro f hf hinj
  obtain ⟨g, hg, hpath⟩ := h _ (rangeTree_mem hf) isTree_rangeTree
    (isFinitelyBranching_rangeTree hinj) (isInfinite_rangeTree hf hinj)
  -- along the path `g`, `i ∈ range f ↔ g i ≠ 0`
  have hrange : Set.range f = {i | g i ≠ 0} := by
    ext i
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨s, ⟨-, hs⟩, hl, hsg⟩ := hpath (f j + j + 1)
      have hi : f j < f j + j + 1 := le_self_add.trans_lt (lt_add_one _)
      rcases hs (f j) (hl ▸ hi) with ⟨-, hne⟩ | ⟨j', -, hj', -⟩
      · exact absurd rfl (hne j (hl ▸ le_add_self.trans_lt (lt_add_one _)))
      · rw [← hsg _ hi, hj']
        simp
    · intro hi
      obtain ⟨s, ⟨-, hs⟩, hl, hsg⟩ := hpath (i + 1)
      rcases hs i (hl ▸ lt_add_one i) with ⟨h0, -⟩ | ⟨j, -, -, hj⟩
      · exact absurd ((hsg i (lt_add_one i)).symm.trans h0) hi
      · exact ⟨j, hj⟩
  rw [hrange]
  exact RCA₀.setOf_mem

/-- **Simpson, Theorem III.7.2**: over `RCA₀`, König's lemma is equivalent to arithmetical
comprehension. -/
theorem RCA₀.kl_iff_aca [RCA₀ 𝔐] : KL 𝔐 ↔ ACA 𝔐 := by
  refine ⟨fun h ↦ RCA₀.aca_iff_rangeInj.2 (RCA₀.rangeInj_of_kl h), fun h ↦ ?_⟩
  have : ACA₀ 𝔐 := (aca₀_iff 𝔐).2 ⟨inferInstance, h⟩
  exact ACA₀.kl

end ReverseMath
