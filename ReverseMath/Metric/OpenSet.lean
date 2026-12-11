module

public import ReverseMath.Metric.Space
public import ReverseMath.RCA0.NormalForm
public import ReverseMath.Model.Column

/-!
# Open sets of a complete separable metric space

An open set is a union of balls `B(a, r)` whose center `a` is in the dense set `A` and whose radius
`r > 0` is rational. Its code is a set of triples `(n, a, r)`, one or more for each ball; the number
`n` is only an index ([Simpson2009], Definition II.5.6). A closed set is the complement of an open
set and gets no code of its own ([Simpson2009], Definition II.5.12).

## Main definitions

* `OpenCode X`: a code of an open set of the space `X`; `OpenCode.Ball U a r` says that `B(a, r)` is
  one of its balls.
* `x ∈ U`, for a point `x` and an open code `U`: `d(x, a) < r` for some ball `B(a, r)` of `U`.
* `OpenSeq X`: a code of a sequence of open sets `U₀, U₁, …`, with `U.row j` the set `Uⱼ`;
  `OpenSeq.Covers U` says that every point is in some `Uⱼ`.
* `MetricCode.InBall x p`: `x` is in the ball `B(a, r)` of the triple `p = (n, a, r)`.
* `OpenCode.union U V`: the union of two open sets.
* `MetricCode.IsDense S`: the set `S` of points is dense, that is, it has a point in every ball.

## Main results

* `OpenCode.mem_iff`: `x ∈ U` iff `x` is in the ball of some triple `p` of the code.
* `MetricCode.inBall_iff_code`: `InBall x p` at the level of codes, as a statement about the numbers
  that code rationals. It shows that the condition is `Σ⁰₁`.
* `MetricCode.exists_openSeq`: for a `Σ⁰₁` condition on a number `j` and a ball, the unions `Uⱼ` of
  the balls that satisfy it form a sequence of open sets. This is how sequences of open sets are
  constructed.

## Implementation notes

* The index `n` gives codes to more families of balls: if `B(a, r)` is in the family iff
  `∃ n, θ(n, a, r)`, where `θ` is `Δ⁰₁` (decidable relative to sets of the model), then the triples
  with `θ(n, a, r)` are a code, although `RCA₀` need not prove that the set of pairs `(a, r)`
  exists.
* A code may contain numbers that are not triples of the right kind. They are ignored, where
  [Simpson2009] excludes them from codes. So every set of the model is the code of an open set, and
  "for every open set" means "for every set of the model".
* `OpenCode.Ball` speaks about the rational `r`, not about its code, since one rational has many
  codes.

## References

* [Simpson2009], §II.5
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace MetricCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : MetricCode 𝔐}

/-- The point `x` is in the ball `B(a, r)` of the triple `p = (n, a, r)`. If `p` is not such a
triple, its ball is empty. -/
def InBall (x : X.Point) (p : 𝔐.N) : Prop :=
  ∃ (ha : π₁ (π₂ p) ∈ X.carrier) (hc : qValid (π₂ (π₂ p))),
    x.dist (ofDense ⟨_, ha⟩) < ModelReal.ofQ (QCode.mk _ hc)

/-- `InBall` at the level of codes: a `Σ⁰₁` condition on `p` and the sequence of `x`. -/
lemma inBall_iff_code (x : X.Point) (p : 𝔐.N) : InBall x p ↔
    π₁ (π₂ p) ∈ X.carrier ∧ qValid (π₂ (π₂ p)) ∧
      ∃ m, qLt (qAdd (X.distSeq.seq ⟪⟪x.seq (m + 1 + 1), π₁ (π₂ p)⟫, m + 1 + 1⟫)
        (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (π₂ (π₂ p)) := by
  constructor
  · rintro ⟨ha, hc, h⟩
    exact ⟨ha, hc, (dist_dense_lt_iff_code x ha hc).1 h⟩
  · rintro ⟨ha, hc, h⟩
    exact ⟨ha, hc, (dist_dense_lt_iff_code x ha hc).2 h⟩

/-- The ball of a triple `(n, a, r)`. -/
lemma inBall_triple (x : X.Point) (n : 𝔐.N) (a : X.Dense) {c : 𝔐.N} (hc : qValid c) :
    InBall x ⟪n, ⟪(a : 𝔐.N), c⟫⟫ ↔ x.dist a < ModelReal.ofQ (QCode.mk c hc) := by
  unfold InBall
  simp only [pi₂_pair, pi₁_pair]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨a.2, hc, h⟩⟩

/-- A code of an open set of the space `X`: a set of triples `(n, a, r)`, each standing for the
ball `B(a, r)` ([Simpson2009], Definition II.5.6). -/
structure OpenCode (X : MetricCode 𝔐) where
  /-- The set of triples `⟪n, ⟪a, r⟫⟫`. -/
  code : Set 𝔐.N
  /-- The code is a set of the model. -/
  code_mem : code ∈ 𝔐.sets

/-- `B(a, r)` is one of the balls of the code `U`: `r > 0` and `(n, a, r) ∈ U` for some `n`. -/
def OpenCode.Ball (U : OpenCode X) (a : X.Dense) (r : QCode 𝔐.N) : Prop :=
  0 < r ∧ ∃ n c, ∃ hc : qValid c, ⟪n, ⟪(a : 𝔐.N), c⟫⟫ ∈ U.code ∧ QCode.mk c hc = r

/-- The point `x` is in the open set `U`: `d(x, a) < r` for some ball `B(a, r)` of `U`
([Simpson2009], Definition II.5.6). -/
def OpenCode.Mem (U : OpenCode X) (x : X.Point) : Prop :=
  ∃ a r, U.Ball a r ∧ x.dist a < ModelReal.ofQ r

instance : Membership X.Point (OpenCode X) := ⟨OpenCode.Mem⟩

/-- `x ∈ U` iff `x` is in the ball of some triple of the code. -/
lemma OpenCode.mem_iff {U : OpenCode X} {x : X.Point} : x ∈ U ↔ ∃ p ∈ U.code, InBall x p := by
  constructor
  · rintro ⟨a, r, ⟨-, n, c, hc, hp, rfl⟩, hx⟩
    exact ⟨_, hp, (inBall_triple x n a hc).2 hx⟩
  · rintro ⟨p, hp, ha, hc, hx⟩
    refine ⟨⟨_, ha⟩, _, ⟨?_, π₁ p, _, hc, by simpa using hp, rfl⟩, hx⟩
    exact RealQuot.ofQ_pos.1 ((mk_dist_nonneg x _).trans_lt (RealQuot.mk_lt_mk.2 hx))

/-- A code of a sequence of open sets `U₀, U₁, …` of the space `X`: a set whose `j`-th column, the
set of all `p` with `⟪j, p⟫` in it, is a code of `Uⱼ`. -/
structure OpenSeq (X : MetricCode 𝔐) where
  /-- The set of pairs `⟪j, p⟫` with `p` a triple of the code of `Uⱼ`. -/
  code : Set 𝔐.N
  /-- The code is a set of the model. -/
  code_mem : code ∈ 𝔐.sets

/-- The `j`-th open set `Uⱼ` of a sequence. -/
def OpenSeq.row (U : OpenSeq X) (j : 𝔐.N) : OpenCode X where
  code := Model.column U.code j
  code_mem := by
    have := U.code_mem
    exact RCA₀.setOf_mem

/-- The open sets `U₀, U₁, …` cover the space: every point is in some `Uⱼ`. -/
def OpenSeq.Covers (U : OpenSeq X) : Prop := ∀ x : X.Point, ∃ j, x ∈ U.row j

/-- The triple `p` is in the code of `Uⱼ` iff `⟪j, p⟫` is in the code of the sequence. -/
lemma OpenSeq.mem_row_code {U : OpenSeq X} {j p : 𝔐.N} :
    p ∈ (U.row j).code ↔ ⟪j, p⟫ ∈ U.code := Iff.rfl

/-- `x ∈ Uⱼ` iff `x` is in the ball of some triple `p` with `⟪j, p⟫` in the code. -/
lemma OpenSeq.mem_row_iff {U : OpenSeq X} {x : X.Point} {j : 𝔐.N} :
    x ∈ U.row j ↔ ∃ p, ⟪j, p⟫ ∈ U.code ∧ InBall x p := OpenCode.mem_iff

/-- The union of two open sets. Its code is the union of the two codes. -/
def OpenCode.union (U V : OpenCode X) : OpenCode X where
  code := {p | p ∈ U.code ∨ p ∈ V.code}
  code_mem := by
    have := U.code_mem
    have := V.code_mem
    exact RCA₀.setOf_mem

/-- `x ∈ U ∪ V` iff `x ∈ U` or `x ∈ V`. -/
lemma OpenCode.mem_union {U V : OpenCode X} {x : X.Point} : x ∈ U.union V ↔ x ∈ U ∨ x ∈ V := by
  simp only [mem_iff]
  change (∃ p, (p ∈ U.code ∨ p ∈ V.code) ∧ _) ↔ _
  simp only [or_and_right, exists_or]

/-- **Open sets from `Σ⁰₁` conditions on balls**: for a `Σ⁰₁` condition `P j a c` there is a
sequence of open sets `U₀, U₁, …` such that `Uⱼ` is the union of the balls `B(a, r)` with `P j a c`,
where `c` is a code of `r`.

Proof: the triples `(n, a, r)` of the code of `Uⱼ` are those for which `n` witnesses the `Σ⁰₁`
condition `P j a c`. -/
theorem exists_openSeq {P : 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (hP : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 3 → 𝔐.N ↦ P (v 0) (v 1) (v 2)) :
    ∃ U : OpenSeq X, ∀ j x, x ∈ U.row j ↔ ∃ (a : X.Dense) (c : 𝔐.N) (hc : qValid c),
      P j a c ∧ x.dist a < ModelReal.ofQ (QCode.mk c hc) := by
  obtain ⟨A, hA, hPA⟩ := RCA₀.exists_set_proj
    (P := fun w ↦ P (π₁ w) (π₁ (π₂ w)) (π₂ (π₂ w)))
  refine ⟨{ code := {w | ⟪⟪π₁ w, π₂ (π₂ w)⟫, π₁ (π₂ w)⟫ ∈ A}
            code_mem := RCA₀.setOf_mem }, fun j x ↦ ?_⟩
  have key (n a c : 𝔐.N) : ⟪j, ⟪n, ⟪a, c⟫⟫⟫ ∈ {w | ⟪⟪π₁ w, π₂ (π₂ w)⟫, π₁ (π₂ w)⟫ ∈ A} ↔
      ⟪⟪j, ⟪a, c⟫⟫, n⟫ ∈ A := by simp
  rw [OpenSeq.mem_row_iff]
  constructor
  · rintro ⟨p, hp, ha, hc, hx⟩
    refine ⟨⟨_, ha⟩, _, hc, ?_, hx⟩
    have hp : ⟪⟪j, ⟪π₁ (π₂ p), π₂ (π₂ p)⟫⟫, π₁ p⟫ ∈ A := by
      rw [← key]
      simpa using hp
    simpa using (hPA _).2 ⟨_, hp⟩
  · rintro ⟨a, c, hc, h, hx⟩
    obtain ⟨n, hn⟩ := (hPA ⟪j, ⟪(a : 𝔐.N), c⟫⟫).1 (by simpa using h)
    exact ⟨_, (key n a c).2 hn, (inBall_triple x n a hc).2 hx⟩

/-! ### Dense sets of points -/

/-- The set `S` of points of `X` is dense: for every point `x` and every rational `ε > 0` there is a
point of `S` at distance less than `ε` from `x`. Here `S` is any set of points, for example an open
set or an intersection of open sets; it need not have a code. -/
def IsDense (S : Set X.Point) : Prop :=
  ∀ (x : X.Point) (ε : QCode 𝔐.N), 0 < ε → ∃ y ∈ S, x.dist y < ModelReal.ofQ ε

end MetricCode

end ReverseMath
