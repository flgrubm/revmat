module

public import ReverseMath.OmegaModel.Arith
public import ReverseMath.OmegaModel.ArithChoice
public import ReverseMath.OmegaModel.BetaModel
public import ReverseMath.OmegaModel.Full
public import ReverseMath.OmegaModel.Hyperjump
public import ReverseMath.OmegaModel.IteratedOmegaJump
public import ReverseMath.OmegaModel.Separation
public import ReverseMath.OmegaModel.ScottIdeal
public import ReverseMath.OmegaModel.LowCohesive
public import ReverseMath.OmegaModel.StableOrdering
public import ReverseMath.OmegaModel.CohesiveOrdering
public import ReverseMath.Principles.Analysis
public import ReverseMath.Principles.ATR
public import ReverseMath.Principles.EffectiveRecursion
public import ReverseMath.Principles.AnalyticChoice
public import ReverseMath.Principles.AnalyticSeparation
public import ReverseMath.Principles.ComparabilityReversal
public import ReverseMath.Principles.DeterminacyReversal
public import ReverseMath.Principles.HeineBorel
public import ReverseMath.Principles.Higman
public import ReverseMath.Principles.IncreasingEnumeration
public import ReverseMath.Principles.LeastUpperBound
public import ReverseMath.Principles.LimitHomogeneous
public import ReverseMath.Principles.ContinuousReversals
public import ReverseMath.Principles.SequentialCompactness
public import ReverseMath.Principles.Basis
public import ReverseMath.Principles.MaximalIdeal
public import ReverseMath.Principles.PerfectKernel
public import ReverseMath.Principles.PrimeIdeal
public import ReverseMath.Principles.RealFieldReversal
public import ReverseMath.Principles.StableOrdering
public import ReverseMath.Principles.Torsion
public import ReverseMath.Principles.DivisibleClosure
public import ReverseMath.Principles.StrongDivisibleClosure
public import ReverseMath.Principles.Choice
public import ReverseMath.Principles.RamseyExponents
public import ReverseMath.Principles.WeakWellOrder
public import ReverseMath.Principles.RamseyTriples
public import ReverseMath.Principles.RamseyJump
public import ReverseMath.Principles.BetterQuasiOrder
public import ReverseMath.NonstandardModel.ExponentialCut
public import ReverseMath.NonstandardModel.IteratedJump
public import ReverseMath.NonstandardModel.SigmaBounding
public import ReverseMath.Theories.RCA0Star

/-!
# The zoo of subsystems

Implications and separations between the subsystems of second-order arithmetic of the library,
all stated with [`⊨ₛ`](##ReverseMath.Entails) ([Simpson2009], Chapter I). `T ⊨ₛ P` says that
every model of `T` satisfies `P`; `¬(T ⊨ₛ P)` says that some model of `T` fails `P`.

## Implications

Each row is a theorem `T ⊨ₛ P`. Between two subsystems the proof is mostly `inferInstance`. Either
the class of `P` is a parent of the class of `T`, or a theorem in `Principles` provides the
instance. Examples of such theorems are `ATR₀ ⇒ Σ¹₁-AC₀` ([Simpson2009], Theorem V.8.3) and
`Σ¹₂-AC₀ ⇒ Π¹₁-CA₀`, a consequence of [Simpson2009], Lemma VII.6.6 (1). The rows about a single
principle, such as `CWO` or Ramsey's theorem, are theorems proved in `Principles`.

| `T` | `P` | theorem |
|---|---|---|
| `RCA₀` | `RCA₀*` | [`rca₀_entails_rca₀Star`](##ReverseMath.rca₀_entails_rca₀Star) |
| `WKL₀` | `RCA₀` | `wkl₀_entails_rca₀` |
| `ACA₀` | `WKL₀` | `aca₀_entails_wkl₀` |
| `ATR₀` | `ACA₀` | `atr₀_entails_aca₀` |
| `ATR₀` | `ACA₀⁺` | `atr₀_entails_aca₀Plus` |
| `ACA₀⁺` | `ACA₀′` | `aca₀Plus_entails_aca₀Prime` |
| `ACA₀′` | `ACA₀` | `aca₀Prime_entails_aca₀` |
| `Π¹₁-CA₀` | `ATR₀` | `pi11CA₀_entails_atr₀` |
| `Z₂` | `Π¹₁-CA₀` | `z₂_entails_pi11CA₀` |
| `Σ¹ₖ-AC₀` | `ACA₀` | `sigma1AC₀_entails_aca₀` |
| `ATR₀` | `Σ¹₁-AC₀` | `atr₀_entails_sigma1AC₀` |
| `Σ¹ₖ'-AC₀` | `Σ¹ₖ-AC₀` (`k ≤ k'`) | `sigma1AC₀_entails_of_le` |
| `Σ¹ₖ-DC₀` | `Σ¹ₖ-AC₀` | `sigma1DC₀_entails_sigma1AC₀` |
| `Σ¹ₖ-DC₀` | `ACA₀` | `sigma1DC₀_entails_aca₀` |
| `Σ¹ₖ'-DC₀` | `Σ¹ₖ-DC₀` (`k ≤ k'`) | `sigma1DC₀_entails_of_le` |
| `Σ¹₂-AC₀` | `Π¹₁-CA₀` | `sigma1AC₀_two_entails_pi11CA₀` |
| `ATR₀` | comparability of countable well-orderings (`CWO`) | `atr₀_entails_cwo` |
| `RCA₀` + `CWO` | `ATR₀` | `cwo_entails_atr₀` |
| `ATR₀` | `Σ¹₁` bounding | `atr₀_entails_sigma11Bounding` |
| `RCA₀` + `Σ¹₁` bounding | `ATR₀` | `sigma11Bounding_entails_atr₀` |
| `ATR₀` | `Σ⁰₁` determinacy (of open games) | `atr₀_entails_sigma01Det` |
| `RCA₀` + `Δ⁰₁` determinacy (of clopen games) | `ATR₀` | `delta01Det_entails_atr₀` |
| `ATR₀` | `Σ¹₁` separation | `atr₀_entails_sigma11Sep` |
| `RCA₀` + `Σ¹₁` separation | `ATR₀` | `sigma11Sep_entails_atr₀` |
| `ACA₀` | effective transfinite recursion (`ETR`) | `aca₀_entails_etr` |
| `Π¹₁-CA₀` | every tree has a perfect kernel (`PerfectKernel`) | `pi11CA₀_entails_perfectKernel` |
| `RCA₀` + `PerfectKernel` | `Π¹₁-CA₀` | `perfectKernel_entails_pi11CA₀` |
| `Π¹₁-CA₀` | strong `Σ¹₁` dependent choice | `pi11CA₀_entails_strongSigma1DC` |
| `ACA₀` + strong `Σ¹₁` dependent choice | `Π¹₁-CA₀` | `strongSigma1DC_entails_pi11CA₀` |
| `Π¹₁-CA₀` | every set belongs to a coded β-model | `pi11CA₀_entails_codedBetaModels` |
| `ACA₀` + (every set belongs to a coded β-model) | `Π¹₁-CA₀` | `codedBetaModels_entails_pi11CA₀` |
| `Z₂` | least upper bounds of classes (`LeastUpperBound`) | `z₂_entails_leastUpperBound` |
| `RCA₀` + `LeastUpperBound` | `Z₂` | `leastUpperBound_entails_z₂` |
| `ACA₀` | Ramsey's theorem for triples `RT³ₖ` | `aca₀_entails_rt3` |
| `RCA₀` + `RT³₂` | `ACA₀` | `rt3_entails_aca₀` |
| `ACA₀` | Ramsey's theorem `RTⁿₖ` for every standard exponent `n` | `aca₀_entails_rt` |
| `RCA₀` + `RTⁿ₂` (`n ≥ 3`) | `ACA₀` | `rt_entails_aca₀` |
| `ACA₀′` | Ramsey's theorem `RT` for all exponents of the model | `aca₀Prime_entails_rtAll` |
| `RCA₀` + `RT` | `ACA₀′` | `rtAll_entails_aca₀Prime` |
| `RCA₀` + (all `ω_n^X` are well-orderings) | `ACA₀′` | `iterOmegaPowWO_entails_aca₀Prime` |
| `RCA₀` + Higman's lemma | `ACA₀` | `higmanLemma_entails_aca₀` |
| `RCA₀` + generalized Higman lemma | `ACA₀′` | `generalizedHigman_entails_aca₀Prime` |
| `RCA₀` + `RT²₂` | chain–antichain principle (`CAC`) | `rt2_entails_cac` |
| `RCA₀` + `CAC` | ascending or descending sequences (`ADS`) | `cac_entails_ads` |
| `RCA₀` + `ADS` | cohesive sets (`COH`) | `ads_entails_coh` |
| `RCA₀` + `SRT²₂` | `CAC` for stable partial orderings (`SCAC`) | `srt2_entails_scac` |
| `RCA₀` + `SCAC` | `ADS` for stable linear orderings (`SADS`) | `scac_entails_sads` |
| `RCA₀` + `COH` | infinite stable parts of linear orderings (`CADS`) | `coh_entails_cads` |
| `RCA₀` + `ADS` | infinite stable parts of partial orderings (`CCAC`) | `ads_entails_ccac` |
| `RCA₀` + `CCAC` | `ADS` | `ccac_entails_ads` |
| `RCA₀` + `RT²₂` | stable Ramsey's theorem for pairs (`SRT²₂`) | `rt2_entails_srt2` |
| `RCA₀` + `SRT²₂` | `Σ⁰₂` bounding (`BΣ⁰₂`) | `srt2_entails_bSigma0_two` |
| `RCA₀` + limit-homogeneous sets (`D²₂`) | `SRT²₂` | `d2_entails_srt2` |

Chaining with `Entails.trans` gives the others:

| `T` | `P` | theorem |
|---|---|---|
| `ATR₀` | `WKL₀` | `atr₀_entails_wkl₀` |
| `Z₂` | `ATR₀` | `z₂_entails_atr₀` |
| `Σ¹₂-AC₀` | `ATR₀` | `sigma1AC₀_two_entails_atr₀` |
| `Σ¹ₖ-AC₀` (`k ≥ 2`) | `ATR₀` | `sigma1AC₀_entails_atr₀` |

## Separations

All countermodels but three are ω-models (the set variables range over a family of subsets of `ℕ`):

* `REC`, the computable sets ([`Model.REC`](##ReverseMath.Model.REC)): a model of `RCA₀` without
  `WKL₀` ([`Model.not_wkl₀_rec`](##ReverseMath.Model.not_wkl₀_rec)), without `SADS`
  ([`Model.not_sads_rec`](##ReverseMath.Model.not_sads_rec)) and without `CADS`
  ([`Model.not_cads_rec`](##ReverseMath.Model.not_cads_rec)).
* A family closed under Turing reducibility and omitting the halting set, a model of `WKL₀`
  ([`Model.exists_wkl₀_not_mem`](##ReverseMath.Model.exists_wkl₀_not_mem)).
* An ω-model of `WKL₀` all of whose sets are low (their Turing jump is computable from the halting
  set), without `COH` ([`Model.not_coh_of_low`](##ReverseMath.Model.not_coh_of_low)).
* `ARITH`, the arithmetical sets ([`Model.ARITH`](##ReverseMath.Model.ARITH)): a model of `ACA₀`
  without `ATR₀` ([`Model.not_atr₀_arith`](##ReverseMath.Model.not_atr₀_arith)), and a model of
  `ACA₀′` without `ACA₀⁺`.
* `omegaJumpSets`, the sets computable from some iterated `ω`-jump of `∅`
  ([`Model.omegaJumpSets`](##ReverseMath.Model.omegaJumpSets)): a model of `ACA₀⁺` without `ATR₀`
  and without `Σ¹ₖ-AC₀`, for every `k`. The `ω`-jump of `X` is the sequence of all Turing jumps
  `X, X′, X″, …`.
* `hyperSets`, the sets computable from some iterated hyperjump of `∅`
  ([`Model.hyperSets`](##ReverseMath.Model.hyperSets)): a model of `Π¹₁-CA₀` without `Δ¹₂`
  comprehension. The hyperjump of `W` decides which trees computable in `W` have a path.
* A *coded β-model*: the family of the columns of one set of `hyperSets`, chosen such that the same
  `Σ¹₁` sentences with parameters in the family are true in it as in `ℕ` with all its subsets
  ([`OmegaModel.BetaModel`](##ReverseMath.OmegaModel.BetaModel)). It is a model of `ATR₀` without
  `Π¹₁-CA₀`.

The other three have nonstandard numbers, because the systems that they separate have the same
ω-models:

* The countermodel for `ACA₀ ⊭ ACA₀′` consists of a nonstandard model of `𝗣𝗔` and its first-order
  definable sets. It is also the countermodel for `ACA₀ ⊭ RT` and for the other statements in the
  table that imply `ACA₀′`.
* The countermodel for `RCA₀* ⊭ RCA₀` is an initial segment of a model of `RCA₀` with a nonstandard
  number `a`: the numbers below one of `a, 2^a, 2^(2^a), …`
  ([`Model.exists_rca₀Star_not_iSigma0_one`](##ReverseMath.Model.exists_rca₀Star_not_iSigma0_one)).
* The countermodel for `RCA₀ ⊭ BΣ⁰₂` consists of the elements that are definable by `Σ₂`
  formulas in a model of `𝗣𝗔` in which `Con(𝗣𝗔)` fails, with their `Δ₁`-definable sets
  ([`Model.exists_rca₀_not_bSigma0_two`](##ReverseMath.Model.exists_rca₀_not_bSigma0_two)).

Each row is a theorem `¬(T ⊨ₛ P)`; the last column names the countermodel behind it. The base cases
are the first two rows for `RCA₀*`, `RCA₀ ⊭ BΣ⁰₂`, `RCA₀ ⊭ WKL₀`, `RCA₀ ⊭ SADS`, `RCA₀ ⊭ CADS`,
`WKL₀ ⊭ ACA₀`, `WKL₀ ⊭ COH`, `ACA₀ ⊭ ATR₀`, `ACA₀ ⊭ ACA₀′`, `ACA₀′ ⊭ ACA₀⁺`, `ACA₀⁺ ⊭ ATR₀`,
`ATR₀ ⊭ Π¹₁-CA₀` and the four rows marked (‡), together with the `Σ¹ₖ` rows, which use `ARITH` or
`omegaJumpSets` directly. The other rows follow with
[`not_entails_of_entails`](##ReverseMath.not_entails_of_entails) from a base case and an implication
of the tables above. The rows for monotone convergence, Cauchy completeness, least upper bounds and
Bolzano–Weierstrass follow from the equivalences of
[`Principles.Analysis`](##ReverseMath.Principles.Analysis) with `ACA` over `RCA₀` and from
`RCA₀ ⊬ ACA`. The rows for the Heine–Borel theorem for compact spaces and for uniform continuity,
boundedness and maxima on `[0, 1]` follow from the equivalences with `WKL` in
[`Principles.MetricHeineBorel`](##ReverseMath.Principles.MetricHeineBorel) and
[`Principles.ContinuousReversals`](##ReverseMath.Principles.ContinuousReversals) and from
`RCA₀ ⊬ WKL₀`. The row for sequential compactness follows from the equivalence with `ACA` in
[`Principles.SequentialCompactness`](##ReverseMath.Principles.SequentialCompactness) and from
`WKL₀ ⊬ ACA₀`.

The rows about countable algebra follow in the same way. All rings, fields, vector spaces and
groups in them are countable, and the rings and groups are commutative.

* The existence of prime ideals ([`Principles.PrimeIdeal`](##ReverseMath.Principles.PrimeIdeal)) and
  of orderings of formally real fields
  ([`Principles.RealFieldReversal`](##ReverseMath.Principles.RealFieldReversal)) is equivalent to
  `WKL`, and `RCA₀ ⊬ WKL₀`.
* The existence of maximal ideals
  ([`Principles.MaximalIdeal`](##ReverseMath.Principles.MaximalIdeal)), of bases of vector spaces
  ([`Principles.Basis`](##ReverseMath.Principles.Basis)) and of torsion subgroups
  ([`Principles.Torsion`](##ReverseMath.Principles.Torsion)) is equivalent to `ACA`, and
  `WKL₀ ⊬ ACA₀`.
* The uniqueness of divisible closures, the injectivity of divisible groups
  ([`Principles.DivisibleClosure`](##ReverseMath.Principles.DivisibleClosure)) and the existence of
  strong divisible closures
  ([`Principles.StrongDivisibleClosure`](##ReverseMath.Principles.StrongDivisibleClosure)) are each
  equivalent to `ACA`, and `WKL₀ ⊬ ACA₀`.

So `WKL₀` proves that every countable commutative ring has a prime ideal, but not that every such
ring has a maximal ideal.

| `T` | `P` | theorem | countermodel |
|---|---|---|---|
| `RCA₀*` | `Σ⁰₁` induction (`IΣ⁰₁`) | `not_rca₀Star_entails_iSigma0_one` (§) | nonstandard |
| `RCA₀*` | `RCA₀` | `not_rca₀Star_entails_rca₀` (§) | nonstandard |
| `RCA₀*` | increasing enumerations | `not_rca₀Star_entails_increasingEnumeration` | nonstandard |
| `RCA₀` | `WKL₀` | [`not_rca₀_entails_wkl₀`](##ReverseMath.not_rca₀_entails_wkl₀) | `REC` |
| `WKL₀` | `ACA₀` | `not_wkl₀_entails_aca₀` | `WKL₀` model |
| `WKL₀` | Higman's lemma | `not_wkl₀_entails_higmanLemma` | `WKL₀` model |
| `ACA₀` | `ATR₀` | [`not_aca₀_entails_atr₀`](##ReverseMath.not_aca₀_entails_atr₀) | `ARITH` |
| `ACA₀` | `ACA₀′` | `not_aca₀_entails_aca₀Prime` (†) | nonstandard |
| `ACA₀′` | `ACA₀⁺` | `not_aca₀Prime_entails_aca₀Plus` (†) | `ARITH` |
| `ACA₀` | `ACA₀⁺` | `not_aca₀_entails_aca₀Plus` | `ARITH` |
| `ACA₀′` | `ATR₀` | `not_aca₀Prime_entails_atr₀` | `ARITH` |
| `ACA₀⁺` | `ATR₀` | `not_aca₀Plus_entails_atr₀` (¶) | `omegaJumpSets` |
| `ACA₀⁺` | `Σ¹ₖ-AC₀` | `not_aca₀Plus_entails_sigma1AC₀` (¶) | `omegaJumpSets` |
| `ACA₀⁺` | `Π¹₁-CA₀` | `not_aca₀Plus_entails_pi11CA₀` | `omegaJumpSets` |
| `ACA₀` | `RT` | `not_aca₀_entails_rtAll` | nonstandard |
| `ACA₀` | all `ω_n^X` are well-orderings | `not_aca₀_entails_iterOmegaPowWO` | nonstandard |
| `ACA₀` | generalized Higman lemma | `not_aca₀_entails_generalizedHigman` | nonstandard |
| `RCA₀` | `ACA₀` | `not_rca₀_entails_aca₀` | `REC` |
| `WKL₀` | `ATR₀` | `not_wkl₀_entails_atr₀` | `WKL₀` model |
| `RCA₀` | `ATR₀` | `not_rca₀_entails_atr₀` | `REC` |
| `ACA₀` | `Π¹₁-CA₀` | `not_aca₀_entails_pi11CA₀` | `ARITH` |
| `WKL₀` | `Π¹₁-CA₀` | `not_wkl₀_entails_pi11CA₀` | `WKL₀` model |
| `RCA₀` | `Π¹₁-CA₀` | `not_rca₀_entails_pi11CA₀` | `REC` |
| `ACA₀` | comparability of countable well-orderings (`CWO`) | `not_aca₀_entails_cwo` | `ARITH` |
| `ACA₀` | `Σ¹₁` bounding | `not_aca₀_entails_sigma11Bounding` | `ARITH` |
| `ACA₀` | `Δ⁰₁` determinacy (of clopen games) | `not_aca₀_entails_delta01Det` | `ARITH` |
| `ACA₀` | `Σ¹₁` separation | `not_aca₀_entails_sigma11Sep` | `ARITH` |
| `ACA₀` | `Z₂` | `not_aca₀_entails_z₂` | `ARITH` |
| `WKL₀` | `Z₂` | `not_wkl₀_entails_z₂` | `WKL₀` model |
| `RCA₀` | `Z₂` | `not_rca₀_entails_z₂` | `REC` |
| `ATR₀` | `Π¹₁-CA₀` | `not_atr₀_entails_pi11CA₀` (#) | coded β-model |
| `ATR₀` | perfect kernels (`PerfectKernel`) | `not_atr₀_entails_perfectKernel` | coded β-model |
| `ATR₀` | sets belong to coded β-models | `not_atr₀_entails_codedBetaModels` | coded β-model |
| `Σ¹₁-AC₀` | `Π¹₁-CA₀` | `not_sigma1AC₀_one_entails_pi11CA₀` | coded β-model |
| `Π¹₁-CA₀` | `Δ¹₂` comprehension | `not_pi11CA₀_entails_delta1CA_two` (‡) | `hyperSets` |
| `Π¹₁-CA₀` | `Σ¹₂` comprehension | `not_pi11CA₀_entails_sigma12_comprehension` (‡) | `hyperSets` |
| `Π¹₁-CA₀` | `Σ¹₂-AC₀` | `not_pi11CA₀_entails_sigma1AC₀_two` (‡) | `hyperSets` |
| `Π¹₁-CA₀` | `Z₂` | `not_pi11CA₀_entails_z₂` (‡) | `hyperSets` |
| `Π¹₁-CA₀` | `LeastUpperBound` | `not_pi11CA₀_entails_leastUpperBound` | `hyperSets` |
| `Σ¹₁-AC₀` | `Σ¹₂-AC₀` | `not_sigma1AC₀_one_entails_sigma1AC₀_two` | `hyperSets` |
| `ATR₀` | `Σ¹₂-AC₀` | `not_atr₀_entails_sigma1AC₀_two` | `hyperSets` |
| `ATR₀` | `Z₂` | `not_atr₀_entails_z₂` | `hyperSets` |
| `ACA₀` | `Σ¹ₖ-AC₀` | `not_aca₀_entails_sigma1AC₀` (*) | `ARITH` |
| `WKL₀` | `Σ¹ₖ-AC₀` | `not_wkl₀_entails_sigma1AC₀` | `ARITH` |
| `RCA₀` | `Σ¹ₖ-AC₀` | `not_rca₀_entails_sigma1AC₀` | `ARITH` |
| `ACA₀` | `Σ¹ₖ-DC₀` | `not_aca₀_entails_sigma1DC₀` | `ARITH` |
| `WKL₀` | `Σ¹ₖ-DC₀` | `not_wkl₀_entails_sigma1DC₀` | `ARITH` |
| `RCA₀` | `Σ¹ₖ-DC₀` | `not_rca₀_entails_sigma1DC₀` | `ARITH` |
| `RCA₀` | monotone convergence (`MCT`) | `not_rca₀_entails_mct` | `REC` |
| `RCA₀` | Cauchy completeness | `not_rca₀_entails_cauchyComplete` | `REC` |
| `RCA₀` | least upper bounds (`SeqSup`) | `not_rca₀_entails_seqSup` | `REC` |
| `RCA₀` | Bolzano–Weierstrass | `not_rca₀_entails_bolzanoWeierstrass` | `REC` |
| `RCA₀` | Heine–Borel covering lemma | `not_rca₀_entails_heineBorel` | `REC` |
| `RCA₀` | Heine–Borel for compact spaces | `not_rca₀_entails_compactHeineBorel` | `REC` |
| `RCA₀` | uniform continuity on `[0, 1]` | `not_rca₀_entails_unitUniformContinuity` | `REC` |
| `RCA₀` | boundedness on `[0, 1]` | `not_rca₀_entails_unitBoundedness` | `REC` |
| `RCA₀` | maximum principle on `[0, 1]` | `not_rca₀_entails_unitMaximum` | `REC` |
| `WKL₀` | sequential compactness | `not_wkl₀_entails_compactSeqCompact` | `WKL₀` model |
| `WKL₀` | `ω^X` is a well-ordering if `X` is one | `not_wkl₀_entails_omegaPowWO` | `WKL₀` model |
| `WKL₀` | weak well-orderings are well-orderings | `not_wkl₀_entails_weakWOImpWO` | `WKL₀` model |
| `RCA₀` | prime ideals in countable rings | `not_rca₀_entails_primeIdeal` | `REC` |
| `RCA₀` | orderings of formally real fields | `not_rca₀_entails_realFieldOrderable` | `REC` |
| `WKL₀` | maximal ideals in countable rings | `not_wkl₀_entails_maximalIdeal` | `WKL₀` model |
| `WKL₀` | bases of countable vector spaces | `not_wkl₀_entails_vectorSpaceBasis` | `WKL₀` model |
| `WKL₀` | torsion subgroups of abelian groups | `not_wkl₀_entails_torsionSubgroup` | `WKL₀` model |
| `WKL₀` | divisible groups are injective | `not_wkl₀_entails_divisibleInjective` | `WKL₀` model |
| `WKL₀` | unique divisible closures | `not_wkl₀_entails_divisibleClosureUnique` | `WKL₀` model |
| `WKL₀` | strong divisible closures | `not_wkl₀_entails_strongDivisibleClosure` | `WKL₀` model |
| `WKL₀` | `RT³ₖ` (`k ≥ 2`) | `not_wkl₀_entails_rt3` | `WKL₀` model |
| `RCA₀` | `RT³ₖ` (`k ≥ 2`) | `not_rca₀_entails_rt3` | `REC` |
| `WKL₀` | `COH` | [`not_wkl₀_entails_coh`](##ReverseMath.not_wkl₀_entails_coh) | low sets |
| `WKL₀` | `ADS` | `not_wkl₀_entails_ads` | low sets |
| `WKL₀` | `CAC` | `not_wkl₀_entails_cac` | low sets |
| `WKL₀` | `RT²₂` | `not_wkl₀_entails_rt2` | low sets |
| `WKL₀` | `RTⁿₖ` (`n, k ≥ 2`) | `not_wkl₀_entails_rt` | low sets |
| `RCA₀` | `COH` | `not_rca₀_entails_coh` | low sets |
| `RCA₀` | `ADS` | `not_rca₀_entails_ads` | low sets |
| `RCA₀` | `CAC` | `not_rca₀_entails_cac` | low sets |
| `RCA₀` | `RT²₂` | `not_rca₀_entails_rt2` | low sets |
| `RCA₀` | `RTⁿₖ` (`n, k ≥ 2`) | `not_rca₀_entails_rt` | low sets |
| `RCA₀` | `SADS` | `not_rca₀_entails_sads` | `REC` |
| `RCA₀` | `CADS` | `not_rca₀_entails_cads` | `REC` |
| `RCA₀` | `Σ⁰₂` bounding (`BΣ⁰₂`) | `not_rca₀_entails_bSigma0_two` | nonstandard |

(*) [`not_aca₀_entails_sigma1AC₀`](##ReverseMath.not_aca₀_entails_sigma1AC₀) is in
[`OmegaModel.ArithChoice`](##ReverseMath.OmegaModel.ArithChoice): `ARITH` fails `Σ¹ₖ-AC` for every
`k` ([`Model.not_sigma1AC_arith`](##ReverseMath.Model.not_sigma1AC_arith)), which gives the `Σ¹ₖ`
rows. For `k ≥ 2` they also follow from `Σ¹₂-AC₀ ⇒ Π¹₁-CA₀ ⇒ ATR₀`.

(†) In [`NonstandardModel.IteratedJump`](##ReverseMath.NonstandardModel.IteratedJump).

(§) In [`NonstandardModel.ExponentialCut`](##ReverseMath.NonstandardModel.ExponentialCut).

(‡) In [`OmegaModel.Hyperjump`](##ReverseMath.OmegaModel.Hyperjump).

(¶) In [`OmegaModel.IteratedOmegaJump`](##ReverseMath.OmegaModel.IteratedOmegaJump).

(#) In [`OmegaModel.BetaModel`](##ReverseMath.OmegaModel.BetaModel).

Not covered:

* Separations between `RT²₂`, `SRT²₂`, `COH`, `ADS` and `CAC`, and between their stable and cohesive
  halves.
* Strictness of the `Σ¹ₖ-AC₀` hierarchy beyond `k = 1`: `¬(Σ¹ₖ-AC₀ ⊨ₛ Σ¹ₖ₊₁-AC₀)` for `k ≥ 2`.

## Main results

* The implications and separations of the tables. They use `Entails.trans` and
  `not_entails_of_entails` of [`Theories.Basic`](##ReverseMath.Theories.Basic).

## See also

* [`Theories.Basic`](##ReverseMath.Theories.Basic): `⊨ₛ` and the subsystems.
* [`Principles.Analytic`](##ReverseMath.Principles.Analytic): `Π¹₁-CA₀` and `Σ¹₁-CA₀`
  are equivalent.

## References

* [DzhafarovMummert2022]
* [Freund2020]
* [Hirschfeldt2014]
* [JockuschStephan1993]
* [ParisKirby1978]
* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

namespace Zoo

open FFL FFL.FirstOrder FFL.SecondOrder

/-! ## Implications -/

/-- `WKL₀` proves `RCA₀`. -/
theorem wkl₀_entails_rca₀ : WKL₀ ⊨ₛ RCA₀ := fun _ _ ↦ inferInstance

/-- `ACA₀` proves `WKL₀`. -/
theorem aca₀_entails_wkl₀ : ACA₀ ⊨ₛ WKL₀ := fun _ _ ↦ inferInstance

/-- `ATR₀` proves `ACA₀`. -/
theorem atr₀_entails_aca₀ : ATR₀ ⊨ₛ ACA₀ := fun _ _ ↦ inferInstance

/-- `ATR₀` proves `ACA₀⁺` ([Simpson2009], proof of Theorem VIII.1.13; see
[`ATR₀.exists_iterate`](##ReverseMath.ATR₀.exists_iterate)). -/
theorem atr₀_entails_aca₀Plus : ATR₀ ⊨ₛ ACA₀Plus := fun _ _ ↦ inferInstance

/-- `ACA₀⁺` proves `ACA₀′`: the `ω`-jump of a set contains its first `n` jumps, for every `n`. -/
theorem aca₀Plus_entails_aca₀Prime : ACA₀Plus ⊨ₛ ACA₀Prime := fun _ _ ↦ inferInstance

/-- `ACA₀′` proves `ACA₀`. -/
theorem aca₀Prime_entails_aca₀ : ACA₀Prime ⊨ₛ ACA₀ := fun _ _ ↦ inferInstance

/-- `Π¹₁-CA₀` proves `ATR₀` (see
[`Pi11CA₀.toATR₀`](##ReverseMath.Pi11CA₀.toATR₀)). -/
theorem pi11CA₀_entails_atr₀ : Pi11CA₀ ⊨ₛ ATR₀ := fun _ _ ↦ inferInstance

/-- `Z₂` proves `Π¹₁-CA₀`. -/
theorem z₂_entails_pi11CA₀ : Z₂ ⊨ₛ Pi11CA₀ := fun _ _ ↦ inferInstance

/-- `Σ¹ₖ-AC₀` proves `ACA₀`. -/
theorem sigma1AC₀_entails_aca₀ (k : ℕ) : Sigma1AC₀ k ⊨ₛ ACA₀ :=
  fun _ _ ↦ inferInstance

/-- `Σ¹ₖ'-AC₀` proves `Σ¹ₖ-AC₀` for `k ≤ k'`. -/
theorem sigma1AC₀_entails_of_le {k k' : ℕ} (hk : k ≤ k') :
    Sigma1AC₀ k' ⊨ₛ Sigma1AC₀ k :=
  fun _ _ ↦ Sigma1AC₀.of_le hk

/-- `Σ¹ₖ'-DC₀` proves `Σ¹ₖ-DC₀` for `k ≤ k'`. -/
theorem sigma1DC₀_entails_of_le {k k' : ℕ} (hk : k ≤ k') :
    Sigma1DC₀ k' ⊨ₛ Sigma1DC₀ k :=
  fun _ _ ↦ Sigma1DC₀.of_le hk

/-- `Σ¹ₖ-DC₀` proves `Σ¹ₖ-AC₀`. -/
theorem sigma1DC₀_entails_sigma1AC₀ (k : ℕ) :
    Sigma1DC₀ k ⊨ₛ Sigma1AC₀ k :=
  fun _ _ ↦ inferInstance

/-- `ATR₀` proves `Σ¹₁-AC₀`, the system `ACA₀` with `Σ¹₁` choice ([Simpson2009], Theorem V.8.3). -/
theorem atr₀_entails_sigma1AC₀ : ATR₀ ⊨ₛ Sigma1AC₀ 1 := fun _ _ ↦ inferInstance

/-- `Σ¹₂-AC₀` proves `Π¹₁-CA₀`, a consequence of [Simpson2009], Lemma VII.6.6 (1). -/
theorem sigma1AC₀_two_entails_pi11CA₀ : Sigma1AC₀ 2 ⊨ₛ Pi11CA₀ :=
  fun _ (h : Sigma1AC₀ 2 _) ↦ have := h; Sigma1AC₀.toPi11CA₀

/-- `ATR₀` proves `WKL₀`. -/
theorem atr₀_entails_wkl₀ : ATR₀ ⊨ₛ WKL₀ := atr₀_entails_aca₀.trans aca₀_entails_wkl₀

/-- `Z₂` proves `ATR₀`. -/
theorem z₂_entails_atr₀ : Z₂ ⊨ₛ ATR₀ := z₂_entails_pi11CA₀.trans pi11CA₀_entails_atr₀

/-- `Σ¹₂-AC₀` proves `ATR₀`. -/
theorem sigma1AC₀_two_entails_atr₀ : Sigma1AC₀ 2 ⊨ₛ ATR₀ :=
  sigma1AC₀_two_entails_pi11CA₀.trans pi11CA₀_entails_atr₀

/-- `Σ¹ₖ-DC₀` proves `ACA₀`. -/
theorem sigma1DC₀_entails_aca₀ (k : ℕ) : Sigma1DC₀ k ⊨ₛ ACA₀ :=
  fun _ _ ↦ inferInstance

/-- `ATR₀` proves the comparability of countable well-orderings ([Simpson2009], Lemma V.2.9; see
[`ATR₀.cwo`](##ReverseMath.ATR₀.cwo)). -/
theorem atr₀_entails_cwo : ATR₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CWO 𝔐 :=
  fun _ (h : ATR₀ _) ↦ have := h; ⟨inferInstance, ATR₀.cwo⟩

/-- Conversely, `RCA₀` with the comparability of countable well-orderings proves `ATR₀`
([Simpson2009], Theorem V.6.8; see [`RCA₀.atr_of_cwo`](##ReverseMath.RCA₀.atr_of_cwo)). -/
theorem cwo_entails_atr₀ : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CWO 𝔐) ⊨ₛ ATR₀ :=
  fun _ ⟨_, h⟩ ↦ RCA₀.atr₀_iff.2 (RCA₀.atr_of_cwo h)

/-- `Π¹₁-CA₀` proves that every tree has a perfect kernel, a largest subtree that branches above
each of its nodes ([Simpson2009], Theorem VI.1.3; see
[`Pi11CA₀.perfectKernel`](##ReverseMath.Pi11CA₀.perfectKernel)). -/
theorem pi11CA₀_entails_perfectKernel : Pi11CA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, PerfectKernel 𝔐 :=
  fun _ (h : Pi11CA₀ _) ↦ have := h; ⟨inferInstance, Pi11CA₀.perfectKernel⟩

/-- `RCA₀` with the statement that every tree has a perfect kernel proves `Π¹₁-CA₀` ([Simpson2009],
Theorem VI.1.3; see
[`RCA₀.perfectKernel_iff_pi11CA₀`](##ReverseMath.RCA₀.perfectKernel_iff_pi11CA₀)). -/
theorem perfectKernel_entails_pi11CA₀ : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, PerfectKernel 𝔐) ⊨ₛ Pi11CA₀ :=
  fun _ ⟨_, h⟩ ↦ RCA₀.perfectKernel_iff_pi11CA₀.1 h

/-- `Π¹₁-CA₀` proves strong `Σ¹₁` dependent choice ([Simpson2009], Theorem VII.6.9 (4)). -/
theorem pi11CA₀_entails_strongSigma1DC :
    Pi11CA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : ACA₀ 𝔐, StrongSigma1DC 𝔐 1 :=
  fun _ _ ↦ ⟨inferInstance, Pi11CA₀.strongSigma1DC⟩

/-- Strong `Σ¹₁` dependent choice implies `Π¹₁` comprehension over `ACA₀`. -/
theorem strongSigma1DC_entails_pi11CA₀ :
    (fun 𝔐 ↦ ∃ _ : ACA₀ 𝔐, StrongSigma1DC 𝔐 1) ⊨ₛ Pi11CA₀ :=
  fun _ ⟨_, h⟩ ↦ h.pi11CA₀

/-- `Π¹₁-CA₀` proves that every set belongs to a coded β-model ([Simpson2009], Theorem VII.2.10). -/
theorem pi11CA₀_entails_codedBetaModels :
    Pi11CA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : ACA₀ 𝔐, Model.CodedBetaModels 𝔐 :=
  fun _ _ ↦ ⟨inferInstance, Pi11CA₀.codedBetaModels⟩

/-- If every set belongs to a coded β-model, then `Π¹₁` comprehension holds, over `ACA₀`. -/
theorem codedBetaModels_entails_pi11CA₀ :
    (fun 𝔐 ↦ ∃ _ : ACA₀ 𝔐, Model.CodedBetaModels 𝔐) ⊨ₛ Pi11CA₀ :=
  fun _ ⟨_, h⟩ ↦ ACA₀.codedBetaModels_iff_pi11CA₀.1 h

/-- `Z₂` proves that every nonempty definable class of reals that is bounded above has a least upper
bound. -/
theorem z₂_entails_leastUpperBound : Z₂ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, LeastUpperBound 𝔐 :=
  fun 𝔐 ↦ (z₂_iff_leastUpperBound 𝔐).1

/-- The least upper bound principle for definable classes of reals implies `Z₂` over `RCA₀`. -/
theorem leastUpperBound_entails_z₂ : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, LeastUpperBound 𝔐) ⊨ₛ Z₂ :=
  fun 𝔐 ↦ (z₂_iff_leastUpperBound 𝔐).2

/-- `ACA₀` proves effective transfinite recursion: a recursion along a well-ordering defines a set
if each stage is `Δ⁰₁` in the earlier stages ([Freund2020], Theorem 5; see
[`ACA₀.etr`](##ReverseMath.ACA₀.etr)). -/
theorem aca₀_entails_etr : ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ETR 𝔐 :=
  fun _ (h : ACA₀ _) ↦ have := h; ⟨inferInstance, ACA₀.etr⟩

/-- `ATR₀` proves `Σ¹₁` bounding: for every `Σ¹₁` class of countable well-orderings there is a
well-ordering such that all of them are isomorphic to initial segments of it ([Simpson2009], Theorem
V.6.9; see [`ATR₀.sigma11Bounding`](##ReverseMath.ATR₀.sigma11Bounding)). -/
theorem atr₀_entails_sigma11Bounding : ATR₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Sigma11Bounding 𝔐 :=
  fun _ (h : ATR₀ _) ↦ have := h; ⟨inferInstance, ATR₀.sigma11Bounding⟩

/-- Conversely, `RCA₀` with `Σ¹₁` bounding proves `ATR₀` ([Simpson2009], Theorem V.6.9; see
[`RCA₀.atr_iff_sigma11Bounding`](##ReverseMath.RCA₀.atr_iff_sigma11Bounding)). -/
theorem sigma11Bounding_entails_atr₀ : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Sigma11Bounding 𝔐) ⊨ₛ ATR₀ :=
  fun _ ⟨_, h⟩ ↦ RCA₀.atr₀_iff.2 (RCA₀.atr_iff_sigma11Bounding.2 h)

/-- `ATR₀` proves `Σ⁰₁` determinacy: in every infinite game of two players with a `Σ⁰₁` winning
condition for the first player, one of the players has a winning strategy ([Simpson2009], Theorem
V.8.2; see [`ATR₀.sigma01Det`](##ReverseMath.ATR₀.sigma01Det)). -/
theorem atr₀_entails_sigma01Det : ATR₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Sigma01Det 𝔐 :=
  fun _ (h : ATR₀ _) ↦ have := h; ⟨inferInstance, ATR₀.sigma01Det⟩

/-- Conversely, `RCA₀` with `Δ⁰₁` determinacy proves `ATR₀` ([Simpson2009], Theorem V.8.7; see
[`RCA₀.atr_of_delta01Det`](##ReverseMath.RCA₀.atr_of_delta01Det)). `Δ⁰₁` determinacy is the special
case of `Σ⁰₁` determinacy in which the winning condition is also `Π⁰₁`. -/
theorem delta01Det_entails_atr₀ : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Delta01Det 𝔐) ⊨ₛ ATR₀ :=
  fun _ ⟨_, h⟩ ↦ RCA₀.atr₀_iff.2 (RCA₀.atr_of_delta01Det h)

/-- `ATR₀` proves `Σ¹₁` separation: disjoint `Σ¹₁` predicates of numbers are separated by a set
([Simpson2009], Theorem V.5.1; see [`ATR₀.sigma11Sep`](##ReverseMath.ATR₀.sigma11Sep)). -/
theorem atr₀_entails_sigma11Sep : ATR₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Sigma11Sep 𝔐 :=
  fun _ (h : ATR₀ _) ↦ have := h; ⟨inferInstance, ATR₀.sigma11Sep⟩

/-- Conversely, `RCA₀` with `Σ¹₁` separation proves `ATR₀` ([Simpson2009], Theorem V.5.1; see
[`RCA₀.atr_of_sigma11Sep`](##ReverseMath.RCA₀.atr_of_sigma11Sep)). -/
theorem sigma11Sep_entails_atr₀ : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Sigma11Sep 𝔐) ⊨ₛ ATR₀ :=
  fun _ ⟨_, h⟩ ↦ RCA₀.atr₀_iff.2 (RCA₀.atr_of_sigma11Sep h)

/-! ## Separations -/

/-- `RCA₀` does not prove the monotone convergence theorem. -/
theorem not_rca₀_entails_mct : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, MCT 𝔐) := fun h ↦
  not_rca₀_entails_aca fun 𝔐 hR ↦ by
    obtain ⟨hR', hm⟩ := h 𝔐 hR
    exact RCA₀.mct_iff_aca.1 hm

/-- `RCA₀` does not prove the Heine–Borel covering lemma for `[0, 1]`. -/
theorem not_rca₀_entails_heineBorel : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, HeineBorel 𝔐) := fun h ↦
  not_rca₀_entails_wkl₀ fun 𝔐 hR ↦ by
    obtain ⟨hR', hh⟩ := h 𝔐 hR
    exact (wkl₀_iff 𝔐).2 ⟨hR', RCA₀.heineBorel_iff_wkl.1 hh⟩

/-- `RCA₀` does not prove the Heine–Borel theorem for compact metric spaces: every sequence of open
sets covering such a space has a finite subcover. -/
theorem not_rca₀_entails_compactHeineBorel :
    ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CompactHeineBorel 𝔐) :=
  not_entails_of_entails not_rca₀_entails_wkl₀ (fun _ h ↦ h)
    fun 𝔐 h ↦ (wkl₀_iff_compactHeineBorel 𝔐).2 h

/-- `RCA₀` does not prove that every continuous function `[0, 1] → ℝ` is uniformly
continuous. -/
theorem not_rca₀_entails_unitUniformContinuity :
    ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, UnitUniformContinuity 𝔐) :=
  not_entails_of_entails not_rca₀_entails_wkl₀ (fun _ h ↦ h)
    fun 𝔐 h ↦ (wkl₀_iff_unitUniformContinuity 𝔐).2 h

/-- `RCA₀` does not prove that every continuous function `[0, 1] → ℝ` is bounded. -/
theorem not_rca₀_entails_unitBoundedness :
    ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, UnitBoundedness 𝔐) :=
  not_entails_of_entails not_rca₀_entails_wkl₀ (fun _ h ↦ h)
    fun 𝔐 h ↦ (wkl₀_iff_unitBoundedness 𝔐).2 h

/-- `RCA₀` does not prove that every continuous function `[0, 1] → ℝ` has a maximum. -/
theorem not_rca₀_entails_unitMaximum :
    ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, UnitMaximum 𝔐) :=
  not_entails_of_entails not_rca₀_entails_wkl₀ (fun _ h ↦ h)
    fun 𝔐 h ↦ (wkl₀_iff_unitMaximum 𝔐).2 h

/-- `RCA₀` does not prove sequential completeness of the reals. -/
theorem not_rca₀_entails_cauchyComplete :
    ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CauchyComplete 𝔐) := fun h ↦
  not_rca₀_entails_aca fun 𝔐 hR ↦ by
    obtain ⟨hR', hm⟩ := h 𝔐 hR
    exact RCA₀.cauchyComplete_iff_aca.1 hm

/-- `RCA₀` does not prove that bounded sequences of reals have least upper bounds. -/
theorem not_rca₀_entails_seqSup : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SeqSup 𝔐) := fun h ↦
  not_rca₀_entails_aca fun 𝔐 hR ↦ by
    obtain ⟨hR', hm⟩ := h 𝔐 hR
    exact RCA₀.seqSup_iff_aca.1 hm

/-- `RCA₀` does not prove the Bolzano–Weierstrass theorem. -/
theorem not_rca₀_entails_bolzanoWeierstrass :
    ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, BolzanoWeierstrass 𝔐) := fun h ↦
  not_rca₀_entails_aca fun 𝔐 hR ↦ by
    obtain ⟨hR', hm⟩ := h 𝔐 hR
    exact RCA₀.bolzanoWeierstrass_iff_aca.1 hm

/-- `WKL₀` does not prove `ACA₀`: a model of `ACA₀` satisfies the arithmetical comprehension
principle, which fails in some model of `WKL₀`. -/
theorem not_wkl₀_entails_aca₀ : ¬(WKL₀ ⊨ₛ ACA₀) :=
  fun h ↦ not_wkl₀_entails_aca fun 𝔐 hw ↦ (h 𝔐 hw).arith_comprehension

/-- `WKL₀` does not prove that every sequence of points of a compact metric space has a convergent
subsequence, although it proves that every sequence of open sets covering such a space has a finite
subcover. -/
theorem not_wkl₀_entails_compactSeqCompact :
    ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CompactSeqCompact 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_aca₀ (fun _ h ↦ h)
    fun 𝔐 h ↦ (aca₀_iff_compactSeqCompact 𝔐).2 h

/-- `WKL₀` does not prove that `ω^X` is a well-ordering for every well-ordering `X`. -/
theorem not_wkl₀_entails_omegaPowWO : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, OmegaPowWO 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_aca₀ (fun _ h ↦ h)
    fun 𝔐 h ↦ (aca₀_iff_omegaPowWO 𝔐).2 h

/-- `WKL₀` does not prove that every weak well-ordering is a well-ordering, as this implies `ACA`.
A linear ordering is a [weak well-ordering](##ReverseMath.Model.WeakWO) if no initial segment embeds
in a proper initial segment of itself. -/
theorem not_wkl₀_entails_weakWOImpWO : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, WeakWOImpWO 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_aca₀ (fun _ h ↦ h) weakWOImpWO_entails_aca₀

/-- `RCA₀` does not prove that every countable commutative ring has a prime ideal. -/
theorem not_rca₀_entails_primeIdeal : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, PrimeIdeal 𝔐) :=
  not_entails_of_entails not_rca₀_entails_wkl₀ (fun _ h ↦ h)
    fun 𝔐 h ↦ (wkl₀_iff_primeIdeal 𝔐).2 h

/-- `RCA₀` does not prove that every countable, formally real field is orderable. -/
theorem not_rca₀_entails_realFieldOrderable :
    ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RealFieldOrderable 𝔐) :=
  not_entails_of_entails not_rca₀_entails_wkl₀ (fun _ h ↦ h)
    fun 𝔐 h ↦ (wkl₀_iff_realFieldOrderable 𝔐).2 h

/-- `WKL₀` does not prove that every countable commutative ring has a maximal ideal, although it
proves that every such ring has a prime ideal. -/
theorem not_wkl₀_entails_maximalIdeal : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, MaximalIdeal 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_aca₀ (fun _ h ↦ h)
    fun 𝔐 h ↦ (aca₀_iff_maximalIdeal 𝔐).2 h

/-- `WKL₀` does not prove that every countable vector space has a basis. -/
theorem not_wkl₀_entails_vectorSpaceBasis :
    ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, VectorSpaceBasis 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_aca₀ (fun _ h ↦ h)
    fun 𝔐 h ↦ (aca₀_iff_vectorSpaceBasis 𝔐).2 h

/-- `WKL₀` does not prove that every countable abelian group has a subgroup that consists of its
torsion elements. -/
theorem not_wkl₀_entails_torsionSubgroup :
    ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, TorsionSubgroup 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_aca₀ (fun _ h ↦ h)
    fun 𝔐 h ↦ (aca₀_iff_torsionSubgroup 𝔐).2 h

/-- `WKL₀` does not prove that every countable divisible abelian group is injective. -/
theorem not_wkl₀_entails_divisibleInjective :
    ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, DivisibleInjective 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_aca₀ (fun _ h ↦ h)
    fun 𝔐 h ↦ (aca₀_iff_divisibleInjective 𝔐).2 h

/-- `WKL₀` does not prove that the divisible closure of a countable abelian group is unique,
although `RCA₀` proves that it exists. -/
theorem not_wkl₀_entails_divisibleClosureUnique :
    ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, DivisibleClosureUnique 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_aca₀ (fun _ h ↦ h)
    fun 𝔐 h ↦ (aca₀_iff_divisibleClosureUnique 𝔐).2 h

/-- `WKL₀` does not prove that every countable abelian group has a strong divisible closure. -/
theorem not_wkl₀_entails_strongDivisibleClosure :
    ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, StrongDivisibleClosure 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_aca₀ (fun _ h ↦ h)
    fun 𝔐 h ↦ (aca₀_iff_strongDivisibleClosure 𝔐).2 h

/-- `RCA₀` does not prove `ACA₀`, as `ACA₀` proves `WKL₀`. -/
theorem not_rca₀_entails_aca₀ : ¬(RCA₀ ⊨ₛ ACA₀) :=
  not_entails_of_entails not_rca₀_entails_wkl₀ (fun _ h ↦ h) aca₀_entails_wkl₀

/-- `WKL₀` does not prove Higman's lemma, as Higman's lemma implies `ACA₀` over `RCA₀`. -/
theorem not_wkl₀_entails_higmanLemma : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, HigmanLemma 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_aca₀ (fun _ h ↦ h) higmanLemma_entails_aca₀

open FFL.FirstOrder.Arithmetic in
/-- `WKL₀` does not prove `RT³ₖ` for any standard `k ≥ 2`: `RT³₂` implies `ACA₀`
([`rt3_entails_aca₀`](##ReverseMath.rt3_entails_aca₀)). -/
theorem not_wkl₀_entails_rt3 {k : ℕ} (hk : 2 ≤ k) :
    ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT3 𝔐 k) :=
  not_entails_of_entails not_wkl₀_entails_aca₀ (fun _ h ↦ h)
    fun _ ⟨h, hk'⟩ ↦ rt3_entails_aca₀ _ ⟨h, hk'.mono (by exact_mod_cast hk)⟩

open FFL.FirstOrder.Arithmetic in
/-- `RCA₀` does not prove `RT³ₖ` for any standard `k ≥ 2`. -/
theorem not_rca₀_entails_rt3 {k : ℕ} (hk : 2 ≤ k) :
    ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT3 𝔐 k) :=
  not_entails_of_entails not_rca₀_entails_aca₀ (fun _ h ↦ h)
    fun _ ⟨h, hk'⟩ ↦ rt3_entails_aca₀ _ ⟨h, hk'.mono (by exact_mod_cast hk)⟩

open FFL.FirstOrder.Arithmetic in
/-- `WKL₀` does not prove `RTⁿₖ` for any standard `n, k ≥ 2`: over `RCA₀`, `RTⁿₖ` implies `RT²₂`
([`RT.of_le`](##ReverseMath.RT.of_le) for the exponent, [`RT.mono`](##ReverseMath.RT.mono) for the
colors), which `WKL₀` does not prove. -/
theorem not_wkl₀_entails_rt {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT 𝔐 n k) :=
  not_entails_of_entails not_wkl₀_entails_rt2 (fun _ h ↦ h) fun _ ⟨h, hr⟩ ↦
    ⟨h, RCA₀.rt_two_iff.1 ((hr.mono (by exact_mod_cast hk)).of_le hn)⟩

/-- `RCA₀` does not prove `COH` ([JockuschStephan1993]; [Hirschfeldt2014], Exercise 6.33), as the
stronger system `WKL₀` does not. -/
theorem not_rca₀_entails_coh : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, COH 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_coh wkl₀_entails_rca₀ fun _ h ↦ h

/-- `RCA₀` does not prove `ADS`, as `WKL₀` does not. -/
theorem not_rca₀_entails_ads : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADS 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_ads wkl₀_entails_rca₀ fun _ h ↦ h

/-- `RCA₀` does not prove `CAC`, as `WKL₀` does not. -/
theorem not_rca₀_entails_cac : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CAC 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_cac wkl₀_entails_rca₀ fun _ h ↦ h

open FFL.FirstOrder.Arithmetic in
/-- `RCA₀` does not prove `RT²₂`, as `WKL₀` does not. -/
theorem not_rca₀_entails_rt2 : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 2) :=
  not_entails_of_entails not_wkl₀_entails_rt2 wkl₀_entails_rca₀ fun _ h ↦ h

open FFL.FirstOrder.Arithmetic in
/-- `RCA₀` does not prove `RTⁿₖ` for any standard `n, k ≥ 2`, as `WKL₀` does not. -/
theorem not_rca₀_entails_rt {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT 𝔐 n k) :=
  not_entails_of_entails (not_wkl₀_entails_rt hn hk) wkl₀_entails_rca₀ fun _ h ↦ h

/-- **`RCA₀` does not prove `SADS`** ([Hirschfeldt2014], Theorem 9.11 and Exercise 9.12):
Tennenbaum's ordering is a computable stable linear ordering without a computable infinite
ascending or descending sequence, so `SADS` fails in `REC`, a model of `RCA₀`. -/
theorem not_rca₀_entails_sads : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SADS 𝔐) := fun h ↦
  Model.not_sads_rec (h Model.REC inferInstance).2

/-- **`RCA₀` does not prove `CADS`** ([Hirschfeldt2014], Exercise 9.13): Lerman's ordering is a
computable linear ordering that is stable on no infinite computable set, so `CADS` fails in `REC`,
a model of `RCA₀`. -/
theorem not_rca₀_entails_cads : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CADS 𝔐) := fun h ↦
  Model.not_cads_rec (h Model.REC inferInstance).2

/-- `RCA₀` does not prove `Σ⁰₂` bounding `BΣ⁰₂`: the case `n = 1` of Parsons' theorem
`IΣ⁰ₙ ⊬ BΣ⁰ₙ₊₁` ([ParisKirby1978]; [DzhafarovMummert2022], Theorem 6.3.4). The countermodel
([`Model.exists_rca₀_not_bSigma0_two`](##ReverseMath.Model.exists_rca₀_not_bSigma0_two)) consists
of the elements that are definable by `Σ₂` formulas in a model of `𝗣𝗔` in which `Con(𝗣𝗔)` fails,
with their `Δ₁`-definable sets. -/
theorem not_rca₀_entails_bSigma0_two : ¬(RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, BSigma0 2 𝔐) := by
  obtain ⟨𝔐, h𝔐, hB⟩ := Model.exists_rca₀_not_bSigma0_two
  exact not_entails_of_model 𝔐 h𝔐 fun ⟨_, h⟩ ↦ hB h

/-- `WKL₀` does not prove `ATR₀`, as `ATR₀` proves `ACA₀`. -/
theorem not_wkl₀_entails_atr₀ : ¬(WKL₀ ⊨ₛ ATR₀) :=
  not_entails_of_entails not_wkl₀_entails_aca₀ (fun _ h ↦ h) atr₀_entails_aca₀

/-- `RCA₀` does not prove `ATR₀`, as `ATR₀` proves `WKL₀`. -/
theorem not_rca₀_entails_atr₀ : ¬(RCA₀ ⊨ₛ ATR₀) :=
  not_entails_of_entails not_rca₀_entails_wkl₀ (fun _ h ↦ h) atr₀_entails_wkl₀

/-- `ACA₀` does not prove `ACA₀⁺`, as even the stronger `ACA₀′` does not. -/
theorem not_aca₀_entails_aca₀Plus : ¬(ACA₀ ⊨ₛ ACA₀Plus) :=
  not_entails_of_entails not_aca₀Prime_entails_aca₀Plus aca₀Prime_entails_aca₀ fun _ h ↦ h

/-- `ACA₀` does not prove Ramsey's theorem `RT` for all exponents of the model ([Hirschfeldt2014],
Corollary 6.24), as `RT` implies `ACA₀′`. By contrast, `ACA₀` proves `RTⁿₖ` for each standard `n`
([`ACA₀.rt`](##ReverseMath.ACA₀.rt)). -/
theorem not_aca₀_entails_rtAll : ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RTAll 𝔐) :=
  not_entails_of_entails not_aca₀_entails_aca₀Prime (fun _ h ↦ h) rtAll_entails_aca₀Prime

/-- `ACA₀` does not prove that the iterated ordinal powers `ω_n^X` of every well-ordering `X` are
well-orderings, for all numbers `n` of the model, as this implies `ACA₀′`. Here `ω_0^X = X` and
`ω_{n+1}^X = ω^(ω_n^X)`. By contrast, `ACA₀` proves it for each standard `n`
([`ACA₀.wo_iterOmegaPow`](##ReverseMath.ACA₀.wo_iterOmegaPow)). -/
theorem not_aca₀_entails_iterOmegaPowWO :
    ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, IterOmegaPowWO 𝔐) :=
  not_entails_of_entails not_aca₀_entails_aca₀Prime (fun _ h ↦ h) iterOmegaPowWO_entails_aca₀Prime

/-- `ACA₀` does not prove the generalized Higman lemma, "if `Q` is a [better
quasi-ordering](##ReverseMath.Model.BQO), then so is the ordering of the finite sequences in `Q`"
([Freund2024], Corollary 7), as it implies `ACA₀′`. By contrast, `ACA₀` proves Higman's lemma, the
same statement for well quasi-orderings ([Simpson2009], Theorem X.3.22; not formalized here). -/
theorem not_aca₀_entails_generalizedHigman :
    ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, GeneralizedHigman 𝔐) :=
  not_entails_of_entails not_aca₀_entails_aca₀Prime (fun _ h ↦ h)
    generalizedHigman_entails_aca₀Prime

/-- `ACA₀′` does not prove `ATR₀`, as `ATR₀` proves `ACA₀⁺`. -/
theorem not_aca₀Prime_entails_atr₀ : ¬(ACA₀Prime ⊨ₛ ATR₀) :=
  not_entails_of_entails not_aca₀Prime_entails_aca₀Plus (fun _ h ↦ h) atr₀_entails_aca₀Plus

/-- `ACA₀` does not prove `Π¹₁-CA₀`, as `Π¹₁-CA₀` proves `ATR₀`. -/
theorem not_aca₀_entails_pi11CA₀ : ¬(ACA₀ ⊨ₛ Pi11CA₀) :=
  not_entails_of_entails not_aca₀_entails_atr₀ (fun _ h ↦ h) pi11CA₀_entails_atr₀

/-- `ACA₀⁺` does not prove `Π¹₁-CA₀`, as `Π¹₁-CA₀` proves `ATR₀`. -/
theorem not_aca₀Plus_entails_pi11CA₀ : ¬(ACA₀Plus ⊨ₛ Pi11CA₀) :=
  not_entails_of_entails not_aca₀Plus_entails_atr₀ (fun _ h ↦ h) pi11CA₀_entails_atr₀

/-- `WKL₀` does not prove `Π¹₁-CA₀`. -/
theorem not_wkl₀_entails_pi11CA₀ : ¬(WKL₀ ⊨ₛ Pi11CA₀) :=
  not_entails_of_entails not_wkl₀_entails_atr₀ (fun _ h ↦ h) pi11CA₀_entails_atr₀

/-- `RCA₀` does not prove `Π¹₁-CA₀`. -/
theorem not_rca₀_entails_pi11CA₀ : ¬(RCA₀ ⊨ₛ Pi11CA₀) :=
  not_entails_of_entails not_rca₀_entails_atr₀ (fun _ h ↦ h) pi11CA₀_entails_atr₀

/-- `ACA₀` does not prove that any two countable well-orderings are comparable, as comparability
implies `ATR₀` over `RCA₀`. -/
theorem not_aca₀_entails_cwo : ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CWO 𝔐) :=
  not_entails_of_entails not_aca₀_entails_atr₀ (fun _ h ↦ h) cwo_entails_atr₀

/-- `ACA₀` does not prove `Σ¹₁` bounding, as `Σ¹₁` bounding implies `ATR₀` over `RCA₀`. -/
theorem not_aca₀_entails_sigma11Bounding :
    ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Sigma11Bounding 𝔐) :=
  not_entails_of_entails not_aca₀_entails_atr₀ (fun _ h ↦ h) sigma11Bounding_entails_atr₀

/-- `ACA₀` does not prove `Δ⁰₁` determinacy, as `Δ⁰₁` determinacy implies `ATR₀` over `RCA₀`. So in
the model `ARITH` of the arithmetical sets there is a clopen game in which neither player has a
winning strategy. -/
theorem not_aca₀_entails_delta01Det : ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Delta01Det 𝔐) :=
  not_entails_of_entails not_aca₀_entails_atr₀ (fun _ h ↦ h) delta01Det_entails_atr₀

/-- `ACA₀` does not prove `Σ¹₁` separation, as `Σ¹₁` separation implies `ATR₀` over `RCA₀`. -/
theorem not_aca₀_entails_sigma11Sep : ¬(ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, Sigma11Sep 𝔐) :=
  not_entails_of_entails not_aca₀_entails_atr₀ (fun _ h ↦ h) sigma11Sep_entails_atr₀

/-- `ACA₀` does not prove `Z₂`. -/
theorem not_aca₀_entails_z₂ : ¬(ACA₀ ⊨ₛ Z₂) :=
  not_entails_of_entails not_aca₀_entails_atr₀ (fun _ h ↦ h) z₂_entails_atr₀

/-- `WKL₀` does not prove `Z₂`. -/
theorem not_wkl₀_entails_z₂ : ¬(WKL₀ ⊨ₛ Z₂) :=
  not_entails_of_entails not_wkl₀_entails_atr₀ (fun _ h ↦ h) z₂_entails_atr₀

/-- `RCA₀` does not prove `Z₂`. -/
theorem not_rca₀_entails_z₂ : ¬(RCA₀ ⊨ₛ Z₂) :=
  not_entails_of_entails not_rca₀_entails_atr₀ (fun _ h ↦ h) z₂_entails_atr₀

/-- `ATR₀` does not prove `Σ¹₂` choice, as even the stronger `Π¹₁-CA₀` does not. -/
theorem not_atr₀_entails_sigma1AC₀_two : ¬(ATR₀ ⊨ₛ Sigma1AC₀ 2) :=
  not_entails_of_entails not_pi11CA₀_entails_sigma1AC₀_two pi11CA₀_entails_atr₀ fun _ h ↦ h

/-- `Σ¹₁-AC₀` does not prove `Σ¹₂` choice, because `ATR₀` proves `Σ¹₁-AC₀` but not `Σ¹₂-AC₀`. So the
step from `k = 1` to `k = 2` in the hierarchy of the systems `Σ¹ₖ-AC₀` is strict. -/
theorem not_sigma1AC₀_one_entails_sigma1AC₀_two : ¬(Sigma1AC₀ 1 ⊨ₛ Sigma1AC₀ 2) :=
  not_entails_of_entails not_atr₀_entails_sigma1AC₀_two atr₀_entails_sigma1AC₀ fun _ h ↦ h

/-- `Σ¹₁-AC₀` does not prove `Π¹₁-CA₀`, as even the stronger `ATR₀` does not. -/
theorem not_sigma1AC₀_one_entails_pi11CA₀ : ¬(Sigma1AC₀ 1 ⊨ₛ Pi11CA₀) :=
  not_entails_of_entails not_atr₀_entails_pi11CA₀ atr₀_entails_sigma1AC₀ fun _ h ↦ h

/-- `ATR₀` does not prove that every tree has a perfect kernel, as this implies `Π¹₁` comprehension.
-/
theorem not_atr₀_entails_perfectKernel :
    ¬(ATR₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, PerfectKernel 𝔐) :=
  not_entails_of_entails not_atr₀_entails_pi11CA₀ (fun _ h ↦ h) perfectKernel_entails_pi11CA₀

/-- `ATR₀` does not prove that every set belongs to a coded β-model ([Simpson2009], Corollary
VII.2.8), as this implies `Π¹₁` comprehension. -/
theorem not_atr₀_entails_codedBetaModels :
    ¬(ATR₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : ACA₀ 𝔐, Model.CodedBetaModels 𝔐) :=
  not_entails_of_entails not_atr₀_entails_pi11CA₀ (fun _ h ↦ h) codedBetaModels_entails_pi11CA₀

/-- `Π¹₁-CA₀` does not prove the least upper bound principle for definable classes of reals, as the
principle implies `Z₂`. -/
theorem not_pi11CA₀_entails_leastUpperBound :
    ¬(Pi11CA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, LeastUpperBound 𝔐) :=
  not_entails_of_entails not_pi11CA₀_entails_z₂ (fun _ h ↦ h) leastUpperBound_entails_z₂

/-- `RCA₀*` does not prove that every infinite set has a strictly increasing enumeration, as over
`RCA₀*` this is equivalent to `RCA₀` (see
[`IncreasingEnumeration`](##ReverseMath.IncreasingEnumeration)). -/
theorem not_rca₀Star_entails_increasingEnumeration :
    ¬(@RCA₀Star ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀Star 𝔐, IncreasingEnumeration 𝔐) := fun h ↦
  not_rca₀Star_entails_rca₀ fun 𝔐 h𝔐 ↦
    let ⟨_, hE⟩ := h 𝔐 h𝔐
    RCA₀Star.increasingEnumeration_iff_rca₀.1 hE

/-- `ATR₀` does not prove `Z₂`, as even the stronger `Π¹₁-CA₀` does not. -/
theorem not_atr₀_entails_z₂ : ¬(ATR₀ ⊨ₛ Z₂) :=
  not_entails_of_entails not_pi11CA₀_entails_z₂ pi11CA₀_entails_atr₀ fun _ h ↦ h

/-- For `k ≥ 2`, `Σ¹ₖ-AC₀` proves `ATR₀` (through `Σ¹₂-AC₀`). -/
theorem sigma1AC₀_entails_atr₀ {k : ℕ} (hk : 2 ≤ k) : Sigma1AC₀ k ⊨ₛ ATR₀ :=
  (sigma1AC₀_entails_of_le hk).trans sigma1AC₀_two_entails_atr₀

/-- `WKL₀` does not prove `Σ¹ₖ-AC₀`, for every `k`: `ACA₀` proves `WKL₀`. -/
theorem not_wkl₀_entails_sigma1AC₀ (k : ℕ) : ¬(WKL₀ ⊨ₛ Sigma1AC₀ k) :=
  not_entails_of_entails (not_aca₀_entails_sigma1AC₀ k) aca₀_entails_wkl₀ (fun _ h ↦ h)

/-- `RCA₀` does not prove `Σ¹ₖ-AC₀`, for every `k`: `ACA₀` proves `RCA₀`. -/
theorem not_rca₀_entails_sigma1AC₀ (k : ℕ) : ¬(RCA₀ ⊨ₛ Sigma1AC₀ k) :=
  not_entails_of_entails (not_aca₀_entails_sigma1AC₀ k) (fun _ h ↦ h.toRCA₀)
    (fun _ h ↦ h)

/-- `ACA₀` does not prove `Σ¹ₖ-DC₀`, for every `k`, as `Σ¹ₖ-DC₀` proves `Σ¹ₖ-AC₀`. -/
theorem not_aca₀_entails_sigma1DC₀ (k : ℕ) : ¬(ACA₀ ⊨ₛ Sigma1DC₀ k) :=
  not_entails_of_entails (not_aca₀_entails_sigma1AC₀ k) (fun _ h ↦ h)
    (sigma1DC₀_entails_sigma1AC₀ k)

/-- `WKL₀` does not prove `Σ¹ₖ-DC₀`, for every `k`. -/
theorem not_wkl₀_entails_sigma1DC₀ (k : ℕ) : ¬(WKL₀ ⊨ₛ Sigma1DC₀ k) :=
  not_entails_of_entails (not_aca₀_entails_sigma1DC₀ k) aca₀_entails_wkl₀ (fun _ h ↦ h)

/-- `RCA₀` does not prove `Σ¹ₖ-DC₀`, for every `k`. -/
theorem not_rca₀_entails_sigma1DC₀ (k : ℕ) : ¬(RCA₀ ⊨ₛ Sigma1DC₀ k) :=
  not_entails_of_entails (not_aca₀_entails_sigma1DC₀ k) (fun _ h ↦ h.toRCA₀)
    (fun _ h ↦ h)

end Zoo

end ReverseMath
