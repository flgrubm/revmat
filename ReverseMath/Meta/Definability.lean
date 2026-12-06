module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.TryThis
public meta import ReverseMath.Meta.Rules
public import ReverseMath.Model.Definable

/-!
# The `rm_definability` tactic

`rm_definability` proves goals `𝔐.Definable c fun v ↦ φ v` (and `DefinablePred`, `DefinableRel`,
`DeltaDefinable`, `Model.DefinableFn`, `Model.TermFn`) by one pass over `φ`, dispatching on the
head symbol of each subformula, in the manner of Mathlib's `fun_prop`. Each step applies one
closure lemma whose arguments are read off the formula, so the cost is linear in the size of the
formula and does not depend on the hypotheses in context, which are only indexed once. The side
conditions of comprehension and induction ([Simpson2009], §I.2) are proved this way.

## Main definitions

* `rm_definability`: the tactic. `rm_definability?` also prints the proof term it found.
* `proveDefinability`: the procedure behind the tactic, on goal expressions.

## How it works

* Connectives `∧ ∨ ¬ → ↔` and the formula classes: the class of a subformula is determined by
  its position (`¬` and the left of `→` flip `Σ` and `Π`; `↔` needs both).
* Number quantifiers: a bounded `∀ x < t` (also `∃`, `≤`) is read as bounded first, with a term
  bound or, at levels `≥ 1`, a definable function as bound; an unbounded `∀` in a `Σ⁰ₛ` goal (or
  `∃` in `Π⁰ₛ`) drops to `Π⁰ₛ₋₁` (`Σ⁰ₛ₋₁`). In `.arith` and `.all` goals, connectives and
  quantifiers are arithmetical. In `Σ¹ₛ` and `Π¹ₛ` goals the same holds for a subformula without
  set quantifiers and without hypotheses about analytical classes (the test is syntactic, memoized
  by subterm, so linear in total); the others are *analytical* and read as below.
* A subformula not mentioning the variables is a parameter (`Definable.const`).
* Atomic formulas and function terms: the lemmas tagged `@[rm_definability]` for the head symbol
  ([`Meta.Rules`](##ReverseMath.Meta.Rules)), tried in order.
* Hypotheses: `X ∈ 𝔐.sets`, `f ∈ 𝔐.funs`, and definability hypotheses, possibly quantified
  (`∀ n, 𝔐.DefinablePred c (P n)`): an atomic formula `θ t₁ … tₘ` is matched against a hypothesis
  `𝔐.Definable c' fun w ↦ θ (w i₁) … (w iₘ)`, so terms and definable functions can be substituted
  into it in any order, and its class converted (`Σ⁰₀` to every class, `Σ⁰ₛ` to `Σ⁰ₛ₊₁` and
  `Π⁰ₛ₊₁`, arithmetical to analytical). Function hypotheses `DefinableFn fun v ↦ g (v 0) (v 1)`
  are used in the same way.
* Otherwise an atomic formula or term whose head is a definition is unfolded, a few times at most
  (e.g. `≤` in models without `𝗣𝗔⁻`, where it means `x = y ∨ x < y`).
* Families ([`Model.Uniform`](##ReverseMath.Model.Uniform)): a goal
  `𝔐.UDefinable c fun X v ↦ φ X v` is proved by the same pass with the lemmas of the same names
  about `UDefinable`. A subformula not mentioning the set variable `X` is proved definable as
  above and lifted; the new atom is `t ∈ X`. A hypothesis `𝔐.UDefinable c fun Y w ↦ Θ Y (w 0)`
  about a family is used for atomic formulas `Θ S t`: by substitution of `t` when `S` is the set
  variable, otherwise, in the arithmetical class, by substitution of the family of sets `S`
  (`comp_family`), whose membership is proved arithmetical in turn.
* Analytical formulas (`Σ¹ₛ`, `Π¹ₛ`, plain and uniform): a set quantifier `∀ Y ∈ 𝔐.sets, φ Y v`
  in a `Π¹ₛ` goal (`∃` in `Σ¹ₛ`) with `φ` uniformly arithmetical (`Definable.all_sets`,
  `exs_sets`); above it, `∧` and `∨` (`sigma1_and`, `sigma1_or`, `pi1_and`, `pi1_or`), `¬` (the
  class flips: `not_pi1`, `not_sigma1`) and `→` (`sigma1_imp`, `pi1_imp`) of
  [`Model.Analytical`](##ReverseMath.Model.Analytical), whose side condition `𝔐.sets.Nonempty` is
  closed by a hypothesis or by an instance `RCA₀ 𝔐`; number quantifiers `∃x₁ … ∃xₘ` in front of
  `∃ Y ∈ 𝔐.sets` (`∀` in front of `∀`) with arithmetical matrix move behind the set quantifier
  (`Definability.exs_comm`, `all_comm`). A hypothesis `Θ : 𝔐.UDefinablePred (𝚺¹ s)` gives atoms
  `Θ S t` for a set `S` that depends on the set variable only (`analHier_comp_set`); `S` depending
  on number variables works for arithmetical `Θ` only.
  Not handled: `↔`, a number quantifier over a set quantifier of the other polarity or over a
  conjunction (these need choice, see `Sigma1AC`), and a set quantifier over a formula that
  mentions the set variable of a family (a family has one).

There is no search: the only alternatives are the rules for one head symbol and the hypotheses
about one head symbol, and these fail early (a term premise fails syntactically). When it fails,
the error names the atomic formula or term it could not handle and what was tried.

## See also

* [`Model.Definable`](##ReverseMath.Model.Definable): the closure lemmas for predicates.
* [`Model.DefinableFn`](##ReverseMath.Model.DefinableFn): the closure lemmas and rules for
  functions.
* [`Meta.Rules`](##ReverseMath.Meta.Rules): the `@[rm_definability]` attribute.

## References

* [Simpson2009]
-/

public meta section

namespace ReverseMath.Definability

open Lean Meta Elab Tactic

/-! ### Formula classes -/

/-- The polarity of an arithmetical class. -/
private inductive Pol where
  | sigma
  | pi
  /-- `Polarity.alt Γ` for a polarity `Γ` that is not a constant. -/
  | alt (Γ : Expr)
  /-- A polarity that is not a constant, typically a variable. -/
  | var (Γ : Expr)

private def sigmaExpr : Expr :=
  mkApp2 (mkConst ``FFL.SigmaSymbol.sigma [Level.zero]) (mkConst ``FFL.Polarity)
    (mkConst ``FFL.Polarity.instSigmaSymbol)

private def piExpr : Expr :=
  mkApp2 (mkConst ``FFL.PiSymbol.pi [Level.zero]) (mkConst ``FFL.Polarity)
    (mkConst ``FFL.Polarity.instPiSymbol)

private def Pol.toExpr : Pol → Expr
  | .sigma => sigmaExpr
  | .pi => piExpr
  | .alt Γ => mkApp (mkConst ``FFL.Polarity.alt) Γ
  | .var Γ => Γ

private partial def parsePol (Γ : Expr) : MetaM Pol := do
  let Γ ← instantiateMVars Γ
  if Γ.isAppOfArity ``FFL.Polarity.alt 1 then
    match ← parsePol Γ.appArg! with
    | .sigma => return .pi
    | .pi => return .sigma
    | _ => return .alt Γ.appArg!
  match (← whnfD Γ).constName? with
  | some ``FFL.Polarity.sigma => return .sigma
  | some ``FFL.Polarity.pi => return .pi
  | _ => return .var Γ

/-- A formula class: `arithHier Γ s` with the level `s` as a literal when it evaluates to one. -/
private inductive Cls where
  | hier (Γ : Pol) (s : Expr) (n : Option Nat)
  | arith
  | anal (Γ s : Expr)
  | all
  /-- A class that is not a constructor application, typically a variable. -/
  | other (c : Expr)

private def Cls.toExpr : Cls → Expr
  | .hier Γ s _ => mkApp2 (mkConst ``FormulaClass.arithHier) Γ.toExpr s
  | .arith => mkConst ``FormulaClass.arith
  | .anal Γ s => mkApp2 (mkConst ``FormulaClass.analHier) Γ s
  | .all => mkConst ``FormulaClass.all
  | .other c => c

private def parseLevel (s : Expr) : MetaM (Expr × Option Nat) := do
  match ← (evalNat (← instantiateMVars s)).run with
  | some n => return (mkNatLit n, some n)
  | none => return (s, none)

private def parseClass (c : Expr) : MetaM Cls := do
  let c ← instantiateMVars c
  let c ← if c.getAppFn.isConst then pure c else whnfR c
  match c.getAppFnArgs with
  | (``FormulaClass.arithHier, #[Γ, s]) =>
    let (s, n) ← parseLevel s
    return .hier (← parsePol Γ) s n
  | (``FormulaClass.arith, #[]) => return .arith
  | (``FormulaClass.analHier, #[Γ, s]) => return .anal Γ s
  | (``FormulaClass.all, #[]) => return .all
  | _ => return .other c

/-! ### Hypotheses -/

/-- A definability hypothesis, possibly quantified, with the head symbol of its predicate or
function. -/
private structure Fact where
  proof : Expr
  type : Expr
  head : Name
  /-- Whether the class of the hypothesis is `𝚺¹ s` or `𝚷¹ s`. -/
  anal : Bool := false

/-- What the tactic knows about the context. -/
private structure Ctx where
  model : Expr
  univ : Level
  /-- Sets `X` with a proof of `X ∈ 𝔐.sets`. -/
  sets : Array (Expr × Expr)
  preds : Array Fact
  fns : Array Fact
  /-- Uniform definability hypotheses `𝔐.UDefinable c fun Y w ↦ Θ Y …` about families. -/
  fams : Array Fact
  /-- The heads of the hypotheses about analytical classes `𝚺¹ s`, `𝚷¹ s`. -/
  analHeads : NameSet := {}
  /-- Memo of `hasAnalytic`, by subterm. -/
  analCache : IO.Ref (Std.HashMap Expr Bool)
  /-- The set variable `X`, while proving a uniform goal `𝔐.UDefinable c fun X v ↦ …`. -/
  setVar : Option Expr := none

private abbrev M := ReaderT Ctx MetaM

/-- The name identifying a constant or a free variable at the head of a formula or term. -/
private def headName? (e : Expr) : Option Name :=
  match e.getAppFn with
  | .const n _ => some n
  | .fvar id => some id.name
  | _ => none

/-- The head of the body of a predicate or function `fun v ↦ …` (or of the predicate itself). -/
private def lamHead? (P : Expr) : Option Name :=
  match P with
  | .lam _ _ b _ => headName? b
  | _ => headName? P

private def definableFnName : Name := `ReverseMath.Model.DefinableFn

/-- Uniform definability ([`Model.Uniform`](##ReverseMath.Model.Uniform), which this file does not
import). -/
private def udefinableName : Name := `ReverseMath.Model.UDefinable

/-- The head of the body of a family `fun X v ↦ …`, under all its binders. -/
private def famHead? : Expr → Option Name
  | .lam _ _ b _ => famHead? b
  | e => headName? e

/-- Indexes the hypotheses: sets, functions of the model, definability hypotheses. -/
private def mkCtx (model : Expr) (univ : Level) : MetaM Ctx := do
  let mut sets := #[]
  let mut preds := #[]
  let mut fns := #[]
  let mut fams := #[]
  let env ← getEnv
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let r ← forallTelescope ty fun xs concl ↦ do
      let concl ← whnfR concl
      let pf := mkAppN d.toExpr xs
      match concl.getAppFnArgs with
      | (``Model.Definable, #[_, c, _, P]) =>
        let some head := lamHead? P | return ([], [], [], [])
        let anal := (← parseClass c) matches .anal ..
        return ([], [{ proof := d.toExpr, type := ← mkForallFVars xs concl, head, anal }], [], [])
      | (``Model.DeltaDefinable, #[𝔐, s, k, P]) =>
        let some head := lamHead? P | return ([], [], [], [])
        let tσ := mkAppN (mkConst ``Model.Definable [univ])
          #[𝔐, Cls.toExpr (.hier .sigma s none), k, P]
        let tπ := mkAppN (mkConst ``Model.Definable [univ])
          #[𝔐, Cls.toExpr (.hier .pi s none), k, P]
        return ([], [
          { proof := ← mkLambdaFVars xs (mkApp3 (mkConst ``And.left) tσ tπ pf),
            type := ← mkForallFVars xs tσ, head },
          { proof := ← mkLambdaFVars xs (mkApp3 (mkConst ``And.right) tσ tπ pf),
            type := ← mkForallFVars xs tπ, head }], [], [])
      | (``Membership.mem, #[_, _, _, S, X]) =>
        unless xs.isEmpty do return ([], [], [], [])
        if S.isAppOfArity ``Model.sets 1 then return ([(X, d.toExpr)], [], [], [])
        -- `F ∈ 𝔐.funs` makes `F` a definable function (`RCA0/Functions.lean`)
        if S.isAppOf `ReverseMath.Model.funs &&
            env.contains `ReverseMath.Model.DefinableFn.of_mem_funs then
          let some head := headName? X | return ([], [], [], [])
          try
            let pf ← mkAppM `ReverseMath.Model.DefinableFn.of_mem_funs #[d.toExpr]
            return ([], [], [{ proof := pf, type := ← inferType pf, head }], [])
          catch _ => return ([], [], [], [])
        return ([], [], [], [])
      | (n, #[_, c, _, Θ]) =>
        unless n == udefinableName do return ([], [], [], [])
        let some head := famHead? Θ | return ([], [], [], [])
        let anal := (← parseClass c) matches .anal ..
        return ([], [], [], [{ proof := d.toExpr, type := ← mkForallFVars xs concl, head, anal }])
      | (n, #[_, _, f]) =>
        unless n == definableFnName do return ([], [], [], [])
        let some head := lamHead? f | return ([], [], [], [])
        return ([], [], [{ proof := d.toExpr, type := ← mkForallFVars xs concl, head }], [])
      | _ => return ([], [], [], [])
    sets := sets ++ r.1.toArray
    preds := preds ++ r.2.1.toArray
    fns := fns ++ r.2.2.1.toArray
    fams := fams ++ r.2.2.2.toArray
  let analHeads := (preds ++ fams).foldl (init := ({} : NameSet)) fun hs f ↦
    if f.anal then hs.insert f.head else hs
  return { model, univ, sets, preds, fns, fams, analHeads, analCache := ← IO.mkRef {} }

/-! ### Building goals -/

private def mkDefinable (c k P : Expr) : M Expr := do
  let ctx ← read
  return mkAppN (mkConst ``Model.Definable [ctx.univ]) #[ctx.model, c, k, P]

private def mkDefinableFn (k f : Expr) : M Expr := do
  let ctx ← read
  return mkAppN (mkConst definableFnName [ctx.univ]) #[ctx.model, k, f]

private def mkTermFn (k f : Expr) : M Expr := do
  let ctx ← read
  return mkAppN (mkConst ``Model.TermFn [ctx.univ]) #[ctx.model, k, f]

private def mkUDefinable (c k Θ : Expr) : M Expr := do
  let ctx ← read
  return mkAppN (mkConst udefinableName [ctx.univ]) #[ctx.model, c, k, Θ]

/-- `𝔐.Definable c k P`, or `𝔐.UDefinable c k P` if `uni`. -/
private def mkDefinableFor (uni : Bool) (c k P : Expr) : M Expr :=
  if uni then mkUDefinable c k P else mkDefinable c k P

/-- The goal `𝔐.Definable c k P`, or `𝔐.UDefinable c k P` while proving a uniform goal. -/
private def mkGoal (c k P : Expr) : M Expr := do
  mkDefinableFor (← read).setVar.isSome c k P

/-- The closure lemma `base` about `Model.Definable`, or about `Model.UDefinable` if `uni`
([`Model.Uniform`](##ReverseMath.Model.Uniform) gives the lemmas the same names and arguments). -/
private def lemNameFor (uni : Bool) (base : String) : Name :=
  (if uni then udefinableName else ``Model.Definable) ++ .mkSimple base

/-- `lemNameFor`, for the current goal. -/
private def lemName (base : String) : M Name := do
  return lemNameFor (← read).setVar.isSome base

/-- `fun v ↦ e`, or `fun X v ↦ e` with the set variable `X` while proving a uniform goal. -/
private def lamVars (vs : Array Expr) (e : Expr) : M Expr := do
  mkLambdaFVars ((← read).setVar.toArray ++ vs) e

/-- `Set 𝔐.N`. -/
private def setType : M Expr := do
  let ctx ← read
  return mkApp (mkConst ``Set [ctx.univ]) (mkApp (mkConst ``Model.N [ctx.univ]) ctx.model)

/-- The names of the binders of a lemma, in the order of `forallMetaTelescope`. -/
private def binderNames : Expr → Array Name
  | .forallE n _ b _ => #[n] ++ binderNames b
  | _ => #[]

/-- `f (g x)` for `(f ∘ g) x`, the body of `p` for `x ∈ {y | p y}`, `<` and `≤` for `>` and
`≥`, and beta and `let` reduction at the head. -/
private partial def normalize (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).cleanupAnnotations.headBeta
  if let .letE _ _ val b _ := e then return ← normalize (b.instantiate1 val)
  let args := e.getAppArgs
  match e.getAppFn with
  | .const ``Function.comp _ =>
    if args.size ≥ 6 then
      return ← normalize (mkAppN (mkApp args[3]! (mkApp args[4]! args[5]!)) (args.extract 6))
  | .const ``Membership.mem _ =>
    if args.size == 5 then
      let S := args[3]!.cleanupAnnotations
      if S.isAppOfArity ``Set.ofPred 2 || S.isAppOfArity `setOf 2 then
        return ← normalize (mkApp S.appArg! args[4]!)
  | .const ``GT.gt us =>
    if args.size == 4 then
      return mkAppN (.const ``LT.lt us) #[args[0]!, args[1]!, args[3]!, args[2]!]
  | .const ``GE.ge us =>
    if args.size == 4 then
      return mkAppN (.const ``LE.le us) #[args[0]!, args[1]!, args[3]!, args[2]!]
  | _ => pure ()
  return e

/-- `v i`, for the vector of variables `v`. -/
private def varIndex? (v : FVarId) (e : Expr) : Option Expr :=
  match e.headBeta with
  | .app (.fvar w) i => if w == v then some i else none
  | _ => none

/-- Whether `e` is a term of `L₂` in the variables `v` (built from `v i`, `+`, `·` and
parameters), so that `TermFn fun v ↦ e`. -/
private partial def isTerm (v : FVarId) (e : Expr) : Bool :=
  let e := e.headBeta
  if !e.containsFVar v then true
  else if (varIndex? v e).isSome then true
  else if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HMul.hMul 6 then
    isTerm v e.appFn!.appArg! && isTerm v e.appArg!
  else false

/-- The value of a literal `i : Fin n`, as in `w 0` or `w (Fin.succ 1)`. -/
private partial def finLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if let some ⟨_, i⟩ ← getFinValue? e then return some i.val
  if e.isAppOfArity ``Fin.succ 2 then return (← finLit? e.appArg!).map (· + 1)
  return none

/-- Natural numbers as `Nat` literals, for side conditions `0 < s` and `s ≤ s'`. -/
private def natLit? (e : Expr) : MetaM (Option Nat) := do
  (evalNat (← instantiateMVars e)).run

/-! ### Failures -/

private def throwFail {α} (msg : MessageData) : M α :=
  throwError msg

/-- Tries the alternatives in order, undoing the effects of the failed ones; on failure, reports
all of them. -/
private def firstOf {α} (what : MessageData) (alts : Array (MessageData × M α)) : M α := do
  let s ← (Meta.saveState : MetaM _)
  let mut errs : Array MessageData := #[]
  for (label, alt) in alts do
    try
      return ← alt
    catch e =>
      if e.isRuntime then throw e
      (s.restore : MetaM Unit)
      errs := errs.push m!"• {label}: {e.toMessageData}"
  throwFail m!"{what}{if errs.isEmpty then m!"" else
    m!"\nTried:{indentD (MessageData.joinSep errs.toList "\n")}"}"

/-- Whether `e` quantifies over a set (`∀ Y : Set _`, `∃ Y : Set _`) or mentions a hypothesis about
an analytical class `𝚺¹ s`, `𝚷¹ s`: such a formula is not arithmetical. The answer is memoized by
subterm, so the calls for all the subformulas on the way down cost no more than one traversal. -/
private partial def hasAnalytic (e : Expr) : M Bool := do
  match e with
  | .app .. | .forallE .. | .lam .. | .letE .. | .mdata .. | .proj .. =>
    let ref := (← read).analCache
    let memo ← ref.get
    if let some b := memo[e]? then return b
    let b ← go e
    ref.modify (·.insert e b)
    return b
  | _ => return false
where
  isSetType (d : Expr) : Bool := d.getAppFn.isConstOf ``Set
  go (e : Expr) : M Bool := do
    match e with
    | .app .. =>
      if let some n := headName? e then
        if (← read).analHeads.contains n then return true
      if e.isAppOfArity ``Exists 2 && isSetType e.appFn!.appArg! then return true
      for a in e.getAppArgs do
        if ← hasAnalytic a then return true
      match e.getAppFn with
      | .const .. | .fvar .. => return false
      | f => hasAnalytic f
    | .forallE _ d b _ =>
      if isSetType d then return true
      return (← hasAnalytic d) || (← hasAnalytic b)
    | .lam _ _ b _ | .mdata _ b | .proj _ _ b => hasAnalytic b
    | .letE _ _ val b _ => return (← hasAnalytic val) || (← hasAnalytic b)
    | _ => return false

/-- `∀ Y, Y ∈ 𝔐.sets → P` or `∃ Y, Y ∈ 𝔐.sets ∧ P`, with `P` under the binder `Y`: whether it is
`∀`, the name of `Y` and `P`. -/
private def setQuantifier? (body : Expr) : Option (Bool × Name × Expr) :=
  let isSets (m : Expr) : Bool :=
    m.isAppOfArity ``Membership.mem 5 && (m.getArg! 3).isAppOfArity ``Model.sets 1 &&
      m.getArg! 4 == .bvar 0
  match body with
  | .forallE n _ (.forallE _ m P _) _ =>
    if isSets m && !P.hasLooseBVar 0 then some (true, n, P.lowerLooseBVars 1 1) else none
  | _ =>
    if body.isAppOfArity ``Exists 2 then
      match body.appArg! with
      | .lam n _ b _ =>
        if b.isAppOfArity ``And 2 && isSets b.appFn!.appArg! then some (false, n, b.appArg!)
        else none
      | _ => none
    else none

/-! ### The procedure -/

/-- The logical structure at the head of a formula. Quantifiers carry their body as a
`fun x ↦ …`. -/
private inductive Connective where
  | and (a b : Expr)
  | or (a b : Expr)
  | not (a : Expr)
  | imp (a b : Expr)
  | iff (a b : Expr)
  | all (p : Expr)
  | exs (p : Expr)

mutual

/-- Proves `goal` by `lem`: instantiates its arguments named in `named`, unifies its conclusion
with `goal`, synthesizes its instance arguments and proves its remaining hypotheses with
`prove`. -/
private partial def applyLemma (lem : Name) (named : Array (Name × Expr)) (goal : Expr) :
    M Expr := do
  unless (← getEnv).contains lem do
    throwFail m!"{lem} is not available here (import the module that proves it)"
  let c ← mkConstWithFreshMVarLevels lem
  let ty ← inferType c
  let names := binderNames ty
  let (args, bis, concl) ← forallMetaTelescope ty
  let mut proofs := #[]
  for (n, e) in named do
    let some i := names.findIdx? (· == n)
      | throwError "rm_definability: internal error: {lem} has no argument {n}"
    if ← isProp (← inferType args[i]!) then
      proofs := proofs.push (i, e)
    else unless ← isDefEq args[i]! e do
      throwError "rm_definability: internal error: cannot instantiate {n} in {lem} by{indentExpr e}"
  unless ← isDefEq concl goal do
    throwFail m!"{.ofConstName lem} does not apply to{indentExpr goal}"
  for (i, e) in proofs do
    unless ← isDefEq args[i]! e do
      throwError "rm_definability: internal error: argument {names[i]!} of {lem} has the wrong \
        type:{indentExpr (← inferType e)}"
  for i in [:args.size] do
    let a := args[i]!
    unless (← instantiateMVars a).isMVar && bis[i]!.isInstImplicit do continue
    let aTy ← instantiateMVars (← inferType a)
    let some inst ← synthInstance? aTy
      | throwFail m!"{.ofConstName lem} needs an instance of{indentExpr aTy}"
    a.mvarId!.assign inst
  for i in [:args.size] do
    let a := args[i]!
    unless (← instantiateMVars a).isMVar do continue
    let aTy ← instantiateMVars (← inferType a)
    unless ← isProp aTy do
      throwError "rm_definability: internal error: {lem} leaves {names[i]!} undetermined"
    a.mvarId!.assign (← prove aTy)
  instantiateMVars (mkAppN c args)

/-- Proves a goal of any of the shapes the tactic knows. -/
private partial def prove (t : Expr) : M Expr := do
  let t ← whnfR (← Core.betaReduce (← instantiateMVars t))
  match t.getAppFnArgs with
  | (``Model.Definable, #[_, c, k, P]) => proveDef c k P
  | (``Model.DeltaDefinable, #[_, s, k, P]) =>
    let tσ ← mkDefinable (Cls.toExpr (.hier .sigma s none)) k P
    let tπ ← mkDefinable (Cls.toExpr (.hier .pi s none)) k P
    return mkApp4 (mkConst ``And.intro) tσ tπ (← prove tσ) (← prove tπ)
  | (``Model.TermFn, #[_, k, f]) => withLam f fun v t ↦ proveTermFn k v t
  | (n, #[_, c, k, Θ]) => if n == udefinableName then proveUDef c k Θ else proveSide t
  | (n, #[_, k, f]) =>
    if n == definableFnName then withLam f fun v t ↦ proveFn k v t else proveSide t
  | _ => proveSide t

/-- Side conditions: `0 < s`, `s ≤ s'`, `c.ContainsDelta01`, `X ∈ 𝔐.sets`; otherwise a
hypothesis. -/
private partial def proveSide (t : Expr) : M Expr := do
  match t.getAppFnArgs with
  | (``LT.lt, #[ty, _, a, b]) =>
    if ty.isConstOf ``Nat then
      if let (some 0, some n) := (← natLit? a, ← natLit? b) then
        if 0 < n then return mkApp (mkConst ``Nat.zero_lt_succ) (mkNatLit (n - 1))
  | (``LE.le, #[ty, _, a, b]) =>
    if ty.isConstOf ``Nat then
      if let (some m, some n) := (← natLit? a, ← natLit? b) then
        if m ≤ n then
          return mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit m) (mkNatLit n)
            (← mkEqRefl (mkConst ``Bool.true))
  | (`ReverseMath.FormulaClass.ContainsDelta01, #[c]) =>
    match ← parseClass c with
    | .hier _ s _ =>
      return ← proveSide (← mkAppM ``LT.lt #[mkNatLit 0, s])
    | .arith | .anal .. | .all => return mkConst ``True.intro
    | .other _ => pure ()
  | (``Set.Nonempty, #[_, S]) =>
    if S.isAppOfArity ``Model.sets 1 then
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if ← isDefEq d.type t then return d.toExpr
      -- `RCA₀` puts `∅` in `𝔐.sets`
      let name := `ReverseMath.RCA₀.empty_mem
      if (← getEnv).contains name then
        try
          return ← mkAppM ``Set.nonempty_of_mem #[← mkAppOptM name #[S.appArg!, none]]
        catch e =>
          if e.isRuntime then throw e
      throwFail m!"cannot prove the side condition{indentExpr t}\n\
        (it follows from an instance `RCA₀ 𝔐`, or from a hypothesis)"
  | (``Membership.mem, #[_, _, _, S, X]) =>
    if S.isAppOfArity ``Model.sets 1 then
      for (Y, pf) in (← read).sets do
        if Y == X then return pf
      for (Y, pf) in (← read).sets do
        if ← isDefEq Y X then return pf
      throwFail m!"no hypothesis{indentExpr t}"
  | _ => pure ()
  -- a hypothesis
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isDefEq d.type t then return d.toExpr
  throwFail m!"cannot prove the side condition{indentExpr t}"

/-- Instantiates `f : (Fin k → 𝔐.N) → α` with a fresh vector of variables. -/
private partial def withLam {α} (f : Expr) (cont : Expr → Expr → M α) : M α := do
  let f ← instantiateMVars f
  let (n, ty, body) ← match f with
    | .lam n ty b _ => pure (n, ty, b)
    | _ => do
      let ty ← whnfD (← inferType f)
      let .forallE _ dom _ _ := ty | throwError "rm_definability: {f} is not a function"
      pure (`v, dom, mkApp (f.liftLooseBVars 0 1) (.bvar 0))
  withLocalDeclD n ty fun v ↦ cont v (body.instantiate1 v)

/-- Proves `𝔐.Definable c P`. -/
private partial def proveDef (c k P : Expr) : M Expr := do
  let cls ← parseClass c
  withReader ({ · with setVar := none }) <| withLam P fun v body ↦ proveBody cls k v body

/-- Proves `𝔐.UDefinable c Θ`, with a fresh local for the set variable of `Θ`. -/
private partial def proveUDef (c k Θ : Expr) : M Expr := do
  let cls ← parseClass c
  let Θ ← instantiateMVars Θ
  let (n, P) := match Θ with
    | .lam n _ b _ => (n, b)
    | _ => (`X, mkApp (Θ.liftLooseBVars 0 1) (.bvar 0))
  withLocalDeclD n (← setType) fun X ↦
    withReader ({ · with setVar := some X }) <|
      withLam (P.instantiate1 X) fun v body ↦ proveBody cls k v body

/-- Proves `𝔐.Definable c fun v ↦ body`, or `𝔐.UDefinable c fun X v ↦ body` while proving a
uniform goal with the set variable `X`. -/
private partial def proveBody (cls : Cls) (k v body : Expr) (fuel : Nat := 8) : M Expr := do
  let body ← normalize body
  let goal ← mkGoal cls.toExpr k (← lamVars #[v] body)
  match (← read).setVar with
  | some X =>
    if !body.containsFVar X.fvarId! then
      -- a subformula not mentioning the set variable
      let R ← mkLambdaFVars #[v] body
      let h ← withReader ({ · with setVar := none }) (proveBody cls k v body fuel)
      return ← applyLemma `ReverseMath.Model.UDefinable.of_definable #[(`R, R), (`h, h)] goal
    if (setQuantifier? body).isSome then
      throwFail m!"a set quantifier over a formula that mentions the set variable is not \
        handled: a family has one set variable"
  | none =>
    if !body.containsFVar v.fvarId! then
      return ← applyLemma ``Model.Definable.const #[(`p, body)] goal
    if let some r ← proveSetQuantifier? cls v body goal then return r
  let some conn ← connective? body
    | proveAtom cls k v body goal fuel
  match cls with
  | .hier Γ s n => proveHier Γ s n v conn goal
  | .arith => proveArith v conn goal
  | .anal Γ _ =>
    if ← hasAnalytic body then proveAnal Γ v conn goal
    else
      let h ← proveBody .arith k v body fuel
      applyLemma (← lemName "analHier_of_arith") #[(`h, h)] goal
  | .all =>
    let h ← proveBody .arith k v body fuel
    applyLemma (← lemName "to_all_class") #[(`h, h)] goal
  | .other c =>
    throwFail m!"the class{indentExpr c}\nis not known, so the connective in{indentExpr body}\n\
      cannot be handled"

/-- A connective in a `Σ¹ₛ`/`Π¹ₛ` formula that has a set quantifier or an analytical hypothesis
below it: `∧`, `∨` (`Σ¹ₛ`, `Π¹ₛ` are closed under them in models with a set), `¬`, `→` (flipping
the polarity of the first argument). The closure lemmas are in
[`Model.Analytical`](##ReverseMath.Model.Analytical). -/
private partial def proveAnal (Γ v : Expr) (conn : Connective) (goal : Expr) : M Expr := do
  let lam (e : Expr) := lamVars #[v] e
  let (and_, or_, not_, imp_) ← match ← parsePol Γ with
    | .sigma => pure ("sigma1_and", "sigma1_or", "not_pi1", "sigma1_imp")
    | .pi => pure ("pi1_and", "pi1_or", "not_sigma1", "pi1_imp")
    | _ => throwFail m!"the polarity{indentExpr Γ}\nis not known, so a connective over a set \
        quantifier cannot be handled"
  let lem (base : String) : M Name := do
    let n ← lemName base
    unless (← getEnv).contains n do
      throwFail m!"{n} is not available: a connective over set quantifiers needs the module \
        `ReverseMath.Model.Analytical`"
    return n
  match conn with
  | .and a b => applyLemma (← lem and_) #[(`P, ← lam a), (`Q, ← lam b)] goal
  | .or a b => applyLemma (← lem or_) #[(`P, ← lam a), (`Q, ← lam b)] goal
  | .not a => applyLemma (← lem not_) #[(`P, ← lam a)] goal
  | .imp a b => applyLemma (← lem imp_) #[(`P, ← lam a), (`Q, ← lam b)] goal
  | .iff .. => throwFail m!"an `↔` over set quantifiers is not handled"
  | .all p | .exs p =>
    let isAll := conn matches .all _
    let ok := match ← parsePol Γ with | .sigma => !isAll | _ => isAll
    unless ok do
      throwFail m!"a number quantifier {if isAll then "∀" else "∃"} in front of a set quantifier \
        is not handled in a {if isAll then "𝚺¹" else "𝚷¹"} formula:\n\
        only ∃ before ∃ (𝚺¹) and ∀ before ∀ (𝚷¹); the other order needs choice"
    unless (← read).setVar.isNone do
      throwFail m!"a number quantifier over a set quantifier is not handled in a family"
    proveNumPrefix isAll v #[] p goal

/-- Number quantifiers `∃x₁ … ∃xₘ` (`∀`, in `Π¹ₛ`) in front of a set quantifier `∃ Y ∈ 𝔐.sets, Φ`
(`∀`) of the same polarity with arithmetical `Φ`: they move behind the set quantifier
(`Definability.exs_comm`, `all_comm`), where they are part of an arithmetical matrix. -/
private partial def proveNumPrefix (isAll : Bool) (v : Expr) (xs : Array Expr) (p goal : Expr) :
    M Expr := do
  let cls ← parseClass (goal.getAppArgs[1]!)
  withLocalDeclD p.bindingName! p.bindingDomain! fun x ↦ do
  let xs := xs.push x
  let body' := p.bindingBody!.instantiate1 x
  match ← connective? body' with
  | some (.exs p') =>
    if !isAll then return ← proveNumPrefix isAll v xs p' goal
  | some (.all p') =>
    if isAll then return ← proveNumPrefix isAll v xs p' goal
  | _ => pure ()
  let some (isAll', n, P) := setQuantifier? body'
    | throwFail m!"after the number quantifiers, a set quantifier is expected, \
        not{indentExpr body'}"
  unless isAll' == isAll do
    throwFail m!"a number quantifier {if isAll then "∀" else "∃"} in front of a set quantifier \
      {if isAll' then "∀" else "∃"} is not handled"
  let ctx ← read
  let N := mkApp (mkConst ``Model.N [ctx.univ]) ctx.model
  let wrap (i : Nat) (e : Expr) : M Expr := do
    let mut e := e
    for j in [:xs.size - i] do
      let x := xs[xs.size - 1 - j]!
      if isAll then
        e ← mkForallFVars #[x] e
      else
        e := mkApp2 (mkConst ``Exists [mkLevelSucc ctx.univ]) N (← mkLambdaFVars #[x] e)
    return e
  let sets ← mkAppM ``Model.sets #[ctx.model]
  -- `∃ Y ∈ 𝔐.sets, ∃ x₁ … xₘ, P Y`: the formula behind which the number quantifiers moved
  let (Φ, mid) ← withLocalDeclD n (← setType) fun Y ↦ do
    let Φ ← mkLambdaFVars #[Y, v] (← wrap 0 (P.instantiate1 Y))
    let setQ (inner : Expr) : M Expr := do
      let mem ← mkAppM ``Membership.mem #[sets, Y]
      if isAll then mkForallFVars #[Y] (← mkArrow mem inner)
      else mkAppM ``Exists #[← mkLambdaFVars #[Y] (← mkAppM ``And #[mem, inner])]
    let Φv := (mkApp2 Φ Y v).headBeta
    return (Φ, ← mkLambdaFVars #[v] (← setQ Φv))
  let midGoal ← mkDefinable cls.toExpr goal.getAppArgs[2]! mid
  let lem := if isAll then "all_sets" else "exs_sets"
  let pmid ← applyLemma (`ReverseMath.Model.Definable ++ .mkSimple lem) #[(`Φ, Φ)] midGoal
  -- `(∃ x₁ … xₘ, ∃ Y ∈ 𝔐.sets, P Y) ↔ ∃ Y ∈ 𝔐.sets, ∃ x₁ … xₘ, P Y`
  let rec swap (i : Nat) : M Expr := do
    if i == xs.size then return ← mkAppM ``Iff.refl #[body']
    let x := xs[i]!
    let E ← swap (i + 1)
    let congr ← mkAppM (if isAll then ``forall_congr' else ``exists_congr)
      #[← mkLambdaFVars #[x] E]
    let comm ← withLocalDeclD n (← setType) fun Y ↦ do
      let Pxy ← mkLambdaFVars #[x, Y] (← wrap (i + 1) (P.instantiate1 Y))
      let comm := if isAll then ``ReverseMath.Definability.all_comm
        else ``ReverseMath.Definability.exs_comm
      mkAppM comm #[sets, Pxy]
    mkAppM ``Iff.trans #[congr, comm]
  let e ← mkLambdaFVars #[v] (← mkAppM ``Iff.symm #[← swap 0])
  applyLemma `ReverseMath.Model.Definable.of_iff #[(`h, pmid), (`e, e)] goal

/-- A set quantifier `∀ Y ∈ 𝔐.sets, Φ Y v` (`∃`) at the head of an `Σ¹ₛ`/`Π¹ₛ` formula, over a
uniformly arithmetical family `Φ` (`Definable.all_sets`, `Definable.exs_sets`). -/
private partial def proveSetQuantifier? (cls : Cls) (v body goal : Expr) : M (Option Expr) := do
  let some (isAll, n, P) := setQuantifier? body | return none
  let quant := if isAll then "∀" else "∃"
  let .anal Γ _ := cls
    | throwFail m!"a set quantifier {quant} is not in{indentExpr cls.toExpr}\nonly at the head \
        of a `Σ¹ₛ` or `Π¹ₛ` formula is it handled"
  match isAll, ← parsePol Γ with
  | true, .pi | false, .sigma =>
    let Φ ← withLocalDeclD n (← setType) fun Y ↦ do
      mkLambdaFVars #[Y, v] (P.instantiate1 Y)
    let lem := if isAll then "all_sets" else "exs_sets"
    some <$> applyLemma (`ReverseMath.Model.Definable ++ .mkSimple lem) #[(`Φ, Φ)] goal
  | _, _ =>
    throwFail m!"a set quantifier {quant} at the head is not in{indentExpr cls.toExpr}"

/-- The logical structure at the head of a formula, if any. -/
private partial def connective? (body : Expr) : M (Option Connective) := do
  match body.getAppFnArgs with
  | (``And, #[a, b]) => return some (.and a b)
  | (``Or, #[a, b]) => return some (.or a b)
  | (``Not, #[a]) => return some (.not a)
  | (``Iff, #[a, b]) => return some (.iff a b)
  | (``Exists, #[α, p]) =>
    unless ← isNumberType α do return none
    let p ← instantiateMVars p
    let p := if p.isLambda then p else .lam `x α (mkApp (p.liftLooseBVars 0 1) (.bvar 0)) .default
    return some (.exs p)
  | _ =>
    match body with
    | .forallE n d b bi =>
      if !b.hasLooseBVars then
        if ← isProp d then return some (.imp d b) else return none
      unless ← isNumberType d do return none
      return some (.all (.lam n d b bi))
    | _ => return none

/-- Whether `α` is the type of numbers of the model. -/
private partial def isNumberType (α : Expr) : M Bool := do
  let N := mkApp (mkConst ``Model.N [(← read).univ]) (← read).model
  if α == N then return true
  isDefEq α N

/-- A bounded quantifier `x < t → P` (`∀`) or `x < t ∧ P` (`∃`), also with `≤`: the bound `t`
(not mentioning `x`), whether it is `≤`, and `P`. -/
private partial def bounded? (isAll : Bool) (x b : Expr) : Option (Expr × Bool × Expr) :=
  let split : Option (Expr × Expr) :=
    if isAll then
      match b with
      | .forallE _ d P _ => if P.hasLooseBVars then none else some (d, P)
      | _ => none
    else if b.isAppOfArity ``And 2 then some (b.appFn!.appArg!, b.appArg!) else none
  match split with
  | none => none
  | some (d, P) =>
    let d := d.cleanupAnnotations
    let isLt := d.isAppOfArity ``LT.lt 4
    let isLe := d.isAppOfArity ``LE.le 4
    if (isLt || isLe) && d.appFn!.appArg!.cleanupAnnotations == x &&
        !d.appArg!.containsFVar x.fvarId! then
      some (d.appArg!, isLe, P)
    else none

/-- Connectives and quantifiers in `Σ⁰ₛ`/`Π⁰ₛ`. -/
private partial def proveHier (Γ : Pol) (s : Expr) (n : Option Nat) (v : Expr)
    (conn : Connective) (goal : Expr) : M Expr := do
  let lam (e : Expr) := lamVars #[v] e
  match conn with
  | .and a b => applyLemma (← lemName "and") #[(`P, ← lam a), (`Q, ← lam b)] goal
  | .or a b => applyLemma (← lemName "or") #[(`P, ← lam a), (`Q, ← lam b)] goal
  | .not a =>
    match Γ with
    | .sigma => applyLemma (← lemName "not_sigma") #[(`P, ← lam a)] goal
    | .pi => applyLemma (← lemName "not_pi") #[(`P, ← lam a)] goal
    | .alt Γ' => applyLemma (← lemName "not") #[(`Γ, Γ'), (`P, ← lam a)] goal
    | .var Γ' => applyLemma (← lemName "not_of_alt") #[(`Γ, Γ'), (`P, ← lam a)] goal
  | .imp a b =>
    let named := #[(`P, ← lam a), (`Q, ← lam b)]
    match Γ with
    | .sigma => applyLemma (← lemName "imp_sigma") named goal
    | .pi => applyLemma (← lemName "imp_pi") named goal
    | .alt Γ' => applyLemma (← lemName "imp_alt") (named.push (`Γ, Γ')) goal
    | .var Γ' => applyLemma (← lemName "imp") (named.push (`Γ, Γ')) goal
  | .iff a b => applyLemma (← lemName "iff") #[(`P, ← lam a), (`Q, ← lam b)] goal
  | .all p | .exs p =>
    let isAll := conn matches .all _
    withLocalDeclD p.bindingName! p.bindingDomain! fun x ↦ do
    let b := p.bindingBody!.instantiate1 x
    -- a bound mentioning the set variable is read as part of an unbounded quantifier
    let X? := (← read).setVar
    let bound := (bounded? isAll x b).filter fun (t, _) ↦ !(X?.any (t.containsFVar ·.fvarId!))
    if let some (t, isLe, P) := bound then
      if !isLe || (← hasPAminus) then
        let named := #[(`P', ← lamVars #[x, v] P), (`f, ← mkLambdaFVars #[v] t)]
        let base := if isAll then (if isLe then "ball_le" else "ball")
          else (if isLe then "bexs_le" else "bexs")
        if isTerm v.fvarId! t then
          return ← applyLemma (← lemName base) named goal
        if n == some 0 then
          throwFail m!"the bound{indentExpr t}\nis not a term (of `+`, `·`, variables and \
            parameters), which a bounded formula needs"
        return ← applyLemma (← lemName (base ++ "_fn")) named goal
    let named := #[(`P', ← lamVars #[x, v] b)]
    let quant := if isAll then "∀" else "∃"
    match isAll, Γ with
    | true, .pi => applyLemma (← lemName "all") named goal
    | false, .sigma => applyLemma (← lemName "exs") named goal
    | _, _ =>
      -- drop to the other polarity, one level lower
      if n == some 0 then
        throwFail m!"an unbounded {quant} is not a bounded formula"
      if n == some 1 then
        throwFail m!"an unbounded {quant} is not in {Cls.toExpr (.hier Γ s n)}: it is in \
          {Cls.toExpr (.hier (if isAll then .pi else .sigma) s n)}"
      applyLemma (← lemName "arithHier_of_pred")
        #[(`Γ, if isAll then piExpr else sigmaExpr), (`Γ', Γ.toExpr)] goal

/-- Connectives and quantifiers in `.arith`. -/
private partial def proveArith (v : Expr) (conn : Connective) (goal : Expr) : M Expr := do
  let lam (e : Expr) := lamVars #[v] e
  match conn with
  | .and a b => applyLemma (← lemName "arith_and") #[(`P, ← lam a), (`Q, ← lam b)] goal
  | .or a b => applyLemma (← lemName "arith_or") #[(`P, ← lam a), (`Q, ← lam b)] goal
  | .not a => applyLemma (← lemName "arith_not") #[(`P, ← lam a)] goal
  | .imp a b => applyLemma (← lemName "arith_imp") #[(`P, ← lam a), (`Q, ← lam b)] goal
  | .iff a b => applyLemma (← lemName "arith_iff") #[(`P, ← lam a), (`Q, ← lam b)] goal
  | .all p | .exs p =>
    withLocalDeclD p.bindingName! p.bindingDomain! fun x ↦ do
    let b := p.bindingBody!.instantiate1 x
    let named := #[(`P', ← lamVars #[x, v] b)]
    if conn matches .all _ then applyLemma (← lemName "arith_all") named goal
    else applyLemma (← lemName "arith_exs") named goal

/-- Whether the numbers of the model satisfy `𝗣𝗔⁻`, for `≤`-bounded quantifiers. -/
private partial def hasPAminus : M Bool := do
  let c ← mkConstWithFreshMVarLevels ``Model.Definable.ball_le
  let (args, bis, _) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq args[0]! (← read).model do return false
  for i in [:args.size] do
    if bis[i]!.isInstImplicit then
      return (← synthInstance? (← instantiateMVars (← inferType args[i]!))).isSome
  return false

/-- Atomic formulas: the rules for the head symbol, then hypotheses about it, then unfolding.
While proving a uniform goal (for an atomic formula mentioning the set variable `X`): `t ∈ X`,
then hypotheses about families, then unfolding. -/
private partial def proveAtom (cls : Cls) (k v body goal : Expr) (fuel : Nat) : M Expr := do
  let X? := (← read).setVar
  if let some X := X? then
    if body.isAppOfArity ``Membership.mem 5 && body.getArg! 3 == X then
      return ← proveMemVar X v (body.getArg! 4) goal
  let what := m!"cannot show that the atomic formula{indentExpr body}\nis \
    {cls.toExpr}-definable{if X?.isSome then m!" uniformly in the set variable" else m!""}"
  let some head := headName? body | throwFail m!"{what}: unknown head symbol"
  let mut alts : Array (MessageData × M Expr) := #[]
  if X?.isNone then
    if body.getAppFn.isConst then
      for rule in (rulesExt.getState (← getEnv)).preds.getD head #[] do
        alts := alts.push (m!"{.ofConstName rule}", applyLemma rule #[] goal)
    for fact in (← read).preds do
      if fact.head == head then
        alts := alts.push (m!"hypothesis {fact.proof}", composePred cls k v body goal fact)
  for fact in (← read).fams do
    if fact.head == head then
      alts := alts.push (m!"hypothesis {fact.proof}", composeFamily cls k v body goal fact)
  if fuel > 0 then
    if let some body' ← unfoldAtom body then
      alts := alts.push (m!"unfolding to{indentExpr body'}", proveBody cls k v body' (fuel - 1))
  -- in analytical classes, try the arithmetical class too
  let viaArith (lem : String) : MessageData × M Expr := (m!"as an arithmetical formula", do
    let h ← proveAtom .arith k v body (← mkGoal (Cls.toExpr .arith) k (← lamVars #[v] body)) fuel
    applyLemma (← lemName lem) #[(`h, h)] goal)
  match cls with
  | .anal .. => alts := alts.push (viaArith "analHier_of_arith")
  | .all => alts := alts.push (viaArith "to_all_class")
  | _ => pure ()
  if alts.isEmpty then
    throwFail m!"{what}: no rule or hypothesis is about its head symbol {body.getAppFn}"
  firstOf what alts

/-- Proves `𝔐.UDefinable c fun X v ↦ t ∈ X`, for the set variable `X`. -/
private partial def proveMemVar (X v t goal : Expr) : M Expr := do
  if t.containsFVar X.fvarId! then
    throwFail m!"the element{indentExpr t}\nof the set variable mentions the set variable"
  let f ← mkLambdaFVars #[v] t
  if isTerm v.fvarId! t then
    applyLemma `ReverseMath.Model.UDefinable.memVar #[(`f, f)] goal
  else
    applyLemma `ReverseMath.Model.UDefinable.memVar_fn #[(`f, f)] goal

/-- Unfolds the head of an atomic formula or term, if it is a definition or a local definition
(`let`). For `x ∈ X` with a set `X`, unfolds `X`. -/
private partial def unfoldAtom (e : Expr) : M (Option Expr) := do
  if let .fvar id := e.getAppFn then
    let some val ← id.getValue? | return none
    return some (val.beta e.getAppArgs)
  if e.isAppOfArity ``Membership.mem 5 then
    let args := e.getAppArgs
    if (← whnfR args[1]!).isAppOf ``Set then
      let some S ← unfoldDefinition? args[3]! | return none
      return some (mkAppN e.getAppFn (args.set! 3 S))
    return none
  if let some e' ← unfoldProjInst? e then return some e'.headBeta
  if let some e' ← unfoldDefinition? e then return some e'.headBeta
  return none

/-- Converts a proof of `𝔐.Definable c' R` into one of `𝔐.Definable c R` (`UDefinable` if
`uni`). -/
private partial def convertClass (uni : Bool) (pf : Expr) (c' c : Cls) (k R : Expr) : M Expr := do
  let goal ← mkDefinableFor uni c.toExpr k R
  if ← withReducible (isDefEq c'.toExpr c.toExpr) then return pf
  let same : Pol → Pol → M Bool
    | .sigma, .sigma | .pi, .pi => pure true
    | Γ, Γ' => withReducible (isDefEq Γ.toExpr Γ'.toExpr)
  match c', c with
  | .hier _ _ (some 0), .hier .. =>
    applyLemma (lemNameFor uni "arithHier_zero") #[(`h, pf)] goal
  | .hier Γ' _ n', .hier Γ _ n =>
    if ← same Γ' Γ then
      if let (some n', some n) := (n', n) then
        if n' ≤ n then return ← applyLemma (lemNameFor uni "arithHier_mono") #[(`h, pf)] goal
    else if let (some n', some n) := (n', n) then
      if n' < n then
        let mid ← mkDefinableFor uni (Cls.toExpr (.hier Γ (mkNatLit (n' + 1)) (some (n' + 1)))) k R
        let pf ← applyLemma (lemNameFor uni "arithHier_succ") #[(`h, pf)] mid
        return ← convertClass uni pf (.hier Γ (mkNatLit (n' + 1)) (some (n' + 1))) c k R
    throwFail m!"a hypothesis in {c'.toExpr} does not give {c.toExpr}"
  | .hier .., .arith => applyLemma (lemNameFor uni "arith_of_arithHier") #[(`h, pf)] goal
  | .hier .., .anal .. =>
    let pf ← convertClass uni pf c' .arith k R
    applyLemma (lemNameFor uni "analHier_of_arith") #[(`h, pf)] goal
  | .arith, .anal .. => applyLemma (lemNameFor uni "analHier_of_arith") #[(`h, pf)] goal
  | _, .all => applyLemma (lemNameFor uni "to_all_class") #[(`h, pf)] goal
  | _, _ => throwFail m!"a hypothesis in {c'.toExpr} does not give {c.toExpr}"

/-- Matches the formula or term `body` (in the variables `v`) against `hb`, the body of the
predicate or function of a hypothesis in the variables `w` (and the set variable `Y` of a family):
`hb = θ b₁ … bₘ`, where each `bⱼ` is a variable `w i`, which is matched with the `j`-th argument of
`body`, or `Y`, which is matched with a set, or does not mention `w` and `Y` and must agree with the
argument of `body`. Returns the set matched with `Y` and the terms to substitute for the variables
(`none`: `w` is applied to the whole vector `v`). -/
private partial def matchArgs (hb w : Expr) (Y? : Option Expr) (n v body : Expr) :
    M (Option (Option Expr × Option (Array Expr))) := do
  let hargs := hb.getAppArgs
  let gargs := body.getAppArgs
  unless hargs.size == gargs.size do return none
  unless headName? hb == headName? body do return none
  let nLit ← natLit? n
  let mut T : Array (Option Expr) := Array.replicate (nLit.getD 0) none
  let mut S : Option Expr := none
  let mut whole := false
  for j in [:hargs.size] do
    let hj := hargs[j]!.headBeta
    let gj := gargs[j]!
    if hj == w then
      unless gj == v do return none
      whole := true
    else if some hj == Y? then
      match S with
      | none => S := some gj
      | some a => unless ← isDefEq a gj do return none
    else if let some i := varIndex? w.fvarId! hj then
      let some i ← finLit? i | return none
      unless i < T.size do return none
      match T[i]! with
      | none => T := T.set! i (some gj)
      | some a => unless ← isDefEq a gj do return none
    else if !hj.containsFVar w.fvarId! && !Y?.any (hj.containsFVar ·.fvarId!) then
      unless ← isDefEq hj gj do return none
    else return none
  if whole then
    return if T.all Option.isNone then some (S, none) else none
  if nLit.isNone then return none
  let zero ← mkAppOptM ``Zero.zero #[mkApp (mkConst ``Model.N [(← read).univ]) (← read).model,
    none]
  return some (S, some (T.map (·.getD zero)))

/-- Matches the formula or term `body` against the predicate or function `R` of a hypothesis,
`fun w ↦ θ b₁ … bₘ` (see `matchArgs`). -/
private partial def matchFact (R n v body : Expr) : M (Option (Option (Array Expr))) := do
  let R ← instantiateMVars R
  let R ← if R.isLambda then pure R else do
    let dom := (← whnfD (← inferType R)).bindingDomain!
    pure (.lam `w dom (mkApp (R.liftLooseBVars 0 1) (.bvar 0)) .default)
  withLocalDeclD `w R.bindingDomain! fun w ↦ do
  let hb ← normalize (R.bindingBody!.instantiate1 w)
  return (← matchArgs hb w none n v body).map (·.2)

/-- Matches the formula `body` against the family `Θ` of a hypothesis, `fun Y w ↦ θ b₁ … bₘ`
with `Y` among the `bⱼ` (see `matchArgs`). Returns the set matched with `Y` and the terms. -/
private partial def matchFamily (Θ n v body : Expr) :
    M (Option (Expr × Option (Array Expr))) := do
  let N := mkApp (mkConst ``Model.N [(← read).univ]) (← read).model
  withLocalDeclD `Y (← setType) fun Y ↦ do
  withLocalDeclD `w (← mkArrow (mkApp (mkConst ``Fin) n) N) fun w ↦ do
  let hb ← normalize ((← instantiateMVars Θ).beta #[Y, w])
  let some (some S, ts) ← matchArgs hb w (some Y) n v body | return none
  return some (S, ts)

/-- `![t₀, …, tₘ]` as a vector of functions `(Fin k → 𝔐.N) → 𝔐.N` of the variables `v`, with a
proof that each entry satisfies `p` (`TermFn` or `DefinableFn`). -/
private partial def mkVec (v : Expr) (ts : Array Expr) (p : Expr)
    (proveEntry : Expr → M Expr) : M (Expr × Expr) := do
  let ctx ← read
  let N := mkApp (mkConst ``Model.N [ctx.univ]) ctx.model
  let α ← mkArrow (← inferType v) N
  let mut vec := mkApp (mkConst ``Matrix.vecEmpty [ctx.univ]) α
  let mut pf := mkApp2 (mkConst ``forall_vecEmpty [ctx.univ]) α p
  for j in [:ts.size] do
    let i := ts.size - 1 - j
    let t ← mkLambdaFVars #[v] ts[i]!
    let ht ← proveEntry ts[i]!
    let len := mkNatLit j
    pf := mkAppN (mkConst ``forall_vecCons [ctx.univ]) #[α, p, len, t, vec, ht, pf]
    vec := mkAppN (mkConst ``Matrix.vecCons [ctx.univ]) #[α, len, t, vec]
  return (vec, pf)

/-- Proves `𝔐.Definable c fun v ↦ body` from a hypothesis about the head symbol of `body`. -/
private partial def composePred (cls : Cls) (k v body goal : Expr) (fact : Fact) : M Expr := do
  let (xs, _, fty) ← forallMetaTelescope fact.type
  let pf := mkAppN fact.proof xs
  let #[_, c', n, R] := fty.getAppArgs | throwFail m!"not a definability hypothesis"
  let some m ← matchFact R n v body | throwFail m!"does not match"
  for x in xs do
    unless !(← instantiateMVars x).hasMVar do throwFail m!"does not determine all its arguments"
  substitute false cls k v goal (← instantiateMVars pf) (← parseClass c') n
    (← instantiateMVars R) m

/-- Proves the goal from `pf : 𝔐.Definable c' R` (`UDefinable` if `uni`) by substituting the
terms `ts` for the variables of `R` (`none`: `R` is the goal's predicate). -/
private partial def substitute (uni : Bool) (cls : Cls) (k v goal pf : Expr) (c' : Cls)
    (n R : Expr) : Option (Array Expr) → M Expr
  | none => convertClass uni pf c' cls k R
  | some ts => do
    if ts.all (isTerm v.fvarId!) then
      let hR ← convertClass uni pf c' cls n R
      let (t, ht) ← mkVec v ts (← mkTermFnP k) fun t ↦ proveTermFn k v t
      applyLemma (lemNameFor uni "comp") #[(`R, R), (`t, t), (`ht, ht), (`hR, hR)] goal
    else
      let lem ← match cls with
        | .hier .. => pure (lemNameFor uni "compFn")
        | .arith => pure (lemNameFor uni "arith_compFn")
        | _ => throwFail m!"function terms need an arithmetical class"
      let hR ← convertClass uni pf c' cls n R
      let (t, ht) ← mkVec v ts (← mkDefinableFnP k) fun t ↦ proveFn k v t
      applyLemma lem #[(`R, R), (`t, t), (`ht, ht), (`hR, hR)] goal

/-- Proves the goal for `body = θ S t₁ … tₘ` from a hypothesis `𝔐.UDefinable c' Θ` about a family
`Θ = fun Y w ↦ θ Y (w i₁) … (w iₘ)`: by substituting the terms `tⱼ` if `S` is the set variable of
the goal, otherwise by substituting the family of sets `S` for `Y` (`comp_family`), which needs
the arithmetical class. -/
private partial def composeFamily (cls : Cls) (k v body goal : Expr) (fact : Fact) : M Expr := do
  let (xs, _, fty) ← forallMetaTelescope fact.type
  let pf := mkAppN fact.proof xs
  let #[_, c', n, Θ] := fty.getAppArgs | throwFail m!"not a uniform definability hypothesis"
  let some (S, m) ← matchFamily Θ n v body | throwFail m!"does not match"
  for x in xs do
    unless !(← instantiateMVars x).hasMVar do throwFail m!"does not determine all its arguments"
  let pf ← instantiateMVars pf
  let Θ ← instantiateMVars Θ
  let c' ← parseClass c'
  let X? := (← read).setVar
  if let (some ts, some X) := (m, X?) then
    if ts.any (·.containsFVar X.fvarId!) then
      throwFail m!"a number argument mentions the set variable"
  if X? == some S then
    return ← substitute true cls k v goal pf c' n Θ m
  let some ts := m | throwFail m!"does not match"
  if c' matches .anal .. then
    -- a hypothesis about `𝚺¹ s` or `𝚷¹ s`: substitute a set that does not depend on the numbers
    if S.containsFVar v.fvarId! then
      throwFail m!"substituting the set{indentExpr S}\nwhich depends on the number variables, is \
        only handled for arithmetical families"
    let uni := X?.isSome
    let N := mkApp (mkConst ``Model.N [(← read).univ]) (← read).model
    let wTy ← mkArrow (mkApp (mkConst ``Fin) n) N
    let (F, R) ← withLocalDeclD `w wTy fun w ↦ match X? with
      | some X => do
        let F ← mkLambdaFVars #[X] S
        withLocalDeclD `Z (← setType) fun Z ↦ do
          return (F, ← mkLambdaFVars #[Z, w] (mkApp2 Θ (F.beta #[Z]) w).headBeta)
      | none => return (S, ← mkLambdaFVars #[w] (mkApp2 Θ S w).headBeta)
    let mid ← mkDefinableFor uni c'.toExpr n R
    let pf' ← applyLemma (lemNameFor uni "analHier_comp_set") #[(`Θ, Θ), (`F, F), (`hΘ, pf)] mid
    return ← substitute uni cls k v goal pf' c' n R (some ts)
  match cls with
  | .hier .. | .other _ =>
    throwFail m!"substituting a family of sets gives {Cls.toExpr .arith}, not\
      {indentExpr cls.toExpr}"
  | _ => pure ()
  let lam ← lamVars #[v] body
  let hΘ ← convertClass true pf c' .arith n Θ
  let (t, ht) ← mkVec v ts (← mkDefinableFnP k) fun t ↦ proveFn k v t
  let named := #[(`Θ, Θ), (`F, ← lamVars #[v] S), (`t, t), (`ht, ht), (`hΘ, hΘ)]
  let pf ← applyLemma (← lemName "comp_family") named (← mkGoal (Cls.toExpr .arith) k lam)
  convertClass X?.isSome pf .arith cls k lam

/-- `@TermFn 𝔐 k` and `@DefinableFn 𝔐 k`, as predicates on functions. -/
private partial def mkTermFnP (k : Expr) : M Expr := do
  let ctx ← read
  return mkApp2 (mkConst ``Model.TermFn [ctx.univ]) ctx.model k

private partial def mkDefinableFnP (k : Expr) : M Expr := do
  let ctx ← read
  return mkApp2 (mkConst definableFnName [ctx.univ]) ctx.model k

/-- Proves `TermFn fun v ↦ t`. -/
private partial def proveTermFn (k v t : Expr) : M Expr := do
  let t ← normalize t
  let goal ← mkTermFn k (← mkLambdaFVars #[v] t)
  let lam (e : Expr) := mkLambdaFVars #[v] e
  if !t.containsFVar v.fvarId! then
    return ← applyLemma ``Model.TermFn.const #[(`c, t)] goal
  if let some i := varIndex? v.fvarId! t then
    return ← applyLemma ``Model.TermFn.var #[(`i, i)] goal
  if t.isAppOfArity ``HAdd.hAdd 6 then
    return ← applyLemma ``Model.TermFn.add #[(`f, ← lam t.appFn!.appArg!), (`g, ← lam t.appArg!)]
      goal
  if t.isAppOfArity ``HMul.hMul 6 then
    return ← applyLemma ``Model.TermFn.mul #[(`f, ← lam t.appFn!.appArg!), (`g, ← lam t.appArg!)]
      goal
  throwFail m!"{t} is not a term (of `+`, `·`, variables and parameters)"

/-- Proves `DefinableFn fun v ↦ t`. -/
private partial def proveFn (k v t : Expr) (fuel : Nat := 8) : M Expr := do
  let t ← normalize t
  let goal ← mkDefinableFn k (← mkLambdaFVars #[v] t)
  if !t.containsFVar v.fvarId! then
    return ← applyLemma `ReverseMath.Model.DefinableFn.const #[(`c, t)] goal
  if let some i := varIndex? v.fvarId! t then
    return ← applyLemma `ReverseMath.Model.DefinableFn.var #[(`i, i)] goal
  if isTerm v.fvarId! t then
    return ← applyLemma `ReverseMath.Model.DefinableFn.of_termFn #[] goal
  let what := m!"cannot show that the function term{indentExpr t}\nis definable"
  let some head := headName? t | throwFail m!"{what}: unknown head symbol"
  let mut alts : Array (MessageData × M Expr) := #[]
  if t.getAppFn.isConst then
    for rule in (rulesExt.getState (← getEnv)).fns.getD head #[] do
      alts := alts.push (m!"{.ofConstName rule}", applyLemma rule #[] goal)
  for fact in (← read).fns do
    if fact.head == head then
      alts := alts.push (m!"hypothesis {fact.proof}", composeFn k v t goal fact)
  if fuel > 0 && !(← isProjectionFn head) then
    if let some t' ← unfoldAtom t then
      alts := alts.push (m!"unfolding to{indentExpr t'}", proveFn k v t' (fuel - 1))
  if alts.isEmpty then
    throwFail m!"{what}: no rule or hypothesis (such as `{t.getAppFn} ∈ 𝔐.funs`) is about \
      its head symbol"
  firstOf what alts

/-- Proves `DefinableFn fun v ↦ t` from a hypothesis about the head symbol of `t`. -/
private partial def composeFn (k v t goal : Expr) (fact : Fact) : M Expr := do
  let (xs, _, fty) ← forallMetaTelescope fact.type
  let pf := mkAppN fact.proof xs
  let #[_, n, g] := fty.getAppArgs | throwFail m!"not a definability hypothesis"
  let some m ← matchFact g n v t | throwFail m!"does not match"
  for x in xs do
    unless !(← instantiateMVars x).hasMVar do throwFail m!"does not determine all its arguments"
  let pf ← instantiateMVars pf
  match m with
  | none => return pf
  | some ts =>
    let (tv, ht) ← mkVec v ts (← mkDefinableFnP k) fun t ↦ proveFn k v t
    applyLemma `ReverseMath.Model.DefinableFn.comp
      #[(`g, ← instantiateMVars g), (`t, tv), (`ht, ht), (`hg, pf)] goal

end

/-! ### The tactic -/

/-- Proves `goal`, a definability goal, with the hypotheses in context. -/
def proveDefinability (goal : Expr) : MetaM Expr := do
  let goal ← instantiateMVars goal
  let t ← whnfR goal
  let some model := t.getAppArgs[0]? | throwError "rm_definability: not a definability goal"
  let .const _ [univ] := (← whnf (← inferType model)).getAppFn
    | throwError "rm_definability: not a definability goal{indentExpr goal}"
  let ctx ← mkCtx model univ
  for d in ← getLCtx do
    if !d.isImplementationDetail && d.type == goal then return d.toExpr
  try
    (prove goal).run ctx
  catch e =>
    if e.isRuntime then throw e
    throwError "rm_definability failed to prove{indentExpr goal}\n{e.toMessageData}"

end ReverseMath.Definability

open ReverseMath.Definability Lean Elab Tactic in
/-- Proves definability side conditions `𝔐.Definable c P`, `𝔐.DefinablePred c P`,
`𝔐.DefinableRel c R`, `𝔐.DeltaDefinable s P`, `Model.DefinableFn f`, `Model.TermFn f`, and
uniform definability `𝔐.UDefinable c Θ`, `𝔐.UDefinablePred c Θ` of families, by one pass over the
predicate or function, closure lemma by closure lemma, without search.

In `𝚺¹ s` and `𝚷¹ s` it also handles set quantifiers `∃ Y ∈ 𝔐.sets`, `∀ Y ∈ 𝔐.sets` below `∧`, `∨`,
`¬`, `→` and number quantifiers of the polarity of the class (the closure lemmas of
`ReverseMath.Model.Analytical`, which must be imported).

Hypotheses `X ∈ 𝔐.sets` and `f ∈ 𝔐.funs` make `X` and `f` available in formulas; definability
hypotheses (`hθ : 𝔐.DefinableRel c θ`, `hg : Model.DefinableFn fun v ↦ g (v 0)`, also quantified)
are used for atomic formulas `θ t u` and terms `g t`, with any terms or definable functions
`t`, `u`; hypotheses `hΘ : 𝔐.UDefinablePred c Θ` about families for atomic formulas `Θ S t`, with
any arithmetical family of sets `S`. Other hypotheses only close side conditions such as `0 < s`;
none is rewritten.
When it fails, it reports the atomic formula or function term it could not handle. -/
elab (name := rmDefinability) "rm_definability" : tactic =>
  liftMetaFinishingTactic fun g ↦ do
    g.assign (← g.withContext (proveDefinability (← g.getType)))

open ReverseMath.Definability Lean Elab Tactic in
/-- Like `rm_definability`, but also prints the proof term it found. -/
elab (name := rmDefinability?) tk:"rm_definability?" : tactic => do
  let g ← getMainGoal
  let pf ← g.withContext (proveDefinability (← g.getType))
  g.assign pf
  replaceMainGoal []
  Meta.Tactic.TryThis.addExactSuggestion tk pf
