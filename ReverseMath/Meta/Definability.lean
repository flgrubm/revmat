module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.TryThis
public meta import ReverseMath.Meta.Rules
public import ReverseMath.Model.Definable

/-!
# The `rm_definability` tactic

`rm_definability` proves goals `𝔐.Definable c fun v ↦ φ v` (and `DefinablePred`, `DefinableRel`,
`DeltaDefinable`, `Model.DefinableFn`, `Model.TermFn`) by one pass over `φ`, dispatching on the head
symbol of each subformula, in the manner of Mathlib's `fun_prop`. Each step applies one closure
lemma whose arguments are read off the formula, so the cost is linear in the size of the formula and
does not depend on the hypotheses in context, which are only indexed once. The side conditions of
comprehension and induction ([Simpson2009], §I.7) are proved this way.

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
* Set variables: every goal is proved as a family `𝔐.DefinableFamily c fun V v ↦ φ V v` in `m`
  set variables `V` ([`Model.Definable`](##ReverseMath.Model.Definable)). A plain `Definable` goal
  is the case `m = 0` and `UDefinable` the case `m = 1`. The atom `t ∈ V i` is `memVar`; a
  subformula without set variables is proved as a plain predicate and lifted
  (`Definable.to_family`).
  A hypothesis about a family `𝔐.DefinableFamily c fun W w ↦ Θ …` is used for atomic formulas
  `Θ S₁ … Sₘ t₁ … tₙ`: the sets `Sᵢ` that are set variables of the goal are renamed
  (`comp_sets`); other sets that do not depend on the numbers are substituted into a hypothesis
  about `𝚺¹ s` or `𝚷¹ s` (`analHier_comp_sets`); in the arithmetical class any family of sets is
  substituted (`comp_family`), whose membership is proved arithmetical in turn.
* Analytical formulas (`Σ¹ₛ`, `Π¹ₛ`): a set quantifier `∀ Y ∈ 𝔐.sets, φ Y v` in a `Π¹ₛ` goal
  (`∃` in `Σ¹ₛ`) is a family in one more set variable (`DefinableFamily.all_sets`, `exs_sets`);
  a quantifier of the other kind in the body, as in `∃ Y ∈ 𝔐.sets, ∀ Z ∈ 𝔐.sets, …`, lowers the
  level (`exs_sets_of_pi`, `all_sets_of_sigma`), so alternating set quantifiers are handled. Above
  the set quantifiers, `∧` and `∨` (`sigma1_and`, `sigma1_or`, `pi1_and`, `pi1_or`), `¬` (the class
  flips: `not_pi1`, `not_sigma1`) and `→` (`sigma1_imp`, `pi1_imp`) of
  [`Model.Analytical`](##ReverseMath.Model.Analytical), whose side condition `𝔐.sets.Nonempty` is
  closed by a hypothesis or by an instance `RCA₀ 𝔐`; number quantifiers `∃x₁ … ∃xₘ` in front of
  `∃ Y ∈ 𝔐.sets` (`∀` in front of `∀`) with arithmetical matrix move behind the set quantifier
  (`Definability.exs_comm`, `all_comm`).
  Not handled: `↔`, and a number quantifier over a set quantifier of the other polarity or over a
  conjunction (these need choice, see `Sigma1AC`).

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
  /-- Hypotheses `𝔐.DefinableFamily c fun W w ↦ Θ …` (also `UDefinable`) about families. -/
  fams : Array Fact
  /-- The heads of the hypotheses about analytical classes `𝚺¹ s`, `𝚷¹ s`. -/
  analHeads : NameSet := {}
  /-- Memo of `hasAnalytic`, by subterm. -/
  analCache : IO.Ref (Std.HashMap Expr Bool)
  /-- The vector of set variables `V : Fin m → Set 𝔐.N` of the goal
  `𝔐.DefinableFamily c fun V v ↦ …` being proved. -/
  V : Option Expr := none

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
  | .lam _ _ b _ => headName? b.headBeta
  | _ => headName? P

private def definableFnName : Name := `ReverseMath.Model.DefinableFn

/-- The head of the body of a family `fun V v ↦ …`, under all its binders. -/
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
      | (``Model.DefinableFamily, #[_, c, _, _, Θ]) =>
        let some head := famHead? (← Core.betaReduce Θ) | return ([], [], [], [])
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

/-- `@DefinableFn 𝔐 k`, as a predicate on functions. -/
private def mkDefinableFnP (k : Expr) : M Expr := do
  let ctx ← read
  return mkApp2 (mkConst definableFnName [ctx.univ]) ctx.model k

/-- `@TermFn 𝔐 k`, as a predicate on functions. -/
private def mkTermFnP (k : Expr) : M Expr := do
  let ctx ← read
  return mkApp2 (mkConst ``Model.TermFn [ctx.univ]) ctx.model k

private def mkDefinableFn (k f : Expr) : M Expr := return mkApp (← mkDefinableFnP k) f

private def mkTermFn (k f : Expr) : M Expr := return mkApp (← mkTermFnP k) f

/-- `𝔐.DefinableFamily c m k Θ`. -/
private def mkFamily (c m k Θ : Expr) : M Expr := do
  let ctx ← read
  return mkAppN (mkConst ``Model.DefinableFamily [ctx.univ]) #[ctx.model, c, m, k, Θ]

/-- The set variables `V` of the goal. -/
private def getV : M Expr := do
  let some V := (← read).V | throwError "rm_definability: internal error: no set variables"
  return V

/-- The number `m` of the set variables of the goal, read off the type of `V`. -/
private def getM : M Expr := do
  match (← inferType (← getV)).bindingDomain!.getAppArgs[0]? with
  | some m => return m
  | none => throwError "rm_definability: internal error: type of the set variables"

/-- The goal `𝔐.DefinableFamily c m k Θ` for the current set variables. -/
private def mkGoal (c k Θ : Expr) : M Expr := do
  mkFamily c (← getM) k Θ

/-- The closure lemma `base` about `Model.DefinableFamily`. -/
private def lemName (base : String) : M Name :=
  return ``Model.DefinableFamily ++ .mkSimple base

/-- `fun V v ↦ e` with the set variables `V` of the goal. -/
private def lamVars (vs : Array Expr) (e : Expr) : M Expr := do
  mkLambdaFVars (#[← getV] ++ vs) e

/-- `Set 𝔐.N`. -/
private def setType : M Expr := do
  let ctx ← read
  return mkApp (mkConst ``Set [ctx.univ]) (mkApp (mkConst ``Model.N [ctx.univ]) ctx.model)

/-- `Fin m → Set 𝔐.N`, the type of `m` set variables. -/
private def setVecType (m : Expr) : M Expr :=
  return mkForall `i .default (mkApp (mkConst ``Fin) m) (← setType)

/-- The names of the binders of a lemma, in the order of `forallMetaTelescope`. -/
private def binderNames : Expr → Array Name
  | .forallE n _ b _ => #[n] ++ binderNames b
  | _ => #[]

/-- `f (g x)` for `(f ∘ g) x`, the body of `p` for `x ∈ {y | p y}`, `<` and `≤` for `>` and
`≥`, and beta and `let` reduction at the head. -/
private partial def normalize (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).cleanupAnnotations.headBeta
  if e.isApp && e.getAppFn.isLambda then return ← normalize e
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

/-- Instantiates `f : (Fin k → 𝔐.N) → α` with a fresh vector of variables. -/
private def withLam {α} (f : Expr) (cont : Expr → Expr → M α) : M α := do
  let f ← instantiateMVars f
  let (n, ty, body) ← match f with
    | .lam n ty b _ => pure (n, ty, b)
    | _ => do
      let ty ← whnfD (← inferType f)
      let .forallE _ dom _ _ := ty | throwError "rm_definability: {f} is not a function"
      pure (`v, dom, mkApp (f.liftLooseBVars 0 1) (.bvar 0))
  withLocalDeclD n ty fun v ↦ cont v (body.instantiate1 v)

/-- Whether `α` is the type of numbers of the model. -/
private def isNumberType (α : Expr) : M Bool := do
  let N := mkApp (mkConst ``Model.N [(← read).univ]) (← read).model
  if α == N then return true
  isDefEq α N

/-- A bounded quantifier `x < t → P` (`∀`) or `x < t ∧ P` (`∃`), also with `≤`: the bound `t`
(not mentioning `x`), whether it is `≤`, and `P`. -/
private def bounded? (isAll : Bool) (x b : Expr) : Option (Expr × Bool × Expr) :=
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

/-- Whether the numbers of the model satisfy `𝗣𝗔⁻`, for `≤`-bounded quantifiers. -/
private def hasPAminus : M Bool := do
  let c ← mkConstWithFreshMVarLevels ``Model.DefinableFamily.ball_le
  let (args, bis, _) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq args[0]! (← read).model do return false
  for i in [:args.size] do
    if bis[i]!.isInstImplicit then
      return (← synthInstance? (← instantiateMVars (← inferType args[i]!))).isSome
  return false

/-- Unfolds the head of an atomic formula or term, if it is a definition or a local definition
(`let`). For `x ∈ X` with a set `X`, unfolds `X`. -/
private def unfoldAtom (e : Expr) : M (Option Expr) := do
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

/-- Whether `e` is `W i` for the vector of set variables `W`: then `i`. -/
private def setIndex? (W e : Expr) : Option Expr :=
  match e.headBeta with
  | .app (.fvar w) i => if w == W.fvarId! then some i else none
  | _ => none

/-- The sets and the number terms that a formula or term `body` (in the variables `v`) has where
a hypothesis has `hb`, the body of its predicate, function or family in the variables `w` (and
the set variables `W` of a family). -/
private structure Match where
  /-- The sets matched with the entries `W i` (all `m'` of them), or `none` if `hb` has the whole
  vector `W`, to which the set variables of the goal are matched. -/
  sets : Option (Array Expr) := none
  /-- The terms to substitute for the variables `w i` (`none`: `w` is applied to the whole vector
  `v`). -/
  terms : Option (Array Expr) := none

/-- Matches the formula or term `body` (in the variables `v`) against `hb`, the body of the
predicate or function of a hypothesis in the variables `w` (and the set variables `W` of a
family with `m'` sets): `hb = θ b₁ … bₘ`, where each `bⱼ` is a variable `w i`, which is matched
with the `j`-th argument of `body`, or a set variable `W i`, which is matched with a set, or does
not mention `w` and `W` and must agree with the argument of `body`, or is an application
`θ' c₁ … cₗ` that is matched with the argument of `body` in the same way, as in `code (f (w 0))`. -/
private def matchArgs (hb w : Expr) (W? : Option Expr) (m' n v body : Expr) :
    M (Option Match) := do
  let hargs := hb.getAppArgs
  let gargs := body.getAppArgs
  unless hargs.size == gargs.size do return none
  unless headName? hb == headName? body do return none
  let nLit ← natLit? n
  let mLit ← natLit? m'
  let mut T : Array (Option Expr) := Array.replicate (nLit.getD 0) none
  let mut S : Array (Option Expr) := Array.replicate (mLit.getD 0) none
  let mut whole := false
  let mut wholeSets := false
  -- the arguments still to be matched, the first one last
  let mut todo := (hargs.zip gargs).reverse
  while !todo.isEmpty do
    let (hj, gj) := todo.back!
    todo := todo.pop
    let hj := hj.headBeta
    if hj == w then
      unless gj == v do return none
      whole := true
    else if W?.any (hj == ·) then
      unless gj == (← read).V.getD gj do return none
      wholeSets := true
    else if let some i := W?.bind (setIndex? · hj) then
      let some i ← finLit? i | return none
      unless i < S.size do return none
      match S[i]! with
      | none => S := S.set! i (some gj)
      | some a => unless ← isDefEq a gj do return none
    else if let some i := varIndex? w.fvarId! hj then
      let some i ← finLit? i | return none
      unless i < T.size do return none
      match T[i]! with
      | none => T := T.set! i (some gj)
      | some a => unless ← isDefEq a gj do return none
    else if !hj.containsFVar w.fvarId! && !W?.any (hj.containsFVar ·.fvarId!) then
      unless ← isDefEq hj gj do return none
    else
      let gj := gj.headBeta
      unless hj.isApp && hj.getAppNumArgs == gj.getAppNumArgs && (headName? hj).isSome &&
        headName? hj == headName? gj do return none
      todo := todo ++ (hj.getAppArgs.zip gj.getAppArgs).reverse
  let sets : Option (Array Expr) ← do
    if W?.isNone || wholeSets then pure none
    else
      if mLit.isNone then return none
      unless S.all Option.isSome do return none
      pure (some (S.map Option.get!))
  if whole then
    return if T.all Option.isNone then some { sets } else none
  if nLit.isNone then return none
  let zero ← mkAppOptM ``Zero.zero #[mkApp (mkConst ``Model.N [(← read).univ]) (← read).model,
    none]
  return some { sets, terms := some (T.map (·.getD zero)) }

/-- Matches the formula or term `body` against the predicate or function `R` of a hypothesis,
`fun w ↦ θ b₁ … bₘ` (see `matchArgs`). Returns the terms to substitute. -/
private def matchFact (R n v body : Expr) : M (Option (Option (Array Expr))) := do
  let R ← instantiateMVars R
  let R ← if R.isLambda then pure R else do
    let dom := (← whnfD (← inferType R)).bindingDomain!
    pure (.lam `w dom (mkApp (R.liftLooseBVars 0 1) (.bvar 0)) .default)
  withLocalDeclD `w R.bindingDomain! fun w ↦ do
  let hb ← normalize (R.bindingBody!.instantiate1 w)
  return (← matchArgs hb w none (mkNatLit 0) n v body).map (·.terms)

/-- Matches the formula `body` against the family `Θ` (with `m'` sets and `n` number variables) of
a hypothesis, `fun W w ↦ θ b₁ … bₘ` (see `matchArgs`). -/
private def matchFamily (Θ m' n v body : Expr) : M (Option Match) := do
  let N := mkApp (mkConst ``Model.N [(← read).univ]) (← read).model
  withLocalDeclD `W (← setVecType m') fun W ↦ do
  withLocalDeclD `w (← mkArrow (mkApp (mkConst ``Fin) n) N) fun w ↦ do
  let hb ← normalize ((← instantiateMVars Θ).beta #[W, w])
  matchArgs hb w (some W) m' n v body

/-- `![e₀, …, eₘ]` of the entries `es` of type `α`, with a proof that each entry satisfies
`p : α → Prop`, from the proofs of the entries. -/
private def mkVecOf (α p : Expr) (es : Array Expr) (proveEntry : Nat → M Expr) :
    M (Expr × Expr) := do
  let ctx ← read
  let mut vec := mkApp (mkConst ``Matrix.vecEmpty [ctx.univ]) α
  let mut pf := mkApp2 (mkConst ``forall_vecEmpty [ctx.univ]) α p
  for j in [:es.size] do
    let i := es.size - 1 - j
    let ht ← proveEntry i
    let len := mkNatLit j
    pf := mkAppN (mkConst ``forall_vecCons [ctx.univ]) #[α, p, len, es[i]!, vec, ht, pf]
    vec := mkAppN (mkConst ``Matrix.vecCons [ctx.univ]) #[α, len, es[i]!, vec]
  return (vec, pf)

/-- `![t₀, …, tₘ]` as a vector of functions `(Fin k → 𝔐.N) → 𝔐.N` of the variables `v`, with a
proof that each entry satisfies `p` (`TermFn` or `DefinableFn`). -/
private def mkVec (v : Expr) (ts : Array Expr) (p : Expr)
    (proveEntry : Expr → M Expr) : M (Expr × Expr) := do
  let ctx ← read
  let N := mkApp (mkConst ``Model.N [ctx.univ]) ctx.model
  let α ← mkArrow (← inferType v) N
  mkVecOf α p (← ts.mapM (mkLambdaFVars #[v] ·)) fun i ↦ proveEntry ts[i]!

/-- The type `Fin n → 𝔐.N` of `n` numbers. -/
private def numVecType (n : Expr) : M Expr := do
  let ctx ← read
  return mkForall `i .default (mkApp (mkConst ``Fin) n)
    (mkApp (mkConst ``Model.N [ctx.univ]) ctx.model)

/-- `![e₀, …, eₘ]` of entries of type `α : Type`, without proofs. -/
private def mkVecRaw (α : Expr) (es : Array Expr) : Expr := Id.run do
  let mut vec := mkApp (mkConst ``Matrix.vecEmpty [Level.zero]) α
  for j in [:es.size] do
    let i := es.size - 1 - j
    vec := mkAppN (mkConst ``Matrix.vecCons [Level.zero]) #[α, mkNatLit j, es[i]!, vec]
  return vec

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
  -- fix the model first, so that the other arguments are checked against it
  if let some i := names.findIdx? (· == `𝔐) then
    unless ← isDefEq args[i]! (← read).model do
      throwFail m!"{.ofConstName lem} is about another model"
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
  | (``Model.DefinableFamily, #[_, c, m, k, Θ]) => proveFam c m k Θ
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

/-- Proves `𝔐.Definable c P` as the family without sets (`Definable.of_family`). -/
private partial def proveDef (c k P : Expr) : M Expr := do
  let cls ← parseClass c
  let pf ← withLocalDeclD `V (← setVecType (mkNatLit 0)) fun V ↦
    withReader ({ · with V := some V }) <| withLam P fun v body ↦ proveBody cls k v body
  applyLemma ``Model.Definable.of_family #[(`P, P), (`h, pf)] (← mkDefinable c k P)

/-- Proves `𝔐.DefinableFamily c m k Θ`, with a fresh local for the vector of its set variables. -/
private partial def proveFam (c m k Θ : Expr) : M Expr := do
  let cls ← parseClass c
  let Θ ← instantiateMVars Θ
  withLocalDeclD `V (← setVecType m) fun V ↦
    withReader ({ · with V := some V }) <| withLam (Θ.beta #[V]) fun v body ↦
      proveBody cls k v body

/-- Proves `𝔐.DefinableFamily c m k fun V v ↦ body`, for the set variables `V` of the goal. -/
private partial def proveBody (cls : Cls) (k v body : Expr) (fuel : Nat := 8) : M Expr := do
  let body ← normalize body
  let V ← getV
  let goal ← mkGoal cls.toExpr k (← lamVars #[v] body)
  if !body.containsFVar V.fvarId! && !body.containsFVar v.fvarId! then
    return ← applyLemma ``Model.DefinableFamily.const #[(`p, body)] goal
  if let some r ← proveSetQuantifier? cls v body goal then return r
  let some conn ← connective? body
    | proveAtom cls k v body goal fuel
  match cls with
  | .hier Γ s n => proveHier Γ s n v conn goal
  | .arith => proveArith v conn goal
  | .anal Γ _ =>
    if ← hasAnalytic body then proveAnal Γ k v conn goal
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
private partial def proveAnal (Γ k v : Expr) (conn : Connective) (goal : Expr) : M Expr := do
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
    proveNumPrefix isAll k v #[] p goal

/-- The set quantifier `∀ Y ∈ 𝔐.sets, P` (`∃`) over `P` as a family in the new set variable
`Y`, with the lemma that closes the class: `Φ V Y v` is `P`, with the set variables `V` of the
goal. For `∃ Y`, the class of the body is that of the quantifier (`exs_sets`) or, if the body
starts with `∀ Z ∈ 𝔐.sets`, the dual one a level lower (`exs_sets_of_pi`). -/
private partial def applySetQuantifier (isAll : Bool) (Y' : Name) (P : Expr) (v goal : Expr) :
    M Expr := do
  let Φ ← withLocalDeclD Y' (← setType) fun Y ↦ lamVars #[Y, v] (P.instantiate1 Y)
  -- the first set quantifier of the body, if any
  let inner? ← withLocalDeclD Y' (← setType) fun Y ↦ do
    return (setQuantifier? (P.instantiate1 Y)).map (·.1)
  let same := if isAll then "all_sets" else "exs_sets"
  let dual := if isAll then "all_sets_of_sigma" else "exs_sets_of_pi"
  let named := #[(`Φ, Φ)]
  match inner? with
  | some b =>
    if b == isAll then applyLemma (← lemName same) named goal
    else applyLemma (← lemName dual) named goal
  | none =>
    firstOf m!"cannot close the set quantifier" #[
      (m!"{← lemName same}", do applyLemma (← lemName same) named goal),
      (m!"{← lemName dual}", do applyLemma (← lemName dual) named goal)]

/-- Number quantifiers `∃x₁ … ∃xₘ` (`∀`, in `Π¹ₛ`) in front of a set quantifier `∃ Y ∈ 𝔐.sets, Φ`
(`∀`) of the same polarity: they move behind the set quantifier (`Definability.exs_comm`,
`all_comm`), where they are part of the body. -/
private partial def proveNumPrefix (isAll : Bool) (k v : Expr) (xs : Array Expr) (p goal : Expr) :
    M Expr := do
  let cls ← parseClass (goal.getAppArgs[1]!)
  withLocalDeclD p.bindingName! p.bindingDomain! fun x ↦ do
  let xs := xs.push x
  let body' := p.bindingBody!.instantiate1 x
  match ← connective? body' with
  | some (.exs p') =>
    if !isAll then return ← proveNumPrefix isAll k v xs p' goal
  | some (.all p') =>
    if isAll then return ← proveNumPrefix isAll k v xs p' goal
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
  let (P₀, mid) ← withLocalDeclD n (← setType) fun Y ↦ do
    let P₀ ← wrap 0 (P.instantiate1 Y)
    let setQ (inner : Expr) : M Expr := do
      let mem ← mkAppM ``Membership.mem #[sets, Y]
      if isAll then mkForallFVars #[Y] (← mkArrow mem inner)
      else mkAppM ``Exists #[← mkLambdaFVars #[Y] (← mkAppM ``And #[mem, inner])]
    return (P₀.abstract #[Y], ← lamVars #[v] (← setQ P₀))
  let midGoal ← mkGoal cls.toExpr k mid
  let pmid ← applySetQuantifier isAll n P₀ v midGoal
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
  let e ← lamVars #[v] (← mkAppM ``Iff.symm #[← swap 0])
  applyLemma ``Model.DefinableFamily.of_iff #[(`e, e), (`h, pmid)] goal

/-- A set quantifier `∀ Y ∈ 𝔐.sets, Φ Y v` (`∃`) at the head of an `Σ¹ₛ`/`Π¹ₛ` formula, over a
family `Φ` in the new set variable (`DefinableFamily.all_sets`, `exs_sets`). -/
private partial def proveSetQuantifier? (cls : Cls) (v body goal : Expr) : M (Option Expr) := do
  let some (isAll, n, P) := setQuantifier? body | return none
  let quant := if isAll then "∀" else "∃"
  let .anal Γ _ := cls
    | throwFail m!"a set quantifier {quant} is not in{indentExpr cls.toExpr}\nonly at the head \
        of a `Σ¹ₛ` or `Π¹ₛ` formula is it handled"
  match isAll, ← parsePol Γ with
  | true, .pi | false, .sigma => some <$> applySetQuantifier isAll n P v goal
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
    -- a bound mentioning the set variables is read as part of an unbounded quantifier
    let V ← getV
    let bound := (bounded? isAll x b).filter fun (t, _) ↦ !t.containsFVar V.fvarId!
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

/-- Atomic formulas: `t ∈ V i` for a set variable, then the rules for the head symbol and the
hypotheses about predicates (for an atom without set variables), then the hypotheses about
families, then unfolding. -/
private partial def proveAtom (cls : Cls) (k v body goal : Expr) (fuel : Nat) : M Expr := do
  let V ← getV
  if body.isAppOfArity ``Membership.mem 5 then
    if let some i := setIndex? V (body.getArg! 3) then
      return ← proveMemVar V i v (body.getArg! 4) goal
  let hasV := body.containsFVar V.fvarId!
  let what := m!"cannot show that the atomic formula{indentExpr body}\nis \
    {cls.toExpr}-definable{if hasV then m!" uniformly in the set variables" else m!""}"
  let some head := headName? body | throwFail m!"{what}: unknown head symbol"
  let mut alts : Array (MessageData × M Expr) := #[]
  if !hasV then
    if body.getAppFn.isConst then
      for rule in (rulesExt.getState (← getEnv)).preds.getD head #[] do
        alts := alts.push (m!"{.ofConstName rule}", do
          let P ← mkLambdaFVars #[v] body
          let pf ← applyLemma rule #[] (← mkDefinable cls.toExpr k P)
          applyLemma ``Model.Definable.to_family #[(`P, P), (`h, pf)] goal)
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

/-- Proves `𝔐.DefinableFamily c m k fun V v ↦ t ∈ V i`, for the set variable `V i`. -/
private partial def proveMemVar (V i v t goal : Expr) : M Expr := do
  if t.containsFVar V.fvarId! then
    throwFail m!"the element{indentExpr t}\nof the set variable mentions a set variable"
  let f ← mkLambdaFVars #[v] t
  if isTerm v.fvarId! t then
    applyLemma ``Model.DefinableFamily.memVar #[(`i, i), (`f, f)] goal
  else
    applyLemma `ReverseMath.Model.DefinableFamily.memVar_fn #[(`i, i), (`f, f)] goal

/-- Converts a proof of `𝔐.DefinableFamily c' m k R` into one of `𝔐.DefinableFamily c m k R`. -/
private partial def convertClass (pf : Expr) (c' c : Cls) (m k R : Expr) : M Expr := do
  let goal ← mkFamily c.toExpr m k R
  if ← withReducible (isDefEq c'.toExpr c.toExpr) then return pf
  let same : Pol → Pol → M Bool
    | .sigma, .sigma | .pi, .pi => pure true
    | Γ, Γ' => withReducible (isDefEq Γ.toExpr Γ'.toExpr)
  match c', c with
  | .hier _ _ (some 0), .hier .. =>
    applyLemma (← lemName "arithHier_zero") #[(`h, pf)] goal
  | .hier Γ' _ n', .hier Γ _ n =>
    if ← same Γ' Γ then
      if let (some n', some n) := (n', n) then
        if n' ≤ n then return ← applyLemma (← lemName "arithHier_mono") #[(`h, pf)] goal
    else if let (some n', some n) := (n', n) then
      if n' < n then
        let mid ← mkFamily (Cls.toExpr (.hier Γ (mkNatLit (n' + 1)) (some (n' + 1)))) m k R
        let pf ← applyLemma (← lemName "arithHier_succ") #[(`h, pf)] mid
        return ← convertClass pf (.hier Γ (mkNatLit (n' + 1)) (some (n' + 1))) c m k R
    throwFail m!"a hypothesis in {c'.toExpr} does not give {c.toExpr}"
  | .hier .., .arith => applyLemma (← lemName "arith_of_arithHier") #[(`h, pf)] goal
  | .hier .., .anal .. =>
    let pf ← convertClass pf c' .arith m k R
    applyLemma (← lemName "analHier_of_arith") #[(`h, pf)] goal
  | .arith, .anal .. => applyLemma (← lemName "analHier_of_arith") #[(`h, pf)] goal
  | _, .all => applyLemma (← lemName "to_all_class") #[(`h, pf)] goal
  | _, _ => throwFail m!"a hypothesis in {c'.toExpr} does not give {c.toExpr}"

/-- Proves the goal from `pf : 𝔐.DefinableFamily c' m n R` by substituting the terms `ts` for the
number variables of `R` (`none`: `R` is the goal's family). -/
private partial def substTerms (cls : Cls) (k v goal pf : Expr) (c' : Cls) (m n R : Expr) :
    Option (Array Expr) → M Expr
  | none => convertClass pf c' cls m k R
  | some ts => do
    if ts.all (isTerm v.fvarId!) then
      let hR ← convertClass pf c' cls m n R
      let (t, ht) ← mkVec v ts (← mkTermFnP k) fun t ↦ proveTermFn k v t
      applyLemma (← lemName "comp") #[(`R, R), (`t, t), (`ht, ht), (`hR, hR)] goal
    else
      let lem ← match cls with
        | .hier .. => lemName "compFn"
        | .arith => lemName "arith_compFn"
        | _ => throwFail m!"function terms need an arithmetical class"
      let hR ← convertClass pf c' cls m n R
      let (t, ht) ← mkVec v ts (← mkDefinableFnP k) fun t ↦ proveFn k v t
      applyLemma lem #[(`R, R), (`t, t), (`ht, ht), (`hR, hR)] goal

/-- Proves `𝔐.DefinableFamily c m n (fun V w ↦ Θ (fun i ↦ V (σ i)) w)` from `pf` about `Θ`: the
set variables of `Θ` are renamed to the `σ i`-th ones. -/
private partial def renameSets (c' : Cls) (pf m m' n Θ : Expr) (js : Array Expr) :
    M (Expr × Expr) := do
  let finM := mkApp (mkConst ``Fin) m
  let σ := mkVecRaw finM js
  let Vty ← setVecType m
  let wty ← numVecType n
  let R ← withLocalDeclD `V Vty fun V ↦ do
    withLocalDeclD `w wty fun w ↦ do
    let F ← withLocalDeclD `i (mkApp (mkConst ``Fin) m') fun i ↦
      mkLambdaFVars #[i] (mkApp V (mkApp σ i))
    mkLambdaFVars #[V, w] (mkApp2 Θ F w).headBeta
  let pf ← applyLemma (← lemName "comp_sets") #[(`R, Θ), (`σ, σ), (`hR, pf)]
    (← mkFamily c'.toExpr m n R)
  return (pf, R)

/-- Proves `∀ i, 𝔐.DefinableFamily .arith m k' fun V u ↦ u 0 ∈ F i V …` for the sets `S` (entries
`fun V v ↦ Sᵢ`): `shift` says whether the new first variable `u 0` is the element and the number
variables `v` of the sets are the rest of `u`. -/
private partial def proveSetFamily (k v : Expr) (S : Array Expr) (withNumbers : Bool) :
    M (Expr × Expr) := do
  let V ← getV
  let m ← getM
  let setT ← setType
  let Vty ← setVecType m
  let α ← do
    let β ← if withNumbers then mkArrow (← numVecType k) setT else pure setT
    mkArrow (← setVecType m) β
  let one := mkNatLit 1
  let kk ← if withNumbers then mkAppM ``HAdd.hAdd #[k, one] else pure one
  let uty ← numVecType kk
  let zero ← mkNumeral (mkApp (mkConst ``Fin) kk) 0
  -- `p g := DefinableFamily .arith m kk fun V u ↦ u 0 ∈ g V (fun j ↦ u j.succ)`
  let p ← withLocalDeclD `g α fun g ↦
    withLocalDeclD `V Vty fun V' ↦
    withLocalDeclD `u uty fun u ↦ do
      let gV ← if withNumbers then do
          let rest ← withLocalDeclD `j (mkApp (mkConst ``Fin) k) fun j ↦ do
            mkLambdaFVars #[j] (mkApp u (← mkAppM ``Fin.succ #[j]))
          pure (mkApp2 g V' rest)
        else pure (mkApp g V')
      let mem ← mkAppM ``Membership.mem #[gV, mkApp u zero]
      mkLambdaFVars #[g] (← mkFamily (Cls.toExpr .arith) m kk (← mkLambdaFVars #[V', u] mem))
  let es ← S.mapM fun e ↦ if withNumbers then mkLambdaFVars #[V, v] e else mkLambdaFVars #[V] e
  mkVecOf α p es fun i ↦ do
    withLocalDeclD `u uty fun u ↦ do
      let Si ← if withNumbers then do
          let rest ← withLocalDeclD `j (mkApp (mkConst ``Fin) k) fun j ↦ do
            mkLambdaFVars #[j] (mkApp u (← mkAppM ``Fin.succ #[j]))
          Core.betaReduce (S[i]!.replaceFVar v rest)
        else pure S[i]!
      let mem ← mkAppM ``Membership.mem #[Si, mkApp u zero]
      proveBody .arith kk u mem

/-- Proves the goal for `body = θ S₁ … Sₘ t₁ … tₙ` from `pf : 𝔐.DefinableFamily c' m' n Θ`,
where `Θ = fun W w ↦ θ …` and `mt` says which sets and terms stand where the hypothesis has `W`
and `w`.
* Sets that are set variables of the goal: renaming (`comp_sets`).
* Other sets not depending on the numbers, with `c'` analytical: `analHier_comp_sets`.
* Other sets, with an arithmetical class: `comp_family`.
Then the terms are substituted. -/
private partial def composeWith (cls : Cls) (k v body goal pf : Expr) (c' : Cls)
    (m' n Θ : Expr) (mt : Match) : M Expr := do
  let V ← getV
  let m ← getM
  let some S := mt.sets | do
    unless ← isDefEq m' m do
      throwFail m!"the hypothesis has {m'} set variables, the goal {m}"
    substTerms cls k v goal pf c' m n Θ mt.terms
  -- the sets are set variables of the goal
  if let some js := S.mapM (setIndex? V ·) then
    let isId ← do
      if ← isDefEq m' m then
        let mut ok := true
        for h : j in [:js.size] do
          unless (← finLit? js[j]) == some j do ok := false
        pure ok
      else pure false
    if isId then return ← substTerms cls k v goal pf c' m n Θ mt.terms
    let (pf, R) ← renameSets c' pf m m' n Θ js
    return ← substTerms cls k v goal pf c' m n R mt.terms
  if c' matches .anal .. then
    -- a hypothesis about `𝚺¹ s` or `𝚷¹ s`: substitute sets that do not depend on the numbers
    if S.any (·.containsFVar v.fvarId!) then
      throwFail m!"substituting sets that depend on the number variables is only handled for \
        arithmetical families"
    let (G, hG) ← proveSetFamily k v S false
    let Vty ← setVecType m
    let wty ← numVecType n
    let R ← withLocalDeclD `V Vty fun V' ↦
      withLocalDeclD `w wty fun w ↦ do
        let F ← withLocalDeclD `i (mkApp (mkConst ``Fin) m') fun i ↦
          mkLambdaFVars #[i] (mkApp2 G i V')
        mkLambdaFVars #[V', w] (mkApp2 Θ F w).headBeta
    let pf ← applyLemma (← lemName "analHier_comp_sets")
      #[(`Θ, Θ), (`G, G), (`hΘ, pf), (`hG, hG)] (← mkFamily c'.toExpr m n R)
    return ← substTerms cls k v goal pf c' m n R mt.terms
  match cls with
  | .hier .. | .other _ =>
    throwFail m!"substituting a family of sets gives {Cls.toExpr .arith}, not\
      {indentExpr cls.toExpr}"
  | _ => pure ()
  let some ts := mt.terms | throwFail m!"does not match"
  let lam ← lamVars #[v] body
  let hΘ ← convertClass pf c' .arith m' n Θ
  let (F, hF) ← proveSetFamily k v S true
  let (t, ht) ← mkVec v ts (← mkDefinableFnP k) fun t ↦ proveFn k v t
  let named := #[(`Θ, Θ), (`F, F), (`hF, hF), (`t, t), (`ht, ht), (`hΘ, hΘ)]
  let pf ← applyLemma (← lemName "comp_family") named (← mkGoal (Cls.toExpr .arith) k lam)
  convertClass pf .arith cls m k lam

/-- Proves `𝔐.DefinableFamily c m k fun V v ↦ body` from a hypothesis `𝔐.Definable c' R` about the
head symbol of `body`, lifted to a family without set variables. -/
private partial def composePred (cls : Cls) (k v body goal : Expr) (fact : Fact) : M Expr := do
  let (xs, _, fty) ← forallMetaTelescope fact.type
  let pf := mkAppN fact.proof xs
  let #[_, c', n, R] := fty.getAppArgs | throwFail m!"not a definability hypothesis"
  let some terms ← matchFact R n v body | throwFail m!"does not match"
  for x in xs do
    unless !(← instantiateMVars x).hasMVar do throwFail m!"does not determine all its arguments"
  let pf ← instantiateMVars pf
  let R ← instantiateMVars R
  let c' ← parseClass c'
  let m ← getM
  let V ← getV
  let wty ← numVecType n
  let R' ← withLocalDeclD `w wty fun w ↦
    mkLambdaFVars #[V, w] (mkApp R w).headBeta
  let pf ← applyLemma ``Model.Definable.to_family #[(`P, R), (`h, pf)]
    (← mkFamily c'.toExpr m n R')
  substTerms cls k v goal pf c' m n R' terms

/-- Proves `𝔐.DefinableFamily c m k fun V v ↦ body` from a hypothesis about a family whose body
has the head symbol of `body` (see `composeWith`). -/
private partial def composeFamily (cls : Cls) (k v body goal : Expr) (fact : Fact) : M Expr := do
  let (xs, _, fty) ← forallMetaTelescope fact.type
  let pf := mkAppN fact.proof xs
  let #[_, c', m', n, Θ] := fty.getAppArgs | throwFail m!"not a family definability hypothesis"
  let some mt ← matchFamily Θ m' n v body | throwFail m!"does not match"
  for x in xs do
    unless !(← instantiateMVars x).hasMVar do throwFail m!"does not determine all its arguments"
  composeWith cls k v body goal (← instantiateMVars pf) (← parseClass c') (← instantiateMVars m')
    n (← instantiateMVars Θ) mt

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
definability of families `𝔐.DefinableFamily c Θ`, `𝔐.UDefinable c Θ`, `𝔐.UDefinablePred c Θ`,
by one pass over the predicate or function, closure lemma by closure lemma, without search.

In `𝚺¹ s` and `𝚷¹ s` it also handles set quantifiers `∃ Y ∈ 𝔐.sets`, `∀ Y ∈ 𝔐.sets` below `∧`, `∨`,
`¬`, `→` and number quantifiers of the polarity of the class (the closure lemmas of
`ReverseMath.Model.Analytical`, which must be imported), also alternating ones
(`∃ Y ∈ 𝔐.sets, ∀ Z ∈ 𝔐.sets, …`).

Hypotheses `X ∈ 𝔐.sets` and `f ∈ 𝔐.funs` make `X` and `f` available in formulas; definability
hypotheses (`hθ : 𝔐.DefinableRel c θ`, `hg : Model.DefinableFn fun v ↦ g (v 0)`, also quantified)
are used for atomic formulas `θ t u` and terms `g t`, with any terms or definable functions
`t`, `u`; hypotheses `hΘ : 𝔐.UDefinablePred c Θ` about families for atomic formulas `Θ S t`, with
any arithmetical family of sets `S`; likewise `𝔐.DefinableFamily c Θ` with several sets. Other
hypotheses only close side conditions such as `0 < s`;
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
