module

public meta import Lean.ScopedEnvExtension
public meta import Lean.Meta.Basic

/-!
# Rules of `rm_definability`

The attribute `@[rm_definability]` marks the lemmas that the tactic
[`rm_definability`](##ReverseMath.Meta.Definability) uses for atomic formulas and function terms.
The tactic decomposes a definability goal along the predicate itself: connectives, number
quantifiers, formula classes and hypotheses are built into it. Atomic formulas and function terms
are left to the tagged lemmas, indexed by the head symbol of the formula or term they are about,
in the manner of Mathlib's `fun_prop`:

```
@[rm_definability] lemma Definable.seq (hc : c.ContainsDelta01) (hf : DefinableFn f) :
    𝔐.Definable c fun v ↦ Seq (f v)                                 -- head `Seq`
@[rm_definability] lemma DefinableFn.pair (hf : DefinableFn f) (hg : DefinableFn g) :
    DefinableFn fun v ↦ ⟪f v, g v⟫                                   -- head `pair`
```

The tactic tries the rules for a head symbol in the order in which they were declared, and
proves their hypotheses recursively. Lean requires the attribute to be declared in a module of
its own, before the modules that use it.

Set quantifiers of analytical classes are not atoms: the tactic reads them itself, with the
closure lemmas of [`Principles.Choice`](##ReverseMath.Principles.Choice) (`Definable.sigma1_and`
and others), which it finds by name and which are therefore not tagged.

## Main definitions

* `Rule`, `RuleKind`: a tagged lemma, and whether it is about an atomic formula or a function term.
* `Rules`, `rulesExt`: the rules known, by head symbol.
* `ruleOf`: reads off the kind and head symbol of a rule from its conclusion.

## See also

* [`Meta.Definability`](##ReverseMath.Meta.Definability): the tactic.
* [`Model.DefinableFn`](##ReverseMath.Model.DefinableFn): the main source of rules.
-/

public meta section

namespace ReverseMath.Definability

open Lean Meta

/-- What a rule is about: an atomic formula (its conclusion is `Model.Definable c fun v ↦ …`) or a
function term (`Model.DefinableFn fun v ↦ …`). -/
inductive RuleKind where
  /-- An atomic formula. -/
  | pred
  /-- A function term. -/
  | fn
  deriving Inhabited, BEq

/-- A lemma tagged `@[rm_definability]`. -/
structure Rule where
  /-- What the rule is about. -/
  kind : RuleKind
  /-- The head symbol of the formula or term in its conclusion. -/
  head : Name
  /-- The lemma. -/
  decl : Name
  deriving Inhabited

/-- The rules for atomic formulas and for function terms, by head symbol, in the order in which
they were declared. -/
structure Rules where
  /-- Rules for atomic formulas. -/
  preds : NameMap (Array Name) := {}
  /-- Rules for function terms. -/
  fns : NameMap (Array Name) := {}
  deriving Inhabited

/-- Adds a rule after the rules already known for its head symbol. -/
def Rules.add (rs : Rules) (r : Rule) : Rules :=
  match r.kind with
  | .pred => { rs with preds := rs.preds.insert r.head ((rs.preds.getD r.head #[]).push r.decl) }
  | .fn => { rs with fns := rs.fns.insert r.head ((rs.fns.getD r.head #[]).push r.decl) }

/-- The environment extension holding the rules of `rm_definability`. -/
initialize rulesExt : SimpleScopedEnvExtension Rule Rules ←
  registerSimpleScopedEnvExtension { initial := {}, addEntry := Rules.add }

/-- Reads off the kind and the head symbol of a rule from its conclusion. -/
def ruleOf (decl : Name) : MetaM Rule := do
  let info ← getConstInfo decl
  forallTelescope info.type fun _ concl ↦ do
    let concl ← whnfR concl
    let (kind, f) ← match concl.getAppFnArgs with
      | (`ReverseMath.Model.Definable, #[_, _, _, P]) => pure (RuleKind.pred, P)
      | (`ReverseMath.Model.DefinableFn, #[_, _, f]) => pure (RuleKind.fn, f)
      | _ => throwError "@[rm_definability]: the conclusion of {decl} must be \
          `𝔐.Definable c fun v ↦ …` or `Model.DefinableFn fun v ↦ …`"
    let .lam _ _ body _ := f
      | throwError "@[rm_definability]: the conclusion of {decl} must be about a `fun v ↦ …`"
    let some head := body.getAppFn.constName?
      | throwError "@[rm_definability]: the formula or term in the conclusion of {decl} must be \
          headed by a constant"
    return { kind, head, decl }

initialize registerBuiltinAttribute {
  name := `rm_definability
  descr := "a rule of `rm_definability` for an atomic formula or a function term"
  add := fun decl _ kind ↦ do
    rulesExt.add (← MetaM.run' (ruleOf decl)) kind
}

end ReverseMath.Definability
