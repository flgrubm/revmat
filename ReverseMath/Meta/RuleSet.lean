module

public meta import Aesop

/-!
# The `RMDefinability` rule set

Declares the Aesop rule set behind the `rm_definability` tactic
(`ReverseMath/Model/Definable.lean`). Aesop rule sets must be declared in a module of their
own, before the module that adds rules to them.
-/

public section

declare_aesop_rule_sets [RMDefinability]
