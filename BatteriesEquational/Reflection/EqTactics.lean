/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Reflection.CommGroup
public import BatteriesEquational.Reflection.CommMonoid
public import BatteriesEquational.Reflection.CommRig
public import BatteriesEquational.Reflection.CommRing
public import BatteriesEquational.Reflection.CommSemigroup
public import BatteriesEquational.Reflection.CommSemiring
public import BatteriesEquational.Reflection.Group
public import BatteriesEquational.Reflection.Monoid
public import BatteriesEquational.Reflection.Rig
public import BatteriesEquational.Reflection.Ring
public import BatteriesEquational.Reflection.Semigroup
public import BatteriesEquational.Reflection.Semiring
public import BatteriesEquational.Reflection.UnitalCommRig
public import BatteriesEquational.Reflection.UnitalCommRing
public import BatteriesEquational.Reflection.UnitalCommSemiring
public import BatteriesEquational.Reflection.UnitalRig
public import BatteriesEquational.Reflection.UnitalRing
public import BatteriesEquational.Reflection.UnitalSemiring
public meta import BatteriesEquational.Reflection.Tactic

/-! The tactics `eq_semigroup`, `eq_monoid`, `eq_group`, `eq_semiring`, `eq_rig` and `eq_ring`. Each
is `reflect` in one of the theories of its kind, which is chosen by the options `comm` and `unit`.
-/

open Lean Meta Elab Tactic

namespace Equational

/-- Run `reflect` in a theory of the given kind, such as `Rig`, chosen by the options `comm` and
`unit`. Other options are passed on. The names of the theories and of their signatures are made from
the kind, such as `UnitalCommRig` and `UnitalRigSig`. -/
meta def Reflection.runKind (kind : String) (allowed : List Name)
    (opts : Array (TSyntax ``reflectOption))
    (s : Term) : TacticM Unit := withMainContext do
  let mut comm? : Option Bool := none
  let mut unit? : Option Bool := none
  let mut rest := #[]
  for opt in opts do
    let x := opt.raw[1]
    let on := opt.raw[0].getAtomVal == "+"
    unless allowed.contains x.getId do
      let names := MessageData.joinSep (allowed.map fun n => m!"`{n}`") ", "
      throwErrorAt x "the options of this tactic are: {names}"
    match x.getId with
    | `comm => comm? := some on
    | `unit => unit? := some on
    | _ => rest := rest.push opt
  let unital (unit : Bool) := if unit then "Unital" else ""
  let e ← instantiateMVars (← Tactic.elabTerm s none)
  let stx ← Term.exprToSyntax e
  -- the part of the signature with the operations of the theory
  let part? (unit : Bool) : TacticM (Option Expr) := do
    let sig := unital unit ++ kind ++ "Sig"
    let some c := (← whnfR (← inferType e)).getAppFn.constName? | return none
    if c == `Equational ++ .mkSimple sig then return some e
    let proj := Name.mkSimple ("to" ++ sig)
    let env ← getEnv
    let parents ← if isStructure env c then getAllParentStructures c else pure #[]
    unless (#[c] ++ parents).any fun p => env.contains (p ++ proj) do return none
    return some (← Tactic.elabTerm (← `($stx.$(mkIdent proj))) none)
  let withUnit? ← if allowed.contains `unit && unit? != some false then part? true else pure none
  let (unit, t) ← match withUnit? with
    | some t => pure (true, t)
    | none =>
      let withoutUnit? ← if unit? == some true then pure none else part? false
      let some t := withoutUnit?
        | throwErrorAt s "the signature{indentExpr e}\n\
          has no part of type `{unital (unit? == some true)}{kind}Sig`"
      pure (false, t)
  let cls (comm : Bool) :=
    `Equational ++ .mkSimple (unital unit ++ (if comm then "Comm" else "") ++ kind)
  let holds (comm : Bool) : TacticM Bool :=
    return (← synthInstance? (← mkAppM (cls comm) #[t])).isSome
  let comm ← comm?.getDM (holds true)
  unless ← holds comm do
    throwErrorAt s "the signature{indentExpr t}\nis not known to satisfy {.ofConstName (cls comm)}"
  evalTactic (← `(tactic| reflect $[$rest:reflectOption]* $(← Term.exprToSyntax t) using
    $(mkIdent (`_root_ ++ cls comm))))

public meta section

/-- `eq_semigroup s` proves an equation that holds in all semigroups, where `s` is the signature.
Commutativity is used if `s` is known to be commutative.
* `eq_semigroup +comm s` requires commutativity, and `eq_semigroup -comm s` does not use it.

The tactic is available after `open Equational`. It is complete, like `reflect`. -/
scoped syntax (name := eqSemigroupTac) "eq_semigroup" reflectOption* ppSpace colGt term : tactic

/-- `eq_monoid s` proves an equation that holds in all monoids, where `s` is the signature.
Commutativity is used if `s` is known to be commutative.
* `eq_monoid +comm s` requires commutativity, and `eq_monoid -comm s` does not use it.

The tactic is available after `open Equational`. It is complete, like `reflect`. -/
scoped syntax (name := eqMonoidTac) "eq_monoid" reflectOption* ppSpace colGt term : tactic

/-- `eq_group s` proves an equation that holds in all groups, where `s` is the signature.
Commutativity is used if `s` is known to be commutative.
* `eq_group +comm s` requires commutativity, and `eq_group -comm s` does not use it.

The tactic is available after `open Equational`. It is complete, like `reflect`. -/
scoped syntax (name := eqGroupTac) "eq_group" reflectOption* ppSpace colGt term : tactic

/-- `eq_semiring s` proves an equation that holds in all semirings, where `s` is the signature or a
richer one, such as the signature of a ring. A semiring need not have a zero or a one.
* `eq_semiring +comm s` requires commutativity, and `eq_semiring -comm s` does not use it. By
  default, it is used if `s` is known to be commutative.
* `eq_semiring +unit s` requires a one, and `eq_semiring -unit s` does not use it, so that it is an
  atom. By default, it is used if `s` has one.
* `eq_semiring +lazy s` and `eq_semiring -lazy s` are as for `reflect`.

The tactic is available after `open Equational`. It is complete, like `reflect`. -/
scoped syntax (name := eqSemiringTac) "eq_semiring" reflectOption* ppSpace colGt term : tactic

/-- `eq_rig s` proves an equation that holds in all rigs, where `s` is the signature or a richer
one, such as the signature of a ring. A rig has a zero, but it need not have a one.
* `eq_rig +comm s` requires commutativity, and `eq_rig -comm s` does not use it. By default, it is
  used if `s` is known to be commutative.
* `eq_rig +unit s` requires a one, and `eq_rig -unit s` does not use it, so that it is an atom. By
  default, it is used if `s` has one.
* `eq_rig +lazy s` and `eq_rig -lazy s` are as for `reflect`.

The tactic is available after `open Equational`. It is complete, like `reflect`. -/
scoped syntax (name := eqRigTac) "eq_rig" reflectOption* ppSpace colGt term : tactic

/-- `eq_ring s` proves an equation that holds in all rings, where `s` is the signature. A ring need
not have a one.
* `eq_ring +comm s` requires commutativity, and `eq_ring -comm s` does not use it. By default, it is
  used if `s` is known to be commutative.
* `eq_ring +unit s` requires a one, and `eq_ring -unit s` does not use it, so that it is an atom. By
  default, it is used if `s` has one.
* `eq_ring +lazy s` and `eq_ring -lazy s` are as for `reflect`.

The tactic is available after `open Equational`. It is complete, like `reflect`. -/
scoped syntax (name := eqRingTac) "eq_ring" reflectOption* ppSpace colGt term : tactic

elab_rules : tactic
| `(tactic| eq_semigroup $[$opts:reflectOption]* $s) =>
  Reflection.runKind "Semigroup" [`comm] opts s
| `(tactic| eq_monoid $[$opts:reflectOption]* $s) => Reflection.runKind "Monoid" [`comm] opts s
| `(tactic| eq_group $[$opts:reflectOption]* $s) => Reflection.runKind "Group" [`comm] opts s
| `(tactic| eq_semiring $[$opts:reflectOption]* $s) =>
  Reflection.runKind "Semiring" [`comm, `unit, `lazy] opts s
| `(tactic| eq_rig $[$opts:reflectOption]* $s) =>
  Reflection.runKind "Rig" [`comm, `unit, `lazy] opts s
| `(tactic| eq_ring $[$opts:reflectOption]* $s) =>
  Reflection.runKind "Ring" [`comm, `unit, `lazy] opts s

end

end Equational
