/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Meta.AppBuilder
public meta import Lean.Meta.WHNF
public meta import Lean.ProjFns

/-! Recognize the operations of a signature in an expression, for the tactics. -/

open Lean Meta

namespace Equational

/-- Unfold a field of a concrete signature, such as `Int.sig.toAddGroupSig.op` to `Int.add`. -/
public meta partial def unfoldField (e : Expr) : MetaM Expr := do
  let .const f _ := e.getAppFn | return e
  let some info ← getProjectionFnInfo? f | return e
  let args := e.getAppArgs
  if args.size < info.numParams + 1 then return e
  let s ← whnf args[info.numParams]!
  let .const c _ := s.getAppFn | return e
  let some (.ctorInfo c) := (← getEnv).find? c | return e
  unfoldField ((mkAppN (s.getArg! (c.numParams + info.i)) args[info.numParams+1:]).headBeta)

/-- Find the subterms such that `e` is an operation applied to them. The operation has the given
number of arguments, and it may appear in several forms, which are functions of the arguments. With
`unify := false`, it must be written in one of these forms, which is a faster test. -/
public meta def matchOp? (arity : Nat) (forms : List Expr) (e : Expr) (unify := true) :
    MetaM (Option (Array Expr)) := do
  if arity == 0 then
    unless unify do return if forms.contains e then some #[] else none
    -- numerals are unfolded further, to recognize `0` and `1`
    let eq (t : Expr) : MetaM Bool := withNewMCtxDepth <|
      if e.isAppOfArity ``OfNat.ofNat 3 then isDefEq t e
      else withReducibleAndInstances <| isDefEq t e
    return if ← forms.anyM eq then some #[] else none
  -- first without unification
  for form in forms do
    let f := form.eta
    if !f.isLambda && e.getAppNumArgs ≥ arity && e.getBoundedAppFn arity == f then
      return some (e.getBoundedAppArgs arity)
  unless unify do return none
  forms.findSomeM? fun form => withNewMCtxDepth <| withReducibleAndInstances do
    let (xs, _, t) ← lambdaMetaTelescope form arity
    if ← isDefEq t e then return some (← xs.mapM instantiateMVars)
    return none

/-- Unfold notation for a defined operation, such as `x - y` on `Int` to `x + -y`. -/
public meta def unfoldNotation? (e : Expr) : MetaM (Option Expr) := do
  let some c := e.getAppFn.constName? | return none
  if c == ``OfNat.ofNat then return none
  let some info ← getProjectionFnInfo? c | return none
  unless info.fromClass do return none
  unfoldDefinition? (← withReducibleAndInstances <| whnf e)

end Equational
