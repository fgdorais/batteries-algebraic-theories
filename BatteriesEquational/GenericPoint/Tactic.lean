/-
Copyright © 2027 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import BatteriesEquational.GenericPoint.Attr
public meta import BatteriesEquational.Operations
public meta import Lean.Data.RArray
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm

/-! The `generic_point` tactic. It knows no theories: they are registered with `@[generic_point]`,
and their operations are read from the function that evaluates terms. The tactic only writes the two
sides of the equation as terms. The kernel computes their values at the generic point. -/

open Lean Meta Elab Tactic

namespace Equational.GenericPoint

/-- An operation of a theory. -/
meta structure Operation where
  /-- The constructor of terms. -/
  ctor : Expr
  /-- The number of arguments. -/
  arity : Nat
  /-- The forms in which the operation may appear, as functions of the arguments. -/
  forms : List Expr

/-- The operations of a theory for the signature `s`, and the constructor for variables. -/
meta def operations (thy : Theory) (α s : Expr) : MetaM (Array Operation × Expr) := do
  let term := mkConst thy.term
  let some (.inductInfo info) := (← getEnv).find? thy.term
    | throwError "`generic_point` expects{indentExpr term}\nto be an inductive type"
  withLocalDeclD `f (← mkArrow (mkConst ``Nat) α) fun f => do
    let eval ← mkAppM thy.eval #[s, f]
    let mut ops := #[]
    let mut var? := none
    for c in info.ctors do
      let ctor := mkConst c
      let op? ← forallTelescope (← inferType ctor) fun args _ => do
        if ← args.anyM fun x => return !(← inferType x).isConstOf thy.term then return none
        let some e ← unfoldDefinition? (.app eval (mkAppN ctor args))
          | throwError "`generic_point` can't read the operation of{indentExpr ctor}"
        withLocalDeclsDND (args.mapIdx fun i _ => (.mkSimple s!"x{i}", α)) fun xs => do
          let e := e.replace fun e => do
            guard (e.isApp && e.appFn! == eval)
            return xs[← args.idxOf? e.appArg!]!
          let form ← mkLambdaFVars xs e
          let form' ← mkLambdaFVars xs (← unfoldField e)
          let forms := if form == form' then [form] else [form, form']
          return some { ctor, arity := args.size, forms : Operation }
      match op? with
      | some op => ops := ops.push op
      | none => var? := some ctor
    let some var := var?
      | throwError "`generic_point` found no variables in{indentExpr term}"
    return (ops, var)

/-- Write an expression as a term, adding the atoms that are not in the list yet. -/
meta partial def read (ops : Array Operation) (var e : Expr) :
    StateRefT (Array Expr) MetaM Expr := withIncRecDepth do
  let e := e.consumeMData
  let node? (e : Expr) : StateRefT (Array Expr) MetaM (Option Expr) := do
    -- first without unification
    for unify in [false, true] do
      for op in ops do
        if let some args ← matchOp? op.arity op.forms e unify then
          return mkAppN op.ctor (← args.mapM (read ops var))
    return none
  unless e.isFVar do
    if let some t ← node? e then return t
    if let some e' ← unfoldNotation? e then
      if let some t ← node? e' then return t
  let atoms ← get
  for h : i in [0:atoms.size] do
    if ← withReducibleAndInstances <| isDefEq atoms[i] e then return .app var (mkRawNatLit i)
  set (atoms.push e)
  return .app var (mkRawNatLit atoms.size)

/-- Prove `a = b` with the generic point of a theory, or return `none` if the two sides have
different values there. -/
meta def proveIn? (thy : Theory) (u : Level) (α s inst a b : Expr) : MetaM (Option Expr) := do
  let (ops, var) ← operations thy α s
  let ((ta, tb), atoms) ← (return (← read ops var a, ← read ops var b) :
    StateRefT (Array Expr) MetaM (Expr × Expr)).run #[]
  -- without atoms, the values of the variables do not matter
  let atoms := if atoms.isEmpty then #[a] else atoms
  let f ← if h : 0 < atoms.size then
      let xs ← (RArray.ofArray atoms h).toExpr α id
      pure (mkApp2 (mkConst ``RArray.get [u]) α xs)
    else unreachable!
  let pf := mkAppN (mkConst thy.thm [u]) #[α, s, inst, f, ta, tb]
  let .forallE _ check _ _ ← instantiateForall (← inferType pf) #[] | unreachable!
  -- the kernel computes the values once, when it checks this lemma
  let lem? ← try
      let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
      -- an asynchronous check would not report the failure here
      some <$> withOptions (Elab.async.set · false) (mkAuxTheorem check refl)
    catch _ => pure none
  if let some lem := lem? then return some (.app pf lem)
  let value ← ofExceptKernelException <| Kernel.whnf (← getEnv) (← getLCtx) check.appFn!.appArg!
  unless value.isConstOf ``Bool.false do
    throwError "`generic_point` could not compute the values of the two sides \
      of{indentExpr (← mkEq a b)}"
  return none

/-- Prove `a = b` with the generic point of the given theory, or else of any theory that `s` is
known to satisfy. -/
meta def prove (s a b : Expr) (using? : Option Name) : MetaM Expr := do
  let sigTy ← whnfR (← inferType s)
  let thys := (theoryExt.getState (← getEnv)).filter fun thy =>
    sigTy.isAppOfArity thy.sig 1 && using?.all (· == thy.cls)
  if thys.isEmpty then
    if let some cls := using? then
      throwError "{.ofConstName cls} is not a theory marked with `@[generic_point]` \
        for signatures of type{indentExpr sigTy}"
    throwError "`generic_point` knows no theory for signatures of type{indentExpr sigTy}"
  let α := sigTy.appArg!
  unless ← isDefEq α (← inferType a) do
    throwError "the signature{indentExpr s}\n\
      is not on the type of the equation{indentExpr (← mkEq a b)}"
  let u ← getDecLevel α
  let mut tried := #[]
  for thy in thys do
    let cls ← mkAppM thy.cls #[s]
    if let some inst ← synthInstance? cls then
      if let some h ← proveIn? thy u α s inst a b then return h
      tried := tried.push m!"it is not a law of {.ofConstName thy.cls}, because the two sides have \
        different values at a generic point"
  if tried.isEmpty then
    throwError "`generic_point` knows no theory that holds for the signature{indentExpr s}"
  throwError "`generic_point` can't prove{indentExpr (← mkEq a b)}\n\
    {MessageData.joinSep tried.toList "\n"}"

end Equational.GenericPoint

public meta section

namespace Equational

/-- `generic_point s` proves an equation that follows from the laws of the signature `s`, by
computing both sides at one point of a concrete model. The point is generic: an equation that holds
there is a law. It works for every theory with a theorem marked `@[generic_point]`.

The atoms are the subterms that are not built with the operations of `s`. If `check` decides the
laws of the theory, then the tactic is complete: it only fails if the equation is not a law.

`generic_point s using T` uses the theory `T`.

The tactic is available after `open Equational`. -/
scoped syntax (name := genericPointTac) "generic_point " term (" using " ident)? : tactic

elab_rules : tactic
| `(tactic| generic_point $s $[using $thy]?) => withMainContext do
  let goal ← getMainGoal
  let s ← instantiateMVars (← Tactic.elabTerm s none)
  let some (_, a, b) := (← whnfR (← goal.getType')).eq?
    | throwError "`generic_point` expects an equation, but the goal is{indentExpr (← goal.getType)}"
  let (a, b) := (← instantiateMVars a, ← instantiateMVars b)
  if a.hasExprMVar || b.hasExprMVar || s.hasExprMVar then
    throwError "`generic_point` can't be used while the equation or the signature has unknown parts"
  let using? ← thy.mapM fun thy => realizeGlobalConstNoOverloadWithInfo thy
  goal.assign (← GenericPoint.prove s a b using?)

end Equational

end
