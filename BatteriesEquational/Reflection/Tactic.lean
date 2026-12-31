/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import BatteriesEquational.Reflection.Attr
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm

/-! The `reflect` tactic. It knows no theories: they are registered with `@[reflect]`, and their
operations are read from the instances of their `Reflect` class. The tactic uses the same instances
that instance search would, but it finds the atoms and builds the proof directly, and it leaves the
comparison of the two normal forms to the kernel. -/

open Lean Meta Elab Tactic

namespace Equational.Reflection

/-- What to pass for an argument of an instance. -/
meta inductive Arg where
  /-- A fixed term, such as the signature. -/
  | fixed (e : Expr)
  /-- The list of atoms. -/
  | atoms
  /-- A subterm. -/
  | term (i : Nat)
  /-- The reflection of a subterm. -/
  | sub (i : Nat)
deriving Inhabited

/-- An instance of `Reflect` for an operation. -/
meta structure Rule where
  /-- The instance. -/
  inst : Expr
  args : Array Arg
  arity : Nat
  /-- The forms in which the operation may appear, as functions of the subterms, such as
  `fun x y => s.op x y` and `fun x y => Int.add x y`. -/
  forms : List Expr
deriving Inhabited

/-- A term as seen by a theory: an atom, or an operation applied to subterms. -/
meta inductive Tree where
  | atom (i : Nat)
  | node (rule : Nat) (xs : Array Expr) (ts : Array Tree)
deriving Inhabited

/-- The global instances of a class. -/
meta def instancesOf (cls : Name) : MetaM (Array Name) := do
  let info ← getConstInfo cls
  let type ← forallMetaTelescope info.type
  let e := mkAppN (← mkConstWithFreshMVarLevels cls) type.1
  let found ← (← getGlobalInstancesIndex).getUnify e
  return found.filterMap (·.globalName?)

/-- Unfold a field of a concrete signature, such as `Int.sig.toAddGroupSig.op` to `Int.add`. -/
meta partial def unfoldField (e : Expr) : MetaM Expr := do
  let .const f _ := e.getAppFn | return e
  let some info ← getProjectionFnInfo? f | return e
  let args := e.getAppArgs
  if args.size < info.numParams + 1 then return e
  let s ← whnf args[info.numParams]!
  let .const c _ := s.getAppFn | return e
  let some (.ctorInfo c) := (← getEnv).find? c | return e
  unfoldField ((mkAppN (s.getArg! (c.numParams + info.i)) args[info.numParams+1:]).headBeta)

/-- Read an instance of `Reflect` for `s`. This fails for the instance that finds atoms. -/
meta def readRule? (thy : Theory) (u : Level) (α s : Expr) (n : Name) : MetaM (Option Rule) := do
  let inst := mkConst n [u]
  forallTelescope (← inferType inst) fun vars type => do
    unless type.isAppOfArity thy.reflect 4 do return none
    let #[α', s', t, xs] := type.getAppArgs | return none
    if t.isFVar || !α'.isFVar || !s'.isFVar || !xs.isFVar then return none
    let subst (e : Expr) := e.replaceFVars #[α', s'] #[α, s]
    let mut args := #[]
    let mut terms := #[]
    for v in vars do
      let type ← inferType v
      if v == α' then args := args.push (.fixed α)
      else if v == s' then args := args.push (.fixed s)
      else if v == xs then args := args.push .atoms
      else if type == α' then
        args := args.push (.term terms.size)
        terms := terms.push v
      else if type.isAppOf thy.reflect then
        let some i := terms.idxOf? (type.getArg! 2) | return none
        args := args.push (.sub i)
      else
        let some i ← synthInstance? (subst type) | return none
        args := args.push (.fixed i)
    let t := subst t.consumeMData
    let form := subst (← mkLambdaFVars terms t)
    let form' := subst (← mkLambdaFVars terms (← unfoldField t))
    return some {
      inst, args, arity := terms.size
      forms := if form == form' then [form] else [form, form'] }

/-- Find the subterms such that `e` is the operation of a rule applied to them. -/
meta def Rule.match? (r : Rule) (e : Expr) : MetaM (Option (Array Expr)) := do
  if r.arity == 0 then
    -- numerals are unfolded further, to recognize `0` and `1`
    let eq (t : Expr) : MetaM Bool := withNewMCtxDepth <|
      if e.isAppOfArity ``OfNat.ofNat 3 then isDefEq t e else withReducibleAndInstances <| isDefEq t e
    return if ← r.forms.anyM eq then some #[] else none
  -- first without unification
  for form in r.forms do
    let f := form.eta
    if !f.isLambda && e.getAppNumArgs ≥ r.arity && e.getBoundedAppFn r.arity == f then
      return some (e.getBoundedAppArgs r.arity)
  r.forms.findSomeM? fun form => withNewMCtxDepth <| withReducibleAndInstances do
    let (xs, _, t) ← lambdaMetaTelescope form r.arity
    if ← isDefEq t e then return some (← xs.mapM instantiateMVars)
    return none

/-- Find a rule for `e`. -/
meta def match? (rules : Array Rule) (e : Expr) : MetaM (Option (Nat × Array Expr)) := do
  for h : i in [0:rules.size] do
    if let some xs ← rules[i].match? e then return some (i, xs)
  return none

/-- Unfold notation for a defined operation, such as `x - y` on `Int` to `x + -y`. -/
meta def unfoldNotation? (e : Expr) : MetaM (Option Expr) := do
  let some c := e.getAppFn.constName? | return none
  if c == ``OfNat.ofNat then return none
  let some info ← getProjectionFnInfo? c | return none
  unless info.fromClass do return none
  unfoldDefinition? (← withReducibleAndInstances <| whnf e)

/-- Read a term, adding the atoms that are not in the list yet. -/
meta partial def read (rules : Array Rule) (e : Expr) : StateRefT (Array Expr) MetaM Tree := withIncRecDepth do
  let e := e.consumeMData
  unless e.isFVar do
    if let some (i, xs) ← match? rules e then return .node i xs (← xs.mapM (read rules))
    if let some e' ← unfoldNotation? e then
      if let some (i, xs) ← match? rules e' then return .node i xs (← xs.mapM (read rules))
  let atoms ← get
  for h : i in [0:atoms.size] do
    if ← withReducibleAndInstances <| isDefEq atoms[i] e then return .atom i
  set (atoms.push e)
  return .atom atoms.size

/-- The reflections of the atoms. -/
meta def reflectAtoms (thy : Theory) (u : Level) (α s : Expr) (atoms tails : Array Expr) : MetaM (Array Expr) := do
  let xs := tails[0]!
  -- `Reflect s x xs` from an instance `Var s x xs` of a class for atoms
  let some toReflect ← (← instancesOf thy.reflect).findM? fun n => do
      forallTelescope (← getConstInfo n).type fun _ type => return type.isAppOfArity thy.reflect 4 && (type.getArg! 2).isFVar
    | throwError "`reflect` found no instance of {.ofConstName thy.reflect} for atoms"
  let toReflect := mkConst toReflect [u]
  let varCls ← forallTelescope (← inferType toReflect) fun vars _ => do
    let some c := (← inferType vars.back!).getAppFn.constName? | throwError "`reflect` expects a class for atoms in the type of {toReflect}"
    return c
  let app (f : Expr) (args : Array Expr) : MetaM Expr := do
    -- some instances need the laws
    let e := mkApp2 f α s
    let .forallE _ d _ bi ← inferType e | return e
    if bi.isInstImplicit then return mkAppN (.app e (← synthInstance d)) args
    return mkAppN e args
  let insts ← instancesOf varCls
  let isLift (n : Name) : MetaM Bool := do
    forallTelescope (← getConstInfo n).type fun vars _ => return (← inferType vars.back!).isAppOf varCls
  let some lift ← insts.findM? isLift | throwError "`reflect` found no instance of {.ofConstName varCls} for the tail of a list"
  let some self ← insts.findM? fun n => return !(← isLift n) | throwError "`reflect` found no instance of {.ofConstName varCls} for the head of a list"
  atoms.mapIdxM fun i x => do
    let mut v ← app (mkConst self [u]) #[x, tails[i+1]!]
    for k in [0:i] do
      let j := i - 1 - k
      v ← app (mkConst lift [u]) #[atoms[j]!, x, tails[j+1]!, v]
    return mkApp5 toReflect α s x xs v

/-- Build the reflection of a term. -/
meta partial def build (rules : Array Rule) (xs : Expr) (vars : Array Expr) : Tree → Expr
  | .atom i => vars[i]!
  | .node r es ts =>
    let ts := ts.map (build rules xs vars)
    let r := rules[r]!
    mkAppN r.inst <| r.args.map fun
      | .fixed e => e
      | .atoms => xs
      | .term i => es[i]!
      | .sub i => ts[i]!

/-- Prove `a = b` in a theory, or return the atoms if the normal forms are different. -/
meta def proveIn (thy : Theory) (u : Level) (α s inst a b : Expr) : MetaM (Except Expr Expr) := do
  let rules ← (← instancesOf thy.reflect).filterMapM (readRule? thy u α s)
  let ((ta, tb), atoms) ← (do return (← read rules a, ← read rules b) : StateRefT (Array Expr) MetaM _).run #[]
  -- `tails[i]` is the list of atoms from `i` on
  let tails := atoms.foldr (init := #[mkApp (mkConst ``List.nil [u]) α]) fun x tails =>
    tails.push (mkApp3 (mkConst ``List.cons [u]) α x tails.back!)
  let tails := tails.reverse
  let xs := tails[0]!
  let vars ← reflectAtoms thy u α s atoms tails
  let pf := mkAppN (mkConst thy.thm [u]) #[α, s, inst, xs, a, b, build rules xs vars ta, build rules xs vars tb]
  let .forallE _ eq _ _ ← whnfCore (← inferType pf) | throwError "`reflect` can't use {.ofConstName thy.thm}"
  let dec ← synthInstance (mkApp (mkConst ``Decidable) eq)
  -- the kernel compares the normal forms once, when it checks this lemma
  let lem? ← try
      let h := mkApp3 (mkConst ``of_decide_eq_true) eq dec (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
      -- an asynchronous check would not report the failure here
      some <$> withOptions (Elab.async.set · false) (mkAuxTheorem eq h)
    catch _ => pure none
  if let some lem := lem? then return .ok (.app pf lem)
  let value ← ofExceptKernelException <|
    Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars (mkApp2 (mkConst ``Decidable.decide) eq dec))
  unless value.isConstOf ``Bool.false do
    throwError "`reflect` could not compare the normal forms of the two sides of{indentExpr (← mkEq a b)}"
  return .error xs

/-- Remove the theories that follow from another one in the list. -/
meta def strongest (sigTy : Expr) (thys : Array (Theory × Expr)) : MetaM (Array (Theory × Expr)) := do
  if thys.size ≤ 1 then return thys
  withLocalDeclD `s sigTy fun s => do
    let app (thy : Theory) := mkAppM thy.cls #[s]
    let implies (t t' : Theory) : MetaM Bool := do
      withLocalDecl `inst .instImplicit (← app t) fun _ => return (← synthInstance? (← app t')).isSome
    let mut out := #[]
    for h : i in [0:thys.size] do
      let t := thys[i].1
      let weaker ← thys.zipIdx.anyM fun ((t', _), j) => do
        if i == j then return false
        -- of two equivalent theories, keep the first
        return (← implies t' t) && (j < i || !(← implies t t'))
      unless weaker do out := out.push thys[i]
    return out

/-- Prove `a = b` by reflection in the given theory, or else in the strongest theories that `s` is
known to satisfy. -/
meta def prove (s a b : Expr) (using? : Option Name) : MetaM Expr := do
  let sigTy ← whnfR (← inferType s)
  let thys : Array Theory := (theoryExt.getState (← getEnv)).filter (sigTy.isAppOfArity ·.sig 1)
  if thys.isEmpty then
    throwError "`reflect` knows no theory for signatures of type{indentExpr sigTy}"
  let thys : Array Theory ← match using? with
    | none => pure thys
    | some cls =>
      let some thy := thys.find? (·.cls == cls)
        | throwError "{.ofConstName cls} is not a theory marked with `@[reflect]` for signatures of type{indentExpr sigTy}"
      pure #[thy]
  let α := sigTy.appArg!
  unless ← isDefEq α (← inferType a) do
    throwError "the signature{indentExpr s}\nis not on the type of the equation{indentExpr (← mkEq a b)}"
  let u ← getDecLevel α
  let thys ← thys.filterMapM fun (thy : Theory) =>
    return (← synthInstance? (← mkAppM thy.cls #[s])).map (thy, ·)
  if thys.isEmpty then throwError "`reflect` knows no theory that holds for the signature{indentExpr s}"
  let thys ← strongest sigTy thys
  let mut msgs := #[]
  for (thy, inst) in thys do
    match ← proveIn thy u α s inst a b with
    | .ok h => return h
    | .error xs => msgs := msgs.push m!"it is not a law of {.ofConstName thy.cls} for the atoms{indentExpr xs}"
  throwError "`reflect` can't prove{indentExpr (← mkEq a b)}\n{MessageData.joinSep msgs.toList "\n"}"

end Equational.Reflection

public meta section

namespace Equational

/-- `reflect s` proves an equation that follows from the laws of the signature `s`. It works for every
theory with a theorem marked `@[reflect]`, and it uses the strongest ones that `s` is known to satisfy.

Both sides are interpreted as normal forms over their atoms, the subterms that are not built with
the operations of `s`. If the normal forms are models of the theory, then the tactic is complete: it
only fails if the equation is not a law of the theory.

`reflect s using T` uses the theory `T`.

The tactic is available after `open Equational`. -/
scoped syntax (name := reflectTac) "reflect " term (" using " ident)? : tactic

elab_rules : tactic
| `(tactic| reflect $s $[using $thy]?) => withMainContext do
  let goal ← getMainGoal
  let s ← instantiateMVars (← Tactic.elabTerm s none)
  let some (_, a, b) := (← whnfR (← goal.getType')).eq? | throwError "`reflect` expects an equation, but the goal is{indentExpr (← goal.getType)}"
  let (a, b) := (← instantiateMVars a, ← instantiateMVars b)
  if a.hasExprMVar || b.hasExprMVar || s.hasExprMVar then
    throwError "`reflect` can't be used while the equation or the signature has unknown parts"
  let using? ← thy.mapM fun thy => realizeGlobalConstNoOverloadWithInfo thy
  goal.assign (← Reflection.prove s a b using?)

end Equational

end
