/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesAlgebraicTheories.Reflection.CommGroup
public import BatteriesAlgebraicTheories.Reflection.CommMonoid
public import BatteriesAlgebraicTheories.Reflection.Group
public import BatteriesAlgebraicTheories.Reflection.Monoid
public import BatteriesAlgebraicTheories.Reflection.Semigroup
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm

/-! The `reflect` tactic. It builds the same `Reflect` instances that instance search finds for the
`reflect` theorem of a theory, but directly, and it leaves the comparison of the two normal forms to
the kernel. -/

open Lean Meta Elab Tactic

namespace Algebra.Reflection

/-- A theory with a `reflect` theorem. -/
meta structure Theory where
  /-- The class, which is also the namespace of the `Reflect` instances. -/
  cls : Name
  /-- What to call its models in messages. -/
  models : String

/-- The theories for each kind of signature, strongest first. -/
meta def theories : Name → List Theory
  | ``SemigroupSig => [⟨``Semigroup, "semigroup"⟩]
  | ``MonoidSig => [⟨``CommMonoid, "commutative monoid"⟩, ⟨``Monoid, "monoid"⟩]
  | ``GroupSig => [⟨``CommGroup, "commutative group"⟩, ⟨``Group, "group"⟩]
  | _ => []

/-- A term as seen by a theory. The subterms are kept because the `Reflect` instances mention them. -/
meta inductive Tree where
  | atom (i : Nat)
  | id
  | inv (x : Expr) (a : Tree)
  | op (x y : Expr) (a b : Tree)

meta structure Context where
  α : Expr
  /-- The forms in which each operation may appear, such as `s.op` and `Int.add`. -/
  ops : List Expr
  ids : List Expr
  invs : List Expr

/-- Unfold a field of a concrete signature, such as `Int.sig.toAddGroupSig.op` to `Int.add`. -/
meta partial def unfoldField (e : Expr) : MetaM Expr := do
  let .const f _ := e.getAppFn | return e
  let some info ← getProjectionFnInfo? f | return e
  if e.getAppNumArgs != info.numParams + 1 then return e
  let s ← whnf e.appArg!
  let .const c _ := s.getAppFn | return e
  let some (.ctorInfo c) := (← getEnv).find? c | return e
  unfoldField (s.getArg! (c.numParams + info.i))

/-- The forms of the operation given by a field of `s`, if `s` has that field. -/
meta def fieldForms (s : Expr) (field : Name) : MetaM (List Expr) := do
  let some e ← observing? (mkProjection s field) | return []
  let e' ← unfoldField e
  return if e == e' then [e] else [e, e']

section Read
variable (c : Context)

/-- Find `x` and `y` such that `e` is one of the operations applied to `x` and `y`. -/
meta def matchOp? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  for op in c.ops do
    if e.isApp && e.appFn!.isApp && e.appFn!.appFn! == op then return some (e.appFn!.appArg!, e.appArg!)
  c.ops.findSomeM? fun op => withNewMCtxDepth <| withReducibleAndInstances do
    let x ← mkFreshExprMVar c.α
    let y ← mkFreshExprMVar c.α
    if ← isDefEq (mkApp2 op x y) e then return some (← instantiateMVars x, ← instantiateMVars y)
    return none

/-- Read `x - y` as `x` times the inverse of `y`, if that is how subtraction is defined. -/
meta def matchSub? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity ``HSub.hSub 6 do return none
  let x := e.appFn!.appArg!
  let y := e.appArg!
  c.ops.findSomeM? fun op => c.invs.findSomeM? fun inv => withNewMCtxDepth do
    if ← isDefEq (mkApp2 op x (mkApp inv y)) e then return some (x, mkApp inv y)
    return none

/-- Find `x` such that `e` is the inverse of `x`. -/
meta def matchInv? (e : Expr) : MetaM (Option Expr) := do
  for inv in c.invs do
    if e.isApp && e.appFn! == inv then return some e.appArg!
  c.invs.findSomeM? fun inv => withNewMCtxDepth <| withReducibleAndInstances do
    let x ← mkFreshExprMVar c.α
    if ← isDefEq (mkApp inv x) e then return some (← instantiateMVars x)
    return none

/-- Is `e` the identity? Numerals are unfolded further, to recognize `0` and `1`. -/
meta def isId (e : Expr) : MetaM Bool :=
  c.ids.anyM fun id =>
    if e.isAppOfArity ``OfNat.ofNat 3 then withNewMCtxDepth <| isDefEq id e
    else withNewMCtxDepth <| withReducibleAndInstances <| isDefEq id e

/-- Read a term, adding the atoms that are not in the list yet. -/
meta partial def read (e : Expr) : StateRefT (Array Expr) MetaM Tree := withIncRecDepth do
  let e := e.consumeMData
  unless e.isFVar do
    if let some (x, y) ← matchOp? c e then return .op x y (← read x) (← read y)
    if let some (x, y) ← matchSub? c e then return .op x y (← read x) (← read y)
    if let some x ← matchInv? c e then return .inv x (← read x)
    if ← isId c e then return .id
  let atoms ← get
  for h : i in [0:atoms.size] do
    if ← withReducibleAndInstances <| isDefEq atoms[i] e then return .atom i
  set (atoms.push e)
  return .atom atoms.size

end Read

/-- Prove `a = b` by reflection in the strongest theory that `s` is known to satisfy. -/
meta def prove (s a b : Expr) : MetaM Expr := do
  let sigTy ← whnfR (← inferType s)
  let .const sig _ := sigTy.getAppFn | throwError "`reflect` expects a signature, but{indentExpr s}\nhas type{indentExpr sigTy}"
  let thys := theories sig
  if thys.isEmpty then
    throwError "`reflect` expects a semigroup, monoid or group signature, but{indentExpr s}\nhas type{indentExpr sigTy}"
  let α := sigTy.appArg!
  unless ← isDefEq α (← inferType a) do
    throwError "the signature{indentExpr s}\nis not on the type of the equation{indentExpr (← mkEq a b)}"
  let some (thy, inst) ← thys.findSomeM? fun thy => do
      return (← synthInstance? (← mkAppM thy.cls #[s])).map (thy, ·)
    | throwError "`reflect` found no theory with a normal form for the signature{indentExpr s}"
  let c : Context := {
    α
    ops := ← fieldForms s `op
    ids := ← fieldForms s `id
    invs := ← fieldForms s `inv }
  let ((ta, tb), atoms) ← (do return (← read c a, ← read c b) : StateRefT (Array Expr) MetaM _).run #[]
  let u ← getDecLevel α
  -- `tails[i]` is the list of atoms from `i` on
  let tails := atoms.foldr (init := #[mkApp (mkConst ``List.nil [u]) α]) fun x tails =>
    tails.push (mkApp3 (mkConst ``List.cons [u]) α x tails.back!)
  let tails := tails.reverse
  let xs := tails[0]!
  let ns := thy.cls ++ `Reflect
  -- some instances don't need the laws
  let mkInst (n : Name) : MetaM Expr := do
    let e := mkApp2 (mkConst (ns ++ n) [u]) α s
    return if (← inferType e).bindingInfo!.isInstImplicit then mkApp e inst else e
  let varSelf ← mkInst `instVarSelf
  let varLift ← mkInst `instVarLift
  let vars := atoms.mapIdx fun i x =>
    let v := i.fold (init := mkApp2 varSelf x tails[i+1]!) fun k _ v =>
      let j := i - 1 - k
      mkApp4 varLift atoms[j]! x tails[j+1]! v
    mkApp5 (mkConst (ns ++ `Var ++ `toReflect) [u]) α s x xs v
  let instOp ← mkInst `instOp
  let instId ← if c.ids.isEmpty then pure instOp else mkInst `instId
  let instInv ← if c.invs.isEmpty then pure instOp else mkInst `instInv
  let rec build : Tree → Expr
    | .atom i => vars[i]!
    | .id => mkApp instId xs
    | .inv x a => mkApp3 instInv x xs (build a)
    | .op x y a b => mkApp5 instOp x y xs (build a) (build b)
  let ra := build ta
  let rb := build tb
  let expr (x r : Expr) := mkApp5 (mkConst (ns ++ `expr) [u]) α s x xs r
  let eq ← mkEq (expr a ra) (expr b rb)
  let dec ← synthInstance (mkApp (mkConst ``Decidable) eq)
  let value ← ofExceptKernelException <|
    Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars (mkApp2 (mkConst ``Decidable.decide) eq dec))
  if value.isConstOf ``Bool.false then
    throwError "the two sides of{indentExpr (← mkEq a b)}\nhave different normal forms, so this equation \
      does not hold in every {thy.models} for all values of the atoms{indentExpr xs}"
  unless value.isConstOf ``Bool.true do
    throwError "`reflect` could not compare the normal forms of the two sides of{indentExpr (← mkEq a b)}"
  let h := mkApp3 (mkConst ``of_decide_eq_true) eq dec (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  return mkAppN (mkConst (thy.cls ++ `reflect) [u]) #[α, s, inst, xs, a, b, ra, rb, h]

end Algebra.Reflection

public meta section

/-- `reflect s` proves an equation that follows from the laws of the signature `s`. It works for
semigroups, monoids and groups, and it uses commutativity for monoids and groups if `s` is known to
be commutative.

Both sides are interpreted as normal forms over their atoms, the subterms that are not built with
the operations of `s`. The tactic is complete: if the normal forms are different, then the equation
fails for some values of the atoms in some model. -/
elab "reflect " s:term : tactic => withMainContext do
  let goal ← getMainGoal
  let s ← instantiateMVars (← Tactic.elabTerm s none)
  let some (_, a, b) := (← whnfR (← goal.getType')).eq? | throwError "`reflect` expects an equation, but the goal is{indentExpr (← goal.getType)}"
  let (a, b) := (← instantiateMVars a, ← instantiateMVars b)
  if a.hasExprMVar || b.hasExprMVar || s.hasExprMVar then
    throwError "`reflect` can't be used while the equation or the signature has unknown parts"
  goal.assign (← Algebra.Reflection.prove s a b)

end
