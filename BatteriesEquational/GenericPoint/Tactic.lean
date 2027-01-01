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
sides of the equation as terms, and for rigs and rings it chooses which variables become numbers.
The kernel computes the values at the generic point. -/

open Lean Meta Elab Tactic

namespace Equational.GenericPoint

meta initialize registerTraceClass `generic_point

/-- An operation of a theory. -/
public meta structure Operation where
  /-- The constructor of terms. -/
  ctor : Expr
  /-- The number of arguments. -/
  arity : Nat
  /-- The forms in which the operation may appear, as functions of the arguments. -/
  forms : List Expr

/-- The operations of a theory for the signature `s`, and the constructor for variables. -/
public meta def operations (thy : Theory) (α s : Expr) : MetaM (Array Operation × Expr) := do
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

/-! For rigs and rings, the values of the two sides grow fast with the number of variables. So the
tactic only makes variables numbers as long as the values stay short enough. -/

/-- A term without its signs. -/
meta inductive Shape where
/-- A variable. -/
| var (i : Nat)
/-- Zero. -/
| zero
/-- One. -/
| one
/-- A sum. -/
| add (a b : Shape)
/-- A product. -/
| mul (a b : Shape)

namespace Shape

/-- Read the shape of a term from the names of its constructors. -/
meta partial def ofTerm (e : Expr) : MetaM Shape := do
  let args := e.getAppArgs
  match e.getAppFn.constName?.map (·.getString!), args with
  | some "zero", #[] => return zero
  | some "one", #[] => return one
  | some "neg", #[a] => ofTerm a
  | some "add", #[a, b] => return add (← ofTerm a) (← ofTerm b)
  | some "mul", #[a, b] => return mul (← ofTerm a) (← ofTerm b)
  | _, #[.lit (.natVal i)] => return var i
  | _, _ => throwError "`generic_point` can't choose a point, because it does not know \
      the operation of{indentExpr e}"

/-- The degrees in all variables, for `n` variables. -/
meta def degrees (n : Nat) : Shape → Array Nat
| var i => (Array.replicate n 0).set! i 1
| add a b => (a.degrees n).zipWith max (b.degrees n)
| mul a b => (a.degrees n).zipWith (· + ·) (b.degrees n)
| _ => Array.replicate n 0

/-- An estimate of the binary logarithm of a sum, given those of the two terms. -/
meta def logAdd (x y : Float) : Float :=
  let (x, y) := if x < y then (y, x) else (x, y)
  if x - y > 60 then x else x + Float.log2 (1 + Float.exp2 (y - x))

/-- An estimate of the binary logarithm of the value, given those of the variables. Zero counts as a
very small number. -/
meta def log (g : Array Float) : Shape → Float
| var i => g[i]!
| zero => -1e18
| one => 0
| add a b => logAdd (a.log g) (b.log g)
| mul a b => max (-1e18) (a.log g + b.log g)

/-- The largest number of bits that the values at the point may have. In our tests, anything from
100,000 to 1,000,000 was about as good. -/
meta def maxBits : Float := 300000

/-- The order of the `n` variables, and how many of them become numbers. Variables of high degree
are the first choice, because numbers are best for them. They get the largest numbers, which was a
little faster in our tests. -/
meta def choose (n : Nat) (a : Shape) : Array Nat × Nat := Id.run do
  let degs := a.degrees n
  let order := (Array.range n).qsort fun i j =>
    degs[i]! > degs[j]! || (degs[i]! == degs[j]! && i < j)
  let mut g := Array.replicate n 0
  let mut k := 0
  for i in order do
    g := g.set! i (logAdd 0 (a.log g))
    if a.log g > maxBits then break
    k := k + 1
  return ((order.take k).reverse ++ order.drop k, k)

end Shape

/-- Renumber the variables of a term. -/
meta def renumber (var : Expr) (number : Nat → Nat) (t : Expr) : Expr :=
  t.replace fun
    | .app f (.lit (.natVal i)) => if f == var then some (.app f (mkRawNatLit (number i))) else none
    | _ => none

/-- Prove that the terms `ta` and `tb` have the same value at `atoms` with the generic point of a
theory, or return `none` if they have different values there. There must be at least one atom. -/
public meta def proveTerms? (thy : Theory) (u : Level) (α s inst var ta tb : Expr)
    (atoms : Array Expr) : MetaM (Option Expr) := do
  -- choose which atoms become numbers, and put them first
  let (ta, tb, atoms, n) ← if !thy.mixed then pure (ta, tb, atoms, #[]) else do
    let (order, k) := (Shape.add (← Shape.ofTerm ta) (← Shape.ofTerm tb)).choose atoms.size
    let number i := (order.idxOf? i).getD i
    trace[generic_point] "numbers: {(order.take k).map (atoms[·]!)}\n\
      symbols: {(order.drop k).map (atoms[·]!)}"
    pure (renumber var number ta, renumber var number tb, order.map (atoms[·]!), #[mkRawNatLit k])
  let f ← if h : 0 < atoms.size then
      let xs ← (RArray.ofArray atoms h).toExpr α id
      pure (mkApp2 (mkConst ``RArray.get [u]) α xs)
    else unreachable!
  let pf := mkAppN (mkConst thy.thm [u]) (#[α, s, inst, f] ++ n ++ #[ta, tb])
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
      of an equation"
  return none

/-- Prove `a = b` with the generic point of a theory, or return `none` if the two sides have
different values there. -/
meta def proveIn? (thy : Theory) (u : Level) (α s inst a b : Expr) : MetaM (Option Expr) := do
  let (ops, var) ← operations thy α s
  let ((ta, tb), atoms) ← (return (← read ops var a, ← read ops var b) :
    StateRefT (Array Expr) MetaM (Expr × Expr)).run #[]
  -- without atoms, the values of the variables do not matter
  proveTerms? thy u α s inst var ta tb (if atoms.isEmpty then #[a] else atoms)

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

For rigs and rings, the coordinates of the point are numbers, which can get very long. So the tactic
only makes atoms numbers while the values stay short enough, and keeps the others as symbols. Then
it compares two polynomials in these symbols. The option `trace.generic_point` shows the choice.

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
