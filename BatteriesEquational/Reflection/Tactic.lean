/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import BatteriesEquational.GenericPoint.Tactic
public meta import BatteriesEquational.Reflection.Attr
public meta import BatteriesEquational.Reflection.Lazy
public meta import BatteriesEquational.Operations
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Parser.Extra

/-! The `reflect` tactic. It knows no theories: they are registered with `@[reflect]`, and their
operations are read from the instances of their `Reflect` class. The tactic uses the same instances
that instance search would, but it finds the atoms and builds the proof directly, and it leaves the
comparison of the two normal forms to the kernel. For theories marked with `@[reflect lazy]`, it can
keep sums in products as atoms until they must be broken up. For theories that also have a generic
point with symbols, it compares the two sides there instead of their normal forms, because numbers
are faster when many products must be multiplied out. -/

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
  /-- What to pass for the arguments of the instance. -/
  args : Array Arg
  /-- The number of subterms. -/
  arity : Nat
  /-- The forms in which the operation may appear, as functions of the subterms, such as
  `fun x y => s.op x y` and `fun x y => Int.add x y`. -/
  forms : List Expr
deriving Inhabited

/-- The global instances of a class. -/
meta def instancesOf (cls : Name) : MetaM (Array Name) := do
  let info ← getConstInfo cls
  let type ← forallMetaTelescope info.type
  let e := mkAppN (← mkConstWithFreshMVarLevels cls) type.1
  let found ← (← getGlobalInstancesIndex).getUnify e
  return found.filterMap (·.globalName?)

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

/-- Find a rule for `e`. -/
meta def match? (rules : Array Rule) (e : Expr) : MetaM (Option (Nat × Array Expr)) := do
  for h : i in [0:rules.size] do
    if let some xs ← matchOp? rules[i].arity rules[i].forms e then return some (i, xs)
  return none

/-- Read a term, adding the atoms that are not in the list yet. -/
meta partial def read (rules : Array Rule) (e : Expr) : StateRefT (Array Expr) MetaM Tree :=
  withIncRecDepth do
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
meta def reflectAtoms (thy : Theory) (u : Level) (α s : Expr) (atoms tails : Array Expr) :
    MetaM (Array Expr) := do
  let xs := tails[0]!
  -- `Reflect s x xs` from an instance `Var s x xs` of a class for atoms
  let some toReflect ← (← instancesOf thy.reflect).findM? fun n => do
      forallTelescope (← getConstInfo n).type fun _ type =>
        return type.isAppOfArity thy.reflect 4 && (type.getArg! 2).isFVar
    | throwError "`reflect` found no instance of {.ofConstName thy.reflect} for atoms"
  let toReflect := mkConst toReflect [u]
  let varCls ← forallTelescope (← inferType toReflect) fun vars _ => do
    let some c := (← inferType vars.back!).getAppFn.constName?
      | throwError "`reflect` expects a class for atoms in the type of {toReflect}"
    return c
  let app (f : Expr) (args : Array Expr) : MetaM Expr := do
    -- some instances need the laws
    let e := mkApp2 f α s
    let .forallE _ d _ bi ← inferType e | return e
    if bi.isInstImplicit then return mkAppN (.app e (← synthInstance d)) args
    return mkAppN e args
  let insts ← instancesOf varCls
  let isLift (n : Name) : MetaM Bool := do
    forallTelescope (← getConstInfo n).type fun vars _ =>
      return (← inferType vars.back!).isAppOf varCls
  let some lift ← insts.findM? isLift
    | throwError "`reflect` found no instance of {.ofConstName varCls} for the tail of a list"
  let some self ← insts.findM? fun n => return !(← isLift n)
    | throwError "`reflect` found no instance of {.ofConstName varCls} for the head of a list"
  atoms.mapIdxM fun i x => do
    let mut v ← app (mkConst self [u]) #[x, tails[i+1]!]
    for k in [0:i] do
      let j := i - 1 - k
      v ← app (mkConst lift [u]) #[atoms[j]!, x, tails[j+1]!, v]
    return mkApp5 toReflect α s x xs v

/-- A theory with a generic point whose coordinates can be numbers or symbols. -/
meta structure Point where
  /-- The theory. -/
  thy : GenericPoint.Theory
  /-- The constructor for variables. -/
  var : Expr
  /-- The constructor for the operation of each rule. -/
  ctors : Array Expr

/-- Find a generic point for the theory `cls`. -/
meta def Point.find? (cls : Name) (α s : Expr) (rules : Array Rule) : MetaM (Option Point) := do
  let thys := GenericPoint.theoryExt.getState (← getEnv)
  let some thy := thys.find? fun thy => thy.cls == cls && thy.mixed | return none
  let (ops, var) ← GenericPoint.operations thy α s
  let some ctors := rules.mapM fun r => (ops.find? (·.forms.head? == r.forms.head?)).map (·.ctor)
    | return none
  return some { thy, var, ctors }

/-- What the proofs for one equation have in common. -/
meta structure Context where
  thy : Theory
  u : Level
  α : Expr
  s : Expr
  /-- The instance of the theory. -/
  inst : Expr
  rules : Array Rule
  atoms : Array Expr
  coarse : Array Lazy.Coarse := #[]
  /-- How to compare the two sides at a generic point, if the theory has one with symbols. -/
  point? : Option Point := none

/-- The atoms of a term, in the order in which they appear: `2*i` for the atom `i`, and `2*j+1` for
the coarse atom `j` unless it is broken up. -/
meta partial def leaves (opened : Std.HashSet Nat) (t : Tree) (acc : Array Nat) : Array Nat :=
  let add (i : Nat) := if acc.contains i then acc else acc.push i
  match t with
  | .atom i => add (2*i)
  | .factor _ j t => if opened.contains j then leaves opened t acc else add (2*j+1)
  | .node _ _ ts => ts.foldl (init := acc) fun acc t => leaves opened t acc

/-- Decide a proposition in the kernel, without a proof. -/
meta def kernelDecide (p dec : Expr) : MetaM Expr := do
  let e ← instantiateMVars (mkApp2 (mkConst ``Decidable.decide) p dec)
  ofExceptKernelException <| Kernel.whnf (← getEnv) (← getLCtx) e

mutual

/-- Build the reflection of a term. The state has the proofs that sums are equal to the first one
with the same coarse atom. -/
meta partial def build (c : Context) (opened : Std.HashSet Nat) (xs : Expr)
    (vars : Std.HashMap Nat Expr) :
    Tree → StateRefT (Std.HashMap Expr Expr) MetaM Expr
| .atom i => return vars[2*i]!
| .factor e j t => do
  if opened.contains j then return ← build c opened xs vars t
  let v := vars[2*j+1]!
  let { rep, tree, .. } := c.coarse[j]!
  if e == rep then return v
  let h ← match (← get)[e]? with
    | some h => pure h
    | none =>
      let some h ← compare c {} rep e tree t
        | throwError "`reflect` could not compare the normal forms of the two sides \
          of{indentExpr (← mkEq rep e)}"
      modify (·.insert e h)
      pure h
  -- the normal form of `rep` is also one of `e`
  let proj (f : Name) := mkApp5 (mkConst (c.thy.reflect ++ f) [c.u]) c.α c.s rep xs v
  return mkAppN (mkConst (c.thy.reflect ++ `mk) [c.u]) #[c.α, c.s, e, xs, proj `expr,
    ← mkEqTrans (proj `eval_eq) h]
| .node r es ts => do
  let ts ← ts.mapM (build c opened xs vars)
  let r := c.rules[r]!
  return mkAppN r.inst <| r.args.map fun
    | .fixed e => e
    | .atoms => xs
    | .term i => es[i]!
    | .sub i => ts[i]!

/-- The comparison of the normal forms of `a` and `b`, where only the coarse atoms in `opened` are
broken up: a proof that `a = b` if they are equal, the proposition that they are, and the instance
that decides it. -/
meta partial def comparison (c : Context) (opened : Std.HashSet Nat) (a b : Expr) (ta tb : Tree) :
    StateRefT (Std.HashMap Expr Expr) MetaM (Expr × Expr × Expr) := do
  let ids := leaves opened tb (leaves opened ta #[])
  let atoms := ids.map fun i => if i % 2 == 0 then c.atoms[i/2]! else c.coarse[i/2]!.rep
  -- `tails[i]` is the list of atoms from `i` on
  let tails := atoms.foldr (init := #[mkApp (mkConst ``List.nil [c.u]) c.α]) fun x tails =>
    tails.push (mkApp3 (mkConst ``List.cons [c.u]) c.α x tails.back!)
  let tails := tails.reverse
  let xs := tails[0]!
  let vars ← reflectAtoms c.thy c.u c.α c.s atoms tails
  let vars := (ids.zip vars).foldl (init := {}) fun m (i, v) => m.insert i v
  let pf :=
    mkAppN (mkConst c.thy.thm [c.u]) #[c.α, c.s, c.inst, xs, a, b, ← build c opened xs vars ta,
      ← build c opened xs vars tb]
  let .forallE _ eq _ _ ← whnfCore (← inferType pf)
    | throwError "`reflect` can't use {.ofConstName c.thy.thm}"
  return (pf, eq, ← synthInstance (mkApp (mkConst ``Decidable) eq))

/-- Replace the coarse atoms that are not broken up by the first sum with the same normal form.
Returns the new term and a proof that the old one is equal to it, or `none` if nothing changes. -/
meta partial def replaceCoarse (c : Context) (opened : Std.HashSet Nat) :
    Tree → StateRefT (Std.HashMap Expr Expr) MetaM (Option (Expr × Expr))
| .atom _ => return none
| .factor e j t => do
  if opened.contains j then return ← replaceCoarse c opened t
  let { rep, tree, .. } := c.coarse[j]!
  if e == rep then return none
  let h ← match (← get)[e]? with
    | some h => pure h
    | none =>
      let some h ← compare c {} e rep t tree
        | throwError "`reflect` could not compare the normal forms of the two sides \
          of{indentExpr (← mkEq e rep)}"
      modify (·.insert e h)
      pure h
  return some (rep, h)
| .node r es ts => do
  let rs ← ts.mapM (replaceCoarse c opened)
  if rs.all (·.isNone) then return none
  let some form := c.rules[r]!.forms.head? | return none
  let mut h ← mkEqRefl form.eta
  for e in es, r in rs do
    h ← mkCongr h (← match r with
      | some (_, h') => pure h'
      | none => mkEqRefl e)
  let es' := (es.zip rs).map fun (e, r) => (r.map (·.1)).getD e
  return some (form.beta es', h)

/-- Prove `a = b` at a generic point, where only the coarse atoms in `opened` are broken up. Returns
`none` if the values there are different. -/
meta partial def comparePoint (c : Context) (point : Point) (opened : Std.HashSet Nat) (a b : Expr)
    (ta tb : Tree) : StateRefT (Std.HashMap Expr Expr) MetaM (Option Expr) := do
  let ids := leaves opened tb (leaves opened ta #[])
  let atoms := ids.map fun i => if i % 2 == 0 then c.atoms[i/2]! else c.coarse[i/2]!.rep
  let vars : Std.HashMap Nat Expr :=
    ids.zipIdx.foldl (init := {}) fun m (i, k) => m.insert i (.app point.var (mkRawNatLit k))
  let rec term : Tree → Expr
    | .atom i => vars[2*i]!
    | .factor _ j t => if opened.contains j then term t else vars[2*j+1]!
    | .node r _ ts => mkAppN point.ctors[r]! (ts.map term)
  -- without atoms, the values of the variables do not matter
  let some h ← GenericPoint.proveTerms? point.thy c.u c.α c.s c.inst point.var (term ta) (term tb)
      (if atoms.isEmpty then #[a] else atoms)
    | return none
  let ra ← replaceCoarse c opened ta
  let rb ← replaceCoarse c opened tb
  let a' := (ra.map (·.1)).getD a
  let b' := (rb.map (·.1)).getD b
  let mut h ← mkExpectedTypeHint h (← mkEq a' b')
  if let some (_, ha) := ra then h ← mkEqTrans (← mkExpectedTypeHint ha (← mkEq a a')) h
  if let some (_, hb) := rb then
    h ← mkEqTrans h (← mkEqSymm (← mkExpectedTypeHint hb (← mkEq b b')))
  return some h

/-- Prove `a = b` by comparing normal forms, where only the coarse atoms in `opened` are broken up.
If the theory has a generic point with symbols, then the two sides are compared there instead.
Returns `none` if they are different. -/
meta partial def compare (c : Context) (opened : Std.HashSet Nat) (a b : Expr) (ta tb : Tree) :
    StateRefT (Std.HashMap Expr Expr) MetaM (Option Expr) := do
  if let some point := c.point? then return ← comparePoint c point opened a b ta tb
  let (pf, eq, dec) ← comparison c opened a b ta tb
  -- the kernel compares the normal forms once, when it checks this lemma
  let lem? ← try
      let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
      let h := mkApp3 (mkConst ``of_decide_eq_true) eq dec refl
      -- an asynchronous check would not report the failure here
      some <$> withOptions (Elab.async.set · false) (mkAuxTheorem eq h)
    catch _ => pure none
  if let some lem := lem? then return some (.app pf lem)
  unless (← kernelDecide eq dec).isConstOf ``Bool.false do
    throwError "`reflect` could not compare the normal forms of the two sides \
      of{indentExpr (← mkEq a b)}"
  return none

end

/-- The operations of the rules for a lazy theory. -/
meta def lazyOps (thy : Theory) (rules : Array Rule) : MetaM (Array Lazy.Op) :=
  rules.mapM fun r => do
    let op? := do
      Lazy.Op.ofString? (← (← r.forms.head?).getLambdaBody.getAppFn.constName?).getString!
    let some op := op?
      | throwError "`reflect` can't be lazy for {.ofConstName thy.cls}, \
        because it does not know the operation of {r.inst}"
    return op

/-! When an equation is not a law, the error message shows the part of it that is to blame. The two
sides are compared from the outside in, and what they have in common is removed. The equation always
follows from the one that is left, because operations preserve equality. So what is left is not a
law either, whether or not the theory is cancellative. -/

namespace Blame

/-- A subterm, and how the theory sees it. -/
meta abbrev Term := Expr × Tree

/-- Whether two trees are the same. -/
meta partial def same : Tree → Tree → Bool
| .atom i, .atom j => i == j
| .node r _ ts, .node r' _ us =>
  r == r' && ts.size == us.size && (ts.zip us).all fun (t, u) => same t u
| _, _ => false

/-- The number of comparisons of normal forms that may be spent on an error message. -/
meta def maxComparisons : Nat := 100

/-- Whether `a = b` is a law. The state counts the comparisons that are left. When there are none,
the answer is `false`, which only makes the error message less precise. -/
meta def isLaw (c : Context) (a b : Term) : StateRefT Nat MetaM Bool := do
  if same a.2 b.2 then return true
  if (← get) == 0 then return false
  modify (· - 1)
  if c.thy.comm then
    return (← Lazy.searchValues (← lazyOps c.thy c.rules) a.2 b.2).isSome
  if c.thy.lazy then
    let (_, _, _, outcome) ← Lazy.search c.thy.comm (← lazyOps c.thy c.rules) a.2 b.2
    return outcome matches .law _
  let (_, eq, dec) ← (comparison c {} a.1 b.1 a.2 b.2).run' {}
  return (← kernelDecide eq dec).isConstOf ``Bool.true

/-- Whether the operation of a rule is associative, and whether it is commutative. -/
meta def assocComm (c : Context) (r : Nat) : StateRefT Nat MetaM (Bool × Bool) := do
  let some form := c.rules[r]!.forms.head? | return (false, false)
  unless c.rules[r]!.arity == 2 do return (false, false)
  withLocalDeclsDND #[(`x, c.α), (`y, c.α), (`z, c.α)] fun atoms => do
    let c := { c with atoms }
    let op (a b : Term) : Term := (form.beta #[a.1, b.1], .node r #[a.1, b.1] #[a.2, b.2])
    let x := (atoms[0]!, .atom 0)
    let y := (atoms[1]!, .atom 1)
    let z := (atoms[2]!, .atom 2)
    return (← isLaw c (op (op x y) z) (op x (op y z)), ← isLaw c (op x y) (op y x))

/-- The operands of an associative operation. -/
meta partial def operands (r : Nat) (a : Term) : Array Term :=
  match a.2 with
  | .node r' xs ts => if r == r' then (xs.zip ts).flatMap (operands r) else #[a]
  | _ => #[a]

/-- Replace the operands of the operation at the root of `e`, keeping the notation if possible. -/
meta def replaceOperands (rule : Rule) (e : Expr) (xs ys : Array Expr) : MetaM Expr := do
  for e in [e.consumeMData] ++ (← unfoldNotation? e.consumeMData).toList do
    if e.getAppNumArgs ≥ xs.size && e.getBoundedAppArgs xs.size == xs then
      return mkAppN (e.getBoundedAppFn xs.size) ys
  let some form := rule.forms.head? | return e
  return form.beta ys

/-- Remove operands of an associative operation. The state is the list of which ones to keep. -/
meta partial def keepOperands (c : Context) (r : Nat) (a : Term) :
    StateRefT (List Bool) MetaM (Option Term) := do
  if let .node r' xs ts := a.2 then
    if r == r' then
      let kept := (← (xs.zip ts).mapM (keepOperands c r)).filterMap id
      if kept.size < 2 then return kept[0]?
      let ys := kept.map (·.1)
      if ys == xs then return some a
      return some (← replaceOperands c.rules[r]! a.1 xs ys, .node r ys (kept.map (·.2)))
  let keep := (← get).headD true
  modify (·.tail)
  return if keep then some a else none

/-- Find operands that the two sides have in common. At least one is kept on each side. Returns
which ones to keep. -/
meta def cancel (c : Context) (comm : Bool) (as bs : Array Term) :
    StateRefT Nat MetaM (Array Bool × Array Bool) := do
  let mut keepA := as.map fun _ => true
  let mut keepB := bs.map fun _ => true
  let mut left := min as.size bs.size - 1
  if comm then
    -- first look for operands that are written in the same way, which is cheaper
    for eq in [fun a b => return same a.2 b.2, isLaw c] do
      for i in [0:as.size] do
        if left == 0 then break
        unless keepA[i]! do continue
        for j in [0:bs.size] do
          if keepB[j]! then
            if ← eq as[i]! bs[j]! then
              keepA := keepA.set! i false
              keepB := keepB.set! j false
              left := left - 1
              break
  else
    for back in [false, true] do
      for k in [0:left] do
        let i := if back then as.size - 1 - k else k
        let j := if back then bs.size - 1 - k else k
        unless ← isLaw c as[i]! bs[j]! do break
        keepA := keepA.set! i false
        keepB := keepB.set! j false
        left := left - 1
  return (keepA, keepB)

/-- Find the smallest part of an equation that is to blame if it is not a law. -/
meta partial def find (c : Context) (a b : Term) : StateRefT Nat MetaM (Term × Term) := do
  checkSystem "reflect"
  let (.node r xs ts, .node r' ys us) := (a.2, b.2) | return (a, b)
  unless r == r' do return (a, b)
  let (assoc, comm) ← assocComm c r
  if assoc then
    let (keepA, keepB) ← cancel c comm (operands r a) (operands r b)
    let some a' ← (keepOperands c r a).run' keepA.toList | return (a, b)
    let some b' ← (keepOperands c r b).run' keepB.toList | return (a, b)
    -- if one operand is left on each side, then the difference is inside
    if keepA.count true == 1 && keepB.count true == 1 then find c a' b' else return (a', b')
  else
    let mut different := #[]
    for p in (xs.zip ts).zip (ys.zip us) do
      unless ← isLaw c p.1 p.2 do different := different.push p
    let #[(a', b')] := different | return (a, b)
    find c a' b'

/-- The operations and atoms in a tree. -/
meta partial def nodes (a : Term) : Array Term :=
  match a.2 with
  | .node _ xs ts => #[a] ++ (xs.zip ts).flatMap nodes
  | _ => #[a]

/-- Write an operation of a ring in the notation of the given terms, if it occurs there. -/
meta def mkOp (c : Context) (ops : Array Lazy.Op) (terms : Array Term) (op : Lazy.Op)
    (ys : Array Expr) : MetaM (Option Expr) := do
  let some r := ops.idxOf? op | return none
  let rule := c.rules[r]!
  let uses := terms.filterMap fun
    | (e, .node r' xs _) => if r == r' then some (e.consumeMData, xs) else none
    | _ => none
  let direct? := uses.find? fun (e, xs) =>
    e.getAppNumArgs ≥ xs.size && e.getBoundedAppArgs xs.size == xs
  if let some (e, xs) := direct? <|> uses[0]? then return some (← replaceOperands rule e xs ys)
  -- a zero or one that does not occur is written as a numeral, if it has one
  let numeral? : Option Nat := match op with
    | .zero => some 0
    | .one => some 1
    | _ => none
  if let some n := numeral? then
    if let some e ← observing? (mkNumeral c.α n) then
      if (← matchOp? rule.arity rule.forms e).isSome then return some e
  return rule.forms.head?.map (·.beta ys)

/-- What is left of an equation when everything is multiplied out and the terms that the two sides
have in common are removed. This is only for theories with the operations of a ring, and only if
there is something to multiply out and the result is not longer. -/
meta def difference? (c : Context) (a b : Term) : MetaM (Option Expr) := do
  unless c.thy.lazy do return none
  let ops ← lazyOps c.thy c.rules
  unless Lazy.hasSumFactor ops a.2 || Lazy.hasSumFactor ops b.2 do return none
  let (_, _, _, .notLaw d) ← Lazy.search c.thy.comm ops a.2 b.2 | return none
  let terms := nodes a ++ nodes b
  let length := terms.countP fun (_, t) => match t with
    | .node _ xs _ => xs.isEmpty
    | _ => true
  let length' := d.foldl (init := 0) fun n m k => n + k.natAbs * max m.length 1
  if length' > length then return none
  let mkOp := mkOp c ops terms
  let combine (op unit : Lazy.Op) (es : List Expr) : MetaM (Option Expr) := do
    let e :: es := es | mkOp unit #[]
    es.foldlM (init := some e) fun
      | some e, e' => mkOp op #[e, e']
      | none, _ => return none
  let side (sign : Int) : MetaM (Option Expr) := do
    let mut es := #[]
    for (m, k) in d do
      let some e ← combine .mul .one (m.map fun i => c.atoms[i/2]!) | return none
      es := es ++ Array.replicate (sign * k).toNat e
    combine .add .zero es.toList
  -- a side with nothing left goes to the right
  let sign := if d.any fun _ k => k > 0 then 1 else -1
  let some l ← side sign | return none
  let some r ← side (-sign) | return none
  return some (← mkEq l r)

end Blame

/-- The part of a message that explains why an equation is not a law. -/
meta def notLaw (c : Context) (a b : Expr) (ta tb : Tree) : MetaM MessageData := do
  let msg := m!"it is not a law of {.ofConstName c.thy.cls} for the atoms\
    {indentExpr (← mkListLit c.α c.atoms.toList)}"
  let ((a', ta'), (b', tb')) ← (Blame.find c (a, ta) (b, tb)).run' Blame.maxComparisons
  let whole := a' == a && b' == b
  let mut msg := msg
  unless whole do msg := m!"{msg}\nit would follow from{indentExpr (← mkEq a' b')}"
  if let some d ← Blame.difference? c (a', ta') (b', tb') then
    -- without negation, sums need not be cancellative
    let relation := match whole, (← lazyOps c.thy c.rules).contains .neg with
      | true, true => "it is equivalent to"
      | true, false => "it would follow from"
      | false, true => "which is equivalent to"
      | false, false => "which would follow from"
    msg := m!"{msg}\n{relation}{indentExpr d}"
  return msg

/-- Prove `a = b` in a theory, or explain why not if the normal forms are different. -/
meta def proveIn (thy : Theory) (u : Level) (α s inst a b : Expr) (lazy? : Option Bool) :
    MetaM (Except MessageData Expr) := do
  let rules ← (← instancesOf thy.reflect).filterMapM (readRule? thy u α s)
  let readBoth : StateRefT (Array Expr) MetaM (Tree × Tree) :=
    return (← read rules a, ← read rules b)
  let ((ta, tb), atoms) ← readBoth.run #[]
  let point? ← Point.find? thy.cls α s rules
  let c : Context := { thy, u, α, s, inst, rules, atoms, point? }
  -- break up everything
  let proveAll (c : Context) : MetaM (Except MessageData Expr) := do
    let some h ← (compare c {} a b ta tb).run' {} | return .error (← notLaw c a b ta tb)
    return .ok h
  if thy.lazy && lazy? != some false then
    let ops ← lazyOps thy rules
    -- without commutativity, the kernel is usually faster at multiplying out than the search
    if lazy? == some true ||
      (thy.comm && (Lazy.hasSumFactor ops ta || Lazy.hasSumFactor ops tb)) then
      if thy.comm then
        let some (coarse, ta', tb', opened) ← Lazy.searchValues ops ta tb
          | return .error (← notLaw c a b ta tb)
        if let some h ← (compare { c with coarse } opened a b ta' tb').run' {} then return .ok h
        return ← proveAll c
      let (coarse, ta', tb', outcome) ← Lazy.search thy.comm ops ta tb
      match outcome with
      | .law opened =>
        if let some h ← (compare { c with coarse } opened a b ta' tb').run' {} then return .ok h
      | .notLaw _ => return .error (← notLaw c a b ta tb)
      | .tooLong => trace[reflect] "the polynomials are too long, everything is broken up"
  proveAll c

/-- Remove the theories that follow from another one in the list. -/
meta def strongest (sigTy : Expr) (thys : Array (Theory × Expr)) :
    MetaM (Array (Theory × Expr)) := do
  if thys.size ≤ 1 then return thys
  withLocalDeclD `s sigTy fun s => do
    let app (thy : Theory) := mkAppM thy.cls #[s]
    let implies (t t' : Theory) : MetaM Bool := do
      withLocalDecl `inst .instImplicit (← app t) fun _ =>
        return (← synthInstance? (← app t')).isSome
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
meta def prove (s a b : Expr) (using? : Option Name) (lazy? : Option Bool) : MetaM Expr := do
  let sigTy ← whnfR (← inferType s)
  let thys : Array Theory := (theoryExt.getState (← getEnv)).filter (sigTy.isAppOfArity ·.sig 1)
  if thys.isEmpty then
    throwError "`reflect` knows no theory for signatures of type{indentExpr sigTy}"
  let thys : Array Theory ← match using? with
    | none => pure thys
    | some cls =>
      let some thy := thys.find? (·.cls == cls)
        | throwError "{.ofConstName cls} is not a theory marked with `@[reflect]` \
          for signatures of type{indentExpr sigTy}"
      pure #[thy]
  let α := sigTy.appArg!
  unless ← isDefEq α (← inferType a) do
    throwError "the signature{indentExpr s}\n\
      is not on the type of the equation{indentExpr (← mkEq a b)}"
  let u ← getDecLevel α
  let thys ← thys.filterMapM fun (thy : Theory) =>
    return (← synthInstance? (← mkAppM thy.cls #[s])).map (thy, ·)
  if thys.isEmpty then
    throwError "`reflect` knows no theory that holds for the signature{indentExpr s}"
  let thys ← strongest sigTy thys
  if lazy? == some true && !thys.any (·.1.lazy) then
    throwError "`reflect` can't be lazy for the signature{indentExpr s}\n\
      because no theory that it uses is marked with `@[reflect lazy]`"
  let mut msgs := #[]
  for (thy, inst) in thys do
    match ← proveIn thy u α s inst a b lazy? with
    | .ok h => return h
    | .error msg => msgs := msgs.push msg
  throwError "`reflect` can't prove{indentExpr (← mkEq a b)}\n\
    {MessageData.joinSep msgs.toList "\n"}"

end Equational.Reflection

public meta section

namespace Equational

/-- An option such as `+lazy` or `-lazy`, of `reflect` or of a tactic based on it. In a macro, `$s`
alone is not an option but a term. -/
def reflectOption := leading_parser (withAnonymousAntiquot := false)
  Parser.ppSpace >> (Parser.symbol "+" <|> Parser.symbol "-") >> Parser.checkNoWsBefore >>
    Parser.ident

/-- `reflect s` proves an equation that follows from the laws of the signature `s`. It works for
every theory with a theorem marked `@[reflect]`, and it uses the strongest ones that `s` is known to
satisfy.

Both sides are interpreted as normal forms over their atoms, the subterms that are not built with
the operations of `s`. If the normal forms are models of the theory, then the tactic is complete: it
only fails if the equation is not a law of the theory. The error message then shows a smaller
equation that is not a law either, and from which this one would follow, if there is one. In
semirings, rigs and rings, it also shows what is left when everything is multiplied out, if that is
not longer.

`reflect s using T` uses the theory `T`.

In semirings, rigs and rings, `reflect` can be lazy: a sum that is a factor of a product is kept as
an atom until it must be broken up. This is much faster if the products need not be multiplied out.
By default, `reflect` does this if multiplication is commutative and there are such sums.
* `reflect +lazy s` is lazy in any case.
* `reflect -lazy s` always breaks up everything.

The option `trace.reflect` shows which sums are kept.

For commutative rigs and rings with a one, `reflect` compares the values at a generic point instead
of the normal forms, as `generic_point` does.

The tactic is available after `open Equational`. -/
scoped syntax (name := reflectTac) "reflect" reflectOption* ppSpace term (" using " ident)? : tactic

/-- Read the options of `reflect`. -/
def Reflection.elabOptions (opts : Array (TSyntax ``reflectOption)) : TacticM (Option Bool) :=
  opts.foldlM (init := none) fun _ opt => do
    let x := opt.raw[1]
    unless x.getId == `lazy do throwErrorAt x "`reflect` has only the option `lazy`"
    return some (opt.raw[0].getAtomVal == "+")

elab_rules : tactic
| `(tactic| reflect $[$opts:reflectOption]* $s $[using $thy]?) => withMainContext do
  let lazy? ← Reflection.elabOptions opts
  let goal ← getMainGoal
  let s ← instantiateMVars (← Tactic.elabTerm s none)
  let some (_, a, b) := (← whnfR (← goal.getType')).eq?
    | throwError "`reflect` expects an equation, but the goal is{indentExpr (← goal.getType)}"
  let (a, b) := (← instantiateMVars a, ← instantiateMVars b)
  if a.hasExprMVar || b.hasExprMVar || s.hasExprMVar then
    throwError "`reflect` can't be used while the equation or the signature has unknown parts"
  let using? ← thy.mapM fun thy => realizeGlobalConstNoOverloadWithInfo thy
  goal.assign (← Reflection.prove s a b using? lazy?)

end Equational

end
