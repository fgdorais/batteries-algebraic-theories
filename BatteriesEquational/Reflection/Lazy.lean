/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Meta.Basic
meta import Std.Data.HashMap
public meta import Std.Data.HashSet
public meta import Std.Data.TreeMap

/-! The search of the `reflect` tactic for theories marked with `@[reflect lazy]`, where products
distribute over sums.

A sum that is a factor of a product becomes a single *coarse atom*. Sums with the same normal form
share it, also when they are written differently. The two sides are compared over the coarse atoms,
and only a coarse atom that is left in their difference is broken up. If the difference is not zero
when nothing is left to break up, then the equation is not a law.

The search here only decides which atoms to use. The proof is still a comparison of the two sides
in a model, checked by the kernel. The coefficients are integers for theories without
negation too, because their free models are contained in free rings. -/

open Lean Meta

namespace Equational.Reflection

meta initialize registerTraceClass `reflect

/-- A term as seen by a theory: an atom, or an operation applied to subterms. -/
public meta inductive Tree where
| atom (i : Nat)
| node (rule : Nat) (xs : Array Expr) (ts : Array Tree)
/-- The sum `e`, which is also the coarse atom `j`. -/
| factor (e : Expr) (j : Nat) (t : Tree)
deriving Inhabited

namespace Lazy

/-- The operations of a ring. -/
public meta inductive Op where
| zero | one | neg | add | mul
deriving BEq, Inhabited

/-- The operation with the given name. -/
public meta def Op.ofString? : String → Option Op
| "zero" => some .zero
| "one" => some .one
| "neg" => some .neg
| "add" => some .add
| "mul" => some .mul
| _ => none

/-- A product of atoms: the atom `i` of the equation is `2*i`, the coarse atom `j` is `2*j+1`. -/
public meta abbrev Mono := List Nat

/-- A sum of monomials, without zero coefficients. -/
public meta abbrev Poly := Std.TreeMap Mono Int compare

namespace Poly

/-- A single monomial. -/
meta def mono (m : Mono) : Poly := ({} : Poly).insert m 1

/-- Add `c` times the monomial `m`. -/
meta def addTerm (p : Poly) (m : Mono) (c : Int) : Poly :=
  let c := c + p.getD m 0
  if c == 0 then p.erase m else p.insert m c

/-- Add `c` times `q`. -/
meta def addMul (p : Poly) (c : Int) (q : Poly) : Poly :=
  q.foldl (init := p) fun p m d => p.addTerm m (c * d)

/-- Multiplication. -/
meta def mul (comm : Bool) (p q : Poly) : Poly :=
  p.foldl (init := {}) fun r m c => q.foldl (init := r) fun r n d =>
    r.addTerm (if comm then m.merge n else m ++ n) (c * d)

end Poly

/-- A coarse atom. -/
public meta structure Coarse where
  /-- The first sum with this normal form. -/
  rep : Expr
  /-- The sum as a tree. -/
  tree : Tree
  /-- The normal form. It is only computed if multiplication does not commute. -/
  poly : Poly
deriving Inhabited

/-- The coarse atoms found so far. -/
meta structure State where
  /-- The coarse atoms. -/
  coarse : Array Coarse := #[]
  /-- The coarse atoms by normal form. -/
  index : Std.HashMap (List (Mono × Int)) Nat := {}

/-- The normal form of a term over coarse atoms, and the term with its coarse atoms marked. -/
meta partial def norm (comm : Bool) (ops : Array Op) : Tree → StateM State (Poly × Tree)
| .atom i => return (.mono [2*i], .atom i)
| .factor _ _ t => norm comm ops t
| .node r es ts => do
  let ps ← ts.mapM (norm comm ops)
  let node := Tree.node r es (ps.map (·.2))
  match ops[r]! with
  | .zero => return ({}, node)
  | .one => return (.mono [], node)
  | .neg => return (({} : Poly).addMul (-1) ps[0]!.1, node)
  | .add => return (ps[0]!.1.addMul 1 ps[1]!.1, node)
  | .mul =>
    let factors ← (ps.zip es).mapM fun ((p, t), e) => do
      if p.size ≤ 1 then return (p, t)
      let key := p.toList
      let st ← get
      if let some j := st.index[key]? then return (.mono [2*j+1], .factor e j t)
      let j := st.coarse.size
      set { coarse := st.coarse.push ⟨e, t, p⟩, index := st.index.insert key j : State }
      return (.mono [2*j+1], .factor e j t)
    return (factors[0]!.1.mul comm factors[1]!.1, .node r es (factors.map (·.2)))

/-- The outcome of a search. -/
public meta inductive Outcome where
/-- The two sides are equal if these coarse atoms are broken up. -/
| law (opened : Std.HashSet Nat)
/-- The equation is not a law. The difference of the two sides, with everything broken up. -/
| notLaw (difference : Poly)
/-- The polynomials became too long. -/
| tooLong

/-- The search stops at polynomials with more terms than this. The kernel shares equal parts of
normal forms, so it can be much faster than writing them out, above all if multiplication does not
commute. -/
meta def maxTerms : Nat := 2000

/-- Break up the coarse atoms that are left in the difference of the two sides, from the outside in,
until it is zero. -/
meta partial def refine (comm : Bool) (coarse : Array Coarse) (d : Poly)
    (opened : Std.HashSet Nat := {}) : MetaM Outcome := do
  checkSystem "reflect"
  if d.isEmpty then return .law opened
  -- a coarse atom only contains earlier ones, so this one is not contained in another
  let last := d.foldl (init := 0) fun k m _ =>
    m.foldl (init := k) fun k i => if i % 2 == 1 then max k i else k
  if last == 0 then return .notLaw d
  let p := coarse[last/2]!.poly
  let mut d' : Poly := {}
  for (m, c) in d do
    if m.contains last then
      let mut q := Poly.mono []
      for i in m do
        q := q.mul comm (if i == last then p else .mono [i])
        if q.size > maxTerms then return .tooLong
      d' := d'.addMul c q
      if d'.size > maxTerms then return .tooLong
    else
      d' := d'.addTerm m c
  refine comm coarse d' (opened.insert (last/2))

/-- Find the coarse atoms of an equation and the ones that must be broken up. Returns the two sides
with the coarse atoms marked. -/
public meta def search (comm : Bool) (ops : Array Op) (a b : Tree) :
    MetaM (Array Coarse × Tree × Tree × Outcome) := do
  let (((p, a), (q, b)), st) :=
    (do return (← norm comm ops a, ← norm comm ops b) : StateM State _).run {}
  let outcome ← refine comm st.coarse (p.addMul (-1) q)
  if let .law opened := outcome then
    let brokenUp := st.coarse.zipIdx.filterMap fun (c, j) =>
      if opened.contains j then some c.rep else none
    trace[reflect] "coarse atoms: {st.coarse.map (·.rep)}\nbroken up: {brokenUp}"
  return (st.coarse, a, b, outcome)

/-- Whether a sum is written anywhere in the tree. -/
meta partial def hasSum (ops : Array Op) : Tree → Bool
| .atom _ => false
| .factor _ _ t => hasSum ops t
| .node r _ ts => ops[r]! == .add || ts.any (hasSum ops)

/-- Whether some product has a sum in a factor. Otherwise there is nothing to gain. -/
public meta partial def hasSumFactor (ops : Array Op) : Tree → Bool
| .atom _ => false
| .factor _ _ t => hasSumFactor ops t
| .node r _ ts => (ops[r]! == .mul && ts.any (hasSum ops)) || ts.any (hasSumFactor ops)

/-! If multiplication is commutative, then no polynomials are needed. Instead, the two sides are
evaluated in the integers modulo a prime, at random values of the atoms. If the results are
different, then this is a counterexample. Otherwise, sums with the same value share a coarse atom,
and each coarse atom gets a random value of its own. A coarse atom is left in the difference of the
two sides if the difference changes with its value. With very small probability, equal values are a
coincidence. Then the kernel rejects the proof, and everything is broken up. -/

namespace Values

/-- A prime, `2 ^ 61 - 1`. -/
meta def prime : Nat := 2305843009213693951

/-- A sequence of numbers that look random. -/
meta def random (i : Nat) : Nat := ((i + 1) * 0x9E3779B97F4A7C15 % prime) ^ 3 % prime

/-- The value of an operation. -/
meta def evalOp (op : Op) (xs : Array Nat) : Nat :=
  match op with
  | .zero => 0
  | .one => 1
  | .neg => (prime - xs[0]!) % prime
  | .add => (xs[0]! + xs[1]!) % prime
  | .mul => xs[0]! * xs[1]! % prime

/-- Whether a term is a sum, up to its sign. -/
meta def isSum (ops : Array Op) : Tree → Bool
| .node r _ ts =>
  match ops[r]!, ts with
  | .add, _ => true
  | .neg, #[t] => isSum ops t
  | _, _ => false
| _ => false

/-- The coarse atoms found so far. -/
meta structure State where
  /-- The coarse atoms. -/
  coarse : Array Coarse := #[]
  /-- The coarse atoms by value. -/
  index : Std.HashMap Nat Nat := {}

/-- The value of a term, and the term with its coarse atoms marked. -/
meta partial def mark (ops : Array Op) : Tree → StateM State (Nat × Tree)
| .atom i => return (random (2*i), .atom i)
| .factor _ _ t => mark ops t
| .node r es ts => do
  let rs ← ts.mapM (mark ops)
  let value := evalOp ops[r]! (rs.map (·.1))
  unless ops[r]! == .mul do return (value, .node r es (rs.map (·.2)))
  let factors ← (rs.zip es).mapM fun ((v, t), e) => do
    unless isSum ops t && v != 0 do return t
    let st ← get
    if let some j := st.index[v]? then return .factor e j t
    let j := st.coarse.size
    set { coarse := st.coarse.push ⟨e, t, {}⟩, index := st.index.insert v j : State }
    return .factor e j t
  return (value, .node r es factors)

/-- The value of a term at a point for the coarse atoms, except for those that are broken up. -/
meta partial def eval (ops : Array Op) (opened : Std.HashSet Nat) (g : Nat → Nat) : Tree → Nat
| .atom i => random (2*i)
| .factor _ j t => if opened.contains j then eval ops opened g t else g j
| .node r _ ts => evalOp ops[r]! (ts.map (eval ops opened g))

/-- The coarse atoms in a term that are not broken up. -/
meta partial def visible (opened : Std.HashSet Nat) (t : Tree) (acc : Std.HashSet Nat) :
    Std.HashSet Nat :=
  match t with
  | .atom _ => acc
  | .factor _ j t => if opened.contains j then visible opened t acc else acc.insert j
  | .node _ _ ts => ts.foldl (init := acc) fun acc t => visible opened t acc

/-- Break up the coarse atoms that are left in the difference of the two sides, from the outside in,
until it is zero. Returns `none` if that does not happen. -/
meta partial def refine (ops : Array Op) (a b : Tree) (opened : Std.HashSet Nat := {}) :
    MetaM (Option (Std.HashSet Nat)) := do
  checkSystem "reflect"
  let difference (g : Nat → Nat) := evalOp .add
    #[eval ops opened g a, evalOp .neg #[eval ops opened g b]]
  let g j := random (2*j+1)
  let d := difference g
  if d == 0 then return some opened
  -- a coarse atom only contains earlier ones, so the last one is not contained in another
  for j in (visible opened b (visible opened a {})).toArray.qsort (· > ·) do
    unless difference (fun i => if i == j then g j + 1 else g i) == d do
      return ← refine ops a b (opened.insert j)
  return none

end Values

/-- Find the coarse atoms of an equation and the ones that must be broken up, for a commutative
multiplication. Returns the two sides with the coarse atoms marked, or `none` if the equation is not
a law. -/
public meta def searchValues (ops : Array Op) (a b : Tree) :
    MetaM (Option (Array Coarse × Tree × Tree × Std.HashSet Nat)) := do
  let (((v, a), (w, b)), st) := (do return (← Values.mark ops a, ← Values.mark ops b) :
    StateM Values.State _).run {}
  unless v == w do return none
  let opened := (← Values.refine ops a b).getD (.ofArray (Array.range st.coarse.size))
  let brokenUp := st.coarse.zipIdx.filterMap fun (c, j) =>
    if opened.contains j then some c.rep else none
  trace[reflect] "coarse atoms: {st.coarse.map (·.rep)}\nbroken up: {brokenUp}"
  return some (st.coarse, a, b, opened)

end Equational.Reflection.Lazy
