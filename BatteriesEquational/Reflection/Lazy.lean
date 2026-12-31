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

The polynomials here only decide which atoms to use. The proof is still a comparison of normal forms
in the free model, checked by the kernel. The coefficients are integers for theories without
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
  /-- The normal form. -/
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

end Equational.Reflection.Lazy
