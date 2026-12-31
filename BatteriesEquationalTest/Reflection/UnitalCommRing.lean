/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection.EqTactics
import BatteriesEquational.Reflection.UnitalCommRing

open Equational

section UnitalCommRing
variable {α : Type _} (s : UnitalRingSig α) [UnitalCommRing s] (a b c d : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x • $y) => `(s.mul $x $y)
  | `(-$x) => `(s.neg $x)
  | `(0) => `(s.zero)
  | `(1) => `(s.one)

example : (a + b) • (a + -b) = a • a + -(b • b) :=
  UnitalCommRing.reflect s [a,b] rfl

example : (a + 1) • (a + 1) = a • a + (1 + 1) • a + 1 := by reflect s

example : a • 0 + b = b := by reflect s

example : -a = -1 • a := by reflect s

example :
    (a + b + c + d) • (a + b + c + d) • (a + b + c + d) =
      ((d + b + c + a) • (a + d + c + b)) • (a + b + c + d) := by
  reflect s

example : (a + b) • (c + d) = (a • c + b • d) + (b • c + a • d) := by eq_ring +unit +comm s

/--
error: `reflect` can't prove
  s.add a a = a
it is not a law of UnitalCommRing for the atoms
  [a]
-/
#guard_msgs in
example : a + a = a := by reflect s

end UnitalCommRing

open Notation in
example (x y : Int) : (x - y) * (x*x + x*y + y*y) = x*x*x - y*y*y := by
  reflect Int.sig

/-! The free unital commutative ring has the universal property. -/

section Universal
variable {α β : Type _}
open UnitalCommRing

/-- Values for the generators extend to a homomorphism. -/
example (s : UnitalRingSig β) [UnitalCommRing s] (xs : List α) (f : Index xs → β) :
    UnitalRingHom (Expr.sig xs) s (Expr.evalAt s f) := inferInstance

/-- Homomorphisms that agree on the generators are equal. -/
example (s : UnitalRingSig β) [UnitalCommRing s] (xs : List α) (g h : Expr xs → β)
    [UnitalRingHom (Expr.sig xs) s g] [UnitalRingHom (Expr.sig xs) s h]
    (w : ∀ i, g (.var i) = h (.var i)) : g = h := by
  funext a
  rw [Expr.hom_eq_evalAt s g a, Expr.hom_eq_evalAt s h a]
  simp only [w]

/-- Evaluation at two integers, whatever the list is. -/
example (a b : α) (m n : Int) :
    Expr.evalAt (xs:=[a,b]) Int.sig (fun | .head => m | .tail .head => n)
    (.mul (.var .head) (.add (.var (.tail .head)) (.neg .one))) = m * (n - 1) := by
  simp only [Expr.evalAt_mul, Expr.evalAt_add, Expr.evalAt_var, Expr.evalAt_neg, Expr.evalAt_one]
  rfl

end Universal

/-! The free unital commutative ring is a functor on lists. -/

section Functor
variable {α β : Type _}
open UnitalCommRing

example : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => Expr.map := inferInstance

example (xs ys : List α) (f : Index.Map xs ys) :
    UnitalRingHom (Expr.sig xs) (Expr.sig ys) (Expr.map f) := inferInstance

/-- If two generators go to the same one, then their product goes to its square. -/
example (a b c : α) :
    Expr.map (xs:=[a,b]) (ys:=[c]) (fun _ => .head) (.mul (.var .head) (.var (.tail .head))) =
    .mul (.var .head) (.var .head) := by
  simp only [Expr.map_mul, Expr.map_var]

/-! Free unital commutative rings with the same number of generators are isomorphic. -/

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    UnitalRingHom (Expr.sig xs) (Expr.sig ys) (Expr.equiv h).toFun := inferInstance

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    UnitalRingHom (Expr.sig ys) (Expr.sig xs) (Expr.equiv h).invFun := inferInstance

end Functor

/-! The kernel must not slow down exponentially with the number of atoms. Sums that are nested to
the right are the hardest. -/

section ManyAtoms
variable {α : Type _} (s : UnitalRingSig α) [UnitalCommRing s] (f : Nat → α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)

example :
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 =
    f 2 + f 10 + f 0 + f 14 + f 6 + f 5 + f 3 + f 8 +
      f 7 + f 11 + f 15 + f 1 + f 12 + f 13 + f 9 + f 4 := by
  reflect s

end ManyAtoms
