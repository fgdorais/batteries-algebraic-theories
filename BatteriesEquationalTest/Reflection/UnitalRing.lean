/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection.EqTactics
import BatteriesEquational.Reflection.UnitalCommRing
import BatteriesEquational.Reflection.UnitalRing

open Equational

section UnitalRing
variable {α : Type _} (s : UnitalRingSig α) [UnitalRing s] (a b c d : α)

-- This is before the numerals change their meaning, since the command uses numerals itself.
local notation "⟦" x ", " y "⟧" => x * y + -(y * x)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)
  | `(-$x) => `(s.neg $x)
  | `(0) => `(s.zero)
  | `(1) => `(s.one)

example : (a + b) * (a + -b) = a * a + (b * a + -(a * b)) + -(b * b) :=
  UnitalRing.reflect s [a,b] rfl

example : (a + 1) * (a + 1) = a * a + (1 + 1) * a + 1 := by reflect s

example : a * 0 + b = b := by reflect s

example : -a = -1 * a := by reflect s

example :
    (a + b + c + d) * (a + b + c + d) * (a + b + c + d) =
      ((d + b + c + a) * (a + d + c + b)) * (a + b + c + d) := by
  reflect s

example : (a + b) * (c + d) = (a * c + b * d) + (b * c + a * d) := by eq_ring +unit s

/--
error: `reflect` can't prove
  s.add a a = a
it is not a law of UnitalRing for the atoms
  [a]
-/
#guard_msgs in
example : a + a = a := by reflect s

/-- The Jacobi identity for commutators. -/
example : ⟦a, ⟦b, c⟧⟧ + ⟦b, ⟦c, a⟧⟧ + ⟦c, ⟦a, b⟧⟧ = 0 := by reflect s

/-- The commutator with `a` is a derivation. -/
example : ⟦a, b * c⟧ = ⟦a, b⟧ * c + b * ⟦a, c⟧ := by reflect s

/--
error: `reflect` can't prove
  s.mul a b = s.mul b a
it is not a law of UnitalRing for the atoms
  [a, b]
-/
#guard_msgs in
example : a * b = b * a := by reflect s

/-- In a commutative ring, the same equation is a law. -/
example {β : Type _} (t : UnitalRingSig β) [UnitalCommRing t] (x y : β) :
    t.mul x y = t.mul y x := by reflect t

end UnitalRing

/-! The free unital ring has the universal property. -/

section Universal
variable {α β : Type _}
open UnitalRing

/-- Values for the generators extend to a homomorphism. -/
example (s : UnitalRingSig β) [UnitalRing s] (xs : List α) (f : Index xs → β) :
    UnitalRingHom (Expr.sig xs) s (Expr.evalAt s f) := inferInstance

/-- Homomorphisms that agree on the generators are equal. -/
example (s : UnitalRingSig β) [UnitalRing s] (xs : List α) (g h : Expr xs → β)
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

/-! The free unital ring is a functor on lists. -/

section Functor
variable {α β : Type _}
open UnitalRing

example : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => Expr.map := inferInstance

example (xs ys : List α) (f : Index.Map xs ys) :
    UnitalRingHom (Expr.sig xs) (Expr.sig ys) (Expr.map f) := inferInstance

/-- If two generators go to the same one, then their product goes to its square. -/
example (a b c : α) :
    Expr.map (xs:=[a,b]) (ys:=[c]) (fun _ => .head) (.mul (.var .head) (.var (.tail .head))) =
    .mul (.var .head) (.var .head) := by
  simp only [Expr.map_mul, Expr.map_var]

/-! Free unital rings with the same number of generators are isomorphic. -/

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    UnitalRingHom (Expr.sig xs) (Expr.sig ys) (Expr.equiv h).toFun := inferInstance

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    UnitalRingHom (Expr.sig ys) (Expr.sig xs) (Expr.equiv h).invFun := inferInstance

end Functor
