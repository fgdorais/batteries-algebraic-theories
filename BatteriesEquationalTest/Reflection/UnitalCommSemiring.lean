/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection.EqTactics
import BatteriesEquational.Reflection.UnitalCommSemiring

open Equational

section UnitalCommSemiring
variable {α : Type _} (s : UnitalSemiringSig α) [UnitalCommSemiring s] (a b c d : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x • $y) => `(s.mul $x $y)
  | `(1) => `(s.one)

example : (a + b) • (a + b) = a • a + (a • b + a • b) + b • b :=
  UnitalCommSemiring.reflect s [a,b] rfl

example :
    (a + b + c + d) • (a + b + c + d) • (a + b + c + d) =
      ((d + b + c + a) • (a + d + c + b)) • (a + b + c + d) := by
  reflect s

example : (a + b) • (c + d) = (a • c + b • d) + (b • c + a • d) := by eq_semiring +unit +comm s

example : (a + 1) • (a + 1) = a • a + (a + a) + 1 := by reflect s

/-- Without atoms, the expressions are the positive natural numbers. -/
example : (1 + 1) • (1 + 1) = 1 + 1 + 1 + 1 := by reflect s

/--
error: `reflect` can't prove
  s.add a a = a
it is not a law of UnitalCommSemiring for the atoms
  [a]
-/
#guard_msgs in
example : a + a = a := by reflect s

end UnitalCommSemiring

open Notation in
example (x y z : Nat) :
    (x + y + z) * (x + y + z) = x*x + y*y + z*z + (x*y + x*y) + (y*z + y*z) + (z*x + z*x) := by
  reflect Nat.sig.toUnitalSemiringSig

open Notation in
example (x y : Nat) : (x + 1) * (y + 1) = x*y + x + y + 1 := by
  reflect Nat.sig.toUnitalSemiringSig

/-! The free unital commutative semiring is a part of the free unital commutative rig. -/

example {α : Type _} (xs : List α) :
    UnitalSemiringHom (UnitalCommSemiring.Expr.sig xs)
      (UnitalCommRig.Expr.sig xs).toUnitalSemiringSig UnitalCommSemiring.Expr.val :=
  inferInstance

/-! The free unital commutative semiring has the universal property. -/

section Universal
variable {α β : Type _}
open UnitalCommSemiring

/-- Values for the generators extend to a homomorphism. -/
example (s : UnitalSemiringSig β) [UnitalCommSemiring s] (xs : List α) (f : Index xs → β) :
    UnitalSemiringHom (Expr.sig xs) s (Expr.evalAt s f) := inferInstance

/-- Homomorphisms that agree on the generators are equal. -/
example (s : UnitalSemiringSig β) [UnitalCommSemiring s] (xs : List α) (g h : Expr xs → β)
    [UnitalSemiringHom (Expr.sig xs) s g] [UnitalSemiringHom (Expr.sig xs) s h]
    (w : ∀ i, g (.var i) = h (.var i)) : g = h := by
  funext a
  rw [Expr.hom_eq_evalAt s g a, Expr.hom_eq_evalAt s h a]
  simp only [w]

/-- Evaluation at two natural numbers, whatever the list is. -/
example (a b : α) (m n : Nat) :
    Expr.evalAt (xs:=[a,b]) Nat.sig.toUnitalSemiringSig (fun | .head => m | .tail .head => n)
    (.mul (.var .head) (.add (.var (.tail .head)) (.var .head))) = m * (n + m) := by
  simp only [Expr.evalAt_mul, Expr.evalAt_add, Expr.evalAt_var]
  rfl

end Universal

/-! The free unital commutative semiring is a functor on lists. -/

section Functor
variable {α β : Type _}
open UnitalCommSemiring

example : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => Expr.map := inferInstance

example (xs ys : List α) (f : Index.Map xs ys) :
    UnitalSemiringHom (Expr.sig xs) (Expr.sig ys) (Expr.map f) := inferInstance

/-- If two generators go to the same one, then their product goes to its square. -/
example (a b c : α) :
    Expr.map (xs:=[a,b]) (ys:=[c]) (fun _ => .head) (.mul (.var .head) (.var (.tail .head))) =
    .mul (.var .head) (.var .head) := by
  simp only [Expr.map_mul, Expr.map_var]

/-! Free unital commutative semirings with the same number of generators are isomorphic. -/

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    UnitalSemiringHom (Expr.sig xs) (Expr.sig ys) (Expr.equiv h).toFun := inferInstance

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    UnitalSemiringHom (Expr.sig ys) (Expr.sig xs) (Expr.equiv h).invFun := inferInstance

end Functor
