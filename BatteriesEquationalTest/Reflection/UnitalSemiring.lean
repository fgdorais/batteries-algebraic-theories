/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection.EqTactics
import BatteriesEquational.Reflection.UnitalCommSemiring
import BatteriesEquational.Reflection.UnitalSemiring

open Equational

section UnitalSemiring
variable {α : Type _} (s : UnitalSemiringSig α) [UnitalSemiring s] (a b c d : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x • $y) => `(s.mul $x $y)
  | `(1) => `(s.one)

example : (a + b) • (a + b) = a • a + (a • b + b • a) + b • b :=
  UnitalSemiring.reflect s [a,b] rfl

example :
    (a + b + c + d) • (a + b + c + d) • (a + b + c + d) =
      ((d + b + c + a) • (a + d + c + b)) • (a + b + c + d) := by
  reflect s

example : (a + b) • (c + d) = (a • c + b • d) + (b • c + a • d) := by eq_semiring +unit s

example : (a + 1) • (a + 1) = a • a + (a + a) + 1 := by reflect s

/-- Without atoms, the expressions are the positive natural numbers. -/
example : (1 + 1) • (1 + 1) = 1 + 1 + 1 + 1 := by reflect s

/--
error: `reflect` can't prove
  s.add a a = a
it is not a law of UnitalSemiring for the atoms
  [a]
-/
#guard_msgs in
example : a + a = a := by reflect s

/--
error: `reflect` can't prove
  s.mul a b = s.mul b a
it is not a law of UnitalSemiring for the atoms
  [a, b]
-/
#guard_msgs in
example : a • b = b • a := by reflect s

/-- In a commutative unital semiring, the same equation is a law. -/
example {β : Type _} (t : UnitalSemiringSig β) [UnitalCommSemiring t] (x y : β) :
    t.mul x y = t.mul y x := by reflect t

end UnitalSemiring

/-! The free unital semiring is a part of the free unital rig. -/

example {α : Type _} (xs : List α) :
    UnitalSemiringHom (UnitalSemiring.Expr.sig xs) (UnitalRig.Expr.sig xs).toUnitalSemiringSig
      UnitalSemiring.Expr.val :=
  inferInstance

/-! The free unital semiring has the universal property. -/

section Universal
variable {α β : Type _}
open UnitalSemiring

/-- Values for the generators extend to a homomorphism. -/
example (s : UnitalSemiringSig β) [UnitalSemiring s] (xs : List α) (f : Index xs → β) :
    UnitalSemiringHom (Expr.sig xs) s (Expr.evalAt s f) := inferInstance

/-- Homomorphisms that agree on the generators are equal. -/
example (s : UnitalSemiringSig β) [UnitalSemiring s] (xs : List α) (g h : Expr xs → β)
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

/-! The free unital semiring is a functor on lists. -/

section Functor
variable {α β : Type _}
open UnitalSemiring

example : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => Expr.map := inferInstance

example (xs ys : List α) (f : Index.Map xs ys) :
    UnitalSemiringHom (Expr.sig xs) (Expr.sig ys) (Expr.map f) := inferInstance

/-- If two generators go to the same one, then their product goes to its square. -/
example (a b c : α) :
    Expr.map (xs:=[a,b]) (ys:=[c]) (fun _ => .head) (.mul (.var .head) (.var (.tail .head))) =
    .mul (.var .head) (.var .head) := by
  simp only [Expr.map_mul, Expr.map_var]

/-! Free unital semirings with the same number of generators are isomorphic. -/

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    UnitalSemiringHom (Expr.sig xs) (Expr.sig ys) (Expr.equiv h).toFun := inferInstance

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    UnitalSemiringHom (Expr.sig ys) (Expr.sig xs) (Expr.equiv h).invFun := inferInstance

end Functor
