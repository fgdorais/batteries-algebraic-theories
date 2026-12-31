/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection.EqTactics
import BatteriesEquational.Reflection.CommSemiring
import BatteriesEquational.Reflection.Semiring

open Equational

section Semiring
variable {α : Type _} (s : SemiringSig α) [Semiring s] (a b c d : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x • $y) => `(s.mul $x $y)

example : (a + b) • (a + b) = a • a + (a • b + b • a) + b • b :=
  Semiring.reflect s [a,b] rfl

example :
    (a + b + c + d) • (a + b + c + d) • (a + b + c + d) =
      ((d + b + c + a) • (a + d + c + b)) • (a + b + c + d) := by
  reflect s

example : (a + b) • (c + d) = (a • c + b • d) + (b • c + a • d) := by eq_semiring s

/--
error: `reflect` can't prove
  s.add a a = a
it is not a law of Semiring for the atoms
  [a]
-/
#guard_msgs in
example : a + a = a := by reflect s

/--
error: `reflect` can't prove
  s.mul a b = s.mul b a
it is not a law of Semiring for the atoms
  [a, b]
-/
#guard_msgs in
example : a • b = b • a := by reflect s

/-- In a commutative semiring, the same equation is a law. -/
example {β : Type _} (t : SemiringSig β) [CommSemiring t] (x y : β) : t.mul x y = t.mul y x := by
  reflect t

end Semiring

/-! The free semiring is a part of the free rig. -/

example {α : Type _} (xs : List α) :
    SemiringHom (Semiring.Expr.sig xs) (Rig.Expr.sig xs).toSemiringSig Semiring.Expr.val :=
  inferInstance

/-! The free semiring has the universal property. -/

section Universal
variable {α β : Type _}
open Semiring

/-- Values for the generators extend to a homomorphism. -/
example (s : SemiringSig β) [Semiring s] (xs : List α) (f : Index xs → β) :
    SemiringHom (Expr.sig xs) s (Expr.evalAt s f) := inferInstance

/-- Homomorphisms that agree on the generators are equal. -/
example (s : SemiringSig β) [Semiring s] (xs : List α) (g h : Expr xs → β)
    [SemiringHom (Expr.sig xs) s g] [SemiringHom (Expr.sig xs) s h]
    (w : ∀ i, g (.var i) = h (.var i)) : g = h := by
  funext a
  rw [Expr.hom_eq_evalAt s g a, Expr.hom_eq_evalAt s h a]
  simp only [w]

/-- Evaluation at two natural numbers, whatever the list is. -/
example (a b : α) (m n : Nat) :
    Expr.evalAt (xs:=[a,b]) Nat.sig.toSemiringSig (fun | .head => m | .tail .head => n)
    (.mul (.var .head) (.add (.var (.tail .head)) (.var .head))) = m * (n + m) := by
  simp only [Expr.evalAt_mul, Expr.evalAt_add, Expr.evalAt_var]
  rfl

end Universal

/-! The free semiring is a functor on lists. -/

section Functor
variable {α β : Type _}
open Semiring

example : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => Expr.map := inferInstance

example (xs ys : List α) (f : Index.Map xs ys) :
    SemiringHom (Expr.sig xs) (Expr.sig ys) (Expr.map f) := inferInstance

/-- If two generators go to the same one, then their product goes to its square. -/
example (a b c : α) :
    Expr.map (xs:=[a,b]) (ys:=[c]) (fun _ => .head) (.mul (.var .head) (.var (.tail .head))) =
    .mul (.var .head) (.var .head) := by
  simp only [Expr.map_mul, Expr.map_var]

/-! Free semirings with the same number of generators are isomorphic. -/

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    SemiringHom (Expr.sig xs) (Expr.sig ys) (Expr.equiv h).toFun := inferInstance

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    SemiringHom (Expr.sig ys) (Expr.sig xs) (Expr.equiv h).invFun := inferInstance

end Functor
