/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection.CommGroup

open Equational

section CommGroup
variable {α : Type _} (s : GroupSig α) [CommGroup s]

local macro_rules
  | `($x • $y) => `(s.op $x $y)
  | `($x⁻¹) => `(s.inv $x)
  | `(1) => `(s.id)

example (a b c d : α) : (a • b)⁻¹ • (c • d⁻¹) = 1 • ((c • a⁻¹ • 1) • b⁻¹ • d⁻¹) :=
  CommGroup.reflect s [a,b,c,d] rfl

end CommGroup

open Notation in
example (x y z : Int) : x + (-y + z) + z + -1 = z + (x - (0 + y)) + z - 1 :=
  CommGroup.reflect Int.sig.toAddGroupSig [1,x,y,z] rfl

/-! The free commutative group has the universal property. -/

section Universal
variable {α β : Type _}
open CommGroup

/-- Values for the generators extend to a homomorphism. -/
example (s : GroupSig β) [CommGroup s] (xs : List α) (f : Index xs → β) :
    GroupHom (Expr.sig xs) s (Expr.evalAt s f) := inferInstance

/-- Homomorphisms that agree on the generators are equal. -/
example (s : GroupSig β) (xs : List α) (g h : Expr xs → β) [GroupHom (Expr.sig xs) s g]
    [GroupHom (Expr.sig xs) s h]
    (w : ∀ i, g (.var i) = h (.var i)) : g = h := by
  funext a
  rw [Expr.hom_eq_evalAt s g a, Expr.hom_eq_evalAt s h a]
  simp only [w]

/-- Evaluation at two integers, whatever the list is. -/
example (a b : α) (m n : Int) :
    Expr.evalAt (xs:=[a,b]) Int.sig.toAddGroupSig (fun | .head => m | .tail .head => n)
    (.op (.var .head) (.inv (.var (.tail .head)))) = m + -n := by
  simp only [Expr.evalAt_op, Expr.evalAt_inv, Expr.evalAt_var]
  rfl

end Universal

/-! The free commutative group is a functor on lists. -/

section Functor
variable {α β : Type _}
open CommGroup

example : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => Expr.map := inferInstance

example (xs : List α) (ys : List β) (f : Index.Map xs ys) :
    GroupHom (Expr.sig xs) (Expr.sig ys) (Expr.map f) := inferInstance

/-- If two generators go to the same one, then their exponents are added. -/
example (a b : α) (c : β) :
    Expr.map (xs:=[a,b]) (ys:=[c]) (fun _ => .head) (.cons 2 (.cons (-3) .nil)) =
      .cons (-1) .nil := by
  have : (.cons 2 (.cons (-3) .nil) : Expr [a,b]) =
      .op (.op (.var .head) (.var .head))
        (.inv (.op (.op (.var (.tail .head)) (.var (.tail .head))) (.var (.tail .head)))) := rfl
  simp only [this, Expr.map_op, Expr.map_inv, Expr.map_var]
  rfl

/-! Free commutative groups with the same number of generators are isomorphic. -/

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    GroupHom (Expr.sig xs) (Expr.sig ys) (Expr.equiv h).toFun := inferInstance

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    GroupHom (Expr.sig ys) (Expr.sig xs) (Expr.equiv h).invFun := inferInstance

end Functor
