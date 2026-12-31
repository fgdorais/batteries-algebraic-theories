/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection.Group

open Equational

section Group
variable {α : Type _} (s : GroupSig α) [Group s] (a b c d : α)

local macro_rules
  | `($x * $y) => `(s.op $x $y)
  | `($x⁻¹) => `(s.inv $x)
  | `(1) => `(s.id)

example : (a * b)⁻¹ * (c * d⁻¹) = 1 * b⁻¹ * ((a⁻¹ * 1 * c) * d⁻¹) :=
  Group.reflect s [a,b,c,d] rfl

end Group

open Notation in
example (x y z : Int) : x + (-y + z) + -1 = (x - (0 + y)) + z - 1 :=
  Group.reflect Int.sig.toAddGroupSig [1,x,y,z] rfl

/-! The free group has the universal property. -/

section Universal
variable {α β : Type _}
open Group

/-- Values for the generators extend to a homomorphism. -/
example (s : GroupSig β) [Group s] (xs : List α) (f : Index xs → β) :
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

/-! The free group is a functor on lists. -/

section Functor
variable {α β : Type _}
open Group

example : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => Expr.map := inferInstance

example (xs : List α) (ys : List β) (f : Index.Map xs ys) :
    GroupHom (Expr.sig xs) (Expr.sig ys) (Expr.map f) := inferInstance

/-- If two generators go to the same one, then one cancels against the inverse of the other. -/
example (a b : α) (c : β) :
    Expr.map (xs:=[a,b]) (ys:=[c]) (fun _ => .head)
      (.op (.var .head) (.inv (.var (.tail .head)))) = .id := by
  simp only [Expr.map_op, Expr.map_inv, Expr.map_var]
  rfl

/-! Free groups with the same number of generators are isomorphic. -/

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    GroupHom (Expr.sig xs) (Expr.sig ys) (Expr.equiv h).toFun := inferInstance

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    GroupHom (Expr.sig ys) (Expr.sig xs) (Expr.equiv h).invFun := inferInstance

end Functor
