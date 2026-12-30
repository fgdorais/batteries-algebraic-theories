/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesAlgebraicTheories.Instances
import BatteriesAlgebraicTheories.Reflection.Semigroup

open Equational

section Semigroup
variable {α : Type _} (s : SemigroupSig α) [Semigroup s] (a b c d : α)

local infix:70 " ⋆ " => s.op

example : (a ⋆ b) ⋆ (c ⋆ d) = a ⋆ ((b ⋆ c) ⋆ d) :=
  Semigroup.reflect s [a,b,c,d] rfl

end Semigroup

open Notation in
example (x y z : Nat) : 1 + (x + y) + (z + y) = (1 + x + (y + z)) + y :=
  Semigroup.reflect Nat.sig.toAddSemigroupSig [1,x,y,z] rfl

/-! The free semigroup is a functor on lists. -/

section
open Semigroup

example : CategoryHom (Index.Map.sig α) Function.sig (fun xs => Expr xs) fun _ _ => Expr.map := inferInstance

example (xs ys : List α) (f : Index.Map xs ys) :
    SemigroupHom (Expr.sig xs) (Expr.sig ys) (Expr.map f) := inferInstance

/-- Two positions can go to the same one. -/
example : Expr.map (xs:=[a,b]) (ys:=[c]) (fun _ => .head) (.app (.var .head) (.tail .head)) =
    .app (.var .head) .head := rfl

/-- Swap the first two positions, along with their values. -/
def swap (a b : α) (xs : List α) : Index.Over (a :: b :: xs) (b :: a :: xs) where
  val
    | .head => .tail .head
    | .tail .head => .head
    | .tail (.tail i) => .tail (.tail i)
  property
    | .head => rfl
    | .tail .head => rfl
    | .tail (.tail _) => rfl

example (e : Expr [a,b]) : (e.map (swap a b []).val).eval s = e.eval s := Expr.eval_map s (swap a b []) e
end
