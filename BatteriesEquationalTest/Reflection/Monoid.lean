/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection.Monoid

open Equational

section Monoid
variable {α : Type _} (s : MonoidSig α) [Monoid s] (a b c d : α)

local infix:70 " ⋆ " => s.op
local notation "e" => s.id

example : (a ⋆ b) ⋆ (c ⋆ (e ⋆ d)) = (a ⋆ e) ⋆ ((b ⋆ c) ⋆ d) :=
  Monoid.reflect s [a,b,c,d] rfl

end Monoid

open Notation in
example (x y z : Nat) : x + (y + z) + 1 = (x + (0 + y)) + z + 1 :=
  Monoid.reflect Nat.sig.toAddMonoidSig [1,x,y,z] rfl

/-! The free monoid is a functor on lists. -/

section Functor
open Monoid

example : CategoryHom (Index.Map.sig α) Function.sig (fun xs => Expr xs) fun _ _ => Expr.map := inferInstance

example (xs ys : List α) (f : Index.Map xs ys) :
    MonoidHom (Expr.sig xs) (Expr.sig ys) (Expr.map f) := inferInstance

/-- The free monoid on no generators maps to every other one. -/
example (ys : List β) : MonoidHom (Expr.sig ([] : List α)) (Expr.sig ys) (Expr.map nofun) := inferInstance

example (s : MonoidSig α) (xs ys : List α) (f : Index.Over xs ys) (a : Expr xs) : (a.map f.val).eval s = a.eval s :=
  Expr.eval_map s f a

/-! Free monoids with the same number of generators are isomorphic. -/

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    MonoidHom (Expr.sig xs) (Expr.sig ys) (Expr.equiv h).toFun := inferInstance

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    MonoidHom (Expr.sig ys) (Expr.sig xs) (Expr.equiv h).invFun := inferInstance

end Functor
