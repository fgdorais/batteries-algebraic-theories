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

local macro_rules
  | `($x • $y) => `(s.op $x $y)
  | `(1) => `(s.id)

example : (a • b) • (c • (1 • d)) = (a • 1) • ((b • c) • d) :=
  Monoid.reflect s [a,b,c,d] rfl

end Monoid

open Notation in
example (x y z : Nat) : x + (y + z) + 1 = (x + (0 + y)) + z + 1 :=
  Monoid.reflect Nat.sig.toAddMonoidSig [1,x,y,z] rfl

/-! The free monoid has the universal property. -/

section Universal
variable {α β : Type _}
open Monoid

/-- Values for the generators extend to a homomorphism. -/
example (s : MonoidSig β) [Monoid s] (xs : List α) (f : Index xs → β) :
    MonoidHom (Expr.sig xs) s (Expr.evalAt s f) := inferInstance

/-- Homomorphisms that agree on the generators are equal. -/
example (s : MonoidSig β) (xs : List α) (g h : Expr xs → β) [MonoidHom (Expr.sig xs) s g]
    [MonoidHom (Expr.sig xs) s h]
    (w : ∀ i, g (.var i) = h (.var i)) : g = h := by
  funext a
  rw [Expr.hom_eq_evalAt s g a, Expr.hom_eq_evalAt s h a]
  simp only [w]

/-- Evaluation at two natural numbers, whatever the list is. -/
example (a b : α) (m n : Nat) :
    Expr.evalAt (xs:=[a,b]) Nat.sig.toMulMonoidSig (fun | .head => m | .tail .head => n)
    (.op (.var .head) (.op .id (.var (.tail .head)))) = m * (1 * n) := by
  simp only [Expr.evalAt_op, Expr.evalAt_id, Expr.evalAt_var]
  rfl

end Universal

/-! The free monoid is cancellative. -/

section Cancel
variable {α : Type _}
open Monoid

example (xs : List α) : CancelMonoid (Expr.sig xs) := inferInstance

/-- An equation that holds in all cancellative monoids holds in all monoids. -/
example (xs : List α) (a b : Expr xs)
    (h : ∀ (s : MonoidSig (Expr xs)) [CancelMonoid s] (f : Index xs → Expr xs),
      a.evalAt s f = b.evalAt s f)
    {β : Type _} (s : MonoidSig β) (f : Index xs → β) : a.evalAt s f = b.evalAt s f := by
  have h := h (Expr.sig xs) .var
  rw [Expr.evalAt_sig_var, Expr.evalAt_sig_var] at h
  rw [h]

end Cancel

/-! The free monoid is a functor on lists. -/

section Functor
open Monoid

example : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => Expr.map := inferInstance

example (xs ys : List α) (f : Index.Map xs ys) :
    MonoidHom (Expr.sig xs) (Expr.sig ys) (Expr.map f) := inferInstance

/-- The free monoid on no generators maps to every other one. -/
example (ys : List β) : MonoidHom (Expr.sig ([] : List α)) (Expr.sig ys) (Expr.map nofun) :=
  inferInstance

example (s : MonoidSig α) (xs ys : List α) (f : Index.Over xs ys) (a : Expr xs) :
    (a.map f.val).eval s = a.eval s :=
  Expr.eval_map s f a

/-! Free monoids with the same number of generators are isomorphic. -/

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    MonoidHom (Expr.sig xs) (Expr.sig ys) (Expr.equiv h).toFun := inferInstance

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    MonoidHom (Expr.sig ys) (Expr.sig xs) (Expr.equiv h).invFun := inferInstance

end Functor
