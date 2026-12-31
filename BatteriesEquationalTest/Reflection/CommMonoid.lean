/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection.CommMonoid

open Equational

section CommMonoid
variable {α : Type _} (s : MonoidSig α) [CommMonoid s] (a b c d : α)

local macro_rules
  | `($x • $y) => `(s.op $x $y)
  | `(1) => `(s.id)

example : ((a • b) • (c • (1 • d))) • a = (a • (a • 1)) • ((b • c) • d) :=
  CommMonoid.reflect s [a,b,c,d] rfl

end CommMonoid

open Notation in
example (x y z : Nat) : x + (z + y) + 1 = 1 + (x + (0 + y)) + z :=
  CommMonoid.reflect Nat.sig.toAddMonoidSig [1,x,y,z] rfl

/-! The free commutative monoid has the universal property. -/

section Universal
variable {α β : Type _}
open CommMonoid

/-- Values for the generators extend to a homomorphism. -/
example (s : MonoidSig β) [CommMonoid s] (xs : List α) (f : Index xs → β) :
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
    (.cons 2 (.cons 1 .nil)) = m * (m * (n * 1)) := by
  simp only [Expr.evalAt_cons_succ, Expr.evalAt_cons_zero, Expr.evalAt_nil]
  rfl

end Universal

/-! The free commutative monoid is cancellative. -/

section Cancel
variable {α : Type _}
open CommMonoid

example (xs : List α) : CancelCommMonoid (Expr.sig xs) := inferInstance

/-- An equation that holds in all cancellative commutative monoids holds in all commutative monoids.
-/
example (xs : List α) (a b : Expr xs)
    (h : ∀ (s : MonoidSig (Expr xs)) [CancelCommMonoid s] (f : Index xs → Expr xs),
      a.evalAt s f = b.evalAt s f)
    {β : Type _} (s : MonoidSig β) (f : Index xs → β) : a.evalAt s f = b.evalAt s f := by
  have h := h (Expr.sig xs) .var
  rw [Expr.evalAt_sig_var, Expr.evalAt_sig_var] at h
  rw [h]

end Cancel

/-! The free commutative monoid is a functor on lists. -/

section Functor
open CommMonoid

example : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => Expr.map := inferInstance

example (xs ys : List α) (f : Index.Map xs ys) :
    MonoidHom (Expr.sig xs) (Expr.sig ys) (Expr.map f) := inferInstance

/-- If two generators go to the same one, then their exponents are added. -/
example (a b c : α) :
    Expr.map (xs:=[a,b]) (ys:=[c]) (fun _ => .head) (.cons 2 (.cons 3 .nil)) = .cons 5 .nil := by
  simp [Expr.map]; rfl

/-! Free commutative monoids with the same number of generators are isomorphic. -/

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    MonoidHom (Expr.sig xs) (Expr.sig ys) (Expr.equiv h).toFun := inferInstance

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    MonoidHom (Expr.sig ys) (Expr.sig xs) (Expr.equiv h).invFun := inferInstance

end Functor
