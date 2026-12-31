/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection.Semigroup

open Equational

section Semigroup
variable {α : Type _} (s : SemigroupSig α) [Semigroup s] (a b c d : α)

local macro_rules
  | `($x * $y) => `(s.op $x $y)

example : (a * b) * (c * d) = a * ((b * c) * d) :=
  Semigroup.reflect s [a,b,c,d] rfl

end Semigroup

open Notation in
example (x y z : Nat) : 1 + (x + y) + (z + y) = (1 + x + (y + z)) + y :=
  Semigroup.reflect Nat.sig.toAddSemigroupSig [1,x,y,z] rfl

/-! The free semigroup has the universal property. -/

section Universal
variable {α β : Type _}
open Semigroup

/-- Values for the generators extend to a homomorphism. -/
example (s : SemigroupSig β) [Semigroup s] (xs : List α) (f : Index xs → β) :
    SemigroupHom (Expr.sig xs) s (Expr.evalAt s f) := inferInstance

/-- Homomorphisms that agree on the generators are equal. -/
example (s : SemigroupSig β) (xs : List α) (g h : Expr xs → β) [SemigroupHom (Expr.sig xs) s g]
    [SemigroupHom (Expr.sig xs) s h]
    (w : ∀ i, g (.var i) = h (.var i)) : g = h := by
  funext a
  rw [Expr.hom_eq_evalAt s g a, Expr.hom_eq_evalAt s h a]
  simp only [w]

/-- Evaluation at two natural numbers, whatever the list is. -/
example (a b : α) (m n : Nat) :
    Expr.evalAt (xs:=[a,b]) Nat.sig.toMulSemigroupSig (fun | .head => m | .tail .head => n)
    (.app (.app (.var .head) (.tail .head)) .head) = m * n * m := by
  simp only [Expr.evalAt_app, Expr.evalAt_var]
  rfl

end Universal

/-! The free semigroup is cancellative. -/

section Cancel
variable {α : Type _}
open Semigroup

example (xs : List α) : CancelSemigroup (Expr.sig xs) := inferInstance

/-- An equation that holds in all cancellative semigroups holds in all semigroups. -/
example (xs : List α) (a b : Expr xs)
    (h : ∀ (s : SemigroupSig (Expr xs)) [CancelSemigroup s] (f : Index xs → Expr xs),
      a.evalAt s f = b.evalAt s f)
    {β : Type _} (s : SemigroupSig β) (f : Index xs → β) : a.evalAt s f = b.evalAt s f := by
  have h := h (Expr.sig xs) .var
  rw [Expr.evalAt_sig_var, Expr.evalAt_sig_var] at h
  rw [h]

end Cancel

/-! The free semigroup is a functor on lists. -/

section
open Semigroup

example : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => Expr.map := inferInstance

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

example (e : Expr [a,b]) : (e.map (swap a b []).val).eval s = e.eval s :=
  Expr.eval_map s (swap a b []) e

/-! Free semigroups with the same number of generators are isomorphic. -/

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    SemigroupHom (Expr.sig xs) (Expr.sig ys) (Expr.equiv h).toFun := inferInstance

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    SemigroupHom (Expr.sig ys) (Expr.sig xs) (Expr.equiv h).invFun := inferInstance

/-- With more generators on the right, there is still a homomorphism. -/
example (xs : List α) (ys : List β) (h : xs.length ≤ ys.length) :
    SemigroupHom (Expr.sig xs) (Expr.sig ys) (Expr.map (Index.cast h)) := inferInstance

/-- The product of two integers, evaluated at two natural numbers instead. -/
example :
    ((Expr.equiv (xs:=[(1 : Int), 2]) (ys:=[(3 : Nat), 5]) rfl).toFun
      (.app (.var .head) (.tail .head))).eval
    Nat.sig.toMulSemigroupSig = 15 := by
  simp only [Expr.map, Index.equiv, Expr.eval_app, Expr.eval_var]
  rfl

/-- Any bijection between the positions gives an isomorphism, not only the one that keeps the order.
-/
def swapEquiv (a b : α) : Index [a, b] ≃ Index [b, a] where
  toFun := (swap a b []).val
  invFun := (swap b a []).val
  left_inv
    | .head => rfl
    | .tail .head => rfl
  right_inv
    | .head => rfl
    | .tail .head => rfl

example (a b : α) (e : Expr [a, b]) :
    (Expr.mapEquiv (swapEquiv a b)).invFun ((Expr.mapEquiv (swapEquiv a b)).toFun e) = e :=
  (Expr.mapEquiv (swapEquiv a b)).left_inv e
end
