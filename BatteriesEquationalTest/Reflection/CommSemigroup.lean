/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection.CommSemigroup

open Equational

section CommSemigroup
variable {α : Type _} (s : SemigroupSig α) [CommSemigroup s] (a b c d : α)

local macro_rules
  | `($x * $y) => `(s.op $x $y)

example : ((a * b) * (c * d)) * a = (a * a) * ((b * c) * d) :=
  CommSemigroup.reflect s [a,b,c,d] rfl

end CommSemigroup

open Notation in
example (x y z : Nat) : x + (z + y) + 1 = 1 + (x + y) + z :=
  CommSemigroup.reflect Nat.sig.toAddSemigroupSig [1,x,y,z] rfl

/-! The free commutative semigroup is a part of the free commutative monoid. -/

example {α : Type _} (xs : List α) :
    SemigroupHom (CommSemigroup.Expr.sig xs) (CommMonoid.Expr.sig xs).toSemigroupSig
      CommSemigroup.Expr.val :=
  inferInstance

/-! The free commutative semigroup has the universal property. -/

section Universal
variable {α β : Type _}
open CommSemigroup

/-- Values for the generators extend to a homomorphism. -/
example (s : SemigroupSig β) [CommSemigroup s] (xs : List α) (f : Index xs → β) :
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
    (.op (.var .head) (.op (.var (.tail .head)) (.var .head))) = m * (n * m) := by
  simp only [Expr.evalAt_op, Expr.evalAt_var]
  rfl

end Universal

/-! The free commutative semigroup is cancellative. -/

section Cancel
variable {α : Type _}
open CommSemigroup

example (xs : List α) : CancelCommSemigroup (Expr.sig xs) := inferInstance

/-- An equation that holds in all cancellative commutative semigroups holds in all commutative
semigroups. -/
example (xs : List α) (a b : Expr xs)
    (h : ∀ (s : SemigroupSig (Expr xs)) [CancelCommSemigroup s] (f : Index xs → Expr xs),
      a.evalAt s f = b.evalAt s f)
    {β : Type _} (s : SemigroupSig β) (f : Index xs → β) : a.evalAt s f = b.evalAt s f := by
  have h := h (Expr.sig xs) .var
  rw [Expr.evalAt_sig_var, Expr.evalAt_sig_var] at h
  rw [h]

end Cancel

/-! The free commutative semigroup is a functor on lists. -/

section Functor
open CommSemigroup

example : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => Expr.map := inferInstance

example (xs ys : List α) (f : Index.Map xs ys) :
    SemigroupHom (Expr.sig xs) (Expr.sig ys) (Expr.map f) := inferInstance

/-- If two generators go to the same one, then their exponents are added. -/
example (a b c : α) :
    Expr.map (xs:=[a,b]) (ys:=[c]) (fun _ => .head) (.op (.var .head) (.var (.tail .head))) =
      ⟨.cons 2 .nil, nofun⟩ := by
  simp only [Expr.map_op, Expr.map_var]
  rfl

/-! Free commutative semigroups with the same number of generators are isomorphic. -/

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    SemigroupHom (Expr.sig xs) (Expr.sig ys) (Expr.equiv h).toFun := inferInstance

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    SemigroupHom (Expr.sig ys) (Expr.sig xs) (Expr.equiv h).invFun := inferInstance

end Functor
