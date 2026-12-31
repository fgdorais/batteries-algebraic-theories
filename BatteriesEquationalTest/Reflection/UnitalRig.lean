/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection.EqTactics
import BatteriesEquational.Reflection.UnitalCommRig
import BatteriesEquational.Reflection.UnitalRig

open Equational

section UnitalRig
variable {α : Type _} (s : UnitalRigSig α) [UnitalRig s] (a b c d : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x • $y) => `(s.mul $x $y)
  | `(0) => `(s.zero)
  | `(1) => `(s.one)

example : (a + b) • (a + b) = a • a + (a • b + b • a) + b • b :=
  UnitalRig.reflect s [a,b] rfl

example : (a + 1) • (a + 1) = a • a + (1 + 1) • a + 1 := by reflect s

example : a • 0 + b = b := by reflect s

example :
    (a + b + c + d) • (a + b + c + d) • (a + b + c + d) =
      ((d + b + c + a) • (a + d + c + b)) • (a + b + c + d) := by
  reflect s

example : (a + b) • (c + d) = (a • c + b • d) + (b • c + a • d) := by eq_rig +unit s

/--
error: `reflect` can't prove
  s.add a a = a
it is not a law of UnitalRig for the atoms
  [a]
-/
#guard_msgs in
example : a + a = a := by reflect s

/--
error: `reflect` can't prove
  s.mul a b = s.mul b a
it is not a law of UnitalRig for the atoms
  [a, b]
-/
#guard_msgs in
example : a • b = b • a := by reflect s

/-- In a commutative rig, the same equation is a law. -/
example {β : Type _} (t : UnitalRigSig β) [UnitalCommRig t] (x y : β) : t.mul x y = t.mul y x := by
  reflect t

end UnitalRig

/-! The free unital rig has the universal property. -/

section Universal
variable {α β : Type _}
open UnitalRig

/-- Values for the generators extend to a homomorphism. -/
example (s : UnitalRigSig β) [UnitalRig s] (xs : List α) (f : Index xs → β) :
    UnitalRigHom (Expr.sig xs) s (Expr.evalAt s f) := inferInstance

/-- Homomorphisms that agree on the generators are equal. -/
example (s : UnitalRigSig β) [UnitalRig s] (xs : List α) (g h : Expr xs → β)
    [UnitalRigHom (Expr.sig xs) s g] [UnitalRigHom (Expr.sig xs) s h]
    (w : ∀ i, g (.var i) = h (.var i)) : g = h := by
  funext a
  rw [Expr.hom_eq_evalAt s g a, Expr.hom_eq_evalAt s h a]
  simp only [w]

/-- Evaluation at two natural numbers, whatever the list is. -/
example (a b : α) (m n : Nat) :
    Expr.evalAt (xs:=[a,b]) Nat.sig (fun | .head => m | .tail .head => n)
    (.mul (.var .head) (.add (.var (.tail .head)) .one)) = m * (n + 1) := by
  simp only [Expr.evalAt_mul, Expr.evalAt_add, Expr.evalAt_var, Expr.evalAt_one]
  rfl

end Universal

/-! The free unital rig is cancellative. -/

section Cancel
variable {α : Type _}
open UnitalRig

example (xs : List α) : CancelUnitalRig (Expr.sig xs) := inferInstance

/-- An equation that holds in all cancellative unital rigs holds in all unital rigs. -/
example (xs : List α) (a b : Expr xs)
    (h : ∀ (s : UnitalRigSig (Expr xs)) [CancelUnitalRig s] (f : Index xs → Expr xs),
      a.evalAt s f = b.evalAt s f)
    {β : Type _} (s : UnitalRigSig β) (f : Index xs → β) : a.evalAt s f = b.evalAt s f := by
  have h := h (Expr.sig xs) .var
  rw [Expr.evalAt_sig_var, Expr.evalAt_sig_var] at h
  rw [h]

end Cancel

/-! The free unital rig is a functor on lists. -/

section Functor
variable {α β : Type _}
open UnitalRig

example : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => Expr.map := inferInstance

example (xs ys : List α) (f : Index.Map xs ys) :
    UnitalRigHom (Expr.sig xs) (Expr.sig ys) (Expr.map f) := inferInstance

/-- If two generators go to the same one, then their product goes to its square. -/
example (a b c : α) :
    Expr.map (xs:=[a,b]) (ys:=[c]) (fun _ => .head) (.mul (.var .head) (.var (.tail .head))) =
    .mul (.var .head) (.var .head) := by
  simp only [Expr.map_mul, Expr.map_var]

/-! Free unital rigs with the same number of generators are isomorphic. -/

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    UnitalRigHom (Expr.sig xs) (Expr.sig ys) (Expr.equiv h).toFun := inferInstance

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    UnitalRigHom (Expr.sig ys) (Expr.sig xs) (Expr.equiv h).invFun := inferInstance

end Functor
