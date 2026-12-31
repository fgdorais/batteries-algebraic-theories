/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection.EqTactics
import BatteriesEquational.Reflection.CommRig
import BatteriesEquational.Reflection.Rig

open Equational

section Rig
variable {α : Type _} (s : RigSig α) [Rig s] (a b c d : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)
  | `(0) => `(s.zero)

example : (a + b) * (a + b) = a * a + (a * b + b * a) + b * b :=
  Rig.reflect s [a,b] rfl

example : a * 0 + b = b := by reflect s

example :
    (a + b + c + d) * (a + b + c + d) * (a + b + c + d) =
      ((d + b + c + a) * (a + d + c + b)) * (a + b + c + d) := by
  reflect s

example : (a + b) * (c + d) = (a * c + b * d) + (b * c + a * d) := by eq_rig s

/--
error: `reflect` can't prove
  s.add a a = a
it is not a law of Rig for the atoms
  [a]
-/
#guard_msgs in
example : a + a = a := by reflect s

/--
error: `reflect` can't prove
  s.mul a b = s.mul b a
it is not a law of Rig for the atoms
  [a, b]
-/
#guard_msgs in
example : a * b = b * a := by reflect s

/-- In a commutative rig, the same equation is a law. -/
example {β : Type _} (t : RigSig β) [CommRig t] (x y : β) : t.mul x y = t.mul y x := by reflect t

end Rig

/-! The free rig is a part of the free unital rig. -/

example {α : Type _} (xs : List α) :
    RigHom (Rig.Expr.sig xs) (UnitalRig.Expr.sig xs).toRigSig Rig.Expr.val := inferInstance

/-! The free rig has the universal property. -/

section Universal
variable {α β : Type _}
open Rig

/-- Values for the generators extend to a homomorphism. -/
example (s : RigSig β) [Rig s] (xs : List α) (f : Index xs → β) :
    RigHom (Expr.sig xs) s (Expr.evalAt s f) := inferInstance

/-- Homomorphisms that agree on the generators are equal. -/
example (s : RigSig β) [Rig s] (xs : List α) (g h : Expr xs → β) [RigHom (Expr.sig xs) s g]
    [RigHom (Expr.sig xs) s h]
    (w : ∀ i, g (.var i) = h (.var i)) : g = h := by
  funext a
  rw [Expr.hom_eq_evalAt s g a, Expr.hom_eq_evalAt s h a]
  simp only [w]

/-- Evaluation at two natural numbers, whatever the list is. -/
example (a b : α) (m n : Nat) :
    Expr.evalAt (xs:=[a,b]) Nat.sig.toRigSig (fun | .head => m | .tail .head => n)
    (.mul (.var .head) (.add (.var (.tail .head)) (.var .head))) = m * (n + m) := by
  simp only [Expr.evalAt_mul, Expr.evalAt_add, Expr.evalAt_var]
  rfl

end Universal

/-! The free rig is cancellative. -/

section Cancel
variable {α : Type _}
open Rig

example (xs : List α) : CancelRig (Expr.sig xs) := inferInstance

/-- An equation that holds in all cancellative rigs holds in all rigs. -/
example (xs : List α) (a b : Expr xs)
    (h : ∀ (s : RigSig (Expr xs)) [CancelRig s] (f : Index xs → Expr xs),
      a.evalAt s f = b.evalAt s f)
    {β : Type _} (s : RigSig β) (f : Index xs → β) : a.evalAt s f = b.evalAt s f := by
  have h := h (Expr.sig xs) .var
  rw [Expr.evalAt_sig_var, Expr.evalAt_sig_var] at h
  rw [h]

end Cancel

/-! The free rig is a functor on lists. -/

section Functor
variable {α β : Type _}
open Rig

example : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => Expr.map := inferInstance

example (xs ys : List α) (f : Index.Map xs ys) :
    RigHom (Expr.sig xs) (Expr.sig ys) (Expr.map f) := inferInstance

/-- If two generators go to the same one, then their product goes to its square. -/
example (a b c : α) :
    Expr.map (xs:=[a,b]) (ys:=[c]) (fun _ => .head) (.mul (.var .head) (.var (.tail .head))) =
    .mul (.var .head) (.var .head) := by
  simp only [Expr.map_mul, Expr.map_var]

/-! Free rigs with the same number of generators are isomorphic. -/

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    RigHom (Expr.sig xs) (Expr.sig ys) (Expr.equiv h).toFun := inferInstance

example (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    RigHom (Expr.sig ys) (Expr.sig xs) (Expr.equiv h).invFun := inferInstance

end Functor
