/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational

/-! The arrows from an object to itself form a semigroup, a monoid or a group. -/

open Equational

section Arrows
variable {α : Type _} {β : α → α → Type _} (a b : α)

example (s : SemicategorySig β) [Semicategory s] : Semigroup (s.toSemigroupSig a) := inferInstance
example (s : SemicategorySig β) [CancelSemicategory s] : CancelSemigroup (s.toSemigroupSig a) :=
  inferInstance
example (s : CategorySig β) [Category s] : Monoid (s.toMonoidSig a) := inferInstance
example (s : CategorySig β) [CancelCategory s] : CancelMonoid (s.toMonoidSig a) := inferInstance
example (s : GroupoidSig β) [Groupoid s] : Group (s.toGroupSig a) := inferInstance
example : Monoid (Function.sig.toMonoidSig α) := inferInstance

/-! The laws can be used by name for the composition itself. -/

example (s : SemicategorySig β) [Semicategory s] (x y z : β a a) :
    s.op (s.op x y) z = s.op x (s.op y z) := op_assoc (s.op (a:=a) (b:=a) (c:=a)) x y z

/-! The tactics work too. A composition through another object is an atom. -/

example (s : GroupoidSig β) [Groupoid s] (x y : β a a) :
    s.inv (s.op x (s.inv y)) = s.op y (s.inv x) := by eq_group s.toGroupSig a

example (s : GroupoidSig β) [Groupoid s] (x : β b a) (y : β a b) (z : β a a) :
    s.op (s.op z (s.op x y)) (s.inv (s.op x y)) = z := by eq_group s.toGroupSig a

example (f g h : α → α) : (f ∘ id) ∘ (g ∘ h) = (f ∘ g) ∘ h := by
  eq_monoid Function.sig.toMonoidSig α

end Arrows

/-! Groups are groupoids and groupoids have groups, but the search for instances does not go around
in circles, whether it succeeds or fails. -/

section Loops
variable {α : Type _} (s : GroupSig α)

set_option synthInstance.maxHeartbeats 200

example [Group s] : Group (s.toGroupoidSig.toGroupSig ()) := inferInstance
example [Group s] :
    Group ((s.toGroupoidSig.toGroupSig ()).toGroupoidSig.toGroupSig ()) := inferInstance

/-- error: failed to synthesize instance of type class
  Group ((s.toGroupoidSig.toGroupSig ()).toGroupoidSig.toGroupSig ())

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example : Group ((s.toGroupoidSig.toGroupSig ()).toGroupoidSig.toGroupSig ()) := inferInstance

/-- error: failed to synthesize instance of type class
  OpAssoc s.op

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example : OpAssoc s.op := inferInstance

end Loops
