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

section Categories
variable {α : Type _}

/-! Maps between the positions of a list, and arrows in an order, where the arrows are proofs. -/

example (xs : List α) (f g h : Index.Map xs xs) : (f ∘ g) ∘ (id ∘ h) = f ∘ (g ∘ h) := by
  eq_monoid (Index.Map.sig α).toMonoidSig xs

example {le : α → α → Prop} (s : CategorySig le) [Category s] (a : α) : Monoid (s.toMonoidSig a) :=
  inferInstance

/-! A functor restricts to a homomorphism of monoids, and associativity can be used with it. -/

example {α' : Type _} {β : α → α → Type _} {β' : α' → α' → Type _} (s : CategorySig β)
    (t : CategorySig β') (f : α → α') (h : {{a b : α}} → β a b → β' (f a) (f b)) [Category s]
    [CategoryHom s t f h] (a : α) (x y z : β a a) :
    h (s.op (s.op x y) z) = t.op (h x) (t.op (h y) (h z)) := by
  rw [op_assoc (s.op (a:=a) (b:=a) (c:=a)),
    dop_hom (s:=s.toSemicategorySig) (t:=t.toSemicategorySig) (h:=h),
    dop_hom (s:=s.toSemicategorySig) (t:=t.toSemicategorySig) (h:=h)]

end Categories

/-! The groupoid of types and bijections. The bijections of a type are a group that does not
commute. -/

section Bijections

/-- Composition and inverses of bijections. -/
def bijections : GroupoidSig fun α β : Type => α ≃ β where
  op _ _ _ g f := f.trans g
  id := Equiv.refl _
  inv _ _ f := f.symm

theorem equiv_ext {α β : Type} : {f g : α ≃ β} → f.toFun = g.toFun → f = g
| ⟨f, i, hl, hr⟩, ⟨_, j, _, hr'⟩, rfl => by
  have : i = j := funext fun y => by rw [← hl (j y), hr' y]
  subst this; rfl

instance : Groupoid bijections where
  dop_assoc := by intros; rfl
  dop_right_id := by intros; rfl
  dop_right_inv _ _ f := equiv_ext (funext f.right_inv)

example (a b : Bool ≃ Bool) : (b.symm.trans a).symm.trans b.symm = a.symm := by
  eq_group bijections.toGroupSig Bool

/--
error: `reflect` can't prove
  a.trans b = b.trans a
it is not a law of Group for the atoms
  [b, a]
-/
#guard_msgs in
example (a b : Bool ≃ Bool) : a.trans b = b.trans a := by eq_group bijections.toGroupSig Bool

end Bijections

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

Hint: Type class instance resolution failures can be inspected with the
`set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example : Group ((s.toGroupoidSig.toGroupSig ()).toGroupoidSig.toGroupSig ()) := inferInstance

/-- error: failed to synthesize instance of type class
  OpAssoc s.op

Hint: Type class instance resolution failures can be inspected with the
`set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example : OpAssoc s.op := inferInstance

end Loops
