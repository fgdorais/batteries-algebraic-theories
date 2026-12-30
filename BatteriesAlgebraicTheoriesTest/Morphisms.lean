/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesAlgebraicTheories.Morphisms
import BatteriesAlgebraicTheories.Theories

open Equational

/-! Each implication between homomorphism classes for categories should be found by instance search. -/

section Category
variable {α α' : Type _} {β : α → α → Sort _} {β' : α' → α' → Sort _}
  (f : α → α') (h : {{a b : α}} → β a b → β' (f a) (f b)) (a : α)
example (s : SemicategorySig β) (t : SemicategorySig β') [SemicategoryHom s t f h] :
    SemigroupHom (s.toSemigroupSig a) (t.toSemigroupSig (f a)) (h (a:=a) (b:=a)) := inferInstance
example (s : CategorySig β) (t : CategorySig β') [CategoryHom s t f h] :
    SemicategoryHom s.toSemicategorySig t.toSemicategorySig f h := inferInstance
example (s : CategorySig β) (t : CategorySig β') [CategoryHom s t f h] :
    MonoidHom (s.toMonoidSig a) (t.toMonoidSig (f a)) (h (a:=a) (b:=a)) := inferInstance
end Category

/-! `List` is a functor from types to types. -/

/-- The category of types and functions. -/
def typeSig : CategorySig fun α β : Type u => α → β where
  op _ _ _ g f := g ∘ f
  id := id

instance : Category typeSig.{u} where
  dop_assoc := by intros; rfl
  dop_left_id := by intros; rfl
  dop_right_id := by intros; rfl

instance : CategoryHom typeSig.{u} typeSig.{u} List fun _ _ => List.map where
  dop_hom := by intros; funext; simp [typeSig]
  did_hom _ := funext List.map_id

/-- Mapping over lists is a monoid homomorphism from the functions `α → α`. -/
example (α : Type _) : MonoidHom (typeSig.toMonoidSig α) (typeSig.toMonoidSig (List α)) List.map :=
  inferInstance
