/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesAlgebraicTheories.Categories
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

instance : CategoryHom Function.sig.{u} Function.sig.{u} List fun _ _ => List.map where
  dop_hom := by intros; funext; simp [Function.sig]
  did_hom _ := funext List.map_id

/-- Mapping over lists is a monoid homomorphism from the functions `α → α`. -/
example (α : Type _) : MonoidHom (Function.sig.toMonoidSig α) (Function.sig.toMonoidSig (List α)) List.map :=
  inferInstance
