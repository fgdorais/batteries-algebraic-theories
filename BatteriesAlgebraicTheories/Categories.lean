/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesAlgebraicTheories.Morphisms
public import BatteriesAlgebraicTheories.Reflection.Index
public import BatteriesAlgebraicTheories.Theories.Category

/-! Categories of types and of lists. The free models used for reflection are functors on lists. -/

open Equational

/-- Composition of functions between types. -/
@[expose] public protected def Function.sig.{u} : CategorySig fun α β : Type u => α → β where
  op _ _ _ g f := g ∘ f
  id := id

public instance : Category Function.sig where
  dop_assoc := by intros; rfl
  dop_left_id := by intros; rfl
  dop_right_id := by intros; rfl

namespace Equational

/-- Functions between the positions of two lists. -/
public abbrev Index.Map {α β : Type _} (xs : List α) (ys : List β) := Index xs → Index ys

/-- Composition of functions between the positions of lists. -/
@[expose] public def Index.Map.sig (α : Type _) : CategorySig fun xs ys : List α => Index.Map xs ys where
  op _ _ _ g f := g ∘ f
  id := id

public instance (α : Type _) : Category (Index.Map.sig α) where
  dop_assoc := by intros; rfl
  dop_left_id := by intros; rfl
  dop_right_id := by intros; rfl

/-- Functions between the positions of two lists that keep the values. -/
public abbrev Index.Over {α : Type _} (xs ys : List α) := { f : Index.Map xs ys // ∀ i, (f i).val = i.val }

/-- Composition of functions between the positions of lists that keep the values. A list is a family of
values indexed by its positions, so this is a slice category over `α`. -/
@[expose] public def Index.Over.sig (α : Type _) : CategorySig fun xs ys : List α => Index.Over xs ys where
  op _ _ _ g f := ⟨g.val ∘ f.val, fun i => (g.property (f.val i)).trans (f.property i)⟩
  id := ⟨id, fun _ => rfl⟩

public instance (α : Type _) : Category (Index.Over.sig α) where
  dop_assoc := by intros; rfl
  dop_left_id := by intros; rfl
  dop_right_id := by intros; rfl

/-- Forgetting that the values are kept is a functor. -/
public instance (α : Type _) : CategoryHom (Index.Over.sig α) (Index.Map.sig α) id fun _ _ => Subtype.val where
  dop_hom := by intros; rfl
  did_hom := by intros; rfl

/-- The positions of a list are positions in a longer list, with the same values. -/
@[expose] public def Index.Over.tail {α : Type _} (x : α) (xs : List α) : Index.Over xs (x :: xs) := ⟨Index.tail, fun _ => rfl⟩

end Equational
