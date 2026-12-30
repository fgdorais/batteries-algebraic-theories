/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesAlgebraicTheories.Morphisms
public import BatteriesAlgebraicTheories.Reflection.Index
public import BatteriesAlgebraicTheories.Theories.Category

/-! Categories of types and of lists. The free models used for reflection are functors on lists. -/

namespace Equational

/-- Types and functions. -/
@[expose] public def typeSig.{u} : CategorySig fun α β : Type u => α → β where
  op _ _ _ g f := g ∘ f
  id := id

public instance : Category typeSig where
  dop_assoc := by intros; rfl
  dop_left_id := by intros; rfl
  dop_right_id := by intros; rfl

/-- Lists, with all functions between their positions. -/
@[expose] public def listSig (α : Type _) : CategorySig fun xs ys : List α => Index xs → Index ys where
  op _ _ _ g f := g ∘ f
  id := id

public instance (α : Type _) : Category (listSig α) where
  dop_assoc := by intros; rfl
  dop_left_id := by intros; rfl
  dop_right_id := by intros; rfl

/-- Functions between the positions of two lists that keep the values. -/
public abbrev Index.Over {α : Type _} (xs ys : List α) := { f : Index xs → Index ys // ∀ i, (f i).val = i.val }

/-- Lists, with the functions between their positions that keep the values. A list is a family of
values indexed by its positions, so this is a slice category over `α`. -/
@[expose] public def listOverSig (α : Type _) : CategorySig fun xs ys : List α => Index.Over xs ys where
  op _ _ _ g f := ⟨g.val ∘ f.val, fun i => (g.property (f.val i)).trans (f.property i)⟩
  id := ⟨id, fun _ => rfl⟩

public instance (α : Type _) : Category (listOverSig α) where
  dop_assoc := by intros; rfl
  dop_left_id := by intros; rfl
  dop_right_id := by intros; rfl

/-- Forgetting that the values are kept is a functor. -/
public instance (α : Type _) : CategoryHom (listOverSig α) (listSig α) id fun _ _ => Subtype.val where
  dop_hom := by intros; rfl
  did_hom := by intros; rfl

/-- The positions of a list are positions in a longer list, with the same values. -/
@[expose] public def Index.Over.tail {α : Type _} (x : α) (xs : List α) : Index.Over xs (x :: xs) := ⟨Index.tail, fun _ => rfl⟩

end Equational
