/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Categories

/-! Families of types indexed by lists that depend only on the positions in the list. -/

namespace Equational.ListFunctor
variable {E : {α : Type u} → List α → Type v}
  (map : ∀ {α β : Type u} {xs : List α} {ys : List β}, Index.Map xs ys → E xs → E ys)
  (map_id : ∀ {α : Type u} {xs : List α} (a : E xs), map id a = a)
  (map_map : ∀ {α β γ : Type u} {xs : List α} {ys : List β} {zs : List γ}
    (g : Index.Map ys zs) (f : Index.Map xs ys) (a : E xs), map g (map f a) = map (g ∘ f) a)
include map_id map_map

/-- A map that respects identities and composition makes the family a functor on lists. -/
public theorem categoryHom (α : Type u) :
    CategoryHom (Index.Map.sig α) Function.sig E fun _ _ => map where
  dop_hom _ _ _ g f := funext fun a => (map_map g f a).symm
  did_hom _ := funext map_id

/-- A bijection between the positions gives a bijection between the types. -/
public abbrev mapEquiv {α β : Type u} {xs : List α} {ys : List β} (e : Index xs ≃ Index ys) :
    E xs ≃ E ys where
  toFun := map e.toFun
  invFun := map e.invFun
  left_inv a := by rw [map_map, e.invFun_comp_toFun, map_id]
  right_inv a := by rw [map_map, e.toFun_comp_invFun, map_id]

end Equational.ListFunctor
