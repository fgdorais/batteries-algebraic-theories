/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

namespace Equational

/-- Positions in a list. The reflection procedures use these to refer to atoms. -/
public inductive Index.{u} {α : Type u} : List α → Type u where
  /-- The first position. -/
  | head {x : α} {xs : List α} : Index (x :: xs)
  /-- A position in the tail. -/
  | tail {x : α} {xs : List α} : Index xs → Index (x :: xs)

namespace Index
variable {α : Type _}

/- Here and for the normal forms, the proofs of equality are not matched with `rfl`: the kernel would
then compare the two sides again to reduce the match, which is slow. -/
public instance instDecidableEq : {xs : List α} → DecidableEq (Index xs)
  | _::_, head, head => isTrue rfl
  | _::_, head, tail _ => isFalse (by intro; contradiction)
  | _::_, tail _, head => isFalse (by intro; contradiction)
  | _::_, tail i, tail j =>
    match instDecidableEq i j with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse fun | rfl => h rfl

/-- The element at a position. -/
public abbrev val : {xs : List α} → Index xs → α
  | x::_, head => x
  | _::_, tail i => val i

@[simp] public theorem val_head (x : α) (xs : List α) : (head : Index (x :: xs)).val = x := rfl

@[simp] public theorem val_tail (x : α) (xs : List α) (i : Index xs) : (tail (x:=x) i).val = i.val := rfl

end Index

end Equational
