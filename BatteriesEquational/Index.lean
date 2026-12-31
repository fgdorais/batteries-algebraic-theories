/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Batteries.Logic.Equiv

/-! Positions in a list, and bijections between the positions of lists of the same length. -/

namespace Equational

/-- Positions in a list. The reflection procedures use these to refer to atoms. -/
public inductive Index.{u} {α : Type u} : List α → Type u where
/-- The first position. -/
| head {x : α} {xs : List α} : Index (x :: xs)
/-- A position in the tail. -/
| tail {x : α} {xs : List α} : Index xs → Index (x :: xs)

namespace Index
variable {α : Type _}

/- Here and for the normal forms, the proofs of equality are not matched with `rfl`: the kernel
would then compare the two sides again to reduce the match, which is slow. -/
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

@[simp] public theorem val_tail (x : α) (xs : List α) (i : Index xs) :
    (tail (x:=x) i).val = i.val := rfl

/-- The same position in another list that is at least as long. -/
@[expose] public def cast :
    {xs : List α} → {ys : List β} → xs.length ≤ ys.length → Index xs → Index ys
| _::_, _::_, _, head => head
| _::_, _::_, h, tail i => tail (cast (Nat.le_of_succ_le_succ h) i)

@[simp] public theorem cast_head {x : α} {xs : List α} {y : β} {ys : List β}
    (h : (x :: xs).length ≤ (y :: ys).length) :
    cast h head = head := rfl

@[simp] public theorem cast_tail {x : α} {xs : List α} {y : β} {ys : List β}
    (h : (x :: xs).length ≤ (y :: ys).length)
    (i : Index xs) : cast h (tail i) = tail (cast (Nat.le_of_succ_le_succ h) i) := rfl

@[simp] public theorem cast_self :
    {xs : List α} → (h : xs.length ≤ xs.length) → (i : Index xs) → cast h i = i
| _::_, _, head => rfl
| _::_, h, tail i => congrArg tail (cast_self (Nat.le_of_succ_le_succ h) i)

@[simp] public theorem cast_cast :
    {xs : List α} → {ys : List β} → {zs : List γ} → (h : xs.length ≤ ys.length) →
    (k : ys.length ≤ zs.length) → (i : Index xs) → cast k (cast h i) = cast (Nat.le_trans h k) i
| _::_, _::_, _::_, _, _, head => rfl
| _::_, _::_, _::_, h, k, tail i =>
  congrArg tail (cast_cast (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ k) i)

/-- Lists of the same length have the same positions. -/
@[expose] public def equiv {xs : List α} {ys : List β} (h : xs.length = ys.length) :
    Index xs ≃ Index ys where
  toFun := cast (Nat.le_of_eq h)
  invFun := cast (Nat.le_of_eq h.symm)
  left_inv i := by rw [cast_cast, cast_self]
  right_inv i := by rw [cast_cast, cast_self]

end Index

end Equational
