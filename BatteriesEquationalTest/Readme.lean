/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational

/-! The examples in `README.md`, in the same order. Change them in both places. -/

open Equational

example {α : Type _} (s : GroupSig α) [Group s] (a b : α) :
    s.inv (s.op a (s.inv b)) = s.op b (s.inv a) := by
  eq_group s

example (x y : Int) : (x + y) * (x - y) = x * x - y * y := by
  eq_ring Int.sig

example (x y : Int) : (x + 1) * y = y * x + y := by
  eq_ring Int.sig

-- only the laws of unital rigs, without commutativity
example (x y : Int) : (x + 1) * y = x * y + y := by
  eq_rig +unit -comm Int.sig

-- the additive group of the integers
example (x y z : Int) : x + (-y + z) + z = z + (x - y) + z := by
  reflect Int.sig.toAddGroupSig

example (x y z : Nat) : (x + y) + (z + 0) = z + (y + x) := by
  eq_monoid Nat.sig.toAddMonoidSig

example (x y z : Nat) : (x * y) * (z * 1) = z * (y * x) := by
  eq_monoid Nat.sig.toMulMonoidSig

def maxSig : MonoidSig Nat where
  op := max
  id := 0

instance : CommMonoid maxSig where
  op_assoc := Nat.max_assoc
  op_comm := Nat.max_comm
  op_right_id := Nat.max_zero

example (x y z : Nat) : max (max x y) (max z 0) = max z (max y x) := by
  eq_monoid maxSig

section Notation
variable {α : Type _} (s : MonoidSig α) [CommMonoid s]
local infixl:70 " ⋆ " => s.op

example (x y z : α) : (x ⋆ y) ⋆ (z ⋆ s.id) = z ⋆ (y ⋆ x) := by
  eq_monoid s

end Notation

example (x y : Int) : (x + y) * (x - y) = x * x - y * y := by
  generic_point Int.sig

def maxPlus : UnitalSemiringSig Nat where
  add := max
  mul := (· + ·)
  one := 0

instance : UnitalCommSemiring maxPlus where
  add_assoc := Nat.max_assoc
  add_comm := Nat.max_comm
  mul_assoc := Nat.add_assoc
  mul_comm := Nat.add_comm
  mul_right_distrib x y z := (Nat.add_max_add_right x y z).symm
  mul_right_id := Nat.add_zero

example (x y z : Nat) : max x y + max z 0 = max (max (x + z) x) (max (z + y) y) := by
  eq_semiring maxPlus

example {α : Type _} (s : GroupSig α) [Group s] : Groupoid s.toGroupoidSig := inferInstance

-- in a groupoid, for arrows `x` from `a` to `b` and `y` from `c` to `a`
example {α : Type _} {β : α → α → Type _} (s : GroupoidSig β) [Groupoid s] {a b c : α}
    (x : β a b) (y : β c a) : s.inv (s.op x y) = s.op (s.inv y) (s.inv x) :=
  dinv_op s.inv x y

-- in a group
example {α : Type _} (s : GroupSig α) [Group s] (x y : α) :
    s.inv (s.op x y) = s.op (s.inv y) (s.inv x) :=
  inv_op s.inv x y

example {α : Type _} (s : GroupSig α) [Group s] (a b : α) :
    s.inv (s.op a (s.inv b)) = s.op b (s.inv a) :=
  Group.reflect s [a, b] rfl

/-! The error message. -/

/--
error: `reflect` can't prove
  (x + y) * (x + y) + 1 = 1 + x * x + y * y
it is not a law of UnitalCommRing for the atoms
  [x, y]
it would follow from
  (x + y) * (x + y) = x * x + y * y
which is equivalent to
  x * y + x * y = 0
-/
#guard_msgs in
example (x y : Int) : (x + y) * (x + y) + 1 = 1 + x * x + y * y := by eq_ring Int.sig
