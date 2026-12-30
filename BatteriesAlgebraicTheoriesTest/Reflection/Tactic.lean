/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesAlgebraicTheories.Instances
import BatteriesAlgebraicTheories.Reflection.Tactic

open Algebra

section Tactic
variable {α : Type _} (a b c d : α)

example (s : SemigroupSig α) [Semigroup s] : s.op (s.op a b) (s.op c d) = s.op a (s.op (s.op b c) d) := by
  reflect s

example (s : MonoidSig α) [Monoid s] : s.op (s.op a b) (s.op c (s.op s.id d)) = s.op (s.op a s.id) (s.op (s.op b c) d) := by
  reflect s

example (s : MonoidSig α) [CommMonoid s] : s.op (s.op a b) (s.op c (s.op s.id d)) = s.op (s.op d c) (s.op b a) := by
  reflect s

example (s : GroupSig α) [Group s] : s.op (s.inv (s.op a b)) (s.op c (s.inv d)) = s.op s.id (s.op (s.inv b) (s.op (s.op (s.inv a) (s.op s.id c)) (s.inv d))) := by
  reflect s

example (s : GroupSig α) [CommGroup s] : s.op (s.inv (s.op a b)) (s.op c (s.inv d)) = s.op s.id (s.op (s.op c (s.op (s.inv a) s.id)) (s.op (s.inv b) (s.inv d))) := by
  reflect s

example (s : GroupSig α) [Group s] : s.op a (s.inv a) = s.id := by
  reflect s

example (s : GroupSig α) [Group s] : s.inv s.id = s.id := by
  reflect s

/-! Other subterms are atoms. -/

example (f : α → α) (s : MonoidSig α) [CommMonoid s] : s.op (f a) (f (s.op a b)) = s.op (f (s.op a b)) (f a) := by
  reflect s

/-! The parts of a ring. -/

example (s : UnitalRingSig α) [UnitalCommRing s] : s.add (s.mul a b) (s.neg (s.mul a b)) = s.zero := by
  reflect s.toAddGroupSig

example (s : UnitalRingSig α) [UnitalCommRing s] : s.mul (s.add a b) (s.mul s.one c) = s.mul c (s.add a b) := by
  reflect s.toMulMonoidSig

/-! Core notation works with and without `open Notation`. -/

example (x y z : Int) : x + (-y + z) + z + -1 = z + (x + -(0 + y)) + z + -1 := by
  reflect Int.sig.toAddGroupSig

example (x y z : Int) : x * (y * z) * 1 = (z * x) * y := by
  reflect Int.sig.toMulMonoidSig

example (x y z : Nat) : x + (z + y) + 1 = 1 + (x + (0 + y)) + z := by
  reflect Nat.sig.toAddMonoidSig

example (x y z : Rat) : x + (z + y) + 1 = 1 + (x + (0 + y)) + z := by
  reflect Rat.sig.toAddGroupSig

example (x y : Int) : x - y + y = x := by
  reflect Int.sig.toAddGroupSig

section
open Notation

example (x y z : Nat) : 1 + (x + y) + (z + y) = (1 + x + (y + z)) + y := by
  reflect Nat.sig.toAddSemigroupSig

example (x y z : Nat) : x + (z + y) + 1 = 1 + (x + (0 + y)) + z := by
  reflect Nat.sig.toAddMonoidSig

example (x y z : Int) : x + (-y + z) + z + -1 = z + (x - (0 + y)) + z - 1 := by
  reflect Int.sig.toAddGroupSig

end

/-! A longer equation, beyond the default limits of instance search. -/

section Long
variable (s : GroupSig α) [CommGroup s]

local infixl:70 " ⋆ " => s.op

example :
    a ⋆ b ⋆ c ⋆ d ⋆ a ⋆ b ⋆ c ⋆ d ⋆ a ⋆ b ⋆ c ⋆ d ⋆ a ⋆ b ⋆ c ⋆ d ⋆ a ⋆ b ⋆ c ⋆ d ⋆ a ⋆ b ⋆ c ⋆ d ⋆ a ⋆ b ⋆ c ⋆ d ⋆ a ⋆ b ⋆ c ⋆ d =
    (a ⋆ a ⋆ a ⋆ a ⋆ a ⋆ a ⋆ a ⋆ a) ⋆ (b ⋆ b ⋆ b ⋆ b ⋆ b ⋆ b ⋆ b ⋆ b) ⋆
    ((d ⋆ d ⋆ d ⋆ d ⋆ d ⋆ d ⋆ d ⋆ d) ⋆ (c ⋆ c ⋆ c ⋆ c ⋆ c ⋆ c ⋆ c ⋆ c)) := by
  reflect s

end Long

/-! Equations that are not laws are rejected. -/

/--
error: the two sides of
  s.op a b = s.op b a
have different normal forms, so this equation does not hold in every group for all values of the atoms
  [a, b]
-/
#guard_msgs in
example (s : GroupSig α) [Group s] : s.op a b = s.op b a := by
  reflect s

/--
error: the two sides of
  s.op a a = a
have different normal forms, so this equation does not hold in every commutative monoid for all values of the atoms
  [a]
-/
#guard_msgs in
example (s : MonoidSig α) [CommMonoid s] : s.op a a = a := by
  reflect s

/--
error: `reflect` expects a semigroup, monoid or group signature, but
  s
has type
  UnitalRingSig α
-/
#guard_msgs in
example (s : UnitalRingSig α) [UnitalCommRing s] : s.add a b = s.add b a := by
  reflect s

end Tactic
