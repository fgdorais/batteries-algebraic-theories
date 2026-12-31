/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection

open Equational

section Tactic
variable {α : Type _} (a b c d : α)

example (s : SemigroupSig α) [Semigroup s] :
    s.op (s.op a b) (s.op c d) = s.op a (s.op (s.op b c) d) := by
  reflect s

example (s : SemigroupSig α) [CommSemigroup s] :
    s.op (s.op a b) (s.op c d) = s.op (s.op d c) (s.op b a) := by
  reflect s

example (s : MonoidSig α) [Monoid s] :
    s.op (s.op a b) (s.op c (s.op s.id d)) = s.op (s.op a s.id) (s.op (s.op b c) d) := by
  reflect s

example (s : MonoidSig α) [CommMonoid s] :
    s.op (s.op a b) (s.op c (s.op s.id d)) = s.op (s.op d c) (s.op b a) := by
  reflect s

example (s : GroupSig α) [Group s] :
    s.op (s.inv (s.op a b)) (s.op c (s.inv d)) =
      s.op s.id (s.op (s.inv b) (s.op (s.op (s.inv a) (s.op s.id c)) (s.inv d))) := by
  reflect s

example (s : GroupSig α) [CommGroup s] :
    s.op (s.inv (s.op a b)) (s.op c (s.inv d)) =
      s.op s.id (s.op (s.op c (s.op (s.inv a) s.id)) (s.op (s.inv b) (s.inv d))) := by
  reflect s

example (s : GroupSig α) [Group s] : s.op a (s.inv a) = s.id := by
  reflect s

example (s : GroupSig α) [Group s] : s.inv s.id = s.id := by
  reflect s

/-! Other subterms are atoms. -/

example (f : α → α) (s : MonoidSig α) [CommMonoid s] :
    s.op (f a) (f (s.op a b)) = s.op (f (s.op a b)) (f a) := by
  reflect s

/-! The parts of a ring. -/

example (s : UnitalRingSig α) [UnitalCommRing s] :
    s.add (s.mul a b) (s.neg (s.mul a b)) = s.zero := by
  reflect s.toAddGroupSig

example (s : UnitalRingSig α) [UnitalCommRing s] :
    s.mul (s.add a b) (s.mul s.one c) = s.mul c (s.add a b) := by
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

local macro_rules
  | `($x • $y) => `(s.op $x $y)

example :
    a • b • c • d • a • b • c • d • a • b • c • d • a • b • c • d • a • b • c • d • a • b • c • d •
      a • b • c • d • a • b • c • d =
    (a • a • a • a • a • a • a • a) • (b • b • b • b • b • b • b • b) •
    ((d • d • d • d • d • d • d • d) • (c • c • c • c • c • c • c • c)) := by
  reflect s

end Long

/-! Equations that are not laws are rejected. -/

/--
error: `reflect` can't prove
  s.op a b = s.op b a
it is not a law of Group for the atoms
  [a, b]
-/
#guard_msgs in
example (s : GroupSig α) [Group s] : s.op a b = s.op b a := by
  reflect s

/--
error: `reflect` can't prove
  s.op a a = a
it is not a law of CommMonoid for the atoms
  [a]
-/
#guard_msgs in
example (s : MonoidSig α) [CommMonoid s] : s.op a a = a := by
  reflect s

/-- A signature without a theory. -/
structure PointedSig (α : Type _) where
  /-- The point. -/
  point : α

/--
error: `reflect` knows no theory for signatures of type
  PointedSig α
-/
#guard_msgs in
example (s : PointedSig α) : s.point = a := by
  reflect s

/-! A theory can be chosen. -/

/--
error: Semigroup is not a theory marked with `@[reflect]` for signatures of type
  GroupSig α
-/
#guard_msgs in
example (s : GroupSig α) [CommGroup s] : s.op a b = s.op b a := by
  reflect s using Semigroup

end Tactic

/-! The theories have their own tactics, which can be told not to use commutativity. -/

section Theories
variable {α : Type _} (a b c : α)

section Semigroup

example (s : MonoidSig α) [CommMonoid s] : s.op (s.op a b) c = s.op a (s.op b c) := by
  eq_semigroup -comm s.toSemigroupSig

/--
error: `reflect` can't prove
  s.op a b = s.op b a
it is not a law of Semigroup for the atoms
  [a, b]
-/
#guard_msgs in
example (s : SemigroupSig α) [CommSemigroup s] : s.op a b = s.op b a := by
  eq_semigroup -comm s

end Semigroup

section CommSemigroup

example (s : MonoidSig α) [CommMonoid s] : s.op (s.op a b) c = s.op c (s.op b a) := by
  eq_semigroup +comm s.toSemigroupSig

/--
error: `reflect` can't prove
  s.op a a = a
it is not a law of CommSemigroup for the atoms
  [a]
-/
#guard_msgs in
example (s : SemigroupSig α) [CommSemigroup s] : s.op a a = a := by
  eq_semigroup +comm s

end CommSemigroup

section Monoid

example (s : MonoidSig α) [CommMonoid s] : s.op (s.op a s.id) b = s.op a b := by
  eq_monoid -comm s

/--
error: `reflect` can't prove
  s.op a b = s.op b a
it is not a law of Monoid for the atoms
  [a, b]
-/
#guard_msgs in
example (s : MonoidSig α) [CommMonoid s] : s.op a b = s.op b a := by
  eq_monoid -comm s

end Monoid

section CommMonoid

example (s : MonoidSig α) [CommMonoid s] : s.op (s.op a s.id) b = s.op b a := by
  eq_monoid +comm s

/--
error: `reflect` can't prove
  s.op a a = a
it is not a law of CommMonoid for the atoms
  [a]
-/
#guard_msgs in
example (s : MonoidSig α) [CommMonoid s] : s.op a a = a := by
  eq_monoid +comm s

end CommMonoid

section Group

example (s : GroupSig α) [CommGroup s] : s.op (s.op a b) (s.inv b) = a := by
  eq_group -comm s

/--
error: `reflect` can't prove
  s.op a b = s.op b a
it is not a law of Group for the atoms
  [a, b]
-/
#guard_msgs in
example (s : GroupSig α) [CommGroup s] : s.op a b = s.op b a := by
  eq_group -comm s

end Group

section CommGroup

example (s : GroupSig α) [CommGroup s] : s.op (s.op a b) (s.inv a) = b := by
  eq_group +comm s

/--
error: `reflect` can't prove
  s.op a a = a
it is not a law of CommGroup for the atoms
  [a]
-/
#guard_msgs in
example (s : GroupSig α) [CommGroup s] : s.op a a = a := by
  eq_group +comm s

end CommGroup

end Theories
