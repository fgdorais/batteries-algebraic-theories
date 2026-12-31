/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection

/-! The tactics `eq_semigroup`, `eq_monoid`, `eq_group`, `eq_semiring`, `eq_rig` and `eq_ring`. -/

open Equational

/-! Every theory, with the options that name it. -/

section Grid
variable {α : Type _} (a b c : α)

example (s : SemigroupSig α) [Semigroup s] : s.op (s.op a b) c = s.op a (s.op b c) := by
  eq_semigroup s
example (s : SemigroupSig α) [CommSemigroup s] : s.op (s.op a b) c = s.op c (s.op b a) := by
  eq_semigroup +comm s
example (s : MonoidSig α) [Monoid s] : s.op (s.op a s.id) c = s.op a c := by eq_monoid s
example (s : MonoidSig α) [CommMonoid s] : s.op (s.op a s.id) c = s.op c a := by eq_monoid +comm s
example (s : GroupSig α) [Group s] : s.op (s.op a b) (s.inv b) = a := by eq_group s
example (s : GroupSig α) [CommGroup s] : s.op (s.op a b) (s.inv a) = b := by eq_group +comm s
example (s : SemiringSig α) [Semiring s] : s.mul (s.add a b) c = s.add (s.mul b c) (s.mul a c) := by
  eq_semiring s
example (s : SemiringSig α) [CommSemiring s] :
    s.mul (s.add a b) c = s.add (s.mul c b) (s.mul a c) := by eq_semiring +comm s
example (s : UnitalSemiringSig α) [UnitalSemiring s] :
    s.mul (s.add a s.one) c = s.add c (s.mul a c) := by eq_semiring +unit s
example (s : UnitalSemiringSig α) [UnitalCommSemiring s] :
    s.mul (s.add a s.one) c = s.add c (s.mul c a) := by eq_semiring +unit +comm s
example (s : RigSig α) [Rig s] : s.mul (s.add a s.zero) c = s.mul a c := by eq_rig s
example (s : RigSig α) [CommRig s] : s.mul (s.add a s.zero) c = s.mul c a := by eq_rig +comm s
example (s : UnitalRigSig α) [UnitalRig s] : s.mul (s.add a s.one) c = s.add c (s.mul a c) := by
  eq_rig +unit s
example (s : UnitalRigSig α) [UnitalCommRig s] : s.mul (s.add a s.one) c = s.add c (s.mul c a) := by
  eq_rig +comm +unit -lazy s
example (s : RingSig α) [Ring s] : s.mul (s.neg a) c = s.neg (s.mul a c) := by eq_ring s
example (s : RingSig α) [CommRing s] : s.mul (s.neg a) c = s.neg (s.mul c a) := by eq_ring +comm s
example (s : UnitalRingSig α) [UnitalRing s] : s.mul (s.neg s.one) c = s.neg c := by eq_ring +unit s
example (s : UnitalRingSig α) [UnitalCommRing s] :
    s.mul (s.neg a) (s.add c s.one) = s.add (s.neg a) (s.neg (s.mul c a)) := by
  eq_ring +unit +comm +lazy s

end Grid

/-! The tactics find the part of the signature that they need. -/

section Concrete

example (x y : Int) : (x + y) * (x - y) + 1 = x * x - y * y + 1 := by eq_ring +comm +unit Int.sig
example (x y : Int) : (x + y) * (x - y) = x * x - y * y := by eq_ring +comm Int.sig
example (x y : Int) : (x + y) * (x + y) = x * x + 2 * 0 + (x * y + y * x + y * y) := by
  eq_rig Int.sig
example (x y : Int) : (x + y) * x = y * x + x * x := by eq_semiring Int.sig
example (x y : Int) : (x + 1) * y = y + x * y := by eq_rig +unit Int.sig
example (x y : Int) : (x + 1) * y = y + x * y := by eq_semiring +unit Int.sig

end Concrete

section Default
variable {α : Type _} (a b : α)

/-! Without options, a one is used if the signature has it, and commutativity if it is known. -/

example (x y : Int) : (x + 1) * y = y * x + y := by eq_ring Int.sig
example (x y : Int) : (x + 1) * y = y * x + y := by eq_rig Int.sig
example (x y : Int) : (x + 1) * y = y * x + y := by eq_semiring Int.sig
example (s : UnitalRingSig α) [UnitalRing s] : s.mul a (s.neg s.one) = s.neg a := by eq_ring s
example (s : RingSig α) [CommRing s] : s.mul a (s.neg b) = s.neg (s.mul b a) := by eq_ring s
example (s : GroupSig α) [CommGroup s] : s.op (s.op a b) (s.inv a) = b := by eq_group s

/-! These laws do not need what is turned off. -/

example (x y : Int) : (x + y) * x = y * x + x * x := by eq_ring -comm -unit -lazy Int.sig
example (x y : Int) : (x + 1) * y = y + x * y := by eq_ring -comm Int.sig
example (x y : Int) : (x + 1) * y = y * x + y * 1 := by eq_ring -unit Int.sig

end Default

/-! The tactics fail if a law needs what is turned off, or if a signature lacks what is required. -/

section Errors
variable {α : Type _} (a b : α)

/--
error: `reflect` can't prove
  x * y = y * x
it is not a law of UnitalRing for the atoms
  [x, y]
-/
#guard_msgs in
example (x y : Int) : x * y = y * x := by eq_ring -comm Int.sig

/--
error: `reflect` can't prove
  x * 1 = x
it is not a law of CommRing for the atoms
  [x, 1]
-/
#guard_msgs in
example (x : Int) : x * 1 = x := by eq_ring -unit Int.sig

/--
error: `reflect` can't prove
  x + -x = 0
it is not a law of UnitalCommRig for the atoms
  [x, -x]
-/
#guard_msgs in
example (x : Int) : x + -x = 0 := by eq_rig Int.sig

/--
error: `reflect` can't prove
  s.mul a b = s.mul b a
it is not a law of Ring for the atoms
  [a, b]
-/
#guard_msgs in
example (s : RingSig α) [Ring s] : s.mul a b = s.mul b a := by eq_ring s

/--
error: the signature
  s
is not known to satisfy CommRing
-/
#guard_msgs in
example (s : RingSig α) [Ring s] : s.mul a b = s.mul b a := by eq_ring +comm s

/--
error: the signature
  s
has no part of type `UnitalRingSig`
-/
#guard_msgs in
example (s : RingSig α) [Ring s] : a = a := by eq_ring +unit s

/-- error: the options of this tactic are: `comm` -/
#guard_msgs in
example (s : GroupSig α) [Group s] : a = a := by eq_group +unit s

/--
error: the signature
  Int.sig
has no part of type `MonoidSig`
-/
#guard_msgs in
example (x y : Int) : x + y = y + x := by eq_monoid Int.sig

end Errors

/-! The signature must be on the same line or indented, so that the next tactic is not read as one.
-/

section Layout

example (x y : Int) (h : x = y) : x * y = y * x ∧ x = y := by
  constructor
  eq_ring
    Int.sig
  exact h

end Layout
