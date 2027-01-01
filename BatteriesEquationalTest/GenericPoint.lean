/-
Copyright © 2027 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.GenericPoint
import BatteriesEquational.Instances

/-! Tests for the `generic_point` tactic. -/

open Equational

section Group
variable {α : Type _} (s : GroupSig α) [Group s] (x y z : α) (f : α → α)

local notation "⁅" x ", " y "⁆" => x⁻¹ * y⁻¹ * x * y

local macro_rules
  | `($x * $y) => `(s.op $x $y)
  | `($x⁻¹) => `(s.inv $x)
  | `(1) => `(s.id)

example : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by generic_point s

example : 1 * 1⁻¹ = 1 := by generic_point s

/-- Subterms that are not built with the operations are atoms. -/
example : f x * (y * f x)⁻¹ = y⁻¹ := by generic_point s

/-- The Hall-Witt identity. -/
example : y⁻¹ * ⁅⁅x, y⁻¹⁆, z⁆ * y * (z⁻¹ * ⁅⁅y, z⁻¹⁆, x⁆ * z) * (x⁻¹ * ⁅⁅z, x⁻¹⁆, y⁆ * x) = 1 := by
  generic_point s

/--
error: `generic_point` can't prove
  s.op x y = s.op y x
it is not a law of Group, because the two sides have different values at a generic point
-/
#guard_msgs in
example : x * y = y * x := by generic_point s

/-! This holds in all groups of derived length 2. -/

/-- it is not a law of Group -/
#guard_msgs (substring := true) in
example : ⁅⁅x, y⁆, ⁅y, z⁆⁆ = 1 := by generic_point s

end Group

section UnitalCommRing
variable {α : Type _} (s : UnitalRingSig α) [UnitalCommRing s]
  (a b c d e f g h i a' b' c' d' e' f' g' h' i' : α)

local notation "det(" a ", " b ", " c "; " d ", " e ", " f "; " g ", " h ", " i ")" =>
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x - $y) => `(s.add $x (s.neg $y))
  | `($x * $y) => `(s.mul $x $y)
  | `(-$x) => `(s.neg $x)
  | `(0) => `(s.zero)
  | `(1) => `(s.one)

example : (a + b) * (a - b) = a * a - b * b := by generic_point s

example : (1 + 1) * (1 - 1) = -0 := by generic_point s

/-- The determinant of a product of 3 by 3 matrices. -/
example :
    det(a * a' + b * d' + c * g', a * b' + b * e' + c * h', a * c' + b * f' + c * i';
      d * a' + e * d' + f * g', d * b' + e * e' + f * h', d * c' + e * f' + f * i';
      g * a' + h * d' + i * g', g * b' + h * e' + i * h', g * c' + h * f' + i * i') =
    det(a, b, c; d, e, f; g, h, i) * det(a', b', c'; d', e', f'; g', h', i') := by
  generic_point s

/--
error: `generic_point` can't prove
  s.add s.one s.one = s.zero
it is not a law of UnitalCommRing, because the two sides have different values at a generic point
-/
#guard_msgs in
example : 1 + 1 = 0 := by generic_point s

/-! This holds at the small point `2, 3`, which is tried first, but not at a generic one. -/

/-- it is not a law of UnitalCommRing -/
#guard_msgs (substring := true) in
example : a + 1 = b := by generic_point s

end UnitalCommRing

section UnitalCommRig
variable {α : Type _} (s : UnitalRigSig α) [UnitalCommRig s] (x y : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)
  | `(0) => `(s.zero)
  | `(1) => `(s.one)

example : (x + 1) * (y + 1) + 0 * x = x * y + x + y + 1 := by generic_point s

/-- it is not a law of UnitalCommRig -/
#guard_msgs (substring := true) in
example : (x + 1) * (y + 1) = x * y + x + y := by generic_point s

end UnitalCommRig

section Concrete

example (x y : Int) : (x + y) * (x - y) = x * x - y * y := by generic_point Int.sig
example (x : Int) : (x + 1) * (x - 1) = x * x - 1 := by generic_point Int.sig
example (x y : Nat) : (x + y + 1) * (x + 0) = x * x + y * x + x := by generic_point Nat.sig
example (x y : Int) : x + y - y = x := by generic_point Int.sig.toAddGroupSig
example (x y : Int) : x + y - y = x := by generic_point Int.sig.toAddGroupSig using Group

/--
error: CommGroup is not a theory marked with `@[generic_point]` for signatures of type
  GroupSig Int
-/
#guard_msgs in
example (x y : Int) : x + y = y + x := by generic_point Int.sig.toAddGroupSig using CommGroup

end Concrete
