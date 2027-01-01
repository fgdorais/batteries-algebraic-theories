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

/-! With many atoms, some of them stay symbols. -/

/--
trace: [generic_point] numbers: [n, m, l, k, j, i, h, g, f, e, d, c, b, a]
    symbols: [o, p, q, r, t, u, v, w, x, y]
-/
#guard_msgs (whitespace := lax) in
set_option trace.generic_point true in
example (j k l m n o p q r t u v w x y : α) :
    (a + b + c + d + e + f + g + h + i + j + k + l + m + n + o + p + q + r + t + u + v + w +
        x + y) *
      (a + b + c + d + e + f + g + h + i + j + k + l + m + n + o + p + q + r + t + u + v + w +
        x + y) =
    (y + x + w + v + u + t + r + q + p + o + n + m + l + k + j + i + h + g + f + e + d + c +
        b + a) *
      (y + x + w + v + u + t + r + q + p + o + n + m + l + k + j + i + h + g + f + e + d + c +
        b + a) := by
  generic_point s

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

section Check

/-! Any number of variables can be numbers. Without numbers, normal forms are compared. -/

open UnitalCommRing in
example (n : Nat) : Term.check n (.mul (.var 0) (.add (.var 1) .one))
    (.add (.mul (.var 0) (.var 1)) (.var 0)) :=
  (check_iff n ..).mpr <| (check_iff 0 ..).mp (by decide +kernel)

open UnitalCommRing in
example : Term.check 1 (.mul (.var 0) (.add (.var 1) .one))
    (.add (.mul (.var 0) (.var 1)) (.var 0)) := by decide +kernel

/-! At the small point `2, 3`, the two sides are equal, but not at any generic point. -/

open UnitalCommRing in
example : Term.check 0 (.add (.var 0) .one) (.var 1) = false ∧
    Term.check 1 (.add (.var 0) .one) (.var 1) = false ∧
    Term.check 2 (.add (.var 0) .one) (.var 1) = false := by decide +kernel

open UnitalCommRig in
example : Term.check 0 (.add (.var 0) .one) (.var 1) = false ∧
    Term.check 1 (.add (.var 0) .one) (.var 1) = false ∧
    Term.check 2 (.add (.var 0) .one) (.var 1) = false := by decide +kernel

end Check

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
