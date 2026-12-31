/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection

/-! The error messages of `reflect` show the part of an equation that is to blame. -/

open Equational

section Words
variable {α : Type _} (a b c d : α)

/-! Common factors are removed from both ends, however the products are grouped. -/

/--
error: `reflect` can't prove
  s.op (s.op a (s.op b c)) d = s.op a (s.op (s.op c b) d)
it is not a law of Group for the atoms
  [a, b, c, d]
it would follow from
  s.op b c = s.op c b
-/
#guard_msgs in
example (s : GroupSig α) [Group s] :
    s.op (s.op a (s.op b c)) d = s.op a (s.op (s.op c b) d) := by reflect s

/--
error: `reflect` can't prove
  s.op a (s.inv (s.op b c)) = s.op a (s.inv (s.op b d))
it is not a law of Group for the atoms
  [a, b, c, d]
it would follow from
  c = d
-/
#guard_msgs in
example (s : GroupSig α) [Group s] :
    s.op a (s.inv (s.op b c)) = s.op a (s.inv (s.op b d)) := by reflect s

end Words

section Commutative
variable {α : Type _} (a b c d : α)

/-! If the operation commutes, they are removed anywhere. One is always left on each side. -/

/--
error: `reflect` can't prove
  s.op (s.op a b) (s.op c d) = s.op (s.op d a) (s.op b b)
it is not a law of CommMonoid for the atoms
  [a, b, c, d]
it would follow from
  c = b
-/
#guard_msgs in
example (s : MonoidSig α) [CommMonoid s] :
    s.op (s.op a b) (s.op c d) = s.op (s.op d a) (s.op b b) := by reflect s

/--
error: `reflect` can't prove
  s.op (s.op a b) a = s.op b a
it is not a law of CommMonoid for the atoms
  [a, b]
it would follow from
  s.op b a = b
-/
#guard_msgs in
example (s : MonoidSig α) [CommMonoid s] : s.op (s.op a b) a = s.op b a := by reflect s

end Commutative

section Atoms
variable {α : Type _} (a b c d : α)

/-! The part to blame can be an equation between atoms. -/

/--
error: `reflect` can't prove
  s.op (s.op a (f (s.op a b))) c = s.op a (s.op (f (s.op b a)) c)
it is not a law of Semigroup for the atoms
  [a, f (s.op a b), c, f (s.op b a)]
it would follow from
  f (s.op a b) = f (s.op b a)
-/
#guard_msgs in
example (s : SemigroupSig α) [Semigroup s] (f : α → α) :
    s.op (s.op a (f (s.op a b))) c = s.op a (s.op (f (s.op b a)) c) := by reflect s

/--
error: `reflect` can't prove
  x * f (y + 0) + 1 = 1 + f y * x
it is not a law of UnitalCommRing for the atoms
  [x, f (y + 0), f y]
it would follow from
  f (y + 0) = f y
-/
#guard_msgs in
example (f : Int → Int) (x y : Int) : x * f (y + 0) + 1 = 1 + f y * x := by eq_ring Int.sig

end Atoms

section Rings
variable {α : Type _} (a b c d : α)

/-! Sums and products are compared up to the laws. The notation is kept. -/

/--
error: `reflect` can't prove
  (x + y) * (z - w) + x * y = y * x + (w - z) * (y + x)
it is not a law of UnitalCommRing for the atoms
  [x, y, z, w]
it would follow from
  z - w = w - z
-/
#guard_msgs in
example (x y z w : Int) : (x + y) * (z - w) + x * y = y * x + (w - z) * (y + x) := by
  eq_ring Int.sig

/--
error: `reflect` can't prove
  x - y + z + 1 = 1 + z - x + y
it is not a law of UnitalCommRing for the atoms
  [x, y, z]
it would follow from
  x - y = -x + y
-/
#guard_msgs in
example (x y z : Int) : x - y + z + 1 = 1 + z - x + y := by eq_ring Int.sig

/--
error: `reflect` can't prove
  (x + y) * (x + y) + 1 = 1 + x * x + y * y
it is not a law of UnitalCommRing for the atoms
  [x, y]
it would follow from
  (x + y) * (x + y) = x * x + y * y
-/
#guard_msgs in
example (x y : Int) : (x + y) * (x + y) + 1 = 1 + x * x + y * y := by eq_ring Int.sig

/--
error: `reflect` can't prove
  x * (y + z) = x * (y + y)
it is not a law of UnitalRing for the atoms
  [x, y, z]
it would follow from
  z = y
-/
#guard_msgs in
example (x y z : Int) : x * (y + z) = x * (y + y) := by eq_ring -comm Int.sig

end Rings
