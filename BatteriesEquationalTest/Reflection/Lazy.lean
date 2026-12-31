/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection

/-! For semirings, rigs and rings, `reflect` keeps sums in products as atoms until they must be
broken up. The trace shows which ones it keeps. -/

open Equational

section UnitalCommRing
variable {α : Type _} (s : UnitalRingSig α) [UnitalCommRing s] (a b c d x y z : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x • $y) => `(s.mul $x $y)
  | `(-$x) => `(s.neg $x)
  | `(0) => `(s.zero)
  | `(1) => `(s.one)

/-! Nothing is broken up, and sums are recognized when they are written differently. -/

/--
trace: [reflect] coarse atoms: [s.add a b, s.add c d]
    broken up: []
-/
#guard_msgs in
set_option trace.reflect true in
example : ((a + b) • (c + d)) • (a + b) = (b + a) • ((a + b) • (d + c)) := by reflect s

/-! The sums that cancel are not broken up. -/

/--
trace: [reflect] coarse atoms: [s.add a b, s.add c d, s.add x y]
    broken up: [s.add x y]
-/
#guard_msgs in
set_option trace.reflect true in
example : (a + b) • (c + d) + z • (x + y) = z • x + (d + c) • (b + a) + z • y := by reflect s

/-! A sum in a sum: only the outer one is broken up. -/

/--
trace: [reflect] coarse atoms: [s.add a b, s.add (s.mul (s.add a b) c) d]
    broken up: [s.add (s.mul (s.add a b) c) d]
-/
#guard_msgs in
set_option trace.reflect true in
example : ((a + b) • c + d) • x = x • c • (b + a) + d • x := by reflect s

/-! Everything is broken up. -/

/--
trace: [reflect] coarse atoms:
    [s.add a (s.neg b), s.add (s.add (s.mul a a) (s.mul a b)) (s.mul b b)]
    broken up: [s.add a (s.neg b), s.add (s.add (s.mul a a) (s.mul a b)) (s.mul b b)]
-/
#guard_msgs (whitespace := lax) in
set_option trace.reflect true in
example : (a + -b) • (a • a + a • b + b • b) = a • a • a + -(b • b • b) := by reflect s

/-! Without sums in products there is nothing to gain, so `reflect` is only lazy when asked. -/

#guard_msgs in
set_option trace.reflect true in
example : a • b + c = c + b • a := by reflect s

/--
trace: [reflect] coarse atoms: []
    broken up: []
-/
#guard_msgs in
set_option trace.reflect true in
example : a • b + c = c + b • a := by reflect +lazy s

#guard_msgs in
set_option trace.reflect true in
example : (a + b) • c = c • (b + a) := by reflect -lazy s

/-! Sums that are zero or a constant. -/

example : (a + -a) • (b + c) = 0 := by reflect s

example : (1 + 1) • (a + b) = (b + a) + (a + b) := by reflect s

/-! Other subterms are atoms. -/

example (f : α → α) : (f (a + b) + c) • (f a + d) = (d + f a) • (c + f (a + b)) := by reflect s

/-- This takes very long if everything is multiplied out. -/
example :
    (a + b + c + d) • (a + b + c + d) • (a + b + c + d) • (a + b + c + d) • (a + b + c + d) •
      (a + b + c + d) •
      (x + y + z) • (x + y + z) • (x + y + z) • (x + y + z) • (x + y + z) • (x + y + z) =
    (z + y + x) • (x + y + z) • (y + x + z) • (x + (y + z)) • (x + y + z) • (z + x + y) •
      (d + b + c + a) • (a + b + (c + d)) • (a + c + b + d) • (a + d + c + b) • (a + b + c + d) •
        (c + b + a + d) := by
  reflect s

/--
error: `reflect` can't prove
  s.mul (s.add a b) (s.add a b) = s.add (s.mul a a) (s.mul b b)
it is not a law of UnitalCommRing for the atoms
  [a, b]
it is equivalent to
  s.add (s.mul a b) (s.mul a b) = s.zero
-/
#guard_msgs in
example : (a + b) • (a + b) = a • a + b • b := by reflect s

end UnitalCommRing

open Notation in
example (x y : Int) : (x - y) * (x*x + x*y + y*y) * (x + y) = (y + x) * (x*x*x - y*y*y) := by
  reflect Int.sig

section Theories
variable {α : Type _} (a b c d : α)

example (s : SemiringSig α) [CommSemiring s] :
    s.mul (s.add a b) (s.add c d) = s.mul (s.add d c) (s.add b a) := by reflect s
example (s : UnitalSemiringSig α) [UnitalCommSemiring s] :
    s.mul (s.add a s.one) (s.add c d) = s.add (s.mul a (s.add d c)) (s.add c d) := by reflect s
example (s : RigSig α) [CommRig s] :
    s.mul (s.add a b) (s.add c s.zero) = s.add (s.mul c a) (s.mul b c) := by reflect s
example (s : UnitalRigSig α) [UnitalCommRig s] :
    s.mul (s.add a b) (s.add a b) =
      s.add (s.mul a a) (s.add (s.mul b b) (s.mul (s.add s.one s.one) (s.mul b a))) := by reflect s
example (s : RingSig α) [CommRing s] :
    s.mul (s.add a b) (s.neg (s.add c d)) = s.neg (s.mul (s.add d c) (s.add b a)) := by reflect s

example (s : SemiringSig α) [Semiring s] :
    s.mul (s.add a b) (s.mul c (s.add b a)) = s.mul (s.mul (s.add b a) c) (s.add a b) := by
  reflect +lazy s
example (s : UnitalSemiringSig α) [UnitalSemiring s] :
    s.mul (s.add a s.one) (s.add c d) = s.add (s.mul a (s.add d c)) (s.add c d) := by
  reflect +lazy s
example (s : RigSig α) [Rig s] :
    s.mul (s.add a b) (s.add c s.zero) = s.add (s.mul b c) (s.mul a c) := by reflect +lazy s
example (s : UnitalRigSig α) [UnitalRig s] :
    s.mul (s.add a b) c = s.add (s.mul b c) (s.mul a c) := by reflect +lazy s
example (s : RingSig α) [Ring s] :
    s.mul (s.add a b) (s.neg (s.add c d)) = s.neg (s.mul (s.add b a) (s.add d c)) := by
  reflect +lazy s

/--
error: `reflect` can't prove
  s.mul (s.add a b) (s.add c d) = s.mul (s.add c d) (s.add a b)
it is not a law of UnitalRing for the atoms
  [a, b, c, d]
-/
#guard_msgs in
example (s : UnitalRingSig α) [UnitalRing s] :
    s.mul (s.add a b) (s.add c d) = s.mul (s.add c d) (s.add a b) := by reflect +lazy s

/-! The tactics of the theories take the same options. -/

example (s : RingSig α) [Ring s] : s.mul (s.add a b) c = s.mul (s.add b a) c := by eq_ring +lazy s

example (s : UnitalRingSig α) [UnitalCommRing s] : s.mul (s.add a b) c = s.mul c (s.add b a) := by
  eq_ring +unit +comm -lazy s

/-! In a macro, `$s` alone is the signature. -/

local macro "my_ring" opts:reflectOption* ppSpace s:term :
    tactic => `(tactic| first | reflect $s | reflect $[$opts:reflectOption]* $s using Ring)

example (s : RingSig α) [CommRing s] : s.mul (s.add a b) c = s.mul c (s.add b a) := by my_ring s
example (s : RingSig α) [Ring s] : s.mul (s.add a b) c = s.mul (s.add b a) c := by my_ring -lazy s
example (s : Unit → RingSig α) [CommRing (s ())] : (s ()).mul a c = (s ()).mul c a := by
  my_ring (s ())

/-! The theory decides if multiplication commutes, not the signature. -/

/--
error: `reflect` can't prove
  s.mul (s.add a b) c = s.mul c (s.add a b)
it is not a law of Ring for the atoms
  [a, b, c]
-/
#guard_msgs in
example (s : RingSig α) [CommRing s] : s.mul (s.add a b) c = s.mul c (s.add a b) := by
  reflect +lazy s using Ring

/-! Only lazy theories take the option, and it is the only one. -/

/--
error: `reflect` can't be lazy for the signature
  s
because no theory that it uses is marked with `@[reflect lazy]`
-/
#guard_msgs in
example (s : GroupSig α) [Group s] : s.op a s.id = a := by reflect +lazy s

example (s : GroupSig α) [Group s] : s.op a s.id = a := by reflect -lazy s

/-- error: `reflect` has only the option `lazy` -/
#guard_msgs in
example (s : GroupSig α) [Group s] : s.op a s.id = a := by reflect +eager s

end Theories

/-! When the polynomials of the search become too long, the kernel compares the two sides instead.
-/

section TooLong
variable {α : Type _} (s : UnitalRingSig α) [UnitalRing s] (a b c d : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x • $y) => `(s.mul $x $y)

/-- trace: [reflect] the polynomials are too long, everything is broken up -/
#guard_msgs (trace, drop error) in
set_option trace.reflect true in
example :
    (a + b + c + d) • (a + b + c + d) • (a + b + c + d) • (a + b + c + d) • (a + b + c + d) •
      (a + b + c + d) = a := by
  reflect +lazy s

/-- trace: [reflect] the polynomials are too long, everything is broken up -/
#guard_msgs (trace) in
set_option trace.reflect true in
example :
    (a + b + c + d) • (a + b + c + d) • (a + b + c + d) • (a + b + c + d) • (a + b + c + d) •
      (a + b + c + d) =
    (a + b + c + d) • (a + b + c + d) • (a + b + c + d) • (a + b + c + d) • (a + b + c + d) • a +
      (a + b + c + d) • (a + b + c + d) • (a + b + c + d) • (a + b + c + d) • (a + b + c + d) •
      (b + c + d) := by
  reflect +lazy s

end TooLong
