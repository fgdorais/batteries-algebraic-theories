/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Theories

/-! The natural numbers, the integers and the rational numbers as rigs and rings. The notation for
their operations is in the namespace `Equational.Notation`. -/

open Equational

/-- The unital rig signature of the natural numbers. -/
@[expose] public protected def Nat.sig : UnitalRigSig Nat where
  add := Nat.add
  mul := Nat.mul
  zero := Nat.zero
  one := Nat.succ Nat.zero

namespace Equational.Notation

/-- The numeral `0` of `Nat`, as given by `Nat.sig`. -/
public scoped instance : OfNat Nat (nat_lit 0) := ⟨Nat.sig.zero⟩
/-- The numeral `1` of `Nat`, as given by `Nat.sig`. -/
public scoped instance : OfNat Nat (nat_lit 1) := ⟨Nat.sig.one⟩
/-- Addition on `Nat`, as given by `Nat.sig`. -/
public scoped instance : Add Nat := ⟨Nat.sig.add⟩
/-- Multiplication on `Nat`, as given by `Nat.sig`. -/
public scoped instance : Mul Nat := ⟨Nat.sig.mul⟩

end Equational.Notation

public instance Nat.instUnitalCommRig : UnitalCommRig Nat.sig where
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  add_right_id := Nat.add_zero
  mul_assoc := Nat.mul_assoc
  mul_comm := Nat.mul_comm
  mul_right_id := Nat.mul_one
  mul_right_distrib := Nat.right_distrib
  mul_right_zero := Nat.mul_zero

/-- The unital ring signature of the integers. -/
@[expose] public protected def Int.sig : UnitalRingSig Int where
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  zero := Int.ofNat 0
  one := Int.ofNat 1

public instance Int.instUnitalCommRing : UnitalCommRing Int.sig where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  add_right_id := Int.add_zero
  add_right_inv := Int.sub_self
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  mul_right_id := Int.mul_one
  mul_right_distrib := Int.add_mul

namespace Equational.Notation

/-- The numeral `0` of `Int`, as given by `Int.sig`. -/
public scoped instance : OfNat Int (nat_lit 0) := ⟨Int.sig.zero⟩
/-- The numeral `1` of `Int`, as given by `Int.sig`. -/
public scoped instance : OfNat Int (nat_lit 1) := ⟨Int.sig.one⟩
/-- Negation on `Int`, as given by `Int.sig`. -/
public scoped instance : Neg Int := ⟨Int.sig.neg⟩
/-- Addition on `Int`, as given by `Int.sig`. -/
public scoped instance : Add Int := ⟨Int.sig.add⟩
/-- Subtraction on `Int`, as given by `Int.sig`. -/
public scoped instance : Sub Int := ⟨Int.sig.sub⟩
/-- Multiplication on `Int`, as given by `Int.sig`. -/
public scoped instance : Mul Int := ⟨Int.sig.mul⟩

end Equational.Notation

/-- The unital ring signature of the rational numbers. -/
@[expose] public protected def Rat.sig : UnitalRingSig Rat where
  add := Rat.add
  mul := Rat.mul
  neg := Rat.neg
  zero := 0
  one := 1

public instance Rat.instUnitalCommRing : UnitalCommRing Rat.sig where
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  add_right_id := Rat.add_zero
  add_right_inv x := show x + -x = 0 by rw [← Rat.sub_eq_add_neg, Rat.sub_self]
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  mul_right_id := Rat.mul_one
  mul_right_distrib := Rat.add_mul

namespace Equational.Notation

/-- The numeral `0` of `Rat`, as given by `Rat.sig`. -/
public scoped instance : OfNat Rat (nat_lit 0) := ⟨Rat.sig.zero⟩
/-- The numeral `1` of `Rat`, as given by `Rat.sig`. -/
public scoped instance : OfNat Rat (nat_lit 1) := ⟨Rat.sig.one⟩
/-- Negation on `Rat`, as given by `Rat.sig`. -/
public scoped instance : Neg Rat := ⟨Rat.sig.neg⟩
/-- Addition on `Rat`, as given by `Rat.sig`. -/
public scoped instance : Add Rat := ⟨Rat.sig.add⟩
/-- Subtraction on `Rat`, as given by `Rat.sig`. -/
public scoped instance : Sub Rat := ⟨Rat.sig.sub⟩
/-- Multiplication on `Rat`, as given by `Rat.sig`. -/
public scoped instance : Mul Rat := ⟨Rat.sig.mul⟩

end Equational.Notation
