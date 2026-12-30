/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesAlgebraicTheories.Theories.Basic
public import BatteriesAlgebraicTheories.Theories.Monoid
public import BatteriesAlgebraicTheories.Theories.Semigroup
public import BatteriesAlgebraicTheories.Theories.Semiring

namespace Equational
variable {α} (s : UnitalSemiringSig α)

local infixr:70 " ⋆ " => s.mul
local infixr:65 " ⊹ " => s.add
local notation "e" => s.one

/-- Unital semirings: semirings with an identity element for multiplication. -/
public class UnitalSemiring : Prop extends Semiring (no_index s.toSemiringSig) where
  protected mul_left_id (x) : e ⋆ x = x
  protected mul_right_id (x) : x ⋆ e = x

/-- Derive `UnitalSemiring s` from instances of its axioms. -/
public protected abbrev UnitalSemiring.infer [OpAssoc s.add] [OpComm s.add] [OpAssoc s.mul] [OpLeftDistrib s.mul s.add] [OpRightDistrib s.mul s.add] [OpLeftId s.mul s.one] [OpRightId s.mul s.one] : UnitalSemiring s where
  add_assoc := op_assoc _
  add_comm := op_comm _
  mul_assoc := op_assoc _
  mul_left_distrib := op_left_distrib _
  mul_right_distrib := op_right_distrib _
  mul_left_id := op_left_id _
  mul_right_id := op_right_id _

namespace UnitalSemiring
variable {s} [self : UnitalSemiring s]

local instance : OpLeftId (no_index s.mul) (no_index s.one) := ⟨UnitalSemiring.mul_left_id⟩
local instance : OpRightId (no_index s.mul) (no_index s.one) := ⟨UnitalSemiring.mul_right_id⟩

public instance toMulMonoid : Monoid (no_index s.toMulMonoidSig) := Monoid.infer _

end UnitalSemiring

/-- Unital commutative semirings. -/
public class UnitalCommSemiring : Prop extends CommSemiring (no_index s.toSemiringSig) where
  protected mul_right_id (x) : x ⋆ e = x

/-- Derive `UnitalCommSemiring s` from instances of its axioms. -/
public protected abbrev UnitalCommSemiring.infer [OpAssoc s.add] [OpComm s.add] [OpAssoc s.mul] [OpComm s.mul] [OpRightDistrib s.mul s.add] [OpRightId s.mul s.one] : UnitalCommSemiring s where
  add_assoc := op_assoc _
  add_comm := op_comm _
  mul_assoc := op_assoc _
  mul_comm := op_comm _
  mul_right_distrib := op_right_distrib _
  mul_right_id := op_right_id _

namespace UnitalCommSemiring
variable {s} [self : UnitalCommSemiring s]

local instance : OpRightId (no_index s.mul) (no_index s.one) := ⟨UnitalCommSemiring.mul_right_id⟩

public protected theorem mul_left_id (x : α) : e ⋆ x = x := calc
  _ = x ⋆ e := by rw [op_comm (.⋆.) e x]
  _ = x := by rw [op_right_id (.⋆.) x]
local instance : OpLeftId (no_index s.mul) (no_index s.one) := ⟨UnitalCommSemiring.mul_left_id⟩

public instance toUnitalSemiring : UnitalSemiring s := UnitalSemiring.infer _

public instance toMulCommMonoid : CommMonoid (no_index s.toMulMonoidSig) := CommMonoid.infer _

end UnitalCommSemiring

end Equational
