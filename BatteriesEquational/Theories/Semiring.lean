/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Theories.Semigroup

/-! Semirings and commutative semirings. They need not have a zero or a one. -/

namespace Equational
variable {α} (s : SemiringSig α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)

/-- Semirings: addition is associative and commutative, multiplication is associative and
distributes over addition. Neither zero nor one is required. -/
public class Semiring : Prop where
  protected add_assoc (x y z) : (x + y) + z = x + (y + z)
  protected add_comm (x y) : x + y = y + x
  protected mul_assoc (x y z) : (x * y) * z = x * (y * z)
  protected mul_left_distrib (x y z) : x * (y + z) = x * y + x * z
  protected mul_right_distrib (x y z) : (x + y) * z = x * z + y * z

/-- Derive `Semiring s` from instances of its axioms. -/
public protected abbrev Semiring.infer [OpAssoc s.add] [OpComm s.add] [OpAssoc s.mul]
    [OpLeftDistrib s.mul s.add] [OpRightDistrib s.mul s.add] : Semiring s where
  add_assoc := op_assoc _
  add_comm := op_comm _
  mul_assoc := op_assoc _
  mul_left_distrib := op_left_distrib _
  mul_right_distrib := op_right_distrib _

namespace Semiring
variable {s} [self : Semiring s]

local instance : OpAssoc (no_index s.add) := ⟨Semiring.add_assoc⟩
local instance : OpComm (no_index s.add) := ⟨Semiring.add_comm⟩
local instance : OpAssoc (no_index s.mul) := ⟨Semiring.mul_assoc⟩
public instance : OpLeftDistrib (no_index s.mul) (no_index s.add) := ⟨Semiring.mul_left_distrib⟩
public instance : OpRightDistrib (no_index s.mul) (no_index s.add) := ⟨Semiring.mul_right_distrib⟩

public instance toAddCommSemigroup : CommSemigroup (no_index s.toAddSemigroupSig) :=
  CommSemigroup.infer _

public instance toMulSemigroup : Semigroup (no_index s.toMulSemigroupSig) := Semigroup.infer _

end Semiring

/-- Commutative semirings: semirings where multiplication is commutative. Distributivity from the
right is enough, since distributivity from the left follows. -/
public class CommSemiring : Prop where
  protected add_assoc (x y z) : (x + y) + z = x + (y + z)
  protected add_comm (x y) : x + y = y + x
  protected mul_assoc (x y z) : (x * y) * z = x * (y * z)
  protected mul_comm (x y) : x * y = y * x
  protected mul_right_distrib (x y z) : (x + y) * z = x * z + y * z

/-- Derive `CommSemiring s` from instances of its axioms. -/
public protected abbrev CommSemiring.infer [OpAssoc s.add] [OpComm s.add] [OpAssoc s.mul]
    [OpComm s.mul] [OpRightDistrib s.mul s.add] : CommSemiring s where
  add_assoc := op_assoc _
  add_comm := op_comm _
  mul_assoc := op_assoc _
  mul_comm := op_comm _
  mul_right_distrib := op_right_distrib _

namespace CommSemiring
variable {s} [self : CommSemiring s]

local instance : OpAssoc (no_index s.add) := ⟨CommSemiring.add_assoc⟩
local instance : OpComm (no_index s.add) := ⟨CommSemiring.add_comm⟩
local instance : OpAssoc (no_index s.mul) := ⟨CommSemiring.mul_assoc⟩
local instance : OpComm (no_index s.mul) := ⟨CommSemiring.mul_comm⟩
local instance : OpRightDistrib (no_index s.mul) (no_index s.add) :=
  ⟨CommSemiring.mul_right_distrib⟩

public protected theorem mul_left_distrib (x y z) : x * (y + z) = x * y + x * z := calc
  _ = (y + z) * x := by rw [op_comm (.*.) x (y + z)]
  _ = y * x + z * x := by rw [op_right_distrib (.*.) y z x]
  _ = x * y + z * x := by rw [op_comm (.*.) x y]
  _ = x * y + x * z := by rw [op_comm (.*.) x z]
local instance : OpLeftDistrib (no_index s.mul) (no_index s.add) := ⟨CommSemiring.mul_left_distrib⟩

public instance toSemiring : Semiring s := Semiring.infer s

public instance toMulCommSemigroup : CommSemigroup (no_index s.toMulSemigroupSig) :=
  CommSemigroup.infer _

end CommSemiring

end Equational
