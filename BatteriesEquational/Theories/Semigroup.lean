/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Theories.Semicategory

/-! Semigroups, with their commutative and cancellative variants. A semigroup is a semicategory with
one object. -/

namespace Equational
variable {α} (s : SemigroupSig α)

local macro_rules
  | `($x • $y) => `(s.op $x $y)

/-- Semigroups: the operation is associative. -/
public class Semigroup : Prop where
  protected op_assoc (x y z) : (x • y) • z = x • (y • z)

/-- Derive `Semigroup s` from instances of its axioms. -/
public protected abbrev Semigroup.infer [OpAssoc s.op] : Semigroup s where
  op_assoc := op_assoc _

namespace Semigroup
variable {s} [self : Semigroup s]

public instance : OpAssoc (no_index s.op) := ⟨Semigroup.op_assoc⟩

public instance : Semicategory (no_index s.toSemicategorySig) where
  dop_assoc _ _ _ _ := op_assoc s.op

end Semigroup

/-- Commutative semigroups. -/
public class CommSemigroup : Prop extends Semigroup s where
  protected op_comm (x y) : x • y = y • x

/-- Derive `CommSemigroup s` from instances of its axioms. -/
public protected abbrev CommSemigroup.infer [OpAssoc s.op] [OpComm s.op] : CommSemigroup s where
  op_assoc := op_assoc _
  op_comm := op_comm _

namespace CommSemigroup
variable {s} [self : CommSemigroup s]

public instance : OpComm (no_index s.op) := ⟨CommSemigroup.op_comm⟩

public protected theorem op_left_comm (x y z) : x • (y • z) = y • (x • z) := calc
  _ = (x • y) • z := by rw [op_assoc (.•.) x y z]
  _ = (y • x) • z := by rw [op_comm (.•.) x y]
  _ = y • (x • z) := by rw [op_assoc (.•.) y x z]
public instance : OpLeftComm (no_index s.op) := ⟨CommSemigroup.op_left_comm⟩

public protected theorem op_right_comm (x y z) : (x • y) • z = (x • z) • y := calc
  _ = x • (y • z) := by rw [op_assoc (.•.) x y z]
  _ = x • (z • y) := by rw [op_comm (.•.) y z]
  _ = (x • z) • y := by rw [op_assoc (.•.) x z y]
public instance : OpRightComm (no_index s.op) := ⟨CommSemigroup.op_right_comm⟩

public protected theorem op_cross_comm (x₁ x₂ y₁ y₂) :
    (x₁ • x₂) • (y₁ • y₂) = (x₁ • y₁) • (x₂ • y₂) := calc
  _ = x₁ • (x₂ • (y₁ • y₂)) := by rw [op_assoc (.•.) x₁ x₂ (y₁ • y₂)]
  _ = x₁ • (y₁ • (x₂ • y₂)) := by rw [op_left_comm (.•.) x₂ y₁ y₂]
  _ = (x₁ • y₁) • (x₂ • y₂) := by rw [op_assoc (.•.) x₁ y₁ (x₂ • y₂)]
public instance : OpCrossComm (no_index s.op) := ⟨CommSemigroup.op_cross_comm⟩

end CommSemigroup

/-- Cancellative semigroups: the operation is cancellative on both sides. -/
public class CancelSemigroup : Prop extends Semigroup s where
  protected op_left_cancel (x) {y z} : x • y = x • z → y = z
  protected op_right_cancel (x) {y z} : y • x = z • x → y = z

/-- Derive `CancelSemigroup s` from instances of its axioms. -/
public protected abbrev CancelSemigroup.infer [OpAssoc s.op] [OpLeftCancel s.op]
    [OpRightCancel s.op] : CancelSemigroup s where
  op_assoc := op_assoc _
  op_left_cancel := op_left_cancel _
  op_right_cancel := op_right_cancel _

namespace CancelSemigroup
variable {s} [self : CancelSemigroup s]

public instance : OpLeftCancel (no_index s.op) := ⟨CancelSemigroup.op_left_cancel⟩
public instance : OpRightCancel (no_index s.op) := ⟨CancelSemigroup.op_right_cancel⟩

public instance : CancelSemicategory (no_index s.toSemicategorySig) where
  toSemicategory := Semicategory.infer _
  dop_left_cancel _ _ _ := op_left_cancel s.op
  dop_right_cancel _ _ _ := op_right_cancel s.op

end CancelSemigroup

/-- Cancellative commutative semigroups. Right cancellation is enough, since left cancellation
follows. -/
public class CancelCommSemigroup : Prop extends CommSemigroup s where
  protected op_right_cancel (x) {y z} : y • x = z • x → y = z

/-- Derive `CancelCommSemigroup s` from instances of its axioms. -/
public protected abbrev CancelCommSemigroup.infer [OpAssoc s.op] [OpComm s.op]
    [OpRightCancel s.op] : CancelCommSemigroup s where
  op_assoc := op_assoc _
  op_comm := op_comm _
  op_right_cancel := op_right_cancel _

namespace CancelCommSemigroup
variable {s} [self : CancelCommSemigroup s]

local instance : OpRightCancel (no_index s.op) := ⟨CancelCommSemigroup.op_right_cancel⟩

public protected theorem op_left_cancel (x) {y z} (h : x • y = x • z) : y = z :=
  op_right_cancel (.•.) x <| calc
  _ = x • y := by rw [op_comm (.•.) x y]
  _ = x • z := by rw [h]
  _ = z • x := by rw [op_comm (.•.) x z]
local instance : OpLeftCancel (no_index s.op) := ⟨CancelCommSemigroup.op_left_cancel⟩

public instance toCancelSemigroup : CancelSemigroup s := CancelSemigroup.infer s

end CancelCommSemigroup

section Arrows
variable {β : α → α → Sort _}

-- The signature is not indexed, so that the instances are also found from the operation alone.

/-- The arrows of a semicategory from an object to itself form a semigroup. -/
public instance Semicategory.toSemigroup (s : SemicategorySig β) [Semicategory s] (a : α) :
    Semigroup (no_index (s.toSemigroupSig a)) where
  op_assoc := dop_assoc s.op (a:=a) (b:=a) (c:=a) (d:=a)

/-- The arrows of a cancellative semicategory from an object to itself form a cancellative
semigroup. -/
public instance CancelSemicategory.toCancelSemigroup (s : SemicategorySig β)
    [CancelSemicategory s] (a : α) : CancelSemigroup (no_index (s.toSemigroupSig a)) where
  op_left_cancel := dop_left_cancel s.op (a:=a) (b:=a) (c:=a)
  op_right_cancel := dop_right_cancel s.op (a:=a) (b:=a) (c:=a)

end Arrows

end Equational
