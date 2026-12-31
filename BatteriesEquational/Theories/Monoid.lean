/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Theories.Category
public import BatteriesEquational.Theories.Semigroup

/-! Monoids, with their commutative and cancellative variants. A monoid is a category with one
object. -/

namespace Equational
variable {α} (s : MonoidSig α)

local macro_rules
  | `($x * $y) => `(s.op $x $y)
  | `(1) => `(s.id)

/-- Monoids: semigroups with an identity element. -/
public class Monoid : Prop extends Semigroup (no_index s.toSemigroupSig) where
  protected op_left_id (x) : 1 * x = x
  protected op_right_id (x) : x * 1 = x

/-- Derive `Monoid s` from instances of its axioms. -/
public protected abbrev Monoid.infer [OpAssoc s.op] [OpLeftId s.op s.id] [OpRightId s.op s.id] :
    Monoid s where
  op_assoc := op_assoc _
  op_left_id := op_left_id _
  op_right_id := op_right_id _

namespace Monoid
variable {s} [self : Monoid s]

public instance : OpLeftId (no_index s.op) (no_index s.id) := ⟨Monoid.op_left_id⟩
public instance : OpRightId (no_index s.op) (no_index s.id) := ⟨Monoid.op_right_id⟩

public instance : Category (no_index s.toCategorySig) where
  toSemicategory := Semicategory.infer _
  dop_left_id _ _ := op_left_id s.op
  dop_right_id _ _ := op_right_id s.op

end Monoid

/-- Commutative monoids. A right identity is enough, since the left identity law follows. -/
public class CommMonoid : Prop extends CommSemigroup (no_index s.toSemigroupSig) where
  protected op_right_id (x) : x * 1 = x

/-- Derive `CommMonoid s` from instances of its axioms. -/
public protected abbrev CommMonoid.infer [OpAssoc s.op] [OpComm s.op] [OpRightId s.op s.id] :
    CommMonoid s where
  op_assoc := op_assoc _
  op_comm := op_comm _
  op_right_id := op_right_id _

namespace CommMonoid
variable {s} [self : CommMonoid s]

local instance : OpRightId (no_index s.op) (no_index s.id) := ⟨CommMonoid.op_right_id⟩

public protected theorem op_left_id (x) : 1 * x = x := calc
  _ = x * 1 := by rw [op_comm (.*.)]
  _ = x := by rw [op_right_id (.*.)]
local instance : OpLeftId (no_index s.op) (no_index s.id) := ⟨CommMonoid.op_left_id⟩

public instance : Monoid s := Monoid.infer s

end CommMonoid

/-- Cancellative monoids: the operation is cancellative on both sides. -/
public class CancelMonoid : Prop extends Monoid s, CancelSemigroup (no_index s.toSemigroupSig)

/-- Derive `CancelMonoid s` from instances of its axioms. -/
public protected abbrev CancelMonoid.infer [OpAssoc s.op] [OpLeftId s.op s.id] [OpRightId s.op s.id]
    [OpLeftCancel s.op] [OpRightCancel s.op] : CancelMonoid s where
  op_assoc := op_assoc _
  op_left_id := op_left_id _
  op_right_id := op_right_id _
  op_left_cancel := op_left_cancel _
  op_right_cancel := op_right_cancel _

namespace CancelMonoid
variable {s} [self : CancelMonoid s]

public instance : CancelCategory (no_index s.toCategorySig) where
  toCategory := Category.infer _
  dop_left_cancel _ _ _ := op_left_cancel s.op
  dop_right_cancel _ _ _ := op_right_cancel s.op

end CancelMonoid

/-- Cancellative commutative monoids. -/
public class CancelCommMonoid : Prop
    extends CommMonoid s, CancelCommSemigroup (no_index s.toSemigroupSig)

/-- Derive `CancelCommMonoid s` from instances of its axioms. -/
public protected abbrev CancelCommMonoid.infer [OpAssoc s.op] [OpComm s.op] [OpRightId s.op s.id]
    [OpRightCancel s.op] : CancelCommMonoid s where
  op_assoc := op_assoc _
  op_comm := op_comm _
  op_right_id := op_right_id _
  op_right_cancel := op_right_cancel _

namespace CancelCommMonoid
variable {s} [self : CancelCommMonoid s]

public instance toCancelMonoid : CancelMonoid s := CancelMonoid.infer _

end CancelCommMonoid

section Arrows
variable {β : α → α → Sort _}

/-- The arrows of a category from an object to itself form a monoid. -/
public instance Category.toMonoid (s : CategorySig β) [Category s] (a : α) :
    Monoid (no_index (s.toMonoidSig a)) where
  op_assoc := dop_assoc s.op (a:=a) (b:=a) (c:=a) (d:=a)
  op_left_id := dop_left_id s.op (a:=a) (b:=a)
  op_right_id := dop_right_id s.op (a:=a) (b:=a)

/-- The arrows of a cancellative category from an object to itself form a cancellative monoid. -/
public instance CancelCategory.toCancelMonoid (s : CategorySig β) [CancelCategory s] (a : α) :
    CancelMonoid (no_index (s.toMonoidSig a)) where
  op_left_cancel := dop_left_cancel s.op (a:=a) (b:=a) (c:=a)
  op_right_cancel := dop_right_cancel s.op (a:=a) (b:=a) (c:=a)

end Arrows

end Equational
