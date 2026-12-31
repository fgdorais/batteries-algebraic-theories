/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Theories.Groupoid
public import BatteriesEquational.Theories.Monoid

/-! Groups and commutative groups. A group is a groupoid with one object, and its laws come from
there. -/

namespace Equational
variable {α} (s : GroupSig α)

local macro_rules
  | `($x • $y) => `(s.op $x $y)
  | `($x⁻¹) => `(s.inv $x)
  | `(1) => `(s.id)

/-- Groups. A right identity and right inverses are enough, since the left laws follow. -/
public class Group : Prop extends Semigroup (no_index s.toSemigroupSig) where
  protected op_right_id (x) : x • 1 = x
  protected op_right_inv (x) : x • x⁻¹ = 1

/-- Derive `Group s` from instances of its axioms. -/
public protected abbrev Group.infer [OpAssoc s.op] [OpRightInv s.op s.inv s.id]
    [OpRightId s.op s.id] : Group s where
  op_assoc := op_assoc _
  op_right_id := op_right_id _
  op_right_inv := op_right_inv _

namespace Group
variable {s} [self : Group s]

local instance : OpRightId (no_index s.op) (no_index s.id) := ⟨Group.op_right_id⟩
public instance : OpRightInv (no_index s.op) (no_index s.inv) (no_index s.id) :=
  ⟨Group.op_right_inv⟩

public instance : Groupoid (no_index s.toGroupoidSig) where
  dop_assoc _ _ _ _ := op_assoc s.op
  dop_right_id _ _ := op_right_id s.op
  dop_right_inv _ _ := op_right_inv s.op

local instance : OpRightCancel (no_index s.op) :=
  ⟨dop_right_cancel s.toGroupoidSig.op (a:=()) (b:=()) (c:=())⟩

local instance : OpLeftId (no_index s.op) (no_index s.id) :=
  ⟨dop_left_id s.toGroupoidSig.op (a:=()) (b:=())⟩

public instance : OpLeftInv (no_index s.op) (no_index s.inv) (no_index s.id) :=
  ⟨dop_left_inv s.toGroupoidSig.op (a:=()) (b:=())⟩

local instance : OpLeftCancel (no_index s.op) :=
  ⟨dop_left_cancel s.toCategorySig.op (a:=()) (b:=()) (c:=())⟩

public instance : InvOp (no_index s.inv) (no_index s.op) :=
  ⟨dinv_op s.toGroupoidSig.inv (a:=()) (b:=()) (c:=())⟩

public instance : InvInvol (no_index s.inv) := ⟨dinv_invol s.toGroupoidSig.inv (a:=()) (b:=())⟩

public instance : InvId (no_index s.inv) (no_index s.id) := ⟨dinv_id s.toGroupoidSig.inv (a:=())⟩

public instance toCancelMonoid : CancelMonoid (no_index s.toMonoidSig) := CancelMonoid.infer _

end Group

/-- Commutative groups. -/
public class CommGroup : Prop extends Group s, CommMonoid (no_index s.toMonoidSig)

/-- Derive `CommGroup s` from instances of its axioms. -/
public protected abbrev CommGroup.infer [OpAssoc s.op] [OpComm s.op] [OpRightId s.op s.id]
    [OpRightInv s.op s.inv s.id] : CommGroup s where
  op_assoc := op_assoc _
  op_comm := op_comm _
  op_right_id := op_right_id _
  op_right_inv := op_right_inv _

namespace CommGroup
variable {s} [self : CommGroup s]

public protected theorem inv_hom (x y) : (x • y)⁻¹ = x⁻¹ • y⁻¹ := calc
  _ = y⁻¹ • x⁻¹ := by rw [inv_op s.inv x y]
  _ = x⁻¹ • y⁻¹ := by rw [op_comm (.•.) x⁻¹ y⁻¹]
public instance : InvHom (no_index s.inv) (no_index s.op) := ⟨CommGroup.inv_hom⟩

public instance toCancelCommMonoid : CancelCommMonoid (no_index s.toMonoidSig) :=
  CancelCommMonoid.infer _

end CommGroup

section Arrows
variable {β : α → α → Sort _}

/-- The arrows of a groupoid from an object to itself form a group. -/
public instance Groupoid.toGroup (s : GroupoidSig β) [Groupoid s] (a : α) :
    Group (no_index (s.toGroupSig a)) where
  op_assoc := dop_assoc s.op (a:=a) (b:=a) (c:=a) (d:=a)
  op_right_id := dop_right_id s.op (a:=a) (b:=a)
  op_right_inv := dop_right_inv s.op (a:=a) (b:=a)

end Arrows

end Equational
