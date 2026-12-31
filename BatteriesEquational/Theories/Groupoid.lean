/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Theories.Category

/-! Groupoids. The laws for groups are proved here, since a group is a groupoid with one object. -/

namespace Equational
variable {α} {β : α → α → Sort _}

/-- Groupoids: categories where every arrow has an inverse. Right identities and right inverses are
enough, since the left laws follow. -/
public class Groupoid (s : GroupoidSig β) : Prop where
  protected dop_assoc {{a b c d}} (x : β c d) (y : β b c) (z : β a b) : s.op (s.op x y) z =
    s.op x (s.op y z)
  protected dop_right_id {{a b}} (x : β a b) : s.op x s.id = x
  protected dop_right_inv {{a b}} (x : β a b) : s.op x (s.inv x) = s.id

/-- Derive `Groupoid s` from instances of its axioms. -/
public protected abbrev Groupoid.infer (s : GroupoidSig β) [DOpAssoc s.op] [DOpRightId s.op s.id]
    [DOpRightInv s.op s.inv s.id] : Groupoid s where
  dop_assoc := dop_assoc _
  dop_right_id := dop_right_id _
  dop_right_inv := dop_right_inv _

namespace Groupoid
variable {s : GroupoidSig β} [Groupoid s]

local macro_rules
  | `($x * $y) => `(s.op $x $y)
  | `($x⁻¹) => `(s.inv $x)
  | `(1) => `(s.id)

local instance : DOpAssoc (no_index s.op) := ⟨Groupoid.dop_assoc⟩
local instance : DOpRightId (no_index s.op) (no_index s.id) := ⟨Groupoid.dop_right_id⟩
public instance : DOpRightInv (no_index s.op) (no_index s.inv) (no_index s.id) :=
  ⟨Groupoid.dop_right_inv⟩

public protected theorem dop_right_cancel {{a b c}} (x : β a b) {y z : β b c}
    (h : s.op y x = s.op z x) : y = z := calc
  _ = y * 1 := by rw [dop_right_id s.op]
  _ = y * (x * x⁻¹) := by rw [dop_right_inv s.op]
  _ = (y * x) * x⁻¹ := by rw [dop_assoc s.op]
  _ = (z * x) * x⁻¹ := by rw [h]
  _ = z * (x * x⁻¹) := by rw [dop_assoc s.op]
  _ = z * 1 := by rw [dop_right_inv s.op]
  _ = z := by rw [dop_right_id s.op]
local instance : DOpRightCancel (no_index s.op) := ⟨Groupoid.dop_right_cancel⟩

public protected theorem dop_left_id {{a b}} (x : β a b) : 1 * x = x :=
  dop_right_cancel s.op x⁻¹ <| calc
  _ = 1 * (x * x⁻¹) := by rw [dop_assoc s.op]
  _ = 1 * 1 := by rw [dop_right_inv s.op]
  _ = 1 := by rw [dop_right_id s.op]
  _ = x * x⁻¹ := by rw [dop_right_inv s.op]
local instance : DOpLeftId (no_index s.op) (no_index s.id) := ⟨Groupoid.dop_left_id⟩

public protected theorem dop_left_inv {{a b}} (x : β a b) : x⁻¹ * x = 1 :=
  dop_right_cancel s.op x⁻¹ <| calc
  _ = x⁻¹ * (x * x⁻¹) := by rw [dop_assoc s.op]
  _ = x⁻¹ * 1 := by rw [dop_right_inv s.op]
  _ = x⁻¹ := by rw [dop_right_id s.op]
  _ = 1 * x⁻¹ := by rw [dop_left_id s.op]
public instance : DOpLeftInv (no_index s.op) (no_index s.inv) (no_index s.id) :=
  ⟨Groupoid.dop_left_inv⟩

public protected theorem dop_left_cancel {{a b c}} (x : β b c) {y z : β a b}
    (h : x * y = x * z) : y = z := calc
  _ = 1 * y := by rw [dop_left_id s.op]
  _ = (x⁻¹ * x) * y := by rw [dop_left_inv s.op]
  _ = x⁻¹ * (x * y) := by rw [dop_assoc s.op]
  _ = x⁻¹ * (x * z) := by rw [h]
  _ = (x⁻¹ * x) * z := by rw [dop_assoc s.op]
  _ = 1 * z := by rw [dop_left_inv s.op]
  _ = z := by rw [dop_left_id s.op]
local instance : DOpLeftCancel (no_index s.op) := ⟨Groupoid.dop_left_cancel⟩

public protected theorem dinv_op {{a b c}} (x : β a b) (y : β c a) : (x * y)⁻¹ = y⁻¹ * x⁻¹ :=
  dop_right_cancel s.op (x * y) <| calc
  _ = 1 := by rw [← dop_left_inv s.op (x * y)]
  _ = y⁻¹ * y := by rw [dop_left_inv s.op y]
  _ = y⁻¹ * (1 * y) := by rw [dop_left_id s.op y]
  _ = y⁻¹ * ((x⁻¹ * x) * y) := by rw [dop_left_inv s.op x]
  _ = y⁻¹ * (x⁻¹ * (x * y)) := by rw [dop_assoc s.op x⁻¹ x y]
  _ = (y⁻¹ * x⁻¹) * (x * y) := by rw [dop_assoc s.op y⁻¹ x⁻¹ (x * y)]
public instance : DInvOp (no_index s.inv) (no_index s.op) := ⟨Groupoid.dinv_op⟩

public protected theorem dinv_invol {{a b}} (x : β a b) : x⁻¹⁻¹ = x :=
  dop_right_cancel s.op x⁻¹ <| calc
  _ = 1 := by rw [← dop_left_inv s.op x⁻¹]
  _ = x * x⁻¹ := by rw [dop_right_inv s.op x]
public instance : DInvInvol (no_index s.inv) := ⟨Groupoid.dinv_invol⟩

public protected theorem dinv_id {{a}} : (1 : β a a)⁻¹ = 1 :=
  dop_right_cancel s.op 1 <| show 1⁻¹ * 1 = 1 * 1 from calc
  _ = 1 := by rw [dop_left_inv s.op 1]
  _ = 1 * 1 := by rw [dop_right_id s.op 1]
public instance : DInvId (no_index s.inv) (no_index s.id) := ⟨Groupoid.dinv_id⟩

public instance : CancelCategory (no_index s.toCategorySig) := CancelCategory.infer _

end Groupoid

end Equational
