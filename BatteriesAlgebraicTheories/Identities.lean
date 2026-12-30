/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

namespace Equational

section Hom
variable {α β} (hom : α → β)
  (ct₁ : outParam α) (ct₂ : outParam β)
  (fn₁ : outParam (α → α)) (fn₂ : outParam (β → β))
  (op₁ : outParam (α → α → α)) (op₂ : outParam (β → β → β))

public class HomCt : Prop where
  protected hom_ct : hom ct₁ = ct₂
public abbrev hom_ct {ct₁ ct₂} [self : HomCt hom ct₁ ct₂] := self.hom_ct

public class HomFn : Prop where
  protected hom_fn (x) : hom (fn₁ x) = fn₂ (hom x)
public abbrev hom_fn {fn₁ fn₂} [self : HomFn hom fn₁ fn₂] := self.hom_fn

public class HomOp : Prop where
  protected hom_op (x y) : hom (op₁ x y) = op₂ (hom x) (hom y)
public abbrev hom_op {op₁ op₂} [self : HomOp hom op₁ op₂] := self.hom_op

end Hom

section Fn
variable {α} (fn : α → α) (ct : outParam α) (fn' : outParam (α → α))

public class FnFix : Prop where
  protected fn_fix : fn ct = ct
public abbrev fn_fix {ct} [self : FnFix fn ct] := self.fn_fix

public class FnComm : Prop where
  protected fn_comm (x) : fn (fn' x) = fn' (fn x)
public abbrev fn_comm {fn'} [self : FnComm fn fn'] := self.fn_comm

public class FnLeftInv : Prop where
  protected fn_left_inv (x) : fn' (fn x) = x
public abbrev fn_left_inv {fn'} [self : FnLeftInv fn fn'] := self.fn_left_inv

public class FnRightInv : Prop where
  protected fn_right_inv (x) : fn (fn' x) = x
public abbrev fn_right_inv {fn'} [self : FnRightInv fn fn'] := self.fn_right_inv

public class FnIdem : Prop where
  protected fn_idem (x) : fn (fn x) = fn x
public abbrev fn_idem [self : FnIdem fn] := self.fn_idem

public class FnInvol : Prop where
  protected fn_invol (x) : fn (fn x) = x
public abbrev fn_invol [self : FnInvol fn] := self.fn_invol

end Fn

section Op
variable {α} (op : α → α → α) (op' : outParam (α → α → α)) (inv : outParam (α → α)) (id : outParam α) (nil : outParam α)

local infix:70 " ⋆ " => op
local infix:65 " ⊹ " => op'
local postfix:max "⁻¹" => inv
local notation "e" => id

public class OpAssoc : Prop where
  protected op_assoc (x y z) : (x ⋆ y) ⋆ z = x ⋆ (y ⋆ z)
public abbrev op_assoc [self : OpAssoc op] := self.op_assoc

public class OpComm : Prop where
  protected op_comm (x y) : x ⋆ y = y ⋆ x
public abbrev op_comm [self : OpComm op] := self.op_comm

public class OpLeftComm : Prop where
  protected op_left_comm (x y z) : x ⋆ (y ⋆ z) = y ⋆ (x ⋆ z)
public abbrev op_left_comm [self : OpLeftComm op] := self.op_left_comm

public class OpRightComm : Prop where
  protected op_right_comm (x y z) : (x ⋆ y) ⋆ z = (x ⋆ z) ⋆ y
public abbrev op_right_comm [self : OpRightComm op] := self.op_right_comm

public class OpCrossComm : Prop where
  protected op_cross_comm (x₁ x₂ y₁ y₂) : (x₁ ⋆ x₂) ⋆ (y₁ ⋆ y₂) = (x₁ ⋆ y₁) ⋆ (x₂ ⋆ y₂)
public abbrev op_cross_comm [self : OpCrossComm op] := self.op_cross_comm

public class OpLeftId : Prop where
  protected op_left_id (x) : e ⋆ x = x
public abbrev op_left_id {id} [self : OpLeftId op id] := self.op_left_id

public class OpRightId : Prop where
  protected op_right_id (x) : x ⋆ e = x
public abbrev op_right_id {id} [self : OpRightId op id] := self.op_right_id

public class OpLeftInv : Prop where
  protected op_left_inv (x) : x⁻¹ ⋆ x = e
public abbrev op_left_inv {inv id} [self : OpLeftInv op inv id] := self.op_left_inv

public class OpRightInv : Prop where
  protected op_right_inv (x) : x ⋆ x⁻¹ = e
public abbrev op_right_inv {inv id} [self : OpRightInv op inv id] := self.op_right_inv

public class OpLeftNil : Prop where
  protected op_left_nil (x) : nil ⋆ x = nil
public abbrev op_left_nil {nil} [self : OpLeftNil op nil] := self.op_left_nil

public class OpRightNil : Prop where
  protected op_right_nil (x) : x ⋆ nil = nil
public abbrev op_right_nil {nil} [self : OpRightNil op nil] := self.op_right_nil

public class OpLeftCancel : Prop where
  protected op_left_cancel (x) {y z} : x ⋆ y = x ⋆ z → y = z
public abbrev op_left_cancel [self : OpLeftCancel op] := self.op_left_cancel

public class OpRightCancel : Prop where
  protected op_right_cancel (x) {y z} : y ⋆ x = z ⋆ x → y = z
public abbrev op_right_cancel [self : OpRightCancel op] := self.op_right_cancel

public class OpLeftDistrib : Prop where
  protected op_left_distrib (x y z) : x ⋆ (y ⊹ z) = x ⋆ y ⊹ x ⋆ z
public abbrev op_left_distrib {op'} [self : OpLeftDistrib op op'] := self.op_left_distrib

public class OpRightDistrib : Prop where
  protected op_right_distrib (x y z) : (x ⊹ y) ⋆ z = x ⋆ z ⊹ y ⋆ z
public abbrev op_right_distrib {op'} [self : OpRightDistrib op op'] := self.op_right_distrib

end Op

section DOp
variable {α} {β : α → α → Sort _} (op : {{a b c : α}} → β b c → β a b → β a c) (inv : outParam ({{a b : α}} → β a b → β b a)) (id : outParam ({a : α} → β a a))

public class DOpAssoc : Prop where
  protected dop_assoc {{a b c d}} (x : β c d) (y : β b c) (z : β a b) : op (op x y) z = op x (op y z)
public abbrev dop_assoc [self : DOpAssoc op] := self.dop_assoc

public class DOpLeftId : Prop where
  protected dop_left_id {{a b}} (x : β a b) : op id x = x
public abbrev dop_left_id {id : {a : α} → β a a} [self : DOpLeftId op id] := self.dop_left_id

public class DOpRightId : Prop where
  protected dop_right_id {{a b}} (x : β a b) : op x id = x
public abbrev dop_right_id (op) {id : {a : α} → β a a} [self : DOpRightId op id] := self.dop_right_id

public class DOpLeftInv : Prop where
  protected dop_left_inv {{a b}} (x : β a b) : op (inv x) x = id
public abbrev dop_left_inv {inv} {id : {a : α} → β a a} [self : DOpLeftInv op inv id] := self.dop_left_inv

public class DOpRightInv : Prop where
  protected dop_right_inv {{a b}} (x : β a b) : op x (inv x) = id
public abbrev dop_right_inv {inv} {id : {a : α} → β a a} [self : DOpRightInv op inv id] := self.dop_right_inv

public class DOpLeftCancel : Prop where
  protected dop_left_cancel {{a b c}} (x : β b c) {y z : β a b} : op x y = op x z → y = z
public abbrev dop_left_cancel [self : DOpLeftCancel op] := self.dop_left_cancel

public class DOpRightCancel : Prop where
  protected dop_right_cancel {{a b c}} (x : β a b) {y z : β b c} : op y x = op z x → y = z
public abbrev dop_right_cancel [self : DOpRightCancel op] := self.dop_right_cancel

end DOp

section Inv
variable {α} (inv : α → α) (op : outParam (α → α → α)) (id : outParam α)

public class InvOp : Prop where
  protected inv_op (x y) : inv (op x y) = op (inv y) (inv x)
public abbrev inv_op {op} [self : InvOp inv op] := self.inv_op

public class InvHom : Prop where
  protected inv_hom (x y) : inv (op x y) = op (inv x) (inv y)
public abbrev inv_hom {op} [self : InvHom inv op] := self.inv_hom

public class InvInvol : Prop where
  protected inv_invol (x) : inv (inv x) = x
public abbrev inv_invol [self : InvInvol inv] := self.inv_invol

public class InvId : Prop where
  protected inv_id : inv id = id
public abbrev inv_id {id} [self : InvId inv id] := self.inv_id

end Inv

section DInv
variable {α} {β : α → α → Sort _} (inv : {{a b : α}} → β a b → β b a) (op : outParam ({{a b c : α}} → β b c → β a b → β a c)) (id : outParam ({a : α} → β a a))

public class DInvOp : Prop where
  protected dinv_op {{a b c}} (x : β a b) (y : β c a) : inv (op x y) = op (inv y) (inv x)
public abbrev dinv_op {op} [self : DInvOp inv op] := self.dinv_op

public class DInvInvol : Prop where
  protected dinv_invol {{a b}} (x : β a b) : inv (inv x) = x
public abbrev dinv_invol [self : DInvInvol inv] := self.dinv_invol

public class DInvId : Prop where
  protected dinv_id {{a}} : inv (id : β a a) = id
public abbrev dinv_id {id : {a : α} → β a a} [self : DInvId inv id] := self.dinv_id

end DInv

section AddMul
variable (α)
  [HAdd α α α] [Neg α] [OfNat α (nat_lit 0)]
  [HMul α α α] [Inv α] [OfNat α (nat_lit 1)]

public abbrev add_assoc [self : OpAssoc (.+.:α→α→α)] := self.op_assoc
public abbrev add_comm [self : OpComm (.+.:α→α→α)] := self.op_comm
public abbrev add_left_comm [self : OpLeftComm (.+.:α→α→α)] := self.op_left_comm
public abbrev add_right_comm [self : OpRightComm (.+.:α→α→α)] := self.op_right_comm
public abbrev add_cross_comm [self : OpCrossComm (.+.:α→α→α)] := self.op_cross_comm
public abbrev add_zero_left [self : OpLeftId (.+.:α→α→α) 0] := self.op_left_id
public abbrev add_zero_right [self : OpRightId (.+.:α→α→α) 0] := self.op_right_id
public abbrev add_neg_left [self : OpLeftInv (.+.:α→α→α) (-.) 0] := self.op_left_inv
public abbrev add_neg_right [self : OpRightInv (.+.:α→α→α) (-.) 0] := self.op_right_inv

public abbrev neg_add [self : InvHom (-.:α→α) (.+.)] := self.inv_hom
public abbrev neg_neg [self : InvInvol (-.:α→α)] := self.inv_invol
public abbrev neg_zero [self : InvId (-.:α→α) 0] := self.inv_id

public abbrev mul_assoc [self : OpAssoc (.*.:α→α→α)] := self.op_assoc
public abbrev mul_comm [self : OpComm (.*.:α→α→α)] := self.op_comm
public abbrev mul_left_comm [self : OpLeftComm (.*.:α→α→α)] := self.op_left_comm
public abbrev mul_right_comm [self : OpRightComm (.*.:α→α→α)] := self.op_right_comm
public abbrev mul_cross_comm [self : OpCrossComm (.*.:α→α→α)] := self.op_cross_comm
public abbrev mul_one_left [self : OpLeftId (.*.:α→α→α) 1] := self.op_left_id
public abbrev mul_one_right [self : OpRightId (.*.:α→α→α) 1] := self.op_right_id
public abbrev mul_inv_left [self : OpLeftInv (.*.:α→α→α) (.⁻¹) 1] := self.op_left_inv
public abbrev mul_inv_right [self : OpRightInv (.*.:α→α→α) (.⁻¹) 1] := self.op_right_inv
public abbrev mul_left_distrib [self : OpLeftDistrib (.*.:α→α→α) (.+.)] := self.op_left_distrib
public abbrev mul_right_distrib [self : OpRightDistrib (.*.:α→α→α) (.+.)] := self.op_right_distrib
public abbrev mul_zero_left [self : OpLeftNil (.*.:α→α→α) 0] := self.op_left_nil
public abbrev mul_zero_right [self : OpRightNil (.*.:α→α→α) 0] := self.op_right_nil

public abbrev inv_mul [self : InvOp (.⁻¹:α→α) (.*.)] := self.inv_op
public abbrev inv_inv [self : InvInvol (.⁻¹:α→α)] := self.inv_invol
public abbrev inv_one [self : InvId (.⁻¹:α→α) 1] := self.inv_id

end AddMul

end Equational
