/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-! Classes for single identities, such as associativity or the existence of inverses. The theories
are built from them, and lemmas can ask for just the identities that they use. The classes whose
name starts with `D` are about the composition of arrows, where the operation has dependent types.
-/

namespace Equational

section Hom
variable {α β} (hom : α → β)
  (ct₁ : outParam α) (ct₂ : outParam β)
  (fn₁ : outParam (α → α)) (fn₂ : outParam (β → β))
  (op₁ : outParam (α → α → α)) (op₂ : outParam (β → β → β))

/-- The map `hom` sends the constant `ct₁` to `ct₂`: `hom ct₁ = ct₂`. -/
public class HomCt : Prop where
  protected hom_ct : hom ct₁ = ct₂
/-- `hom ct₁ = ct₂`, if `hom` preserves the constant. -/
public abbrev hom_ct {ct₁ ct₂} [self : HomCt hom ct₁ ct₂] := self.hom_ct

/-- The map `hom` sends the unary operation `fn₁` to `fn₂`: `hom (fn₁ x) = fn₂ (hom x)`. -/
public class HomFn : Prop where
  protected hom_fn (x) : hom (fn₁ x) = fn₂ (hom x)
/-- `hom (fn₁ x) = fn₂ (hom x)`, if `hom` preserves the unary operation. -/
public abbrev hom_fn {fn₁ fn₂} [self : HomFn hom fn₁ fn₂] := self.hom_fn

/-- The map `hom` sends the binary operation `op₁` to `op₂`:
`hom (op₁ x y) = op₂ (hom x) (hom y)`. -/
public class HomOp : Prop where
  protected hom_op (x y) : hom (op₁ x y) = op₂ (hom x) (hom y)
/-- `hom (op₁ x y) = op₂ (hom x) (hom y)`, if `hom` preserves the binary operation. -/
public abbrev hom_op {op₁ op₂} [self : HomOp hom op₁ op₂] := self.hom_op

end Hom

section Fn
variable {α} (fn : α → α) (ct : outParam α) (fn' : outParam (α → α))

/-- The function `fn` fixes `ct`: `fn ct = ct`. -/
public class FnFix : Prop where
  protected fn_fix : fn ct = ct
/-- `fn ct = ct`, if `ct` is a fixed point of `fn`. -/
public abbrev fn_fix {ct} [self : FnFix fn ct] := self.fn_fix

/-- The functions `fn` and `fn'` commute: `fn (fn' x) = fn' (fn x)`. -/
public class FnComm : Prop where
  protected fn_comm (x) : fn (fn' x) = fn' (fn x)
/-- `fn (fn' x) = fn' (fn x)`, if `fn` and `fn'` commute. -/
public abbrev fn_comm {fn'} [self : FnComm fn fn'] := self.fn_comm

/-- The function `fn'` is a left inverse of `fn`: `fn' (fn x) = x`. -/
public class FnLeftInv : Prop where
  protected fn_left_inv (x) : fn' (fn x) = x
/-- `fn' (fn x) = x`, if `fn'` is a left inverse of `fn`. -/
public abbrev fn_left_inv {fn'} [self : FnLeftInv fn fn'] := self.fn_left_inv

/-- The function `fn'` is a right inverse of `fn`: `fn (fn' x) = x`. -/
public class FnRightInv : Prop where
  protected fn_right_inv (x) : fn (fn' x) = x
/-- `fn (fn' x) = x`, if `fn'` is a right inverse of `fn`. -/
public abbrev fn_right_inv {fn'} [self : FnRightInv fn fn'] := self.fn_right_inv

/-- The function `fn` is idempotent: `fn (fn x) = fn x`. -/
public class FnIdem : Prop where
  protected fn_idem (x) : fn (fn x) = fn x
/-- `fn (fn x) = fn x`, if `fn` is idempotent. -/
public abbrev fn_idem [self : FnIdem fn] := self.fn_idem

/-- The function `fn` is an involution: `fn (fn x) = x`. -/
public class FnInvol : Prop where
  protected fn_invol (x) : fn (fn x) = x
/-- `fn (fn x) = x`, if `fn` is an involution. -/
public abbrev fn_invol [self : FnInvol fn] := self.fn_invol

end Fn

section Op
variable {α} (op : α → α → α) (op' : outParam (α → α → α)) (inv : outParam (α → α))
  (id : outParam α) (nil : outParam α)

local macro_rules
  | `($x + $y) => `(op' $x $y)
  | `($x • $y) => `(op $x $y)
  | `($x⁻¹) => `(inv $x)
  | `(1) => `(id)

/-- The operation `op` is associative: `op (op x y) z = op x (op y z)`. -/
public class OpAssoc : Prop where
  protected op_assoc (x y z) : (x • y) • z = x • (y • z)
/-- `op (op x y) z = op x (op y z)`, if `op` is associative. -/
public abbrev op_assoc [self : OpAssoc op] := self.op_assoc

/-- The operation `op` is commutative: `op x y = op y x`. -/
public class OpComm : Prop where
  protected op_comm (x y) : x • y = y • x
/-- `op x y = op y x`, if `op` is commutative. -/
public abbrev op_comm [self : OpComm op] := self.op_comm

/-- The operation `op` is left commutative: `op x (op y z) = op y (op x z)`. -/
public class OpLeftComm : Prop where
  protected op_left_comm (x y z) : x • (y • z) = y • (x • z)
/-- `op x (op y z) = op y (op x z)`, if `op` is left commutative. -/
public abbrev op_left_comm [self : OpLeftComm op] := self.op_left_comm

/-- The operation `op` is right commutative: `op (op x y) z = op (op x z) y`. -/
public class OpRightComm : Prop where
  protected op_right_comm (x y z) : (x • y) • z = (x • z) • y
/-- `op (op x y) z = op (op x z) y`, if `op` is right commutative. -/
public abbrev op_right_comm [self : OpRightComm op] := self.op_right_comm

/-- The two middle terms can be exchanged in a product of products:
`op (op x₁ x₂) (op y₁ y₂) = op (op x₁ y₁) (op x₂ y₂)`. -/
public class OpCrossComm : Prop where
  protected op_cross_comm (x₁ x₂ y₁ y₂) : (x₁ • x₂) • (y₁ • y₂) = (x₁ • y₁) • (x₂ • y₂)
/-- `op (op x₁ x₂) (op y₁ y₂) = op (op x₁ y₁) (op x₂ y₂)`, if the middle terms can be exchanged. -/
public abbrev op_cross_comm [self : OpCrossComm op] := self.op_cross_comm

/-- The element `id` is a left identity for the operation `op`: `op id x = x`. -/
public class OpLeftId : Prop where
  protected op_left_id (x) : 1 • x = x
/-- `op id x = x`, if `id` is a left identity for `op`. -/
public abbrev op_left_id {id} [self : OpLeftId op id] := self.op_left_id

/-- The element `id` is a right identity for the operation `op`: `op x id = x`. -/
public class OpRightId : Prop where
  protected op_right_id (x) : x • 1 = x
/-- `op x id = x`, if `id` is a right identity for `op`. -/
public abbrev op_right_id {id} [self : OpRightId op id] := self.op_right_id

/-- The function `inv` gives left inverses for the operation `op`: `op (inv x) x = id`. -/
public class OpLeftInv : Prop where
  protected op_left_inv (x) : x⁻¹ • x = 1
/-- `op (inv x) x = id`, if `inv` gives left inverses for `op`. -/
public abbrev op_left_inv {inv id} [self : OpLeftInv op inv id] := self.op_left_inv

/-- The function `inv` gives right inverses for the operation `op`: `op x (inv x) = id`. -/
public class OpRightInv : Prop where
  protected op_right_inv (x) : x • x⁻¹ = 1
/-- `op x (inv x) = id`, if `inv` gives right inverses for `op`. -/
public abbrev op_right_inv {inv id} [self : OpRightInv op inv id] := self.op_right_inv

/-- The element `nil` is absorbing on the left: `op nil x = nil`. -/
public class OpLeftNil : Prop where
  protected op_left_nil (x) : nil • x = nil
/-- `op nil x = nil`, if `nil` is absorbing on the left. -/
public abbrev op_left_nil {nil} [self : OpLeftNil op nil] := self.op_left_nil

/-- The element `nil` is absorbing on the right: `op x nil = nil`. -/
public class OpRightNil : Prop where
  protected op_right_nil (x) : x • nil = nil
/-- `op x nil = nil`, if `nil` is absorbing on the right. -/
public abbrev op_right_nil {nil} [self : OpRightNil op nil] := self.op_right_nil

/-- The operation `op` is left cancellative: `op x y = op x z → y = z`. -/
public class OpLeftCancel : Prop where
  protected op_left_cancel (x) {y z} : x • y = x • z → y = z
/-- `op x y = op x z → y = z`, if `op` is left cancellative. -/
public abbrev op_left_cancel [self : OpLeftCancel op] := self.op_left_cancel

/-- The operation `op` is right cancellative: `op y x = op z x → y = z`. -/
public class OpRightCancel : Prop where
  protected op_right_cancel (x) {y z} : y • x = z • x → y = z
/-- `op y x = op z x → y = z`, if `op` is right cancellative. -/
public abbrev op_right_cancel [self : OpRightCancel op] := self.op_right_cancel

/-- The operation `op` distributes over `op'` from the left:
`op x (op' y z) = op' (op x y) (op x z)`. -/
public class OpLeftDistrib : Prop where
  protected op_left_distrib (x y z) : x • (y + z) = x • y + x • z
/-- `op x (op' y z) = op' (op x y) (op x z)`, if `op` distributes over `op'` from the left. -/
public abbrev op_left_distrib {op'} [self : OpLeftDistrib op op'] := self.op_left_distrib

/-- The operation `op` distributes over `op'` from the right:
`op (op' x y) z = op' (op x z) (op y z)`. -/
public class OpRightDistrib : Prop where
  protected op_right_distrib (x y z) : (x + y) • z = x • z + y • z
/-- `op (op' x y) z = op' (op x z) (op y z)`, if `op` distributes over `op'` from the right. -/
public abbrev op_right_distrib {op'} [self : OpRightDistrib op op'] := self.op_right_distrib

end Op

section DOp
variable {α} {β : α → α → Sort _} (op : {{a b c : α}} → β b c → β a b → β a c)
  (inv : outParam ({{a b : α}} → β a b → β b a)) (id : outParam ({a : α} → β a a))

/-- The dependent operation `op` is associative: `op (op x y) z = op x (op y z)`. -/
public class DOpAssoc : Prop where
  protected dop_assoc {{a b c d}} (x : β c d) (y : β b c) (z : β a b) : op (op x y) z =
    op x (op y z)
/-- `op (op x y) z = op x (op y z)`, if `op` is associative. -/
public abbrev dop_assoc [self : DOpAssoc op] := self.dop_assoc

/-- The element `id` is a left identity for the dependent operation `op`: `op id x = x`. -/
public class DOpLeftId : Prop where
  protected dop_left_id {{a b}} (x : β a b) : op id x = x
/-- `op id x = x`, if `id` is a left identity for `op`. -/
public abbrev dop_left_id {id : {a : α} → β a a} [self : DOpLeftId op id] := self.dop_left_id

/-- The element `id` is a right identity for the dependent operation `op`: `op x id = x`. -/
public class DOpRightId : Prop where
  protected dop_right_id {{a b}} (x : β a b) : op x id = x
/-- `op x id = x`, if `id` is a right identity for `op`. -/
public abbrev dop_right_id (op) {id : {a : α} → β a a} [self : DOpRightId op id] :=
  self.dop_right_id

/-- The function `inv` gives left inverses for the dependent operation `op`: `op (inv x) x = id`. -/
public class DOpLeftInv : Prop where
  protected dop_left_inv {{a b}} (x : β a b) : op (inv x) x = id
/-- `op (inv x) x = id`, if `inv` gives left inverses for `op`. -/
public abbrev dop_left_inv {inv} {id : {a : α} → β a a} [self : DOpLeftInv op inv id] :=
  self.dop_left_inv

/-- The function `inv` gives right inverses for the dependent operation `op`:
`op x (inv x) = id`. -/
public class DOpRightInv : Prop where
  protected dop_right_inv {{a b}} (x : β a b) : op x (inv x) = id
/-- `op x (inv x) = id`, if `inv` gives right inverses for `op`. -/
public abbrev dop_right_inv {inv} {id : {a : α} → β a a} [self : DOpRightInv op inv id] :=
  self.dop_right_inv

/-- The dependent operation `op` is left cancellative: `op x y = op x z → y = z`. -/
public class DOpLeftCancel : Prop where
  protected dop_left_cancel {{a b c}} (x : β b c) {y z : β a b} : op x y = op x z → y = z
/-- `op x y = op x z → y = z`, if `op` is left cancellative. -/
public abbrev dop_left_cancel [self : DOpLeftCancel op] := self.dop_left_cancel

/-- The dependent operation `op` is right cancellative: `op y x = op z x → y = z`. -/
public class DOpRightCancel : Prop where
  protected dop_right_cancel {{a b c}} (x : β a b) {y z : β b c} : op y x = op z x → y = z
/-- `op y x = op z x → y = z`, if `op` is right cancellative. -/
public abbrev dop_right_cancel [self : DOpRightCancel op] := self.dop_right_cancel

end DOp

section Inv
variable {α} (inv : α → α) (op : outParam (α → α → α)) (id : outParam α)

/-- The function `inv` reverses the operation `op`: `inv (op x y) = op (inv y) (inv x)`. -/
public class InvOp : Prop where
  protected inv_op (x y) : inv (op x y) = op (inv y) (inv x)
/-- `inv (op x y) = op (inv y) (inv x)`, if `inv` reverses `op`. -/
public abbrev inv_op {op} [self : InvOp inv op] := self.inv_op

/-- The function `inv` preserves the operation `op`: `inv (op x y) = op (inv x) (inv y)`. -/
public class InvHom : Prop where
  protected inv_hom (x y) : inv (op x y) = op (inv x) (inv y)
/-- `inv (op x y) = op (inv x) (inv y)`, if `inv` preserves `op`. -/
public abbrev inv_hom {op} [self : InvHom inv op] := self.inv_hom

/-- The function `inv` is an involution: `inv (inv x) = x`. -/
public class InvInvol : Prop where
  protected inv_invol (x) : inv (inv x) = x
/-- `inv (inv x) = x`, if `inv` is an involution. -/
public abbrev inv_invol [self : InvInvol inv] := self.inv_invol

/-- The function `inv` fixes the identity: `inv id = id`. -/
public class InvId : Prop where
  protected inv_id : inv id = id
/-- `inv id = id`, if `inv` fixes the identity. -/
public abbrev inv_id {id} [self : InvId inv id] := self.inv_id

end Inv

section DInv
variable {α} {β : α → α → Sort _} (inv : {{a b : α}} → β a b → β b a)
  (op : outParam ({{a b c : α}} → β b c → β a b → β a c)) (id : outParam ({a : α} → β a a))

/-- The dependent function `inv` reverses the operation `op`:
`inv (op x y) = op (inv y) (inv x)`. -/
public class DInvOp : Prop where
  protected dinv_op {{a b c}} (x : β a b) (y : β c a) : inv (op x y) = op (inv y) (inv x)
/-- `inv (op x y) = op (inv y) (inv x)`, if `inv` reverses `op`. -/
public abbrev dinv_op {op} [self : DInvOp inv op] := self.dinv_op

/-- The dependent function `inv` is an involution: `inv (inv x) = x`. -/
public class DInvInvol : Prop where
  protected dinv_invol {{a b}} (x : β a b) : inv (inv x) = x
/-- `inv (inv x) = x`, if `inv` is an involution. -/
public abbrev dinv_invol [self : DInvInvol inv] := self.dinv_invol

/-- The dependent function `inv` fixes the identity: `inv id = id`. -/
public class DInvId : Prop where
  protected dinv_id {{a}} : inv (id : β a a) = id
/-- `inv id = id`, if `inv` fixes the identity. -/
public abbrev dinv_id {id : {a : α} → β a a} [self : DInvId inv id] := self.dinv_id

end DInv

section AddMul
variable (α)
  [HAdd α α α] [Neg α] [OfNat α (nat_lit 0)]
  [HMul α α α] [Inv α] [OfNat α (nat_lit 1)]

/-- Addition is associative: `(x + y) + z = x + (y + z)`. -/
public abbrev add_assoc [self : OpAssoc (.+.:α→α→α)] := self.op_assoc
/-- Addition is commutative: `x + y = y + x`. -/
public abbrev add_comm [self : OpComm (.+.:α→α→α)] := self.op_comm
/-- Addition is left commutative: `x + (y + z) = y + (x + z)`. -/
public abbrev add_left_comm [self : OpLeftComm (.+.:α→α→α)] := self.op_left_comm
/-- Addition is right commutative: `(x + y) + z = (x + z) + y`. -/
public abbrev add_right_comm [self : OpRightComm (.+.:α→α→α)] := self.op_right_comm
/-- The middle terms of a sum of sums can be exchanged:
`(x₁ + x₂) + (y₁ + y₂) = (x₁ + y₁) + (x₂ + y₂)`. -/
public abbrev add_cross_comm [self : OpCrossComm (.+.:α→α→α)] := self.op_cross_comm
/-- Zero is a left identity for addition: `0 + x = x`. -/
public abbrev add_zero_left [self : OpLeftId (.+.:α→α→α) 0] := self.op_left_id
/-- Zero is a right identity for addition: `x + 0 = x`. -/
public abbrev add_zero_right [self : OpRightId (.+.:α→α→α) 0] := self.op_right_id
/-- Negation gives left inverses for addition: `-x + x = 0`. -/
public abbrev add_neg_left [self : OpLeftInv (.+.:α→α→α) (-.) 0] := self.op_left_inv
/-- Negation gives right inverses for addition: `x + -x = 0`. -/
public abbrev add_neg_right [self : OpRightInv (.+.:α→α→α) (-.) 0] := self.op_right_inv

/-- Negation preserves addition: `-(x + y) = -x + -y`. -/
public abbrev neg_add [self : InvHom (-.:α→α) (.+.)] := self.inv_hom
/-- Negation is an involution: `- -x = x`. -/
public abbrev neg_neg [self : InvInvol (-.:α→α)] := self.inv_invol
/-- Negation fixes zero: `-0 = 0`. -/
public abbrev neg_zero [self : InvId (-.:α→α) 0] := self.inv_id

/-- Multiplication is associative: `(x * y) * z = x * (y * z)`. -/
public abbrev mul_assoc [self : OpAssoc (.*.:α→α→α)] := self.op_assoc
/-- Multiplication is commutative: `x * y = y * x`. -/
public abbrev mul_comm [self : OpComm (.*.:α→α→α)] := self.op_comm
/-- Multiplication is left commutative: `x * (y * z) = y * (x * z)`. -/
public abbrev mul_left_comm [self : OpLeftComm (.*.:α→α→α)] := self.op_left_comm
/-- Multiplication is right commutative: `(x * y) * z = (x * z) * y`. -/
public abbrev mul_right_comm [self : OpRightComm (.*.:α→α→α)] := self.op_right_comm
/-- The middle terms of a product of products can be exchanged:
`(x₁ * x₂) * (y₁ * y₂) = (x₁ * y₁) * (x₂ * y₂)`. -/
public abbrev mul_cross_comm [self : OpCrossComm (.*.:α→α→α)] := self.op_cross_comm
/-- One is a left identity for multiplication: `1 * x = x`. -/
public abbrev mul_one_left [self : OpLeftId (.*.:α→α→α) 1] := self.op_left_id
/-- One is a right identity for multiplication: `x * 1 = x`. -/
public abbrev mul_one_right [self : OpRightId (.*.:α→α→α) 1] := self.op_right_id
/-- Inversion gives left inverses for multiplication: `x⁻¹ * x = 1`. -/
public abbrev mul_inv_left [self : OpLeftInv (.*.:α→α→α) (.⁻¹) 1] := self.op_left_inv
/-- Inversion gives right inverses for multiplication: `x * x⁻¹ = 1`. -/
public abbrev mul_inv_right [self : OpRightInv (.*.:α→α→α) (.⁻¹) 1] := self.op_right_inv
/-- Multiplication distributes over addition from the left: `x * (y + z) = x * y + x * z`. -/
public abbrev mul_left_distrib [self : OpLeftDistrib (.*.:α→α→α) (.+.)] := self.op_left_distrib
/-- Multiplication distributes over addition from the right: `(x + y) * z = x * z + y * z`. -/
public abbrev mul_right_distrib [self : OpRightDistrib (.*.:α→α→α) (.+.)] := self.op_right_distrib
/-- Zero is absorbing on the left: `0 * x = 0`. -/
public abbrev mul_zero_left [self : OpLeftNil (.*.:α→α→α) 0] := self.op_left_nil
/-- Zero is absorbing on the right: `x * 0 = 0`. -/
public abbrev mul_zero_right [self : OpRightNil (.*.:α→α→α) 0] := self.op_right_nil

/-- Inversion reverses multiplication: `(x * y)⁻¹ = y⁻¹ * x⁻¹`. -/
public abbrev inv_mul [self : InvOp (.⁻¹:α→α) (.*.)] := self.inv_op
/-- Inversion is an involution: `x⁻¹⁻¹ = x`. -/
public abbrev inv_inv [self : InvInvol (.⁻¹:α→α)] := self.inv_invol
/-- Inversion fixes one: `1⁻¹ = 1`. -/
public abbrev inv_one [self : InvId (.⁻¹:α→α) 1] := self.inv_id

end AddMul

end Equational
