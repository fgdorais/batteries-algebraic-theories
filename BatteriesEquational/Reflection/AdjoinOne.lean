/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Instances
public import BatteriesEquational.Morphisms
import BatteriesEquational.Reflection.CommGroup
import BatteriesEquational.Reflection.CommMonoid
import all BatteriesEquational.Reflection.Polynomial

/-! Adjoining a one to a rig.

This module is internal and has no public declarations. The rig needs an action by a unital
commutative rig `κ`, which provides the multiples of the new one. In practice, `κ` is `Nat` or
`Int`. -/

namespace Equational.Internal

/-- Multiplication of the elements of a rig by those of a unital commutative rig, which commute with
everything. -/
structure Action {κ β : Type _} (k : UnitalRigSig κ) (s : RigSig β) (act : κ → β → β) : Prop where
  add_act (m n x) : act (k.add m n) x = s.add (act m x) (act n x)
  mul_act (m n x) : act (k.mul m n) x = act m (act n x)
  one_act (x) : act k.one x = x
  act_add (n x y) : act n (s.add x y) = s.add (act n x) (act n y)
  act_mul (n x y) : act n (s.mul x y) = s.mul (act n x) y
  mul_act_right (n x y) : s.mul x (act n y) = act n (s.mul x y)
  zero_act (x) : act k.zero x = s.zero
  act_zero (n) : act n s.zero = s.zero

/-- Adjoin a one: `(n, x)` stands for `n + x`. -/
def adjoinOne {κ β : Type _} (k : UnitalRigSig κ) (s : RigSig β) (act : κ → β → β) :
    UnitalRigSig (κ × β) where
  add a b := (k.add a.1 b.1, s.add a.2 b.2)
  mul a b := (k.mul a.1 b.1, s.add (s.add (act a.1 b.2) (act b.1 a.2)) (s.mul a.2 b.2))
  zero := (k.zero, s.zero)
  one := (k.one, s.zero)

section Laws
variable {κ β : Type _} {k : UnitalRigSig κ} {s : RigSig β} {act : κ → β → β} [UnitalCommRig k]

theorem adjoinOne_add (x y : β) :
    (adjoinOne k s act).add (k.zero, x) (k.zero, y) = (k.zero, s.add x y) :=
  congrArg (·, _) (op_right_id k.add _)

theorem adjoinOne_mul (h : Action k s act) [Rig s] (x y : β) :
    (adjoinOne k s act).mul (k.zero, x) (k.zero, y) = (k.zero, s.mul x y) := by
  simp only [adjoinOne, h.zero_act, op_left_nil k.mul, op_left_id s.add]

theorem adjoinOne_unitalRig (h : Action k s act) [Rig s] : UnitalRig (adjoinOne k s act) where
  add_assoc _ _ _ := Prod.ext (op_assoc k.add ..) (op_assoc s.add ..)
  add_comm _ _ := Prod.ext (op_comm k.add ..) (op_comm s.add ..)
  add_right_id _ := Prod.ext (op_right_id k.add _) (op_right_id s.add _)
  mul_assoc a b c := by
    apply Prod.ext (op_assoc k.mul ..)
    simp only [adjoinOne, h.act_add, h.mul_act, ← h.act_mul, h.mul_act_right, op_left_distrib s.mul,
      op_right_distrib s.mul, op_assoc s.mul]
    rw [← h.mul_act c.1 a.1, ← h.mul_act c.1 b.1, op_comm k.mul c.1 a.1, op_comm k.mul c.1 b.1,
      h.mul_act, h.mul_act]
    reflect s.toAddMonoidSig
  mul_left_distrib a b c := by
    apply Prod.ext (op_left_distrib k.mul ..)
    simp only [adjoinOne, h.add_act, h.act_add, op_left_distrib s.mul]
    reflect s.toAddMonoidSig
  mul_right_distrib a b c := by
    apply Prod.ext (op_right_distrib k.mul ..)
    simp only [adjoinOne, h.add_act, h.act_add, op_right_distrib s.mul]
    reflect s.toAddMonoidSig
  mul_left_id a := by
    apply Prod.ext (op_left_id k.mul _)
    show s.add (s.add (act k.one a.2) (act a.1 s.zero)) (s.mul s.zero a.2) = a.2
    rw [h.act_zero, h.one_act, op_left_nil s.mul, op_right_id s.add, op_right_id s.add]
  mul_right_id a := by
    apply Prod.ext (op_right_id k.mul _)
    show s.add (s.add (act a.1 s.zero) (act k.one a.2)) (s.mul a.2 s.zero) = a.2
    rw [h.act_zero, h.one_act, op_right_nil s.mul, op_left_id s.add, op_right_id s.add]
  mul_left_zero a := by
    apply Prod.ext (op_left_nil k.mul _)
    simp only [adjoinOne, h.act_zero, h.zero_act, op_left_nil s.mul, op_left_id s.add]
  mul_right_zero a := by
    apply Prod.ext (op_right_nil k.mul _)
    simp only [adjoinOne, h.act_zero, h.zero_act, op_right_nil s.mul, op_left_id s.add]

theorem adjoinOne_unitalCommRig (h : Action k s act) [CommRig s] :
    UnitalCommRig (adjoinOne k s act) :=
  have := adjoinOne_unitalRig h
  have : OpComm (adjoinOne k s act).mul := ⟨fun a b => by
    apply Prod.ext (op_comm k.mul ..)
    simp only [adjoinOne, op_comm s.mul b.2]
    rw [op_comm s.add (act a.1 b.2)]⟩
  UnitalCommRig.infer _

end Laws

section Hom
variable {κ β γ : Type _} (k : UnitalRigSig κ) (s : RigSig β) (t : RigSig γ) (act : κ → β → β)
  (act' : κ → γ → γ)

instance adjoinOne_fst : UnitalRigHom (adjoinOne k s act) k Prod.fst where
  add_hom _ _ := rfl
  mul_hom _ _ := rfl
  zero_hom := rfl
  one_hom := rfl

/-- A homomorphism of rigs that keeps the action extends to the rigs with a one. -/
theorem adjoinOne_map (h : β → γ) [hh : RigHom s t h]
    (w : ∀ n x, h (act n x) = act' n (h x)) :
    UnitalRigHom (adjoinOne k s act) (adjoinOne k t act') (Prod.map id h) where
  add_hom _ _ := Prod.ext rfl (hh.add_hom ..)
  mul_hom _ _ := Prod.ext rfl <| by
    simp only [adjoinOne, Prod.map, hh.add_hom, hh.mul_hom, w, id]
  zero_hom := Prod.ext rfl hh.zero_hom
  one_hom := Prod.ext rfl hh.zero_hom

/-- A homomorphism to a unital rig extends when the multiples are products there, and commute with
everything. -/
theorem adjoinOne_extend (u : UnitalRigSig γ) [UnitalRig u] (c : κ → γ) [hc : UnitalRigHom k u c]
    (central : ∀ n x, u.mul (c n) x = u.mul x (c n))
    (h : β → γ) [hh : RigHom s u.toRigSig h] (w : ∀ n x, h (act n x) = u.mul (c n) (h x)) :
    UnitalRigHom (adjoinOne k s act) u (fun a => u.add (c a.1) (h a.2)) where
  add_hom a b := by
    simp only [adjoinOne, hc.add_hom, hh.add_hom]
    exact op_cross_comm u.add ..
  mul_hom a b := by
    simp only [adjoinOne, hc.mul_hom, hh.add_hom, hh.mul_hom, w, op_left_distrib u.mul,
      op_right_distrib u.mul]
    rw [← central b.1 (h a.2)]
    reflect u.toAddMonoidSig
  zero_hom := (congr (congrArg u.add hc.zero_hom) hh.zero_hom).trans (op_right_id u.add _)
  one_hom := (congr (congrArg u.add hc.one_hom) hh.zero_hom).trans (op_right_id u.add _)

end Hom

section NatMul
variable {β : Type _} (s : RigSig β)

/-- Multiples by natural numbers. -/
def natMul : Nat → β → β
| 0, _ => s.zero
| n+1, x => s.add (natMul n x) x

theorem natMul_add [Rig s] (x : β) (m : Nat) :
    ∀ n, natMul s (m + n) x = s.add (natMul s m x) (natMul s n x)
| 0 => (op_right_id s.add _).symm
| n+1 => by rw [← Nat.add_assoc, natMul, natMul, natMul_add x m n, op_assoc s.add]

theorem natMul_mul [Rig s] (n : Nat) (x y : β) :
    natMul s n (s.mul x y) = s.mul (natMul s n x) y := by
  induction n with
  | zero => exact (op_left_nil s.mul _).symm
  | succ n ih => rw [natMul, natMul, ih, op_right_distrib s.mul]

theorem mul_natMul [Rig s] (n : Nat) (x y : β) :
    s.mul x (natMul s n y) = natMul s n (s.mul x y) := by
  induction n with
  | zero => exact op_right_nil s.mul _
  | succ n ih => rw [natMul, natMul, op_left_distrib s.mul, ih]

/-- The multiples by natural numbers are an action on any rig. -/
theorem natMul_action [Rig s] : Action Nat.sig s (natMul s) where
  add_act m n x := natMul_add s x m n
  mul_act m n x := by
    show natMul s (m * n) x = _
    induction m with
    | zero => rw [Nat.zero_mul]; rfl
    | succ m ih => rw [Nat.succ_mul, natMul_add, ih]; rfl
  one_act x := op_left_id s.add x
  act_add n x y := by
    induction n with
    | zero => exact (op_right_id s.add _).symm
    | succ n ih => rw [natMul, natMul, natMul, ih]; exact op_cross_comm s.add ..
  act_mul := natMul_mul s
  mul_act_right := mul_natMul s
  zero_act _ := rfl
  act_zero n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [natMul, ih, op_right_id s.add]

/-- Homomorphisms keep multiples by natural numbers. -/
theorem hom_natMul {γ : Type _} (t : RigSig γ) (h : β → γ) [hh : RigHom s t h] :
    ∀ n x, h (natMul s n x) = natMul t n (h x)
| 0, _ => hh.zero_hom
| n+1, x => (hh.add_hom ..).trans (congrArg (t.add · _) (hom_natMul t h n x))

/-- In a unital rig, multiples are products with a multiple of one. -/
theorem natMul_eq_mul (u : UnitalRigSig β) [UnitalRig u] (n : Nat) (x : β) :
    natMul u.toRigSig n x = u.mul (natMul u.toRigSig n u.one) x := by
  rw [← (natMul_action u.toRigSig).act_mul]
  exact congrArg _ (op_left_id u.mul x).symm

/-- The multiples of one commute with everything. -/
theorem natMul_one_comm (u : UnitalRigSig β) [UnitalRig u] (n : Nat) (x : β) :
    u.mul (natMul u.toRigSig n u.one) x = u.mul x (natMul u.toRigSig n u.one) := by
  rw [← natMul_eq_mul]
  exact ((mul_natMul u.toRigSig n x u.one).trans (congrArg _ (op_right_id u.mul x))).symm

instance natMul_one (u : UnitalRigSig β) [UnitalRig u] :
    UnitalRigHom Nat.sig u (natMul u.toRigSig · u.one) where
  add_hom m n := natMul_add u.toRigSig u.one m n
  mul_hom m n := ((natMul_action u.toRigSig).mul_act m n u.one).trans (natMul_eq_mul ..)
  zero_hom := rfl
  one_hom := op_left_id u.add _

/-- The natural numbers have only one homomorphism to a unital rig. -/
theorem hom_eq_natMul_one (u : UnitalRigSig β) (h : Nat → β) [hh : UnitalRigHom Nat.sig u h] :
    ∀ n, h n = natMul u.toRigSig n u.one
| 0 => hh.zero_hom
| n+1 => by
  rw [natMul, ← hom_eq_natMul_one u h n, ← UnitalRigHom.one Nat.sig u h]; exact hh.add_hom n 1

end NatMul

section Neg
variable {β γ : Type _} (s : RingSig β) (t : RingSig γ)

/-- A homomorphism of rigs between rings preserves negation. -/
theorem rigHom_neg [Ring s] [Ring t] (h : β → γ) [hh : RigHom s.toRigSig t.toRigSig h] (x : β) :
    h (s.neg x) = t.neg (h x) := by
  apply op_right_cancel t.add (h x)
  rw [op_left_inv t.add]
  refine (hh.add_hom _ _).symm.trans (.trans (congrArg h ?_) hh.zero_hom)
  exact op_left_inv s.add x

theorem neg_mul [Ring s] (x y : β) : s.mul (s.neg x) y = s.neg (s.mul x y) := by
  apply op_right_cancel s.add (s.mul x y)
  rw [← op_right_distrib s.mul, op_left_inv s.add, op_left_inv s.add, op_left_nil s.mul]

theorem mul_neg [Ring s] (x y : β) : s.mul x (s.neg y) = s.neg (s.mul x y) := by
  apply op_right_cancel s.add (s.mul x y)
  rw [← op_left_distrib s.mul, op_left_inv s.add, op_left_inv s.add, op_right_nil s.mul]

end Neg

section IntMul
variable {β : Type _} (s : RingSig β)

/-- Multiples by integers. -/
def intMul (n : Int) (x : β) : β :=
  CommGroup.Expr.evalAt (xs:=[()]) s.toAddGroupSig (fun _ => x) (.cons n .nil)

theorem intMul_hom [Ring s] (x : β) :
    GroupHom Int.sig.toAddGroupSig s.toAddGroupSig (intMul s · x) where
  op_hom m n := CommGroup.Expr.evalAt_op s.toAddGroupSig _ (.cons m .nil) (.cons n .nil)
  id_hom := CommGroup.Expr.evalAt_id s.toAddGroupSig _
  inv_hom n := CommGroup.Expr.evalAt_inv s.toAddGroupSig _ (.cons n .nil)

theorem one_intMul [Ring s] (x : β) : intMul s 1 x = x :=
  CommGroup.Expr.evalAt_var (xs:=[()]) s.toAddGroupSig (fun _ => x) .head

/-- An additive map from the integers gives the multiples of its value at one. -/
theorem addHom_eq_intMul (h : Int → β) (hh : GroupHom Int.sig.toAddGroupSig s.toAddGroupSig h)
    (n : Int) : h n = intMul s n (h 1) := by
  let r : CommGroup.Expr [()] → Int | .cons n .nil => n
  have : GroupHom (CommGroup.Expr.sig [()]) s.toAddGroupSig (fun a => h (r a)) := {
    op_hom := fun | .cons _ .nil, .cons _ .nil => hh.op_hom _ _
    id_hom := hh.id_hom
    inv_hom := fun | .cons _ .nil => hh.inv_hom _ }
  refine (CommGroup.Expr.hom_eq_evalAt s.toAddGroupSig (fun a => h (r a)) (.cons n .nil)).trans ?_
  unfold intMul
  congr 1
  funext i
  cases i with
  | head => rfl
  | tail i => cases i

theorem intMul_mul [Ring s] (n : Int) (x y : β) :
    intMul s n (s.mul x y) = s.mul (intMul s n x) y := by
  have i := intMul_hom s x
  refine .symm <| (addHom_eq_intMul s (fun n => s.mul (intMul s n x) y) ?_ n).trans
    (by rw [one_intMul])
  exact {
    op_hom a b := (congrArg (s.mul · y) (i.op_hom a b)).trans (op_right_distrib s.mul ..)
    id_hom := (congrArg (s.mul · y) i.id_hom).trans (op_left_nil s.mul _)
    inv_hom a := (congrArg (s.mul · y) (i.inv_hom a)).trans (neg_mul ..) }

theorem mul_intMul [Ring s] (n : Int) (x y : β) :
    s.mul x (intMul s n y) = intMul s n (s.mul x y) := by
  have i := intMul_hom s y
  refine (addHom_eq_intMul s (fun n => s.mul x (intMul s n y)) ?_ n).trans (by rw [one_intMul])
  exact {
    op_hom a b := (congrArg (s.mul x) (i.op_hom a b)).trans (op_left_distrib s.mul ..)
    id_hom := (congrArg (s.mul x) i.id_hom).trans (op_right_nil s.mul _)
    inv_hom a := (congrArg (s.mul x) (i.inv_hom a)).trans (mul_neg ..) }

/-- The multiples by integers are an action on any ring. -/
theorem intMul_action [Ring s] : Action Int.sig.toUnitalRigSig s.toRigSig (intMul s) where
  add_act m n x := (intMul_hom s x).op_hom m n
  mul_act m n x := by
    have i := intMul_hom s x
    refine (addHom_eq_intMul s (fun m => intMul s (m * n) x) ?_ m).trans (by rw [Int.one_mul])
    exact {
      op_hom a b := (congrArg (intMul s · x) (Int.add_mul a b n)).trans (i.op_hom ..)
      id_hom := (congrArg (intMul s · x) (Int.zero_mul n)).trans i.id_hom
      inv_hom a := (congrArg (intMul s · x) (Int.neg_mul a n)).trans (i.inv_hom _) }
  one_act := one_intMul s
  act_add n x y := by
    have i := intMul_hom s x
    have j := intMul_hom s y
    refine .symm <| (addHom_eq_intMul s (fun n => s.add (intMul s n x) (intMul s n y)) ?_ n).trans
      (by rw [one_intMul, one_intMul])
    exact {
      op_hom a b :=
        (congr (congrArg s.add (i.op_hom a b)) (j.op_hom a b)).trans (op_cross_comm s.add ..)
      id_hom := (congr (congrArg s.add i.id_hom) j.id_hom).trans (op_right_id s.add _)
      inv_hom a := (congr (congrArg s.add (i.inv_hom a)) (j.inv_hom a)).trans <| by
        show s.add (s.neg _) (s.neg _) = s.neg (s.add _ _)
        reflect s.toAddGroupSig }
  act_mul := intMul_mul s
  mul_act_right := mul_intMul s
  zero_act x := (intMul_hom s x).id_hom
  act_zero n := by
    refine .symm (addHom_eq_intMul s (fun _ => s.zero) ?_ n)
    exact {
      op_hom _ _ := (op_right_id s.add _).symm
      id_hom := rfl
      inv_hom _ := by show s.zero = s.neg s.zero; reflect s.toAddGroupSig }

/-- Homomorphisms keep multiples by integers. -/
theorem hom_intMul {γ : Type _} (t : RingSig γ) [Ring s] (h : β → γ) [hh : RingHom s t h] (n : Int)
    (x : β) :
    h (intMul s n x) = intMul t n (h x) := by
  have i := intMul_hom s x
  refine (addHom_eq_intMul t (fun n => h (intMul s n x)) ?_ n).trans (by rw [one_intMul])
  exact {
    op_hom a b := (congrArg h (i.op_hom a b)).trans (hh.add_hom ..)
    id_hom := (congrArg h i.id_hom).trans hh.zero_hom
    inv_hom a := (congrArg h (i.inv_hom a)).trans (hh.neg_hom _) }

/-- In a unital ring, multiples are products with a multiple of one. -/
theorem intMul_eq_mul (u : UnitalRingSig β) [UnitalRing u] (n : Int) (x : β) :
    intMul u.toRingSig n x = u.mul (intMul u.toRingSig n u.one) x := by
  refine .trans ?_ ((intMul_action u.toRingSig).act_mul n u.one x)
  exact congrArg _ (op_left_id u.toUnitalRigSig.mul x).symm

/-- The multiples of one commute with everything. -/
theorem intMul_one_comm (u : UnitalRingSig β) [UnitalRing u] (n : Int) (x : β) :
    u.mul (intMul u.toRingSig n u.one) x = u.mul x (intMul u.toRingSig n u.one) := by
  rw [← intMul_eq_mul]
  exact ((mul_intMul u.toRingSig n x u.one).trans
    (congrArg _ (op_right_id u.toUnitalRigSig.mul x))).symm

instance intMul_one (u : UnitalRingSig β) [UnitalRing u] :
    UnitalRigHom Int.sig.toUnitalRigSig u.toUnitalRigSig (intMul u.toRingSig · u.one) where
  add_hom := (intMul_hom u.toRingSig u.one).op_hom
  mul_hom m n := ((intMul_action u.toRingSig).mul_act m n u.one).trans (intMul_eq_mul ..)
  zero_hom := (intMul_hom u.toRingSig u.one).id_hom
  one_hom := one_intMul u.toRingSig u.one

/-- The integers have only one homomorphism to a unital ring. -/
theorem hom_eq_intMul_one (u : UnitalRingSig β) [UnitalRing u] (h : Int → β)
    [hh : UnitalRigHom Int.sig.toUnitalRigSig u.toUnitalRigSig h] (n : Int) :
    h n = intMul u.toRingSig n u.one :=
  have : GroupHom Int.sig.toAddGroupSig u.toRingSig.toAddGroupSig h :=
    { op_hom := hh.add_hom, id_hom := hh.zero_hom,
      inv_hom := rigHom_neg Int.sig.toRingSig u.toRingSig h }
  (addHom_eq_intMul u.toRingSig h this n).trans (congrArg _ hh.one_hom)

end IntMul

end Equational.Internal
