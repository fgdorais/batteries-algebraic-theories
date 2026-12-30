/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Instances
public import BatteriesEquational.Morphisms
import BatteriesEquational.Reflection.CommMonoid
import all BatteriesEquational.Reflection.Polynomial

/-! Adjoining a one to a commutative rig.

This module is internal and has no public declarations. The rig needs an action by a unital
commutative rig `κ`, which provides the multiples of the new one. In practice, `κ` is `Nat` or `Int`. -/

namespace Equational.Internal

/-- Multiplication of the elements of a commutative rig by those of a unital commutative rig. -/
structure Action {κ β : Type _} (k : UnitalRigSig κ) (s : RigSig β) (act : κ → β → β) : Prop where
  add_act (m n x) : act (k.add m n) x = s.add (act m x) (act n x)
  mul_act (m n x) : act (k.mul m n) x = act m (act n x)
  one_act (x) : act k.one x = x
  act_add (n x y) : act n (s.add x y) = s.add (act n x) (act n y)
  act_mul (n x y) : act n (s.mul x y) = s.mul (act n x) y
  zero_act (x) : act k.zero x = s.zero
  act_zero (n) : act n s.zero = s.zero

/-- Adjoin a one: `(n, x)` stands for `n + x`. -/
def adjoinOne {κ β : Type _} (k : UnitalRigSig κ) (s : RigSig β) (act : κ → β → β) : UnitalRigSig (κ × β) where
  add a b := (k.add a.1 b.1, s.add a.2 b.2)
  mul a b := (k.mul a.1 b.1, s.add (s.add (act a.1 b.2) (act b.1 a.2)) (s.mul a.2 b.2))
  zero := (k.zero, s.zero)
  one := (k.one, s.zero)

section Laws
variable {κ β : Type _} {k : UnitalRigSig κ} {s : RigSig β} {act : κ → β → β} [UnitalCommRig k]

theorem adjoinOne_add (x y : β) :
    (adjoinOne k s act).add (k.zero, x) (k.zero, y) = (k.zero, s.add x y) :=
  congrArg (·, _) (op_right_id k.add _)

theorem adjoinOne_mul (h : Action k s act) [CommRig s] (x y : β) :
    (adjoinOne k s act).mul (k.zero, x) (k.zero, y) = (k.zero, s.mul x y) := by
  simp only [adjoinOne, h.zero_act, op_left_nil k.mul, op_left_id s.add]

theorem adjoinOne_unitalCommRig (h : Action k s act) [CommRig s] : UnitalCommRig (adjoinOne k s act) where
  add_assoc _ _ _ := Prod.ext (op_assoc k.add ..) (op_assoc s.add ..)
  add_comm _ _ := Prod.ext (op_comm k.add ..) (op_comm s.add ..)
  add_right_id _ := Prod.ext (op_right_id k.add _) (op_right_id s.add _)
  mul_assoc a b c := by
    apply Prod.ext (op_assoc k.mul ..)
    have act_mul' (n x y) : s.mul x (act n y) = act n (s.mul x y) := by
      rw [op_comm s.mul, ← h.act_mul, op_comm s.mul]
    simp only [adjoinOne, h.act_add, h.mul_act, ← h.act_mul, act_mul', op_left_distrib s.mul, op_right_distrib s.mul, op_assoc s.mul]
    rw [← h.mul_act c.1 a.1, ← h.mul_act c.1 b.1, op_comm k.mul c.1 a.1, op_comm k.mul c.1 b.1, h.mul_act, h.mul_act]
    reflect s.toAddMonoidSig
  mul_comm a b := by
    apply Prod.ext (op_comm k.mul ..)
    simp only [adjoinOne, op_comm s.mul b.2]
    rw [op_comm s.add (act a.1 b.2)]
  mul_right_distrib a b c := by
    apply Prod.ext (op_right_distrib k.mul ..)
    simp only [adjoinOne, h.add_act, h.act_add, op_right_distrib s.mul]
    reflect s.toAddMonoidSig
  mul_right_id a := by
    apply Prod.ext (op_right_id k.mul _)
    show s.add (s.add (act a.1 s.zero) (act k.one a.2)) (s.mul a.2 s.zero) = a.2
    rw [h.act_zero, h.one_act, op_right_nil s.mul, op_left_id s.add, op_right_id s.add]
  mul_right_zero a := by
    apply Prod.ext (op_right_nil k.mul _)
    simp only [adjoinOne, h.act_zero, h.zero_act, op_right_nil s.mul, op_left_id s.add]

end Laws

section Hom
variable {κ β γ : Type _} (k : UnitalRigSig κ) (s : RigSig β) (t : RigSig γ) (act : κ → β → β) (act' : κ → γ → γ)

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

/-- A homomorphism to a unital commutative rig extends when the multiples are products there. -/
theorem adjoinOne_extend (u : UnitalRigSig γ) [UnitalCommRig u] (c : κ → γ) [hc : UnitalRigHom k u c]
    (h : β → γ) [hh : RigHom s u.toRigSig h] (w : ∀ n x, h (act n x) = u.mul (c n) (h x)) :
    UnitalRigHom (adjoinOne k s act) u (fun a => u.add (c a.1) (h a.2)) where
  add_hom a b := by
    simp only [adjoinOne, hc.add_hom, hh.add_hom]
    exact op_cross_comm u.add ..
  mul_hom a b := by
    simp only [adjoinOne, hc.mul_hom, hh.add_hom, hh.mul_hom, w, op_left_distrib u.mul, op_right_distrib u.mul]
    rw [op_comm u.mul (h a.2) (c b.1)]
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

theorem natMul_add [CommRig s] (x : β) (m : Nat) : ∀ n, natMul s (m + n) x = s.add (natMul s m x) (natMul s n x)
| 0 => (op_right_id s.add _).symm
| n+1 => by rw [← Nat.add_assoc, natMul, natMul, natMul_add x m n, op_assoc s.add]

/-- The multiples by natural numbers are an action on any commutative rig. -/
theorem natMul_action [CommRig s] : Action Nat.sig s (natMul s) where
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
  act_mul n x y := by
    induction n with
    | zero => exact (op_left_nil s.mul _).symm
    | succ n ih => rw [natMul, natMul, ih, op_right_distrib s.mul]
  zero_act _ := rfl
  act_zero n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [natMul, ih, op_right_id s.add]

/-- Homomorphisms keep multiples by natural numbers. -/
theorem hom_natMul {γ : Type _} (t : RigSig γ) (h : β → γ) [hh : RigHom s t h] : ∀ n x, h (natMul s n x) = natMul t n (h x)
| 0, _ => hh.zero_hom
| n+1, x => (hh.add_hom ..).trans (congrArg (t.add · _) (hom_natMul t h n x))

/-- In a unital rig, multiples are products with a multiple of one. -/
theorem natMul_eq_mul (u : UnitalRigSig β) [UnitalCommRig u] (n : Nat) (x : β) :
    natMul u.toRigSig n x = u.mul (natMul u.toRigSig n u.one) x := by
  rw [← (natMul_action u.toRigSig).act_mul]
  exact congrArg _ (op_left_id u.mul x).symm

instance natMul_one (u : UnitalRigSig β) [UnitalCommRig u] : UnitalRigHom Nat.sig u (natMul u.toRigSig · u.one) where
  add_hom m n := natMul_add u.toRigSig u.one m n
  mul_hom m n := ((natMul_action u.toRigSig).mul_act m n u.one).trans (natMul_eq_mul ..)
  zero_hom := rfl
  one_hom := op_left_id u.add _

/-- The natural numbers have only one homomorphism to a unital rig. -/
theorem hom_eq_natMul_one (u : UnitalRigSig β) (h : Nat → β) [hh : UnitalRigHom Nat.sig u h] : ∀ n, h n = natMul u.toRigSig n u.one
| 0 => hh.zero_hom
| n+1 => by rw [natMul, ← hom_eq_natMul_one u h n, ← UnitalRigHom.one Nat.sig u h]; exact hh.add_hom n 1

end NatMul

end Equational.Internal
