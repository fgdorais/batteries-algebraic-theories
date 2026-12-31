/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Morphisms
public import BatteriesEquational.Reflection.UnitalCommRig
public import BatteriesEquational.Reflection.UnitalRig
import all BatteriesEquational.Reflection.AdjoinOne
import all BatteriesEquational.Reflection.NCPolynomial
import all BatteriesEquational.Reflection.Polynomial
import all BatteriesEquational.Reflection.UnitalCommRig
import all BatteriesEquational.Reflection.UnitalRig

/-! Adjoining a zero to a semiring.

This module is internal and has no public declarations. Whether an element is zero is a homomorphism
to the booleans, for the rig with a zero and for the free unital rigs, commutative or not. -/

namespace Equational.Internal

section AdjoinZero
variable {β γ : Type _} (s : SemiringSig β) (t : SemiringSig γ)

/-- Adjoin a zero. -/
def adjoinZero : RigSig (Option β) where
  add
  | none, y => y
  | x, none => x
  | some x, some y => some (s.add x y)
  mul
  | some x, some y => some (s.mul x y)
  | _, _ => none
  zero := none

instance adjoinZero_rig [Semiring s] : Rig (adjoinZero s) where
  add_assoc
  | none, _, _ => rfl
  | some _, none, _ => rfl
  | some _, some _, none => rfl
  | some x, some y, some z => congrArg some (op_assoc s.add x y z)
  add_comm
  | none, none => rfl
  | none, some _ => rfl
  | some _, none => rfl
  | some x, some y => congrArg some (op_comm s.add x y)
  add_right_id
  | none => rfl
  | some _ => rfl
  mul_assoc
  | none, _, _ => rfl
  | some _, none, _ => rfl
  | some _, some _, none => rfl
  | some x, some y, some z => congrArg some (op_assoc s.mul x y z)
  mul_left_distrib
  | none, _, _ => rfl
  | some _, none, none => rfl
  | some _, none, some _ => rfl
  | some _, some _, none => rfl
  | some x, some y, some z => congrArg some (op_left_distrib s.mul x y z)
  mul_right_distrib
  | none, none, none => rfl
  | none, none, some _ => rfl
  | none, some _, none => rfl
  | none, some _, some _ => rfl
  | some _, none, none => rfl
  | some _, none, some _ => rfl
  | some _, some _, none => rfl
  | some x, some y, some z => congrArg some (op_right_distrib s.mul x y z)
  mul_left_zero _ := rfl
  mul_right_zero
  | none => rfl
  | some _ => rfl

instance adjoinZero_commRig [CommSemiring s] : CommRig (adjoinZero s) :=
  have : OpComm (adjoinZero s).mul := ⟨fun
    | none, none => rfl
    | none, some _ => rfl
    | some _, none => rfl
    | some x, some y => congrArg some (op_comm s.mul x y)⟩
  CommRig.infer _

/-- A homomorphism of semirings extends to the rigs with a zero. -/
theorem adjoinZero_map (h : β → γ) [hh : SemiringHom s t h] :
    RigHom (adjoinZero s) (adjoinZero t) (Option.map h) where
  add_hom
  | none, _ => rfl
  | some _, none => rfl
  | some x, some y => congrArg some (hh.add_hom x y)
  mul_hom
  | none, _ => rfl
  | some _, none => rfl
  | some x, some y => congrArg some (hh.mul_hom x y)
  zero_hom := rfl

/-- A homomorphism to a rig extends to the rig with a zero. -/
theorem adjoinZero_extend (u : RigSig γ) [Rig u] (h : β → γ)
    [hh : SemiringHom s u.toSemiringSig h] :
    RigHom (adjoinZero s) u (Option.elim · u.zero h) where
  add_hom
  | none, _ => (op_left_id u.add _).symm
  | some _, none => (op_right_id u.add _).symm
  | some x, some y => hh.add_hom x y
  mul_hom
  | none, _ => (op_left_nil u.mul _).symm
  | some _, none => (op_right_nil u.mul _).symm
  | some x, some y => hh.mul_hom x y
  zero_hom := rfl

end AdjoinZero

section AdjoinZeroUnital
variable {β γ : Type _} (s : UnitalSemiringSig β) (t : UnitalSemiringSig γ)

/-- Adjoin a zero to a semiring with a one. -/
def adjoinZeroUnital : UnitalRigSig (Option β) where
  toRigSig := adjoinZero s.toSemiringSig
  one := some s.one

instance adjoinZeroUnital_unitalRig [UnitalSemiring s] : UnitalRig (adjoinZeroUnital s) where
  toRig := adjoinZero_rig s.toSemiringSig
  mul_left_id
  | none => rfl
  | some x => congrArg some (op_left_id s.mul x)
  mul_right_id
  | none => rfl
  | some x => congrArg some (op_right_id s.mul x)

instance adjoinZeroUnital_unitalCommRig [UnitalCommSemiring s] :
    UnitalCommRig (adjoinZeroUnital s) where
  toCommRig := adjoinZero_commRig s.toSemiringSig
  mul_right_id
  | none => rfl
  | some x => congrArg some (op_right_id s.mul x)

/-- A homomorphism of semirings with a one extends to the rigs with a zero. -/
theorem adjoinZeroUnital_map (h : β → γ) [hh : UnitalSemiringHom s t h] :
    UnitalRigHom (adjoinZeroUnital s) (adjoinZeroUnital t) (Option.map h) where
  toRigHom := adjoinZero_map s.toSemiringSig t.toSemiringSig h
  one_hom := congrArg some hh.one_hom

/-- A homomorphism to a unital rig extends to the rig with a zero. -/
theorem adjoinZeroUnital_extend (u : UnitalRigSig γ) [UnitalRig u] (h : β → γ)
    [hh : UnitalSemiringHom s u.toUnitalSemiringSig h] :
    UnitalRigHom (adjoinZeroUnital s) u (Option.elim · u.zero h) where
  toRigHom := adjoinZero_extend s.toSemiringSig u.toRigSig h
  one_hom := hh.one_hom

end AdjoinZeroUnital

section NeZero

/-- The booleans as a rig: `false` stands for zero, and `true` for everything else. -/
def boolSig : UnitalRigSig Bool where
  add := or
  mul := and
  zero := false
  one := true

instance : UnitalCommRig boolSig where
  add_assoc := Bool.or_assoc
  add_comm := Bool.or_comm
  add_right_id := Bool.or_false
  mul_assoc := Bool.and_assoc
  mul_comm := Bool.and_comm
  mul_right_id := Bool.and_true
  mul_right_distrib := by unfold boolSig; decide
  mul_right_zero := Bool.and_false

instance adjoinZero_isSome {β : Type _} (s : SemiringSig β) :
    RigHom (adjoinZero s) boolSig.toRigSig Option.isSome where
  add_hom
  | none, none => rfl
  | none, some _ => rfl
  | some _, none => rfl
  | some _, some _ => rfl
  mul_hom
  | none, none => rfl
  | none, some _ => rfl
  | some _, none => rfl
  | some _, some _ => rfl
  zero_hom := rfl

instance adjoinZeroUnital_isSome {β : Type _} (s : UnitalSemiringSig β) :
    UnitalRigHom (adjoinZeroUnital s) boolSig Option.isSome where
  toRigHom := adjoinZero_isSome s.toSemiringSig
  one_hom := rfl

theorem Poly.evalAt_bool {m : Model} (c : m.carrier → Bool)
    [UnitalRigHom m.sig boolSig fun a => c a.raw]
    (hc : ∀ a : m.Elem, c a.raw = false → a = m.sig.zero) (p : Poly m) :
    Poly.evalAt boolSig c true p = false → p = .zero := by
  induction p using Poly.ind with
  | h0 => intro _; rfl
  | h a p ih =>
    rw [Poly.evalAt_scons]
    show (c a.raw || (true && _)) = false → _
    rw [Bool.true_and, Bool.or_eq_false_iff]
    intro ⟨h₁, h₂⟩
    rw [hc a h₁, ih h₂, Poly.scons_zero_zero]

theorem MPoly.evalAt_bool {α ι : Type _} [DecidableEq α] {s : UnitalRigSig α} [UnitalCommRig s]
    (c : α → Bool) [UnitalRigHom s boolSig c] (hc : ∀ a, c a = false → a = s.zero) :
    ∀ {xs : List ι} (a : MPoly s xs),
      MPoly.evalAt boolSig c (fun _ => true) a = false → a = (MPoly.sig s xs).zero
| [], a => fun h => Model.Elem.eq (hc a.raw h)
| _::xs, a =>
  have : UnitalRigHom (MPoly.model s xs).sig boolSig
      fun a => MPoly.evalRaw boolSig c (fun _ => true) a.raw :=
    MPoly.instHom boolSig c fun _ => true
  Poly.evalAt_bool (m := MPoly.model s xs) (MPoly.evalRaw boolSig c fun _ => true)
    (MPoly.evalAt_bool c hc) a

/-- Whether an element of the free unital commutative rig is not zero. -/
def neZero {α : Type _} {xs : List α} : UnitalCommRig.Expr xs → Bool :=
  UnitalCommRig.Expr.evalAt boolSig fun _ => true

theorem neZero_eq_true {α : Type _} {xs : List α} {a : UnitalCommRig.Expr xs} (h : a ≠ .zero) :
    neZero a = true := by
  rw [← Bool.not_eq_false]
  refine fun h' => h (MPoly.evalAt_bool _ ?_ a h')
  intro n hn
  cases n with
  | zero => rfl
  | succ n => exact absurd (hn.symm.trans (Bool.or_true _)) (by decide)

theorem ne_zero {α : Type _} {xs : List α} {a : UnitalCommRig.Expr xs} (h : neZero a = true) :
    a ≠ .zero := by
  rintro rfl
  rw [neZero, UnitalCommRig.Expr.evalAt_zero] at h
  exact absurd h (by decide)

theorem NCPoly.Raw.eval_bool {α ι : Type _} {s : UnitalRigSig α} {xs : List ι} (c : α → Bool)
    (hc : ∀ a, c a = false → a = s.zero) : {p : Raw α xs} → {n : Nat} → NF s p n →
      eval boolSig c (fun _ => true) p = false → p = const s.zero
| .const a, _, _, h => congrArg _ (hc a h)
| .cons _ p _, _, ⟨_, hp, hn, _⟩, h =>
  have h : ((eval boolSig c (fun _ => true) p && true) || _) = false := h
  absurd (eval_bool c hc hn ((Bool.and_true _).symm.trans (Bool.or_eq_false_iff.1 h).1)) hp

/-- Whether an element of the free unital rig is not zero. -/
def ncNeZero {α : Type _} {xs : List α} : UnitalRig.Expr xs → Bool :=
  UnitalRig.Expr.evalAt boolSig fun _ => true

theorem ncNeZero_eq_true {α : Type _} {xs : List α} {a : UnitalRig.Expr xs} (h : a ≠ .zero) :
    ncNeZero a = true := by
  rw [← Bool.not_eq_false]
  refine fun h' => h (NCPoly.eq (NCPoly.Raw.eval_bool _ ?_ a.nf h'))
  intro n hn
  cases n with
  | zero => rfl
  | succ n => exact absurd (hn.symm.trans (Bool.or_true _)) (by decide)

theorem nc_ne_zero {α : Type _} {xs : List α} {a : UnitalRig.Expr xs} (h : ncNeZero a = true) :
    a ≠ .zero := by
  rintro rfl
  rw [ncNeZero, UnitalRig.Expr.evalAt_zero] at h
  exact absurd h (by decide)

end NeZero

end Equational.Internal
