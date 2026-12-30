/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
public meta import BatteriesEquational.Reflection.Tactic
public import BatteriesEquational.Categories
public import BatteriesEquational.Instances
public import BatteriesEquational.Theories.UnitalRig
public import BatteriesEquational.Reflection.Polynomial
import all BatteriesEquational.Reflection.Polynomial

/-! The free unital commutative rig consists of the polynomials with natural number coefficients. The
natural numbers have exactly one homomorphism to every unital commutative rig. -/

namespace Equational.UnitalCommRig

section NatHom
variable {β : Type _} (s : UnitalRigSig β)

/-- The natural numbers in a unital rig, as multiples of one. -/
private def natHom : Nat → β
| 0 => s.zero
| n+1 => s.add (natHom n) s.one

private theorem natHom_add [UnitalCommRig s] (m : Nat) : ∀ n, natHom s (m + n) = s.add (natHom s m) (natHom s n)
| 0 => (op_right_id s.add _).symm
| n+1 => by rw [← Nat.add_assoc, natHom, natHom, natHom_add m n, op_assoc s.add]

private theorem natHom_mul [UnitalCommRig s] (m : Nat) : ∀ n, natHom s (m * n) = s.mul (natHom s m) (natHom s n)
| 0 => (op_right_nil s.mul _).symm
| n+1 => by rw [Nat.mul_succ, natHom_add, natHom, natHom_mul m n, op_left_distrib s.mul, op_right_id s.mul]

private instance [UnitalCommRig s] : UnitalRigHom Nat.sig s (natHom s) where
  add_hom := natHom_add s
  mul_hom := natHom_mul s
  zero_hom := rfl
  one_hom := op_left_id s.add _

private theorem hom_eq_natHom (h : Nat → β) [UnitalRigHom Nat.sig s h] : ∀ n, h n = natHom s n
| 0 => UnitalRigHom.zero Nat.sig s h
| n+1 => (UnitalRigHom.add Nat.sig s h n 1).trans (congr (congrArg s.add (hom_eq_natHom h n)) (UnitalRigHom.one Nat.sig s h))

end NatHom

/-- The free unital commutative rig: polynomials with natural number coefficients and one variable for
each position of the list. -/
@[expose] public def Expr {α : Type _} (xs : List α) : Type := Internal.MPoly Nat.sig xs

namespace Expr

public instance instDecidableEq {α} (xs : List α) : DecidableEq (Expr xs) :=
  Internal.MPoly.instDecidableEq Nat.sig xs

section Defs
variable {α} {xs : List α}

/-- The same expression over a longer list. -/
@[expose] public def lift (x : α) : Expr xs → Expr (x :: xs) := Internal.MPoly.lift Nat.sig x

/-- The generator at a position. -/
@[expose] public def var : Index xs → Expr xs := Internal.MPoly.var Nat.sig

/-- The zero of the free unital commutative rig. -/
@[expose] public protected def zero : Expr xs := (Internal.MPoly.sig Nat.sig xs).zero

/-- The one of the free unital commutative rig. -/
@[expose] public protected def one : Expr xs := (Internal.MPoly.sig Nat.sig xs).one

/-- The addition of the free unital commutative rig. -/
@[expose] public protected def add : Expr xs → Expr xs → Expr xs := (Internal.MPoly.sig Nat.sig xs).add

/-- The multiplication of the free unital commutative rig. -/
@[expose] public protected def mul : Expr xs → Expr xs → Expr xs := (Internal.MPoly.sig Nat.sig xs).mul

end Defs

section Completeness
variable {α} (xs : List α)

/-- The signature of the free unital commutative rig. -/
@[expose] public def sig : UnitalRigSig (Expr xs) where
  add := Expr.add
  mul := Expr.mul
  zero := Expr.zero
  one := Expr.one

public instance : UnitalCommRig (sig xs) := Internal.MPoly.instUnitalCommRig Nat.sig xs

public instance : CancelUnitalCommRig (sig xs) :=
  have : OpRightCancel Nat.sig.add := ⟨fun _ _ _ => Nat.add_right_cancel⟩
  have : OpRightCancel (sig xs).add := Internal.MPoly.instCancel Nat.sig xs
  CancelUnitalCommRig.infer _

end Completeness

section EvalAt
variable {α} {β : Type _} {xs : List α} (s : UnitalRigSig β)

/-- Evaluation with any values for the generators. -/
public def evalAt : (Index xs → β) → Expr xs → β := Internal.MPoly.evalAt s (natHom s)

public instance [UnitalCommRig s] (f : Index xs → β) : UnitalRigHom (sig xs) s (evalAt s f) :=
  Internal.MPoly.instHom s (natHom s) f

@[simp] public theorem evalAt_lift [UnitalCommRig s] {x : α} (f : Index (x :: xs) → β) (a : Expr xs) :
    evalAt s f (lift x a) = evalAt s (fun i => f i.tail) a := Internal.MPoly.evalAt_lift ..

@[simp] public theorem evalAt_var [UnitalCommRig s] (f : Index xs → β) (i : Index xs) : evalAt s f (var i) = f i :=
  Internal.MPoly.evalAt_var ..

@[simp] public theorem evalAt_zero [UnitalCommRig s] (f : Index xs → β) : evalAt s f Expr.zero = s.zero :=
  UnitalRigHom.zero (sig xs) s (evalAt s f)

@[simp] public theorem evalAt_one [UnitalCommRig s] (f : Index xs → β) : evalAt s f Expr.one = s.one :=
  UnitalRigHom.one (sig xs) s (evalAt s f)

@[simp] public theorem evalAt_add [UnitalCommRig s] (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.add a b) = s.add (evalAt s f a) (evalAt s f b) := UnitalRigHom.add (sig xs) s (evalAt s f) a b

@[simp] public theorem evalAt_mul [UnitalCommRig s] (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.mul a b) = s.mul (evalAt s f a) (evalAt s f b) := UnitalRigHom.mul (sig xs) s (evalAt s f) a b

end EvalAt

section Eval
variable {α} {xs : List α} (s : UnitalRigSig α)

/-- Evaluation at the values in the list. -/
public def eval : Expr xs → α := evalAt s Index.val

public theorem eval_eq_evalAt (a : Expr xs) : eval s a = evalAt s Index.val a := by rfl

@[simp] public theorem eval_lift [UnitalCommRig s] {x : α} (a : Expr xs) : eval s (lift x a) = eval s a := by
  simp only [eval, evalAt_lift, Index.val_tail]

@[simp] public theorem eval_var [UnitalCommRig s] (i : Index xs) : eval s (var i) = i.val := evalAt_var ..

@[simp] public theorem eval_zero [UnitalCommRig s] : eval s (Expr.zero (xs:=xs)) = s.zero := evalAt_zero ..

@[simp] public theorem eval_one [UnitalCommRig s] : eval s (Expr.one (xs:=xs)) = s.one := evalAt_one ..

@[simp] public theorem eval_add [UnitalCommRig s] (a b : Expr xs) : eval s (Expr.add a b) = s.add (eval s a) (eval s b) := evalAt_add ..

@[simp] public theorem eval_mul [UnitalCommRig s] (a b : Expr xs) : eval s (Expr.mul a b) = s.mul (eval s a) (eval s b) := evalAt_mul ..

end Eval

section Universal
variable {α} {β γ : Type _} {xs : List α} (s : UnitalRigSig β) (t : UnitalRigSig γ)

/-- The universal property: a homomorphism is evaluation at its values on the generators. -/
public theorem hom_eq_evalAt [UnitalCommRig s] (h : Expr xs → β) [hh : UnitalRigHom (sig xs) s h] (a : Expr xs) :
    h a = evalAt s (fun i => h (var i)) a :=
  have : UnitalRigHom (Internal.MPoly.sig Nat.sig xs) s h := hh
  have := UnitalRigHom.comp Nat.sig (Internal.MPoly.sig Nat.sig xs) s h (Internal.MPoly.const Nat.sig)
  Internal.MPoly.hom_eq_evalAt s (natHom s) h (hom_eq_natHom s _) a

/-- A homomorphism after evaluation is evaluation at the images of the values. -/
public theorem hom_evalAt [UnitalCommRig s] [UnitalCommRig t] (h : β → γ) [UnitalRigHom s t h] (f : Index xs → β) (a : Expr xs) :
    h (evalAt s f a) = evalAt t (fun i => h (f i)) a := by
  have := UnitalRigHom.comp (sig xs) s t h (evalAt s f)
  rw [hom_eq_evalAt t (fun a => h (evalAt s f a)) a]
  simp only [evalAt_var]

/-- Evaluation at the generators changes nothing. -/
@[simp] public theorem evalAt_sig_var (a : Expr xs) : evalAt (sig xs) var a = a :=
  have : UnitalRigHom (sig xs) (sig xs) id := { add_hom _ _ := rfl, mul_hom _ _ := rfl, zero_hom := rfl, one_hom := rfl }
  (hom_eq_evalAt (sig xs) id a).symm

public instance (x : α) : UnitalRigHom (sig xs) (sig (x :: xs)) (lift x) :=
  inferInstanceAs (UnitalRigHom (Internal.MPoly.sig Nat.sig xs) (Internal.MPoly.sig Nat.sig (x :: xs)) (Internal.MPoly.lift Nat.sig x))

end Universal

section Functor
variable {α β γ : Type _} {xs : List α} {ys : List β} {zs : List γ}

/-- Send each generator to its image. -/
@[expose] public def map (f : Index.Map xs ys) : Expr xs → Expr ys := evalAt (sig ys) fun i => var (f i)

@[simp] public theorem map_var (f : Index.Map xs ys) (i : Index xs) : map f (var i) = var (f i) :=
  evalAt_var (sig ys) ..

public instance (f : Index.Map xs ys) : UnitalRigHom (sig xs) (sig ys) (map f) :=
  inferInstanceAs (UnitalRigHom (sig xs) (sig ys) (evalAt (sig ys) fun i => var (f i)))

public theorem map_add (f : Index.Map xs ys) (a b : Expr xs) : map f (Expr.add a b) = Expr.add (map f a) (map f b) :=
  evalAt_add (sig ys) ..

public theorem map_mul (f : Index.Map xs ys) (a b : Expr xs) : map f (Expr.mul a b) = Expr.mul (map f a) (map f b) :=
  evalAt_mul (sig ys) ..

public theorem evalAt_map (s : UnitalRigSig γ) [UnitalCommRig s] (g : Index ys → γ) (f : Index.Map xs ys) (a : Expr xs) :
    evalAt s g (map f a) = evalAt s (fun i => g (f i)) a := by
  simp only [map, hom_evalAt (sig ys) s (evalAt s g), evalAt_var]

/-- Evaluation is natural: a map that keeps the values does not change the result. -/
public theorem eval_map (s : UnitalRigSig α) [UnitalCommRig s] {xs ys : List α} (f : Index.Over xs ys) (a : Expr xs) :
    eval s (map f.val a) = eval s a := by
  simp only [eval_eq_evalAt, evalAt_map, f.property]

public theorem lift_eq_map (x : α) (a : Expr xs) : lift x a = map Index.tail a :=
  hom_eq_evalAt (sig (x :: xs)) (lift x) a

public theorem map_id (a : Expr xs) : map id a = a := evalAt_sig_var a

public theorem map_map (g : Index.Map ys zs) (f : Index.Map xs ys) (a : Expr xs) : map g (map f a) = map (g ∘ f) a :=
  evalAt_map (sig zs) ..

/-- The free unital commutative rig is a functor on lists. -/
public instance : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => map where
  dop_hom _ _ _ g f := funext fun a => (map_map g f a).symm
  did_hom _ := funext map_id

/-- A bijection between the generators extends to the free unital commutative rigs. -/
@[expose] public def mapEquiv (e : Index xs ≃ Index ys) : Expr xs ≃ Expr ys where
  toFun := map e.toFun
  invFun := map e.invFun
  left_inv a := by rw [map_map, e.invFun_comp_toFun, map_id]
  right_inv a := by rw [map_map, e.toFun_comp_invFun, map_id]

public instance (e : Index xs ≃ Index ys) : UnitalRigHom (sig xs) (sig ys) (mapEquiv e).toFun :=
  inferInstanceAs (UnitalRigHom (sig xs) (sig ys) (map e.toFun))

public instance (e : Index xs ≃ Index ys) : UnitalRigHom (sig ys) (sig xs) (mapEquiv e).invFun :=
  inferInstanceAs (UnitalRigHom (sig ys) (sig xs) (map e.invFun))

/-- Free unital commutative rigs with the same number of generators are isomorphic. -/
public abbrev equiv (h : xs.length = ys.length) : Expr xs ≃ Expr ys := mapEquiv (Index.equiv h)

end Functor

end Expr

/-- `Reflect s x xs` gives a normal form for `x` over the atoms `xs`. -/
public class Reflect {α} (s : UnitalRigSig α) (x : α) (xs : List α) where
  /-- The normal form. -/
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq {α} (s : UnitalRigSig α) (x xs) [inst : Reflect s x xs] : inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable {α} (s : UnitalRigSig α) [UnitalCommRig s]

/-- `Var s x xs` finds the atom `x` in the list `xs`. -/
public class Var (x : α) (xs : List α) extends Reflect s x xs

public instance (priority:=low) instVarLift (x y : α) (xs : List α) [Var s y xs] : Var s y (x :: xs) where
  expr := Expr.lift x (expr s y)
  eval_eq := by simp [eval_eq]

public instance instVarSelf (x : α) (xs : List α) : Var s x (x :: xs) where
  expr := Expr.var Index.head
  eval_eq := by simp

public instance instZero {xs : List α} : Reflect s (no_index (s.zero)) xs where
  expr := Expr.zero
  eval_eq := by simp

public instance instOne {xs : List α} : Reflect s (no_index (s.one)) xs where
  expr := Expr.one
  eval_eq := by simp

public instance instAdd (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] : Reflect s (no_index (s.add x y)) xs where
  expr := Expr.add (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

public instance instMul (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] : Reflect s (no_index (s.mul x y)) xs where
  expr := Expr.mul (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

end Reflect

@[reflect, nolint unusedArguments] public theorem reflect {α} (s : UnitalRigSig α) [UnitalCommRig s] (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] : Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [←Reflect.eq s a xs, ←Reflect.eq s b xs, h]

public meta section

/-- `unital_comm_rig s` proves an equation that holds in all unital commutative rigs, where `s` is the signature.
It is `reflect s using UnitalCommRig`, and it is available after `open UnitalCommRig`. -/
scoped macro "unital_comm_rig " s:term : tactic => `(tactic| reflect $s using UnitalCommRig)

end

end Equational.UnitalCommRig
