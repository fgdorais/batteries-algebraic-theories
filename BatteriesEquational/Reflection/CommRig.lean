/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
public meta import BatteriesEquational.Reflection.Tactic
public import BatteriesEquational.Categories
public import BatteriesEquational.Instances
public import BatteriesEquational.Theories.Rig
public import BatteriesEquational.Reflection.UnitalCommRig
import all BatteriesEquational.Reflection.AdjoinOne
import all BatteriesEquational.Reflection.Polynomial

/-! The free commutative rig consists of the elements of the free unital commutative rig without constant
term. To evaluate in a commutative rig, a one is adjoined to it, and the result has no constant term
either. -/

namespace Equational.CommRig

/-- The free commutative rig: polynomials with natural number coefficients and no constant term. -/
public structure Expr {α : Type _} (xs : List α) where
  /-- The element of the free unital commutative rig. -/
  val : UnitalCommRig.Expr xs
  /-- The constant term, which is the value at zero, is zero. -/
  const_eq_zero : val.evalAt Nat.sig (fun _ => Nat.sig.zero) = Nat.sig.zero

namespace Expr

public protected theorem eq {α} {xs : List α} : {a b : Expr xs} → a.val = b.val → a = b
| ⟨_,_⟩, ⟨_,_⟩, rfl => rfl

public instance instDecidableEq {α} (xs : List α) : DecidableEq (Expr xs)
| ⟨a,_⟩, ⟨b,_⟩ =>
  match (inferInstance : Decidable (a = b)) with
  | isTrue h => isTrue (Expr.eq h)
  | isFalse h => isFalse fun | rfl => h rfl

section Defs
variable {α} {xs : List α}

/-- The same expression over a longer list. -/
@[expose] public def lift (x : α) (a : Expr xs) : Expr (x :: xs) where
  val := a.val.lift x
  const_eq_zero := by rw [UnitalCommRig.Expr.evalAt_lift, a.const_eq_zero]

/-- The generator at a position. -/
@[expose] public def var (i : Index xs) : Expr xs where
  val := .var i
  const_eq_zero := by rw [UnitalCommRig.Expr.evalAt_var]

/-- The zero of the free commutative rig. -/
@[expose] public protected def zero : Expr xs where
  val := .zero
  const_eq_zero := by rw [UnitalCommRig.Expr.evalAt_zero]

/-- The addition of the free commutative rig. -/
@[expose] public protected def add (a b : Expr xs) : Expr xs where
  val := a.val.add b.val
  const_eq_zero := by rw [UnitalCommRig.Expr.evalAt_add, a.const_eq_zero, b.const_eq_zero]; rfl

/-- The multiplication of the free commutative rig. -/
@[expose] public protected def mul (a b : Expr xs) : Expr xs where
  val := a.val.mul b.val
  const_eq_zero := by rw [UnitalCommRig.Expr.evalAt_mul, a.const_eq_zero, b.const_eq_zero]; rfl

end Defs

section Completeness
variable {α} (xs : List α)

/-- The signature of the free commutative rig. -/
@[expose] public def sig : RigSig (Expr xs) where
  add := Expr.add
  mul := Expr.mul
  zero := Expr.zero

public instance : CommRig (sig xs) where
  add_assoc _ _ _ := Expr.eq (op_assoc (UnitalCommRig.Expr.sig xs).add ..)
  add_comm _ _ := Expr.eq (op_comm (UnitalCommRig.Expr.sig xs).add ..)
  add_right_id _ := Expr.eq (op_right_id (UnitalCommRig.Expr.sig xs).add _)
  mul_assoc _ _ _ := Expr.eq (op_assoc (UnitalCommRig.Expr.sig xs).mul ..)
  mul_comm _ _ := Expr.eq (op_comm (UnitalCommRig.Expr.sig xs).mul ..)
  mul_right_distrib _ _ _ := Expr.eq (op_right_distrib (UnitalCommRig.Expr.sig xs).mul ..)
  mul_right_zero _ := Expr.eq (op_right_nil (UnitalCommRig.Expr.sig xs).mul _)

public instance : RigHom (sig xs) (UnitalCommRig.Expr.sig xs).toRigSig val where
  add_hom _ _ := rfl
  mul_hom _ _ := rfl
  zero_hom := rfl

public instance : CancelCommRig (sig xs) :=
  have : OpRightCancel (sig xs).add := ⟨fun a _ _ h => Expr.eq (op_right_cancel (UnitalCommRig.Expr.sig xs).add a.val (congrArg val h))⟩
  CancelCommRig.infer _

end Completeness

section WithOne
variable {β γ : Type _} (s : RigSig β) (t : RigSig γ)

/-- Adjoin a one to a commutative rig. -/
private def withOne : UnitalRigSig (Nat × β) := Internal.adjoinOne Nat.sig s (Internal.natMul s)

private instance [CommRig s] : UnitalCommRig (withOne s) := Internal.adjoinOne_unitalCommRig (Internal.natMul_action s)

private instance withOne_fst : UnitalRigHom (withOne s) Nat.sig Prod.fst := Internal.adjoinOne_fst ..

private theorem withOne_map (h : β → γ) [RigHom s t h] : UnitalRigHom (withOne s) (withOne t) (Prod.map id h) :=
  Internal.adjoinOne_map _ _ _ _ _ h (Internal.hom_natMul s t h)

end WithOne

section EvalAt
variable {α} {β : Type _} {xs : List α} (s : RigSig β)

/-- Evaluation with any values for the generators. -/
public def evalAt (f : Index xs → β) (a : Expr xs) : β :=
  (a.val.evalAt (withOne s) fun i => (Nat.sig.zero, f i)).2

private theorem pair_evalAt [CommRig s] (f : Index xs → β) (a : Expr xs) :
    (Nat.sig.zero, evalAt s f a) = a.val.evalAt (withOne s) fun i => (Nat.sig.zero, f i) :=
  Prod.ext ((UnitalCommRig.Expr.hom_evalAt (withOne s) Nat.sig Prod.fst _ a.val).trans a.const_eq_zero).symm rfl

@[simp] public theorem evalAt_lift [CommRig s] {x : α} (f : Index (x :: xs) → β) (a : Expr xs) :
    evalAt s f (lift x a) = evalAt s (fun i => f i.tail) a :=
  congrArg Prod.snd (UnitalCommRig.Expr.evalAt_lift ..)

@[simp] public theorem evalAt_var [CommRig s] (f : Index xs → β) (i : Index xs) : evalAt s f (var i) = f i :=
  congrArg Prod.snd (UnitalCommRig.Expr.evalAt_var ..)

@[simp] public theorem evalAt_zero [CommRig s] (f : Index xs → β) : evalAt s f Expr.zero = s.zero :=
  congrArg Prod.snd (UnitalCommRig.Expr.evalAt_zero (withOne s) _)

@[simp] public theorem evalAt_add [CommRig s] (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.add a b) = s.add (evalAt s f a) (evalAt s f b) :=
  congrArg Prod.snd (UnitalCommRig.Expr.evalAt_add (withOne s) _ a.val b.val)

@[simp] public theorem evalAt_mul [CommRig s] (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.mul a b) = s.mul (evalAt s f a) (evalAt s f b) := by
  apply congrArg Prod.snd (a₁ := (Nat.sig.zero, _)) (a₂ := (Nat.sig.zero, _))
  show (Nat.sig.zero, evalAt s f (Expr.mul a b)) = (Nat.sig.zero, s.mul _ _)
  rw [pair_evalAt, ← Internal.adjoinOne_mul (Internal.natMul_action s), pair_evalAt, pair_evalAt]
  exact UnitalCommRig.Expr.evalAt_mul (withOne s) _ a.val b.val

public instance [CommRig s] (f : Index xs → β) : RigHom (sig xs) s (evalAt s f) where
  add_hom := evalAt_add s f
  mul_hom := evalAt_mul s f
  zero_hom := evalAt_zero s f

end EvalAt

section Eval
variable {α} {xs : List α} (s : RigSig α)

/-- Evaluation at the values in the list. -/
public def eval : Expr xs → α := evalAt s Index.val

public theorem eval_eq_evalAt (a : Expr xs) : eval s a = evalAt s Index.val a := by rfl

@[simp] public theorem eval_lift [CommRig s] {x : α} (a : Expr xs) : eval s (lift x a) = eval s a := by
  simp only [eval, evalAt_lift, Index.val_tail]

@[simp] public theorem eval_var [CommRig s] (i : Index xs) : eval s (var i) = i.val := evalAt_var ..

@[simp] public theorem eval_zero [CommRig s] : eval s (Expr.zero (xs:=xs)) = s.zero := evalAt_zero ..

@[simp] public theorem eval_add [CommRig s] (a b : Expr xs) : eval s (Expr.add a b) = s.add (eval s a) (eval s b) := evalAt_add ..

@[simp] public theorem eval_mul [CommRig s] (a b : Expr xs) : eval s (Expr.mul a b) = s.mul (eval s a) (eval s b) := evalAt_mul ..

end Eval

section Universal
variable {α} {β γ : Type _} {xs : List α} (s : RigSig β) (t : RigSig γ)

/-- A homomorphism after evaluation is evaluation at the images of the values. -/
public theorem hom_evalAt [CommRig s] [CommRig t] (h : β → γ) [RigHom s t h] (f : Index xs → β) (a : Expr xs) :
    h (evalAt s f a) = evalAt t (fun i => h (f i)) a :=
  have := withOne_map s t h
  congrArg Prod.snd (UnitalCommRig.Expr.hom_evalAt (withOne s) (withOne t) (Prod.map id h) _ a.val)

/-- The free unital commutative rig is the free commutative rig with a one. -/
private def ofWithOne (a : Nat × Expr xs) : UnitalCommRig.Expr xs :=
  let s := UnitalCommRig.Expr.sig xs
  s.add (Internal.natMul s.toRigSig a.1 s.one) a.2.val

private theorem ofWithOne_zero (a : Expr xs) : ofWithOne (Nat.sig.zero, a) = a.val :=
  op_left_id (UnitalCommRig.Expr.sig xs).add a.val

private instance : UnitalRigHom (withOne (sig xs)) (UnitalCommRig.Expr.sig xs) ofWithOne :=
  let s := UnitalCommRig.Expr.sig xs
  Internal.adjoinOne_extend _ _ _ s (Internal.natMul s.toRigSig · s.one) (Internal.natMul_one_comm s) val fun n x =>
    (Internal.hom_natMul (sig xs) s.toRigSig val n x).trans (Internal.natMul_eq_mul s n x.val)

private theorem val_evalAt_sig {ys : List β} (f : Index xs → Index ys) (a : Expr xs) :
    (evalAt (sig ys) (fun i => var (f i)) a).val = a.val.map f := by
  rw [← ofWithOne_zero, pair_evalAt, UnitalCommRig.Expr.hom_evalAt (withOne (sig ys)) (UnitalCommRig.Expr.sig ys) ofWithOne]
  simp only [ofWithOne_zero]
  rfl

/-- Evaluation at the generators changes nothing. -/
@[simp] public theorem evalAt_sig_var (a : Expr xs) : evalAt (sig xs) var a = a :=
  Expr.eq <| (val_evalAt_sig id a).trans (UnitalCommRig.Expr.map_id a.val)

/-- The universal property: a homomorphism is evaluation at its values on the generators. -/
public theorem hom_eq_evalAt [CommRig s] (h : Expr xs → β) [RigHom (sig xs) s h] (a : Expr xs) :
    h a = evalAt s (fun i => h (var i)) a := by
  rw [← hom_evalAt (sig xs) s h var a, evalAt_sig_var]

public instance (x : α) : RigHom (sig xs) (sig (x :: xs)) (lift x) where
  add_hom a b := Expr.eq ((inferInstance : UnitalRigHom (UnitalCommRig.Expr.sig xs) (UnitalCommRig.Expr.sig (x :: xs)) (.lift x)).add_hom a.val b.val)
  mul_hom a b := Expr.eq ((inferInstance : UnitalRigHom (UnitalCommRig.Expr.sig xs) (UnitalCommRig.Expr.sig (x :: xs)) (.lift x)).mul_hom a.val b.val)
  zero_hom := Expr.eq (inferInstance : UnitalRigHom (UnitalCommRig.Expr.sig xs) (UnitalCommRig.Expr.sig (x :: xs)) (.lift x)).zero_hom

end Universal

section Functor
variable {α β γ : Type _} {xs : List α} {ys : List β} {zs : List γ}

/-- Send each generator to its image. -/
@[expose] public def map (f : Index.Map xs ys) : Expr xs → Expr ys := evalAt (sig ys) fun i => var (f i)

@[simp] public theorem map_var (f : Index.Map xs ys) (i : Index xs) : map f (var i) = var (f i) :=
  evalAt_var (sig ys) ..

public instance (f : Index.Map xs ys) : RigHom (sig xs) (sig ys) (map f) :=
  inferInstanceAs (RigHom (sig xs) (sig ys) (evalAt (sig ys) fun i => var (f i)))

public theorem map_add (f : Index.Map xs ys) (a b : Expr xs) : map f (Expr.add a b) = Expr.add (map f a) (map f b) :=
  evalAt_add (sig ys) ..

public theorem map_mul (f : Index.Map xs ys) (a b : Expr xs) : map f (Expr.mul a b) = Expr.mul (map f a) (map f b) :=
  evalAt_mul (sig ys) ..

/-- The map on free commutative rigs is the one on free unital commutative rigs. -/
public theorem val_map (f : Index.Map xs ys) (a : Expr xs) : (map f a).val = a.val.map f :=
  val_evalAt_sig ..

public theorem evalAt_map (s : RigSig γ) [CommRig s] (g : Index ys → γ) (f : Index.Map xs ys) (a : Expr xs) :
    evalAt s g (map f a) = evalAt s (fun i => g (f i)) a := by
  simp only [map, hom_evalAt (sig ys) s (evalAt s g), evalAt_var]

/-- Evaluation is natural: a map that keeps the values does not change the result. -/
public theorem eval_map (s : RigSig α) [CommRig s] {xs ys : List α} (f : Index.Over xs ys) (a : Expr xs) :
    eval s (map f.val a) = eval s a := by
  simp only [eval_eq_evalAt, evalAt_map, f.property]

public theorem lift_eq_map (x : α) (a : Expr xs) : lift x a = map Index.tail a :=
  hom_eq_evalAt (sig (x :: xs)) (lift x) a

public theorem map_id (a : Expr xs) : map id a = a := evalAt_sig_var a

public theorem map_map (g : Index.Map ys zs) (f : Index.Map xs ys) (a : Expr xs) : map g (map f a) = map (g ∘ f) a :=
  evalAt_map (sig zs) ..

/-- The free commutative rig is a functor on lists. -/
public instance : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => map where
  dop_hom _ _ _ g f := funext fun a => (map_map g f a).symm
  did_hom _ := funext map_id

/-- A bijection between the generators extends to the free commutative rigs. -/
@[expose] public def mapEquiv (e : Index xs ≃ Index ys) : Expr xs ≃ Expr ys where
  toFun := map e.toFun
  invFun := map e.invFun
  left_inv a := by rw [map_map, e.invFun_comp_toFun, map_id]
  right_inv a := by rw [map_map, e.toFun_comp_invFun, map_id]

public instance (e : Index xs ≃ Index ys) : RigHom (sig xs) (sig ys) (mapEquiv e).toFun :=
  inferInstanceAs (RigHom (sig xs) (sig ys) (map e.toFun))

public instance (e : Index xs ≃ Index ys) : RigHom (sig ys) (sig xs) (mapEquiv e).invFun :=
  inferInstanceAs (RigHom (sig ys) (sig xs) (map e.invFun))

/-- Free commutative rigs with the same number of generators are isomorphic. -/
public abbrev equiv (h : xs.length = ys.length) : Expr xs ≃ Expr ys := mapEquiv (Index.equiv h)

end Functor

end Expr

/-- `Reflect s x xs` gives a normal form for `x` over the atoms `xs`. -/
public class Reflect {α} (s : RigSig α) (x : α) (xs : List α) where
  /-- The normal form. -/
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq {α} (s : RigSig α) (x xs) [inst : Reflect s x xs] : inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable {α} (s : RigSig α) [CommRig s]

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

public instance instAdd (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] : Reflect s (no_index (s.add x y)) xs where
  expr := Expr.add (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

public instance instMul (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] : Reflect s (no_index (s.mul x y)) xs where
  expr := Expr.mul (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

end Reflect

@[reflect lazy, nolint unusedArguments] public theorem reflect {α} (s : RigSig α) [CommRig s] (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] : Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [←Reflect.eq s a xs, ←Reflect.eq s b xs, h]

public meta section

/-- `comm_rig s` proves an equation that holds in all commutative rigs, where `s` is the signature.
It is `reflect s using CommRig`, and it is available after `open CommRig`. -/
scoped macro "comm_rig" opts:reflectOption* ppSpace s:term : tactic => `(tactic| reflect $[$opts:reflectOption]* $s:term using CommRig)

end

end Equational.CommRig
