/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
public meta import BatteriesEquational.Reflection.Tactic
public import BatteriesEquational.Categories
public import BatteriesEquational.Instances
public import BatteriesEquational.Theories.Ring
public import BatteriesEquational.Reflection.UnitalCommRing
import all BatteriesEquational.Reflection.AdjoinOne
import all BatteriesEquational.Reflection.Polynomial

/-! The free commutative ring consists of the elements of the free unital commutative ring without constant
term. To evaluate in a commutative ring, a one is adjoined to it, and the result has no constant term
either. -/

namespace Equational.CommRing

/-- The free commutative ring: polynomials with integer coefficients and no constant term. -/
public structure Expr {α : Type _} (xs : List α) where
  /-- The element of the free unital commutative ring. -/
  val : UnitalCommRing.Expr xs
  /-- The constant term, which is the value at zero, is zero. -/
  const_eq_zero : val.evalAt Int.sig (fun _ => Int.sig.zero) = Int.sig.zero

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
  const_eq_zero := by rw [UnitalCommRing.Expr.evalAt_lift, a.const_eq_zero]

/-- The generator at a position. -/
@[expose] public def var (i : Index xs) : Expr xs where
  val := .var i
  const_eq_zero := by rw [UnitalCommRing.Expr.evalAt_var]

/-- The zero of the free commutative ring. -/
@[expose] public protected def zero : Expr xs where
  val := .zero
  const_eq_zero := by rw [UnitalCommRing.Expr.evalAt_zero]

/-- The negation of the free commutative ring. -/
@[expose] public protected def neg (a : Expr xs) : Expr xs where
  val := a.val.neg
  const_eq_zero := by rw [UnitalCommRing.Expr.evalAt_neg, a.const_eq_zero]; rfl

/-- The addition of the free commutative ring. -/
@[expose] public protected def add (a b : Expr xs) : Expr xs where
  val := a.val.add b.val
  const_eq_zero := by rw [UnitalCommRing.Expr.evalAt_add, a.const_eq_zero, b.const_eq_zero]; rfl

/-- The multiplication of the free commutative ring. -/
@[expose] public protected def mul (a b : Expr xs) : Expr xs where
  val := a.val.mul b.val
  const_eq_zero := by rw [UnitalCommRing.Expr.evalAt_mul, a.const_eq_zero, b.const_eq_zero]; rfl

end Defs

section Completeness
variable {α} (xs : List α)

/-- The signature of the free commutative ring. -/
@[expose] public def sig : RingSig (Expr xs) where
  add := Expr.add
  mul := Expr.mul
  zero := Expr.zero
  neg := Expr.neg

public instance : CommRing (sig xs) where
  add_assoc _ _ _ := Expr.eq (op_assoc (UnitalCommRing.Expr.sig xs).toUnitalRigSig.add ..)
  add_comm _ _ := Expr.eq (op_comm (UnitalCommRing.Expr.sig xs).toUnitalRigSig.add ..)
  add_right_id _ := Expr.eq (op_right_id (UnitalCommRing.Expr.sig xs).toUnitalRigSig.add _)
  add_right_inv a :=
    let s := UnitalCommRing.Expr.sig xs
    Expr.eq (op_right_inv s.add (inv:=s.neg) (id:=s.zero) a.val)
  mul_assoc _ _ _ := Expr.eq (op_assoc (UnitalCommRing.Expr.sig xs).toUnitalRigSig.mul ..)
  mul_comm _ _ := Expr.eq (op_comm (UnitalCommRing.Expr.sig xs).toUnitalRigSig.mul ..)
  mul_right_distrib _ _ _ := Expr.eq (op_right_distrib (UnitalCommRing.Expr.sig xs).toUnitalRigSig.mul ..)

public instance : RingHom (sig xs) (UnitalCommRing.Expr.sig xs).toRingSig val where
  add_hom _ _ := rfl
  mul_hom _ _ := rfl
  zero_hom := rfl
  neg_hom _ := rfl

end Completeness

section WithOne
variable {β γ : Type _} (s : RingSig β) (t : RingSig γ)

/-- Adjoin a one to a commutative ring. -/
private def withOne : UnitalRingSig (Int × β) :=
  let u := Internal.adjoinOne Int.sig.toUnitalRigSig s.toRigSig (Internal.intMul s)
  { toRigSig := u.toRigSig, one := u.one, neg := fun a => (Int.sig.neg a.1, s.neg a.2) }

private instance [CommRing s] : UnitalCommRing (withOne s) :=
  let u := withOne s
  have : UnitalCommRig u.toUnitalRigSig := Internal.adjoinOne_unitalCommRig (Internal.intMul_action s)
  { toCommSemiring := inferInstanceAs (CommSemiring u.toUnitalRigSig.toSemiringSig)
    add_right_id := op_right_id u.toUnitalRigSig.add
    mul_right_id := op_right_id u.toUnitalRigSig.mul
    add_right_inv := fun _ => Prod.ext (op_right_inv Int.sig.add _) (op_right_inv s.add _) }

private instance withOne_fst : UnitalRingHom (withOne s) Int.sig Prod.fst where
  toUnitalRigHom := Internal.adjoinOne_fst ..
  neg_hom _ := rfl

private theorem withOne_map [CommRing s] (h : β → γ) [hh : RingHom s t h] : UnitalRingHom (withOne s) (withOne t) (Prod.map id h) where
  toUnitalRigHom := Internal.adjoinOne_map _ _ _ _ _ h (Internal.hom_intMul s t h)
  neg_hom _ := Prod.ext rfl (hh.neg_hom _)

end WithOne

section EvalAt
variable {α} {β : Type _} {xs : List α} (s : RingSig β)

/-- Evaluation with any values for the generators. -/
public def evalAt (f : Index xs → β) (a : Expr xs) : β :=
  (a.val.evalAt (withOne s) fun i => (Int.sig.zero, f i)).2

private theorem pair_evalAt [CommRing s] (f : Index xs → β) (a : Expr xs) :
    (Int.sig.zero, evalAt s f a) = a.val.evalAt (withOne s) fun i => (Int.sig.zero, f i) :=
  Prod.ext ((UnitalCommRing.Expr.hom_evalAt (withOne s) Int.sig Prod.fst _ a.val).trans a.const_eq_zero).symm rfl

@[simp] public theorem evalAt_lift [CommRing s] {x : α} (f : Index (x :: xs) → β) (a : Expr xs) :
    evalAt s f (lift x a) = evalAt s (fun i => f i.tail) a :=
  congrArg Prod.snd (UnitalCommRing.Expr.evalAt_lift ..)

@[simp] public theorem evalAt_var [CommRing s] (f : Index xs → β) (i : Index xs) : evalAt s f (var i) = f i :=
  congrArg Prod.snd (UnitalCommRing.Expr.evalAt_var ..)

@[simp] public theorem evalAt_zero [CommRing s] (f : Index xs → β) : evalAt s f Expr.zero = s.zero :=
  congrArg Prod.snd (UnitalCommRing.Expr.evalAt_zero (withOne s) _)

@[simp] public theorem evalAt_neg [CommRing s] (f : Index xs → β) (a : Expr xs) :
    evalAt s f (Expr.neg a) = s.neg (evalAt s f a) :=
  congrArg Prod.snd (UnitalCommRing.Expr.evalAt_neg (withOne s) _ a.val)

@[simp] public theorem evalAt_add [CommRing s] (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.add a b) = s.add (evalAt s f a) (evalAt s f b) :=
  congrArg Prod.snd (UnitalCommRing.Expr.evalAt_add (withOne s) _ a.val b.val)

@[simp] public theorem evalAt_mul [CommRing s] (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.mul a b) = s.mul (evalAt s f a) (evalAt s f b) := by
  apply congrArg Prod.snd (a₁ := (Int.sig.zero, _)) (a₂ := (Int.sig.zero, _))
  show (Int.sig.zero, evalAt s f (Expr.mul a b)) = (Int.sig.zero, s.mul _ _)
  rw [pair_evalAt, ← Internal.adjoinOne_mul (Internal.intMul_action s), pair_evalAt, pair_evalAt]
  exact UnitalCommRing.Expr.evalAt_mul (withOne s) _ a.val b.val

public instance [CommRing s] (f : Index xs → β) : RingHom (sig xs) s (evalAt s f) where
  add_hom := evalAt_add s f
  mul_hom := evalAt_mul s f
  zero_hom := evalAt_zero s f
  neg_hom := evalAt_neg s f

end EvalAt

section Eval
variable {α} {xs : List α} (s : RingSig α)

/-- Evaluation at the values in the list. -/
public def eval : Expr xs → α := evalAt s Index.val

public theorem eval_eq_evalAt (a : Expr xs) : eval s a = evalAt s Index.val a := by rfl

@[simp] public theorem eval_lift [CommRing s] {x : α} (a : Expr xs) : eval s (lift x a) = eval s a := by
  simp only [eval, evalAt_lift, Index.val_tail]

@[simp] public theorem eval_var [CommRing s] (i : Index xs) : eval s (var i) = i.val := evalAt_var ..

@[simp] public theorem eval_zero [CommRing s] : eval s (Expr.zero (xs:=xs)) = s.zero := evalAt_zero ..

@[simp] public theorem eval_neg [CommRing s] (a : Expr xs) : eval s (Expr.neg a) = s.neg (eval s a) := evalAt_neg ..

@[simp] public theorem eval_add [CommRing s] (a b : Expr xs) : eval s (Expr.add a b) = s.add (eval s a) (eval s b) := evalAt_add ..

@[simp] public theorem eval_mul [CommRing s] (a b : Expr xs) : eval s (Expr.mul a b) = s.mul (eval s a) (eval s b) := evalAt_mul ..

end Eval

section Universal
variable {α} {β γ : Type _} {xs : List α} (s : RingSig β) (t : RingSig γ)

/-- A homomorphism after evaluation is evaluation at the images of the values. -/
public theorem hom_evalAt [CommRing s] [CommRing t] (h : β → γ) [RingHom s t h] (f : Index xs → β) (a : Expr xs) :
    h (evalAt s f a) = evalAt t (fun i => h (f i)) a :=
  have := withOne_map s t h
  congrArg Prod.snd (UnitalCommRing.Expr.hom_evalAt (withOne s) (withOne t) (Prod.map id h) _ a.val)

/-- The free unital commutative ring is the free commutative ring with a one. -/
private def ofWithOne (a : Int × Expr xs) : UnitalCommRing.Expr xs :=
  let s := UnitalCommRing.Expr.sig xs
  s.add (Internal.intMul s.toRingSig a.1 s.one) a.2.val

private theorem ofWithOne_zero (a : Expr xs) : ofWithOne (Int.sig.zero, a) = a.val :=
  let s := UnitalCommRing.Expr.sig xs
  (congrArg (s.add · a.val) (Internal.intMul_hom s.toRingSig s.one).id_hom).trans (op_left_id s.toUnitalRigSig.add a.val)

private instance : UnitalRingHom (withOne (sig xs)) (UnitalCommRing.Expr.sig xs) ofWithOne :=
  let s := UnitalCommRing.Expr.sig xs
  have hv : RingHom (sig xs) s.toRingSig val := inferInstance
  have : UnitalRigHom (withOne (sig xs)).toUnitalRigSig s.toUnitalRigSig ofWithOne :=
    Internal.adjoinOne_extend _ _ _ s.toUnitalRigSig (Internal.intMul s.toRingSig · s.one) (Internal.intMul_one_comm s) val (hh := hv.toRigHom) fun n x =>
      (Internal.hom_intMul (sig xs) s.toRingSig val n x).trans (Internal.intMul_eq_mul s n x.val)
  { toUnitalRigHom := this
    neg_hom := Internal.rigHom_neg (withOne (sig xs)).toRingSig s.toRingSig ofWithOne }

private theorem val_evalAt_sig {ys : List β} (f : Index xs → Index ys) (a : Expr xs) :
    (evalAt (sig ys) (fun i => var (f i)) a).val = a.val.map f := by
  rw [← ofWithOne_zero, pair_evalAt, UnitalCommRing.Expr.hom_evalAt (withOne (sig ys)) (UnitalCommRing.Expr.sig ys) ofWithOne]
  simp only [ofWithOne_zero]
  rfl

/-- Evaluation at the generators changes nothing. -/
@[simp] public theorem evalAt_sig_var (a : Expr xs) : evalAt (sig xs) var a = a :=
  Expr.eq <| (val_evalAt_sig id a).trans (UnitalCommRing.Expr.map_id a.val)

/-- The universal property: a homomorphism is evaluation at its values on the generators. -/
public theorem hom_eq_evalAt [CommRing s] (h : Expr xs → β) [RingHom (sig xs) s h] (a : Expr xs) :
    h a = evalAt s (fun i => h (var i)) a := by
  rw [← hom_evalAt (sig xs) s h var a, evalAt_sig_var]

public instance (x : α) : RingHom (sig xs) (sig (x :: xs)) (lift x) where
  add_hom a b := Expr.eq ((inferInstance : UnitalRingHom (UnitalCommRing.Expr.sig xs) (UnitalCommRing.Expr.sig (x :: xs)) (.lift x)).add_hom a.val b.val)
  mul_hom a b := Expr.eq ((inferInstance : UnitalRingHom (UnitalCommRing.Expr.sig xs) (UnitalCommRing.Expr.sig (x :: xs)) (.lift x)).mul_hom a.val b.val)
  zero_hom := Expr.eq (inferInstance : UnitalRingHom (UnitalCommRing.Expr.sig xs) (UnitalCommRing.Expr.sig (x :: xs)) (.lift x)).zero_hom
  neg_hom a := Expr.eq ((inferInstance : UnitalRingHom (UnitalCommRing.Expr.sig xs) (UnitalCommRing.Expr.sig (x :: xs)) (.lift x)).neg_hom a.val)

end Universal

section Functor
variable {α β γ : Type _} {xs : List α} {ys : List β} {zs : List γ}

/-- Send each generator to its image. -/
@[expose] public def map (f : Index.Map xs ys) : Expr xs → Expr ys := evalAt (sig ys) fun i => var (f i)

@[simp] public theorem map_var (f : Index.Map xs ys) (i : Index xs) : map f (var i) = var (f i) :=
  evalAt_var (sig ys) ..

public instance (f : Index.Map xs ys) : RingHom (sig xs) (sig ys) (map f) :=
  inferInstanceAs (RingHom (sig xs) (sig ys) (evalAt (sig ys) fun i => var (f i)))

public theorem map_neg (f : Index.Map xs ys) (a : Expr xs) : map f (Expr.neg a) = Expr.neg (map f a) :=
  evalAt_neg (sig ys) ..

public theorem map_add (f : Index.Map xs ys) (a b : Expr xs) : map f (Expr.add a b) = Expr.add (map f a) (map f b) :=
  evalAt_add (sig ys) ..

public theorem map_mul (f : Index.Map xs ys) (a b : Expr xs) : map f (Expr.mul a b) = Expr.mul (map f a) (map f b) :=
  evalAt_mul (sig ys) ..

/-- The map on free commutative rings is the one on free unital commutative rings. -/
public theorem val_map (f : Index.Map xs ys) (a : Expr xs) : (map f a).val = a.val.map f :=
  val_evalAt_sig ..

public theorem evalAt_map (s : RingSig γ) [CommRing s] (g : Index ys → γ) (f : Index.Map xs ys) (a : Expr xs) :
    evalAt s g (map f a) = evalAt s (fun i => g (f i)) a := by
  simp only [map, hom_evalAt (sig ys) s (evalAt s g), evalAt_var]

/-- Evaluation is natural: a map that keeps the values does not change the result. -/
public theorem eval_map (s : RingSig α) [CommRing s] {xs ys : List α} (f : Index.Over xs ys) (a : Expr xs) :
    eval s (map f.val a) = eval s a := by
  simp only [eval_eq_evalAt, evalAt_map, f.property]

public theorem lift_eq_map (x : α) (a : Expr xs) : lift x a = map Index.tail a :=
  hom_eq_evalAt (sig (x :: xs)) (lift x) a

public theorem map_id (a : Expr xs) : map id a = a := evalAt_sig_var a

public theorem map_map (g : Index.Map ys zs) (f : Index.Map xs ys) (a : Expr xs) : map g (map f a) = map (g ∘ f) a :=
  evalAt_map (sig zs) ..

/-- The free commutative ring is a functor on lists. -/
public instance : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => map where
  dop_hom _ _ _ g f := funext fun a => (map_map g f a).symm
  did_hom _ := funext map_id

/-- A bijection between the generators extends to the free commutative rings. -/
@[expose] public def mapEquiv (e : Index xs ≃ Index ys) : Expr xs ≃ Expr ys where
  toFun := map e.toFun
  invFun := map e.invFun
  left_inv a := by rw [map_map, e.invFun_comp_toFun, map_id]
  right_inv a := by rw [map_map, e.toFun_comp_invFun, map_id]

public instance (e : Index xs ≃ Index ys) : RingHom (sig xs) (sig ys) (mapEquiv e).toFun :=
  inferInstanceAs (RingHom (sig xs) (sig ys) (map e.toFun))

public instance (e : Index xs ≃ Index ys) : RingHom (sig ys) (sig xs) (mapEquiv e).invFun :=
  inferInstanceAs (RingHom (sig ys) (sig xs) (map e.invFun))

/-- Free commutative rings with the same number of generators are isomorphic. -/
public abbrev equiv (h : xs.length = ys.length) : Expr xs ≃ Expr ys := mapEquiv (Index.equiv h)

end Functor

end Expr

/-- `Reflect s x xs` gives a normal form for `x` over the atoms `xs`. -/
public class Reflect {α} (s : RingSig α) (x : α) (xs : List α) where
  /-- The normal form. -/
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq {α} (s : RingSig α) (x xs) [inst : Reflect s x xs] : inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable {α} (s : RingSig α) [CommRing s]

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

public instance instNeg (x : α) {xs : List α} [Reflect s x xs] : Reflect s (no_index (s.neg x)) xs where
  expr := Expr.neg (expr s x)
  eval_eq := by simp [eval_eq]

public instance instAdd (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] : Reflect s (no_index (s.add x y)) xs where
  expr := Expr.add (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

public instance instMul (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] : Reflect s (no_index (s.mul x y)) xs where
  expr := Expr.mul (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

end Reflect

@[reflect lazy, nolint unusedArguments] public theorem reflect {α} (s : RingSig α) [CommRing s] (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] : Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [←Reflect.eq s a xs, ←Reflect.eq s b xs, h]

public meta section

/-- `comm_ring s` proves an equation that holds in all commutative rings, where `s` is the signature.
It is `reflect s using CommRing`, and it is available after `open CommRing`. -/
scoped macro "comm_ring" opts:reflectOption* ppSpace s:term : tactic => `(tactic| reflect $[$opts:reflectOption]* $s:term using CommRing)

end

end Equational.CommRing
