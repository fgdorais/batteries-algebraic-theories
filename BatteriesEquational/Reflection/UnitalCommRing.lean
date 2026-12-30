/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
public meta import BatteriesEquational.Reflection.Tactic
public import BatteriesEquational.Categories
public import BatteriesEquational.Instances
public import BatteriesEquational.Theories.UnitalRing
public import BatteriesEquational.Reflection.CommGroup
public import BatteriesEquational.Reflection.Polynomial
import all BatteriesEquational.Reflection.Polynomial

/-! The free unital commutative ring consists of the polynomials with integer coefficients. The
integers have exactly one homomorphism to every unital commutative ring, because they are the free
commutative group on one generator. Negation is multiplication by the constant `-1`. -/

namespace Equational.UnitalCommRing

section Hom
variable {β γ : Type _} (s : UnitalRingSig β) (t : UnitalRingSig γ)

/-- A homomorphism of unital rigs between unital commutative rings preserves negation. -/
private theorem ofRigHom [UnitalCommRing s] [UnitalCommRing t] (h : β → γ) (hh : UnitalRigHom s.toUnitalRigSig t.toUnitalRigSig h) :
    UnitalRingHom s t h where
  toUnitalRigHom := hh
  neg_hom x := by
    apply op_right_cancel t.add (h x)
    rw [op_left_inv t.add]
    refine (hh.add_hom _ _).symm.trans (.trans (congrArg h ?_) hh.zero_hom)
    exact op_left_inv s.add x

end Hom

section IntHom
variable {β : Type _} (s : UnitalRingSig β)

/-- The integers in a unital ring, as multiples of one. -/
private def intHom (n : Int) : β := CommGroup.Expr.evalAt (xs:=[()]) s.toAddGroupSig (fun _ => s.one) (.cons n .nil)

private theorem intHom_one [UnitalCommRing s] : intHom s 1 = s.one :=
  CommGroup.Expr.evalAt_var (xs:=[()]) s.toAddGroupSig (fun _ => s.one) .head

private instance instAddHom [UnitalCommRing s] : GroupHom Int.sig.toAddGroupSig s.toAddGroupSig (intHom s) where
  op_hom m n := CommGroup.Expr.evalAt_op s.toAddGroupSig _ (.cons m .nil) (.cons n .nil)
  id_hom := CommGroup.Expr.evalAt_id s.toAddGroupSig _
  inv_hom n := CommGroup.Expr.evalAt_inv s.toAddGroupSig _ (.cons n .nil)

/-- Additive maps from the integers are determined by the value at one. -/
private theorem addHom_ext (g h : Int → β) (hg : GroupHom Int.sig.toAddGroupSig s.toAddGroupSig g)
    (hh : GroupHom Int.sig.toAddGroupSig s.toAddGroupSig h) (w : g 1 = h 1) (n : Int) : g n = h n := by
  let r : CommGroup.Expr [()] → Int | .cons n .nil => n
  have e (g : Int → β) (hg : GroupHom Int.sig.toAddGroupSig s.toAddGroupSig g) :
      g n = CommGroup.Expr.evalAt s.toAddGroupSig (fun i => g (r (.var i))) (.cons n .nil) :=
    have : GroupHom (CommGroup.Expr.sig [()]) s.toAddGroupSig (fun a => g (r a)) := {
      op_hom := fun | .cons _ .nil, .cons _ .nil => hg.op_hom _ _
      id_hom := hg.id_hom
      inv_hom := fun | .cons _ .nil => hg.inv_hom _ }
    CommGroup.Expr.hom_eq_evalAt s.toAddGroupSig (fun a => g (r a)) (.cons n .nil)
  rw [e g hg, e h hh]
  congr 1
  funext i
  cases i with
  | head => exact w
  | tail i => cases i

private theorem mul_right_neg [UnitalCommRing s] (x y : β) : s.mul x (s.neg y) = s.neg (s.mul x y) := by
  apply op_right_cancel s.add (s.mul x y)
  rw [← op_left_distrib s.mul, op_left_inv s.add, op_left_inv s.add, op_right_nil s.mul]

private theorem intHom_mul [UnitalCommRing s] (m n : Int) : intHom s (m * n) = s.mul (intHom s m) (intHom s n) := by
  have i := instAddHom s
  refine addHom_ext s (fun n => intHom s (m * n)) (fun n => s.mul (intHom s m) (intHom s n)) ?_ ?_ ?_ n
  · exact {
      op_hom a b := (congrArg (intHom s) (Int.mul_add m a b)).trans (i.op_hom _ _)
      id_hom := (congrArg (intHom s) (Int.mul_zero m)).trans i.id_hom
      inv_hom a := (congrArg (intHom s) (Int.mul_neg m a)).trans (i.inv_hom _) }
  · exact {
      op_hom a b := (congrArg (s.mul _) (i.op_hom a b)).trans (op_left_distrib s.mul _ _ _)
      id_hom := (congrArg (s.mul _) i.id_hom).trans (op_right_nil s.mul _)
      inv_hom a := (congrArg (s.mul _) (i.inv_hom a)).trans (mul_right_neg s _ _) }
  · simp only [Int.mul_one, intHom_one, op_right_id s.mul]

private instance [UnitalCommRing s] : UnitalRigHom Int.sig.toUnitalRigSig s.toUnitalRigSig (intHom s) where
  add_hom := (instAddHom s).op_hom
  mul_hom := intHom_mul s
  zero_hom := (instAddHom s).id_hom
  one_hom := intHom_one s

private theorem hom_eq_intHom [UnitalCommRing s] (h : Int → β) [hh : UnitalRigHom Int.sig.toUnitalRigSig s.toUnitalRigSig h] (n : Int) :
    h n = intHom s n :=
  have hr := ofRigHom Int.sig s h hh
  addHom_ext s h (intHom s) { op_hom := hr.add_hom, id_hom := hr.zero_hom, inv_hom := hr.neg_hom } (instAddHom s)
    (hr.one_hom.trans (intHom_one s).symm) n

end IntHom

/-- The free unital commutative ring: polynomials with integer coefficients and one variable for
each position of the list. -/
@[expose] public def Expr {α : Type _} (xs : List α) : Type := Internal.MPoly Int.sig.toUnitalRigSig xs

namespace Expr

public instance instDecidableEq {α} (xs : List α) : DecidableEq (Expr xs) :=
  Internal.MPoly.instDecidableEq Int.sig.toUnitalRigSig xs

section Defs
variable {α} {xs : List α}

/-- The same expression over a longer list. -/
@[expose] public def lift (x : α) : Expr xs → Expr (x :: xs) := Internal.MPoly.lift Int.sig.toUnitalRigSig x

/-- The generator at a position. -/
@[expose] public def var : Index xs → Expr xs := Internal.MPoly.var Int.sig.toUnitalRigSig

/-- The zero of the free unital commutative ring. -/
@[expose] public protected def zero : Expr xs := (Internal.MPoly.sig Int.sig.toUnitalRigSig xs).zero

/-- The one of the free unital commutative ring. -/
@[expose] public protected def one : Expr xs := (Internal.MPoly.sig Int.sig.toUnitalRigSig xs).one

/-- The negation of the free unital commutative ring. -/
@[expose] public protected def neg : Expr xs → Expr xs :=
  (Internal.MPoly.sig Int.sig.toUnitalRigSig xs).mul (Internal.MPoly.const _ (Int.sig.neg Int.sig.one))

/-- The addition of the free unital commutative ring. -/
@[expose] public protected def add : Expr xs → Expr xs → Expr xs := (Internal.MPoly.sig Int.sig.toUnitalRigSig xs).add

/-- The multiplication of the free unital commutative ring. -/
@[expose] public protected def mul : Expr xs → Expr xs → Expr xs := (Internal.MPoly.sig Int.sig.toUnitalRigSig xs).mul

end Defs

section Completeness
variable {α} (xs : List α)

/-- The signature of the free unital commutative ring. -/
@[expose] public def sig : UnitalRingSig (Expr xs) where
  add := Expr.add
  mul := Expr.mul
  neg := Expr.neg
  zero := Expr.zero
  one := Expr.one

public instance : UnitalCommRing (sig xs) :=
  have : UnitalCommRig (sig xs).toUnitalRigSig := Internal.MPoly.instUnitalCommRig Int.sig.toUnitalRigSig xs
  { toCommSemiring := inferInstanceAs (CommSemiring (sig xs).toUnitalRigSig.toSemiringSig)
    add_right_id := op_right_id (sig xs).toUnitalRigSig.add
    mul_right_id := op_right_id (sig xs).toUnitalRigSig.mul
    add_right_inv := by
      let r := Int.sig.toUnitalRigSig
      let s := Internal.MPoly.sig r xs
      let c : Expr xs := Internal.MPoly.const r (Int.sig.neg Int.sig.one)
      have : UnitalCommRig s := Internal.MPoly.instUnitalCommRig r xs
      intro a
      show s.add a (s.mul c a) = s.zero
      have h : s.add s.one c = s.zero := by
        rw [← UnitalRigHom.one r s (Internal.MPoly.const r), ← UnitalRigHom.zero r s (Internal.MPoly.const r)]
        exact (UnitalRigHom.add r s (Internal.MPoly.const r) _ _).symm
      have h := (op_right_distrib s.mul s.one c a).symm.trans (congrArg (s.mul · a) h)
      exact (congrArg (s.add · (s.mul c a)) (op_left_id s.mul (id:=s.one) a)).symm.trans (h.trans (op_left_nil s.mul a)) }

end Completeness

section EvalAt
variable {α} {β : Type _} {xs : List α} (s : UnitalRingSig β)

/-- Evaluation with any values for the generators. -/
public def evalAt : (Index xs → β) → Expr xs → β := Internal.MPoly.evalAt s.toUnitalRigSig (intHom s)

public instance [UnitalCommRing s] (f : Index xs → β) : UnitalRingHom (sig xs) s (evalAt s f) :=
  ofRigHom (sig xs) s (evalAt s f) (Internal.MPoly.instHom s.toUnitalRigSig (intHom s) f)

@[simp] public theorem evalAt_lift [UnitalCommRing s] {x : α} (f : Index (x :: xs) → β) (a : Expr xs) :
    evalAt s f (lift x a) = evalAt s (fun i => f i.tail) a := Internal.MPoly.evalAt_lift ..

@[simp] public theorem evalAt_var [UnitalCommRing s] (f : Index xs → β) (i : Index xs) : evalAt s f (var i) = f i :=
  Internal.MPoly.evalAt_var ..

@[simp] public theorem evalAt_zero [UnitalCommRing s] (f : Index xs → β) : evalAt s f Expr.zero = s.zero :=
  UnitalRigHom.zero (sig xs).toUnitalRigSig s.toUnitalRigSig (evalAt s f)

@[simp] public theorem evalAt_one [UnitalCommRing s] (f : Index xs → β) : evalAt s f Expr.one = s.one :=
  UnitalRigHom.one (sig xs).toUnitalRigSig s.toUnitalRigSig (evalAt s f)

@[simp] public theorem evalAt_neg [UnitalCommRing s] (f : Index xs → β) (a : Expr xs) :
    evalAt s f (Expr.neg a) = s.neg (evalAt s f a) := neg_hom (s:=(sig xs).toRingSig) (t:=s.toRingSig) (h:=evalAt s f) a

@[simp] public theorem evalAt_add [UnitalCommRing s] (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.add a b) = s.add (evalAt s f a) (evalAt s f b) := UnitalRigHom.add (sig xs).toUnitalRigSig s.toUnitalRigSig (evalAt s f) a b

@[simp] public theorem evalAt_mul [UnitalCommRing s] (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.mul a b) = s.mul (evalAt s f a) (evalAt s f b) := UnitalRigHom.mul (sig xs).toUnitalRigSig s.toUnitalRigSig (evalAt s f) a b

end EvalAt

section Eval
variable {α} {xs : List α} (s : UnitalRingSig α)

/-- Evaluation at the values in the list. -/
public def eval : Expr xs → α := evalAt s Index.val

public theorem eval_eq_evalAt (a : Expr xs) : eval s a = evalAt s Index.val a := by rfl

@[simp] public theorem eval_lift [UnitalCommRing s] {x : α} (a : Expr xs) : eval s (lift x a) = eval s a := by
  simp only [eval, evalAt_lift, Index.val_tail]

@[simp] public theorem eval_var [UnitalCommRing s] (i : Index xs) : eval s (var i) = i.val := evalAt_var ..

@[simp] public theorem eval_zero [UnitalCommRing s] : eval s (Expr.zero (xs:=xs)) = s.zero := evalAt_zero ..

@[simp] public theorem eval_one [UnitalCommRing s] : eval s (Expr.one (xs:=xs)) = s.one := evalAt_one ..

@[simp] public theorem eval_neg [UnitalCommRing s] (a : Expr xs) : eval s (Expr.neg a) = s.neg (eval s a) := evalAt_neg ..

@[simp] public theorem eval_add [UnitalCommRing s] (a b : Expr xs) : eval s (Expr.add a b) = s.add (eval s a) (eval s b) := evalAt_add ..

@[simp] public theorem eval_mul [UnitalCommRing s] (a b : Expr xs) : eval s (Expr.mul a b) = s.mul (eval s a) (eval s b) := evalAt_mul ..

end Eval

section Universal
variable {α} {β γ : Type _} {xs : List α} (s : UnitalRingSig β) (t : UnitalRingSig γ)

/-- The universal property: a homomorphism is evaluation at its values on the generators. -/
public theorem hom_eq_evalAt [UnitalCommRing s] (h : Expr xs → β) [hh : UnitalRingHom (sig xs) s h] (a : Expr xs) :
    h a = evalAt s (fun i => h (var i)) a :=
  have : UnitalRigHom (Internal.MPoly.sig Int.sig.toUnitalRigSig xs) s.toUnitalRigSig h := hh.toUnitalRigHom
  have := UnitalRigHom.comp Int.sig.toUnitalRigSig (Internal.MPoly.sig Int.sig.toUnitalRigSig xs) s.toUnitalRigSig h (Internal.MPoly.const _)
  Internal.MPoly.hom_eq_evalAt s.toUnitalRigSig (intHom s) h (hom_eq_intHom s _) a

/-- A homomorphism after evaluation is evaluation at the images of the values. -/
public theorem hom_evalAt [UnitalCommRing s] [UnitalCommRing t] (h : β → γ) [UnitalRingHom s t h] (f : Index xs → β) (a : Expr xs) :
    h (evalAt s f a) = evalAt t (fun i => h (f i)) a := by
  have := ofRigHom (sig xs) t (fun a => h (evalAt s f a)) (UnitalRigHom.comp (sig xs).toUnitalRigSig s.toUnitalRigSig t.toUnitalRigSig h (evalAt s f))
  rw [hom_eq_evalAt t (fun a => h (evalAt s f a)) a]
  simp only [evalAt_var]

/-- Evaluation at the generators changes nothing. -/
@[simp] public theorem evalAt_sig_var (a : Expr xs) : evalAt (sig xs) var a = a :=
  have : UnitalRingHom (sig xs) (sig xs) id := { add_hom _ _ := rfl, mul_hom _ _ := rfl, zero_hom := rfl, neg_hom _ := rfl, one_hom := rfl }
  (hom_eq_evalAt (sig xs) id a).symm

public instance (x : α) : UnitalRingHom (sig xs) (sig (x :: xs)) (lift x) :=
  ofRigHom (sig xs) (sig (x :: xs)) (lift x) (inferInstanceAs (UnitalRigHom (Internal.MPoly.sig _ xs) (Internal.MPoly.sig _ (x :: xs)) (Internal.MPoly.lift _ x)))

end Universal

section Functor
variable {α β γ : Type _} {xs : List α} {ys : List β} {zs : List γ}

/-- Send each generator to its image. -/
@[expose] public def map (f : Index.Map xs ys) : Expr xs → Expr ys := evalAt (sig ys) fun i => var (f i)

@[simp] public theorem map_var (f : Index.Map xs ys) (i : Index xs) : map f (var i) = var (f i) :=
  evalAt_var (sig ys) ..

public instance (f : Index.Map xs ys) : UnitalRingHom (sig xs) (sig ys) (map f) :=
  inferInstanceAs (UnitalRingHom (sig xs) (sig ys) (evalAt (sig ys) fun i => var (f i)))

public theorem map_neg (f : Index.Map xs ys) (a : Expr xs) : map f (Expr.neg a) = Expr.neg (map f a) :=
  evalAt_neg (sig ys) ..

public theorem map_add (f : Index.Map xs ys) (a b : Expr xs) : map f (Expr.add a b) = Expr.add (map f a) (map f b) :=
  evalAt_add (sig ys) ..

public theorem map_mul (f : Index.Map xs ys) (a b : Expr xs) : map f (Expr.mul a b) = Expr.mul (map f a) (map f b) :=
  evalAt_mul (sig ys) ..

public theorem evalAt_map (s : UnitalRingSig γ) [UnitalCommRing s] (g : Index ys → γ) (f : Index.Map xs ys) (a : Expr xs) :
    evalAt s g (map f a) = evalAt s (fun i => g (f i)) a := by
  simp only [map, hom_evalAt (sig ys) s (evalAt s g), evalAt_var]

/-- Evaluation is natural: a map that keeps the values does not change the result. -/
public theorem eval_map (s : UnitalRingSig α) [UnitalCommRing s] {xs ys : List α} (f : Index.Over xs ys) (a : Expr xs) :
    eval s (map f.val a) = eval s a := by
  simp only [eval_eq_evalAt, evalAt_map, f.property]

public theorem lift_eq_map (x : α) (a : Expr xs) : lift x a = map Index.tail a :=
  hom_eq_evalAt (sig (x :: xs)) (lift x) a

public theorem map_id (a : Expr xs) : map id a = a := evalAt_sig_var a

public theorem map_map (g : Index.Map ys zs) (f : Index.Map xs ys) (a : Expr xs) : map g (map f a) = map (g ∘ f) a :=
  evalAt_map (sig zs) ..

/-- The free unital commutative ring is a functor on lists. -/
public instance : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => map where
  dop_hom _ _ _ g f := funext fun a => (map_map g f a).symm
  did_hom _ := funext map_id

/-- A bijection between the generators extends to the free unital commutative rings. -/
@[expose] public def mapEquiv (e : Index xs ≃ Index ys) : Expr xs ≃ Expr ys where
  toFun := map e.toFun
  invFun := map e.invFun
  left_inv a := by rw [map_map, e.invFun_comp_toFun, map_id]
  right_inv a := by rw [map_map, e.toFun_comp_invFun, map_id]

public instance (e : Index xs ≃ Index ys) : UnitalRingHom (sig xs) (sig ys) (mapEquiv e).toFun :=
  inferInstanceAs (UnitalRingHom (sig xs) (sig ys) (map e.toFun))

public instance (e : Index xs ≃ Index ys) : UnitalRingHom (sig ys) (sig xs) (mapEquiv e).invFun :=
  inferInstanceAs (UnitalRingHom (sig ys) (sig xs) (map e.invFun))

/-- Free unital commutative rings with the same number of generators are isomorphic. -/
public abbrev equiv (h : xs.length = ys.length) : Expr xs ≃ Expr ys := mapEquiv (Index.equiv h)

end Functor

end Expr

/-- `Reflect s x xs` gives a normal form for `x` over the atoms `xs`. -/
public class Reflect {α} (s : UnitalRingSig α) (x : α) (xs : List α) where
  /-- The normal form. -/
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq {α} (s : UnitalRingSig α) (x xs) [inst : Reflect s x xs] : inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable {α} (s : UnitalRingSig α) [UnitalCommRing s]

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

@[reflect, nolint unusedArguments] public theorem reflect {α} (s : UnitalRingSig α) [UnitalCommRing s] (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] : Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [←Reflect.eq s a xs, ←Reflect.eq s b xs, h]

public meta section

/-- `unital_comm_ring s` proves an equation that holds in all unital commutative rings, where `s` is the signature.
It is `reflect s using UnitalCommRing`, and it is available after `open UnitalCommRing`. -/
scoped macro "unital_comm_ring " s:term : tactic => `(tactic| reflect $s using UnitalCommRing)

end

end Equational.UnitalCommRing
