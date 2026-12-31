/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
public meta import BatteriesEquational.Reflection.Tactic
public import BatteriesEquational.Categories
public import BatteriesEquational.Instances
public import BatteriesEquational.Theories.UnitalSemiring
public import BatteriesEquational.Reflection.UnitalCommRig
import all BatteriesEquational.Reflection.AdjoinZero

/-! The free unital commutative semiring is the free unital commutative rig without zero. To evaluate in a
unital commutative semiring, a zero is adjoined to it, and the result is never that zero. -/

namespace Equational.UnitalCommSemiring

/-- The free unital commutative semiring: polynomials with natural number coefficients,
other than zero. -/
public structure Expr {α : Type _} (xs : List α) where
  /-- The element of the free unital commutative rig. -/
  val : UnitalCommRig.Expr xs
  /-- It is not zero. -/
  ne_zero : val ≠ .zero

namespace Expr

public protected theorem eq {α} {xs : List α} : {a b : Expr xs} → a.val = b.val → a = b
| ⟨_,_⟩, ⟨_,_⟩, rfl => rfl

public instance instDecidableEq {α} (xs : List α) : DecidableEq (Expr xs)
| ⟨a,_⟩, ⟨b,_⟩ =>
  match (inferInstance : Decidable (a = b)) with
  | isTrue h => isTrue (Expr.eq h)
  | isFalse h => isFalse fun | rfl => h rfl

section NeZero
variable {α} {xs : List α}

public theorem var_ne_zero (i : Index xs) : UnitalCommRig.Expr.var i ≠ .zero :=
  Internal.ne_zero (UnitalCommRig.Expr.evalAt_var Internal.boolSig _ i)

public theorem one_ne_zero : (UnitalCommRig.Expr.one : UnitalCommRig.Expr xs) ≠ .zero :=
  Internal.ne_zero (UnitalCommRig.Expr.evalAt_one Internal.boolSig _)

public theorem lift_ne_zero (x : α) {a : UnitalCommRig.Expr xs} (h : a ≠ .zero) : a.lift x ≠ .zero :=
  Internal.ne_zero ((UnitalCommRig.Expr.evalAt_lift Internal.boolSig (x:=x) (fun _ => true) a).trans (Internal.neZero_eq_true h))

public theorem add_ne_zero {a : UnitalCommRig.Expr xs} (b : UnitalCommRig.Expr xs) (h : a ≠ .zero) : a.add b ≠ .zero := by
  apply Internal.ne_zero
  refine (UnitalCommRig.Expr.evalAt_add Internal.boolSig _ a b).trans ?_
  show (Internal.neZero a || Internal.neZero b) = true
  rw [Internal.neZero_eq_true h, Bool.true_or]

public theorem mul_ne_zero {a b : UnitalCommRig.Expr xs} (h : a ≠ .zero) (k : b ≠ .zero) : a.mul b ≠ .zero := by
  apply Internal.ne_zero
  refine (UnitalCommRig.Expr.evalAt_mul Internal.boolSig _ a b).trans ?_
  show (Internal.neZero a && Internal.neZero b) = true
  rw [Internal.neZero_eq_true h, Internal.neZero_eq_true k, Bool.true_and]

end NeZero

section Defs
variable {α} {xs : List α}

/-- The same expression over a longer list. -/
@[expose] public def lift (x : α) (a : Expr xs) : Expr (x :: xs) where
  val := a.val.lift x
  ne_zero := lift_ne_zero x a.ne_zero

/-- The generator at a position. -/
@[expose] public def var (i : Index xs) : Expr xs where
  val := .var i
  ne_zero := var_ne_zero i

/-- The one of the free unital commutative semiring. -/
@[expose] public protected def one : Expr xs where
  val := .one
  ne_zero := one_ne_zero

/-- The addition of the free unital commutative semiring. -/
@[expose] public protected def add (a b : Expr xs) : Expr xs where
  val := a.val.add b.val
  ne_zero := add_ne_zero b.val a.ne_zero

/-- The multiplication of the free unital commutative semiring. -/
@[expose] public protected def mul (a b : Expr xs) : Expr xs where
  val := a.val.mul b.val
  ne_zero := mul_ne_zero a.ne_zero b.ne_zero

end Defs

section Completeness
variable {α} (xs : List α)

/-- The signature of the free unital commutative semiring. -/
@[expose] public def sig : UnitalSemiringSig (Expr xs) where
  add := Expr.add
  mul := Expr.mul
  one := Expr.one

public instance : UnitalCommSemiring (sig xs) where
  add_assoc _ _ _ := Expr.eq (op_assoc (UnitalCommRig.Expr.sig xs).add ..)
  add_comm _ _ := Expr.eq (op_comm (UnitalCommRig.Expr.sig xs).add ..)
  mul_assoc _ _ _ := Expr.eq (op_assoc (UnitalCommRig.Expr.sig xs).mul ..)
  mul_comm _ _ := Expr.eq (op_comm (UnitalCommRig.Expr.sig xs).mul ..)
  mul_right_distrib _ _ _ := Expr.eq (op_right_distrib (UnitalCommRig.Expr.sig xs).mul ..)
  mul_right_id _ := Expr.eq (op_right_id (UnitalCommRig.Expr.sig xs).mul ..)

public instance : UnitalSemiringHom (sig xs) (UnitalCommRig.Expr.sig xs).toUnitalSemiringSig val where
  add_hom _ _ := rfl
  mul_hom _ _ := rfl
  one_hom := rfl

end Completeness

section EvalAt
variable {α} {β : Type _} {xs : List α} (s : UnitalSemiringSig β)

/-- Evaluation with any values for the generators. -/
public def evalAt (f : Index xs → β) (a : Expr xs) : β :=
  (a.val.evalAt (Internal.adjoinZeroUnital s) fun i => some (f i)).getD s.one

private theorem some_evalAt [UnitalCommSemiring s] (f : Index xs → β) (a : Expr xs) :
    some (evalAt s f a) = a.val.evalAt (Internal.adjoinZeroUnital s) fun i => some (f i) := by
  have h : (a.val.evalAt (Internal.adjoinZeroUnital s) fun i => some (f i)).isSome = true := by
    rw [UnitalCommRig.Expr.hom_evalAt (Internal.adjoinZeroUnital s) Internal.boolSig Option.isSome, ← Internal.neZero_eq_true a.ne_zero]
    rfl
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  rw [evalAt, hb, Option.getD_some]

@[simp] public theorem evalAt_lift [UnitalCommSemiring s] {x : α} (f : Index (x :: xs) → β) (a : Expr xs) :
    evalAt s f (lift x a) = evalAt s (fun i => f i.tail) a := by
  apply Option.some.inj
  rw [some_evalAt, some_evalAt, lift, UnitalCommRig.Expr.evalAt_lift]

@[simp] public theorem evalAt_var [UnitalCommSemiring s] (f : Index xs → β) (i : Index xs) : evalAt s f (var i) = f i := by
  apply Option.some.inj
  rw [some_evalAt, var, UnitalCommRig.Expr.evalAt_var]

@[simp] public theorem evalAt_one [UnitalCommSemiring s] (f : Index xs → β) : evalAt s f Expr.one = s.one := by
  apply Option.some.inj
  rw [some_evalAt, Expr.one, UnitalCommRig.Expr.evalAt_one]
  rfl

@[simp] public theorem evalAt_add [UnitalCommSemiring s] (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.add a b) = s.add (evalAt s f a) (evalAt s f b) := by
  apply Option.some.inj
  rw [some_evalAt, Expr.add, UnitalCommRig.Expr.evalAt_add, ← some_evalAt, ← some_evalAt]
  rfl

@[simp] public theorem evalAt_mul [UnitalCommSemiring s] (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.mul a b) = s.mul (evalAt s f a) (evalAt s f b) := by
  apply Option.some.inj
  rw [some_evalAt, Expr.mul, UnitalCommRig.Expr.evalAt_mul, ← some_evalAt, ← some_evalAt]
  rfl

public instance [UnitalCommSemiring s] (f : Index xs → β) : UnitalSemiringHom (sig xs) s (evalAt s f) where
  add_hom := evalAt_add s f
  mul_hom := evalAt_mul s f
  one_hom := evalAt_one s f

end EvalAt

section Eval
variable {α} {xs : List α} (s : UnitalSemiringSig α)

/-- Evaluation at the values in the list. -/
public def eval : Expr xs → α := evalAt s Index.val

public theorem eval_eq_evalAt (a : Expr xs) : eval s a = evalAt s Index.val a := by rfl

@[simp] public theorem eval_lift [UnitalCommSemiring s] {x : α} (a : Expr xs) : eval s (lift x a) = eval s a := by
  simp only [eval, evalAt_lift, Index.val_tail]

@[simp] public theorem eval_var [UnitalCommSemiring s] (i : Index xs) : eval s (var i) = i.val := evalAt_var ..

@[simp] public theorem eval_one [UnitalCommSemiring s] : eval s (Expr.one (xs:=xs)) = s.one := evalAt_one ..

@[simp] public theorem eval_add [UnitalCommSemiring s] (a b : Expr xs) : eval s (Expr.add a b) = s.add (eval s a) (eval s b) := evalAt_add ..

@[simp] public theorem eval_mul [UnitalCommSemiring s] (a b : Expr xs) : eval s (Expr.mul a b) = s.mul (eval s a) (eval s b) := evalAt_mul ..

end Eval

section Universal
variable {α} {β γ : Type _} {xs : List α} (s : UnitalSemiringSig β) (t : UnitalSemiringSig γ)

/-- A homomorphism after evaluation is evaluation at the images of the values. -/
public theorem hom_evalAt [UnitalCommSemiring s] [UnitalCommSemiring t] (h : β → γ) [UnitalSemiringHom s t h] (f : Index xs → β) (a : Expr xs) :
    h (evalAt s f a) = evalAt t (fun i => h (f i)) a := by
  have := Internal.adjoinZeroUnital_map s t h
  apply Option.some.inj
  rw [some_evalAt, ← Option.map_some, some_evalAt, UnitalCommRig.Expr.hom_evalAt (Internal.adjoinZeroUnital s) (Internal.adjoinZeroUnital t) (Option.map h)]
  rfl

/-- The free unital commutative rig is the free unital commutative semiring with a zero. -/
private def ofOption (a : Option (Expr xs)) : UnitalCommRig.Expr xs := a.elim (UnitalCommRig.Expr.sig xs).zero val

private instance : UnitalRigHom (Internal.adjoinZeroUnital (sig xs)) (UnitalCommRig.Expr.sig xs) ofOption :=
  Internal.adjoinZeroUnital_extend (sig xs) (UnitalCommRig.Expr.sig xs) val

private theorem val_evalAt_sig {ys : List β} (f : Index xs → Index ys) (a : Expr xs) :
    (evalAt (sig ys) (fun i => var (f i)) a).val = a.val.map f := by
  show ofOption (some _) = _
  rw [some_evalAt, UnitalCommRig.Expr.hom_evalAt (Internal.adjoinZeroUnital (sig ys)) (UnitalCommRig.Expr.sig ys) ofOption]
  rfl

/-- Evaluation at the generators changes nothing. -/
@[simp] public theorem evalAt_sig_var (a : Expr xs) : evalAt (sig xs) var a = a :=
  Expr.eq <| (val_evalAt_sig id a).trans (UnitalCommRig.Expr.map_id a.val)

/-- The universal property: a homomorphism is evaluation at its values on the generators. -/
public theorem hom_eq_evalAt [UnitalCommSemiring s] (h : Expr xs → β) [UnitalSemiringHom (sig xs) s h] (a : Expr xs) :
    h a = evalAt s (fun i => h (var i)) a := by
  rw [← hom_evalAt (sig xs) s h var a, evalAt_sig_var]

public instance (x : α) : UnitalSemiringHom (sig xs) (sig (x :: xs)) (lift x) where
  add_hom a b := Expr.eq ((inferInstance : UnitalRigHom (UnitalCommRig.Expr.sig xs) (UnitalCommRig.Expr.sig (x :: xs)) (.lift x)).add_hom a.val b.val)
  mul_hom a b := Expr.eq ((inferInstance : UnitalRigHom (UnitalCommRig.Expr.sig xs) (UnitalCommRig.Expr.sig (x :: xs)) (.lift x)).mul_hom a.val b.val)
  one_hom := Expr.eq (inferInstance : UnitalRigHom (UnitalCommRig.Expr.sig xs) (UnitalCommRig.Expr.sig (x :: xs)) (.lift x)).one_hom

end Universal

section Functor
variable {α β γ : Type _} {xs : List α} {ys : List β} {zs : List γ}

/-- Send each generator to its image. -/
@[expose] public def map (f : Index.Map xs ys) : Expr xs → Expr ys := evalAt (sig ys) fun i => var (f i)

@[simp] public theorem map_var (f : Index.Map xs ys) (i : Index xs) : map f (var i) = var (f i) :=
  evalAt_var (sig ys) ..

public instance (f : Index.Map xs ys) : UnitalSemiringHom (sig xs) (sig ys) (map f) :=
  inferInstanceAs (UnitalSemiringHom (sig xs) (sig ys) (evalAt (sig ys) fun i => var (f i)))

public theorem map_add (f : Index.Map xs ys) (a b : Expr xs) : map f (Expr.add a b) = Expr.add (map f a) (map f b) :=
  evalAt_add (sig ys) ..

public theorem map_mul (f : Index.Map xs ys) (a b : Expr xs) : map f (Expr.mul a b) = Expr.mul (map f a) (map f b) :=
  evalAt_mul (sig ys) ..

/-- The map on free unital commutative semirings is the one on free unital commutative rigs. -/
public theorem val_map (f : Index.Map xs ys) (a : Expr xs) : (map f a).val = a.val.map f :=
  val_evalAt_sig ..

public theorem evalAt_map (s : UnitalSemiringSig γ) [UnitalCommSemiring s] (g : Index ys → γ) (f : Index.Map xs ys) (a : Expr xs) :
    evalAt s g (map f a) = evalAt s (fun i => g (f i)) a := by
  simp only [map, hom_evalAt (sig ys) s (evalAt s g), evalAt_var]

/-- Evaluation is natural: a map that keeps the values does not change the result. -/
public theorem eval_map (s : UnitalSemiringSig α) [UnitalCommSemiring s] {xs ys : List α} (f : Index.Over xs ys) (a : Expr xs) :
    eval s (map f.val a) = eval s a := by
  simp only [eval_eq_evalAt, evalAt_map, f.property]

public theorem lift_eq_map (x : α) (a : Expr xs) : lift x a = map Index.tail a :=
  hom_eq_evalAt (sig (x :: xs)) (lift x) a

public theorem map_id (a : Expr xs) : map id a = a := evalAt_sig_var a

public theorem map_map (g : Index.Map ys zs) (f : Index.Map xs ys) (a : Expr xs) : map g (map f a) = map (g ∘ f) a :=
  evalAt_map (sig zs) ..

/-- The free unital commutative semiring is a functor on lists. -/
public instance : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => map where
  dop_hom _ _ _ g f := funext fun a => (map_map g f a).symm
  did_hom _ := funext map_id

/-- A bijection between the generators extends to the free unital commutative semirings. -/
@[expose] public def mapEquiv (e : Index xs ≃ Index ys) : Expr xs ≃ Expr ys where
  toFun := map e.toFun
  invFun := map e.invFun
  left_inv a := by rw [map_map, e.invFun_comp_toFun, map_id]
  right_inv a := by rw [map_map, e.toFun_comp_invFun, map_id]

public instance (e : Index xs ≃ Index ys) : UnitalSemiringHom (sig xs) (sig ys) (mapEquiv e).toFun :=
  inferInstanceAs (UnitalSemiringHom (sig xs) (sig ys) (map e.toFun))

public instance (e : Index xs ≃ Index ys) : UnitalSemiringHom (sig ys) (sig xs) (mapEquiv e).invFun :=
  inferInstanceAs (UnitalSemiringHom (sig ys) (sig xs) (map e.invFun))

/-- Free unital commutative semirings with the same number of generators are isomorphic. -/
public abbrev equiv (h : xs.length = ys.length) : Expr xs ≃ Expr ys := mapEquiv (Index.equiv h)

end Functor

end Expr

/-- `Reflect s x xs` gives a normal form for `x` over the atoms `xs`. -/
public class Reflect {α} (s : UnitalSemiringSig α) (x : α) (xs : List α) where
  /-- The normal form. -/
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq {α} (s : UnitalSemiringSig α) (x xs) [inst : Reflect s x xs] : inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable {α} (s : UnitalSemiringSig α) [UnitalCommSemiring s]

/-- `Var s x xs` finds the atom `x` in the list `xs`. -/
public class Var (x : α) (xs : List α) extends Reflect s x xs

public instance (priority:=low) instVarLift (x y : α) (xs : List α) [Var s y xs] : Var s y (x :: xs) where
  expr := Expr.lift x (expr s y)
  eval_eq := by simp [eval_eq]

public instance instVarSelf (x : α) (xs : List α) : Var s x (x :: xs) where
  expr := Expr.var Index.head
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

@[reflect lazy, nolint unusedArguments] public theorem reflect {α} (s : UnitalSemiringSig α) [UnitalCommSemiring s] (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] : Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [←Reflect.eq s a xs, ←Reflect.eq s b xs, h]

public meta section

/-- `unital_comm_semiring s` proves an equation that holds in all unital commutative semirings, where `s` is the signature.
It is `reflect s using UnitalCommSemiring`, and it is available after `open UnitalCommSemiring`. -/
scoped macro "unital_comm_semiring" opts:reflectOption* ppSpace s:term : tactic => `(tactic| reflect $[$opts:reflectOption]* $s:term using UnitalCommSemiring)

end

end Equational.UnitalCommSemiring
