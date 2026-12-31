/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
public meta import BatteriesEquational.Reflection.Tactic
public import BatteriesEquational.Categories
public import BatteriesEquational.Instances
public import BatteriesEquational.Theories.Semiring
public import BatteriesEquational.Reflection.CommRig
import all BatteriesEquational.Reflection.AdjoinZero

/-! The free commutative semiring is the free commutative rig without zero. To evaluate in a commutative
semiring, a zero is adjoined to it, and the result is never that zero. -/

namespace Equational.CommSemiring

/-- The free commutative semiring: polynomials with natural number coefficients and no constant term, other
than zero. -/
public structure Expr {α : Type _} (xs : List α) where
  /-- The element of the free commutative rig. -/
  val : CommRig.Expr xs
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

/-- Whether an element of the free commutative rig is not zero. -/
private def neZero (a : CommRig.Expr xs) : Bool := Internal.neZero a.val

private instance : RigHom (CommRig.Expr.sig xs) Internal.boolSig.toRigSig neZero where
  add_hom a b := UnitalCommRig.Expr.evalAt_add Internal.boolSig _ a.val b.val
  mul_hom a b := UnitalCommRig.Expr.evalAt_mul Internal.boolSig _ a.val b.val
  zero_hom := UnitalCommRig.Expr.evalAt_zero Internal.boolSig _

private theorem neZero_eq_true {a : CommRig.Expr xs} (h : a ≠ .zero) : neZero a = true :=
  Internal.neZero_eq_true fun e => h (CommRig.Expr.eq e)

private theorem ne_zero_of {a : CommRig.Expr xs} (h : neZero a = true) : a ≠ .zero :=
  fun e => Internal.ne_zero h (congrArg CommRig.Expr.val e)

private theorem neZero_var (i : Index xs) : neZero (.var i) = true :=
  UnitalCommRig.Expr.evalAt_var Internal.boolSig _ i

public theorem var_ne_zero (i : Index xs) : CommRig.Expr.var i ≠ .zero := ne_zero_of (neZero_var i)

public theorem lift_ne_zero (x : α) {a : CommRig.Expr xs} (h : a ≠ .zero) : a.lift x ≠ .zero :=
  ne_zero_of ((UnitalCommRig.Expr.evalAt_lift Internal.boolSig (x:=x) (fun _ => true) a.val).trans (neZero_eq_true h))

public theorem add_ne_zero {a : CommRig.Expr xs} (b : CommRig.Expr xs) (h : a ≠ .zero) : a.add b ≠ .zero := by
  apply ne_zero_of
  refine (RigHom.toSemiringHom.add_hom (s:=(CommRig.Expr.sig xs).toSemiringSig) (t:=Internal.boolSig.toSemiringSig) (h:=neZero) a b).trans ?_
  show (neZero a || neZero b) = true
  rw [neZero_eq_true h, Bool.true_or]

public theorem mul_ne_zero {a b : CommRig.Expr xs} (h : a ≠ .zero) (k : b ≠ .zero) : a.mul b ≠ .zero := by
  apply ne_zero_of
  refine (RigHom.toSemiringHom.mul_hom (s:=(CommRig.Expr.sig xs).toSemiringSig) (t:=Internal.boolSig.toSemiringSig) (h:=neZero) a b).trans ?_
  show (neZero a && neZero b) = true
  rw [neZero_eq_true h, neZero_eq_true k, Bool.true_and]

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

/-- The addition of the free commutative semiring. -/
@[expose] public protected def add (a b : Expr xs) : Expr xs where
  val := a.val.add b.val
  ne_zero := add_ne_zero b.val a.ne_zero

/-- The multiplication of the free commutative semiring. -/
@[expose] public protected def mul (a b : Expr xs) : Expr xs where
  val := a.val.mul b.val
  ne_zero := mul_ne_zero a.ne_zero b.ne_zero

end Defs

section Completeness
variable {α} (xs : List α)

/-- The signature of the free commutative semiring. -/
@[expose] public def sig : SemiringSig (Expr xs) where
  add := Expr.add
  mul := Expr.mul

public instance : CommSemiring (sig xs) where
  add_assoc _ _ _ := Expr.eq (op_assoc (CommRig.Expr.sig xs).add ..)
  add_comm _ _ := Expr.eq (op_comm (CommRig.Expr.sig xs).add ..)
  mul_assoc _ _ _ := Expr.eq (op_assoc (CommRig.Expr.sig xs).mul ..)
  mul_comm _ _ := Expr.eq (op_comm (CommRig.Expr.sig xs).mul ..)
  mul_right_distrib _ _ _ := Expr.eq (op_right_distrib (CommRig.Expr.sig xs).mul ..)

public instance : SemiringHom (sig xs) (CommRig.Expr.sig xs).toSemiringSig val where
  add_hom _ _ := rfl
  mul_hom _ _ := rfl

end Completeness

section EvalAt
variable {α} {β : Type _} {xs : List α} (s : SemiringSig β)

/-- There are no expressions without generators, so there is always a value. -/
private def someValue : {xs : List α} → (Index xs → β) → Expr xs → β
| [], _, a => absurd (by
    have : RigHom (CommRig.Expr.sig (α:=α) []) (CommRig.Expr.sig (α:=α) []) (fun _ => .zero) := {
      add_hom _ _ := (op_right_id (CommRig.Expr.sig (α:=α) []).add _).symm
      mul_hom _ _ := (op_right_nil (CommRig.Expr.sig (α:=α) []).mul _).symm
      zero_hom := rfl }
    rw [← CommRig.Expr.evalAt_sig_var a.val, CommRig.Expr.hom_eq_evalAt (CommRig.Expr.sig []) (fun _ => .zero) a.val]
    congr 1
    funext i
    cases i) a.ne_zero
| _::_, f, _ => f .head

/-- Evaluation with any values for the generators. -/
public def evalAt (f : Index xs → β) (a : Expr xs) : β :=
  (a.val.evalAt (Internal.adjoinZero s) fun i => some (f i)).getD (someValue f a)

private theorem some_evalAt [CommSemiring s] (f : Index xs → β) (a : Expr xs) :
    some (evalAt s f a) = a.val.evalAt (Internal.adjoinZero s) fun i => some (f i) := by
  have h : (a.val.evalAt (Internal.adjoinZero s) fun i => some (f i)).isSome = true := by
    rw [CommRig.Expr.hom_evalAt (Internal.adjoinZero s) Internal.boolSig.toRigSig Option.isSome, ← neZero_eq_true a.ne_zero,
      CommRig.Expr.hom_eq_evalAt Internal.boolSig.toRigSig neZero a.val]
    simp only [neZero_var, Option.isSome_some]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  rw [evalAt, hb, Option.getD_some]

@[simp] public theorem evalAt_lift [CommSemiring s] {x : α} (f : Index (x :: xs) → β) (a : Expr xs) :
    evalAt s f (lift x a) = evalAt s (fun i => f i.tail) a := by
  apply Option.some.inj
  rw [some_evalAt, some_evalAt, lift, CommRig.Expr.evalAt_lift]

@[simp] public theorem evalAt_var [CommSemiring s] (f : Index xs → β) (i : Index xs) : evalAt s f (var i) = f i := by
  apply Option.some.inj
  rw [some_evalAt, var, CommRig.Expr.evalAt_var]

@[simp] public theorem evalAt_add [CommSemiring s] (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.add a b) = s.add (evalAt s f a) (evalAt s f b) := by
  apply Option.some.inj
  rw [some_evalAt, Expr.add, CommRig.Expr.evalAt_add, ← some_evalAt, ← some_evalAt]
  rfl

@[simp] public theorem evalAt_mul [CommSemiring s] (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.mul a b) = s.mul (evalAt s f a) (evalAt s f b) := by
  apply Option.some.inj
  rw [some_evalAt, Expr.mul, CommRig.Expr.evalAt_mul, ← some_evalAt, ← some_evalAt]
  rfl

public instance [CommSemiring s] (f : Index xs → β) : SemiringHom (sig xs) s (evalAt s f) where
  add_hom := evalAt_add s f
  mul_hom := evalAt_mul s f

end EvalAt

section Eval
variable {α} {xs : List α} (s : SemiringSig α)

/-- Evaluation at the values in the list. -/
public def eval : Expr xs → α := evalAt s Index.val

public theorem eval_eq_evalAt (a : Expr xs) : eval s a = evalAt s Index.val a := by rfl

@[simp] public theorem eval_lift [CommSemiring s] {x : α} (a : Expr xs) : eval s (lift x a) = eval s a := by
  simp only [eval, evalAt_lift, Index.val_tail]

@[simp] public theorem eval_var [CommSemiring s] (i : Index xs) : eval s (var i) = i.val := evalAt_var ..

@[simp] public theorem eval_add [CommSemiring s] (a b : Expr xs) : eval s (Expr.add a b) = s.add (eval s a) (eval s b) := evalAt_add ..

@[simp] public theorem eval_mul [CommSemiring s] (a b : Expr xs) : eval s (Expr.mul a b) = s.mul (eval s a) (eval s b) := evalAt_mul ..

end Eval

section Universal
variable {α} {β γ : Type _} {xs : List α} (s : SemiringSig β) (t : SemiringSig γ)

/-- A homomorphism after evaluation is evaluation at the images of the values. -/
public theorem hom_evalAt [CommSemiring s] [CommSemiring t] (h : β → γ) [SemiringHom s t h] (f : Index xs → β) (a : Expr xs) :
    h (evalAt s f a) = evalAt t (fun i => h (f i)) a := by
  have := Internal.adjoinZero_map s t h
  apply Option.some.inj
  rw [some_evalAt, ← Option.map_some, some_evalAt, CommRig.Expr.hom_evalAt (Internal.adjoinZero s) (Internal.adjoinZero t) (Option.map h)]
  rfl

/-- The free commutative rig is the free commutative semiring with a zero. -/
private def ofOption (a : Option (Expr xs)) : CommRig.Expr xs := a.elim (CommRig.Expr.sig xs).zero val

private instance : RigHom (Internal.adjoinZero (sig xs)) (CommRig.Expr.sig xs) ofOption :=
  Internal.adjoinZero_extend (sig xs) (CommRig.Expr.sig xs) val

private theorem val_evalAt_sig {ys : List β} (f : Index xs → Index ys) (a : Expr xs) :
    (evalAt (sig ys) (fun i => var (f i)) a).val = a.val.map f := by
  show ofOption (some _) = _
  rw [some_evalAt, CommRig.Expr.hom_evalAt (Internal.adjoinZero (sig ys)) (CommRig.Expr.sig ys) ofOption]
  rfl

/-- Evaluation at the generators changes nothing. -/
@[simp] public theorem evalAt_sig_var (a : Expr xs) : evalAt (sig xs) var a = a :=
  Expr.eq <| (val_evalAt_sig id a).trans (CommRig.Expr.map_id a.val)

/-- The universal property: a homomorphism is evaluation at its values on the generators. -/
public theorem hom_eq_evalAt [CommSemiring s] (h : Expr xs → β) [SemiringHom (sig xs) s h] (a : Expr xs) :
    h a = evalAt s (fun i => h (var i)) a := by
  rw [← hom_evalAt (sig xs) s h var a, evalAt_sig_var]

public instance (x : α) : SemiringHom (sig xs) (sig (x :: xs)) (lift x) where
  add_hom a b := Expr.eq ((inferInstance : RigHom (CommRig.Expr.sig xs) (CommRig.Expr.sig (x :: xs)) (.lift x)).add_hom a.val b.val)
  mul_hom a b := Expr.eq ((inferInstance : RigHom (CommRig.Expr.sig xs) (CommRig.Expr.sig (x :: xs)) (.lift x)).mul_hom a.val b.val)

end Universal

section Functor
variable {α β γ : Type _} {xs : List α} {ys : List β} {zs : List γ}

/-- Send each generator to its image. -/
@[expose] public def map (f : Index.Map xs ys) : Expr xs → Expr ys := evalAt (sig ys) fun i => var (f i)

@[simp] public theorem map_var (f : Index.Map xs ys) (i : Index xs) : map f (var i) = var (f i) :=
  evalAt_var (sig ys) ..

public instance (f : Index.Map xs ys) : SemiringHom (sig xs) (sig ys) (map f) :=
  inferInstanceAs (SemiringHom (sig xs) (sig ys) (evalAt (sig ys) fun i => var (f i)))

public theorem map_add (f : Index.Map xs ys) (a b : Expr xs) : map f (Expr.add a b) = Expr.add (map f a) (map f b) :=
  evalAt_add (sig ys) ..

public theorem map_mul (f : Index.Map xs ys) (a b : Expr xs) : map f (Expr.mul a b) = Expr.mul (map f a) (map f b) :=
  evalAt_mul (sig ys) ..

/-- The map on free commutative semirings is the one on free commutative rigs. -/
public theorem val_map (f : Index.Map xs ys) (a : Expr xs) : (map f a).val = a.val.map f :=
  val_evalAt_sig ..

public theorem evalAt_map (s : SemiringSig γ) [CommSemiring s] (g : Index ys → γ) (f : Index.Map xs ys) (a : Expr xs) :
    evalAt s g (map f a) = evalAt s (fun i => g (f i)) a := by
  simp only [map, hom_evalAt (sig ys) s (evalAt s g), evalAt_var]

/-- Evaluation is natural: a map that keeps the values does not change the result. -/
public theorem eval_map (s : SemiringSig α) [CommSemiring s] {xs ys : List α} (f : Index.Over xs ys) (a : Expr xs) :
    eval s (map f.val a) = eval s a := by
  simp only [eval_eq_evalAt, evalAt_map, f.property]

public theorem lift_eq_map (x : α) (a : Expr xs) : lift x a = map Index.tail a :=
  hom_eq_evalAt (sig (x :: xs)) (lift x) a

public theorem map_id (a : Expr xs) : map id a = a := evalAt_sig_var a

public theorem map_map (g : Index.Map ys zs) (f : Index.Map xs ys) (a : Expr xs) : map g (map f a) = map (g ∘ f) a :=
  evalAt_map (sig zs) ..

/-- The free commutative semiring is a functor on lists. -/
public instance : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => map where
  dop_hom _ _ _ g f := funext fun a => (map_map g f a).symm
  did_hom _ := funext map_id

/-- A bijection between the generators extends to the free commutative semirings. -/
@[expose] public def mapEquiv (e : Index xs ≃ Index ys) : Expr xs ≃ Expr ys where
  toFun := map e.toFun
  invFun := map e.invFun
  left_inv a := by rw [map_map, e.invFun_comp_toFun, map_id]
  right_inv a := by rw [map_map, e.toFun_comp_invFun, map_id]

public instance (e : Index xs ≃ Index ys) : SemiringHom (sig xs) (sig ys) (mapEquiv e).toFun :=
  inferInstanceAs (SemiringHom (sig xs) (sig ys) (map e.toFun))

public instance (e : Index xs ≃ Index ys) : SemiringHom (sig ys) (sig xs) (mapEquiv e).invFun :=
  inferInstanceAs (SemiringHom (sig ys) (sig xs) (map e.invFun))

/-- Free commutative semirings with the same number of generators are isomorphic. -/
public abbrev equiv (h : xs.length = ys.length) : Expr xs ≃ Expr ys := mapEquiv (Index.equiv h)

end Functor

end Expr

/-- `Reflect s x xs` gives a normal form for `x` over the atoms `xs`. -/
public class Reflect {α} (s : SemiringSig α) (x : α) (xs : List α) where
  /-- The normal form. -/
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq {α} (s : SemiringSig α) (x xs) [inst : Reflect s x xs] : inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable {α} (s : SemiringSig α) [CommSemiring s]

/-- `Var s x xs` finds the atom `x` in the list `xs`. -/
public class Var (x : α) (xs : List α) extends Reflect s x xs

public instance (priority:=low) instVarLift (x y : α) (xs : List α) [Var s y xs] : Var s y (x :: xs) where
  expr := Expr.lift x (expr s y)
  eval_eq := by simp [eval_eq]

public instance instVarSelf (x : α) (xs : List α) : Var s x (x :: xs) where
  expr := Expr.var Index.head
  eval_eq := by simp

public instance instAdd (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] : Reflect s (no_index (s.add x y)) xs where
  expr := Expr.add (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

public instance instMul (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] : Reflect s (no_index (s.mul x y)) xs where
  expr := Expr.mul (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

end Reflect

@[reflect lazy, nolint unusedArguments] public theorem reflect {α} (s : SemiringSig α) [CommSemiring s] (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] : Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [←Reflect.eq s a xs, ←Reflect.eq s b xs, h]

public meta section

/-- `comm_semiring s` proves an equation that holds in all commutative semirings, where `s` is the signature.
It is `reflect s using CommSemiring`, and it is available after `open CommSemiring`. -/
scoped macro "comm_semiring" opts:reflectOption* ppSpace s:term : tactic => `(tactic| reflect $[$opts:reflectOption]* $s:term using CommSemiring)

end

end Equational.CommSemiring
