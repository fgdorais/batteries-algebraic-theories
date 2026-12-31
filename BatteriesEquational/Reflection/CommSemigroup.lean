/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
public meta import BatteriesEquational.Reflection.Tactic
public import BatteriesEquational.Categories
public import BatteriesEquational.Theories.Semigroup
public import BatteriesEquational.Reflection.CommMonoid

/-! The free commutative semigroup is the free commutative monoid without the identity. To evaluate
in a commutative semigroup, an identity is added to it, and the result is never that identity. -/

namespace Equational.CommSemigroup

section WithId
variable {β γ : Type _} (s : SemigroupSig β) (t : SemigroupSig γ)

/-- Add an identity to a semigroup. -/
private def withId : MonoidSig (Option β) where
  op
  | none, y => y
  | x, none => x
  | some x, some y => some (s.op x y)
  id := none

private instance [CommSemigroup s] : CommMonoid (withId s) where
  op_assoc
  | none, _, _ => rfl
  | some _, none, _ => rfl
  | some _, some _, none => rfl
  | some x, some y, some z => congrArg some (op_assoc s.op x y z)
  op_comm
  | none, none => rfl
  | none, some _ => rfl
  | some _, none => rfl
  | some x, some y => congrArg some (op_comm s.op x y)
  op_right_id
  | none => rfl
  | some _ => rfl

private instance (h : β → γ) [SemigroupHom s t h] : MonoidHom (withId s) (withId t) (Option.map h) where
  op_hom
  | none, _ => rfl
  | some _, none => rfl
  | some x, some y => congrArg some (op_hom (s:=s) (t:=t) (h:=h) x y)
  id_hom := rfl

end WithId

/-- The free commutative semigroup: the elements of the free commutative monoid other than the identity. -/
public structure Expr {α : Type _} (xs : List α) where
  /-- The element of the free commutative monoid. -/
  val : CommMonoid.Expr xs
  /-- It is not the identity. -/
  ne_id : val ≠ .id

namespace Expr

public protected theorem eq {α} {xs : List α} : {a b : Expr xs} → a.val = b.val → a = b
| ⟨_,_⟩, ⟨_,_⟩, rfl => rfl

public instance instDecidableEq {α} (xs : List α) : DecidableEq (Expr xs)
| ⟨a,_⟩, ⟨b,_⟩ =>
  match (inferInstance : Decidable (a = b)) with
  | isTrue h => isTrue (Expr.eq h)
  | isFalse h => isFalse fun | rfl => h rfl

public theorem lift_ne_id {α} (x : α) {xs : List α} {a : CommMonoid.Expr xs} (h : a ≠ .id) : a.lift x ≠ .id
| h' => h (by injection h')

public theorem op_ne_id {α} : ∀ {xs : List α} {a : CommMonoid.Expr xs} (b : CommMonoid.Expr xs), a ≠ .id → a.op b ≠ .id
| [], .nil, _, h => absurd rfl h
| _::_, .cons m a, .cons n b, h => fun h' => by
  rw [CommMonoid.Expr.op, CommMonoid.Expr.id] at h'
  injection h' with _ _ hn h'
  obtain rfl : m = 0 := by omega
  exact op_ne_id b (fun e => h (by rw [e, CommMonoid.Expr.id])) h'

public theorem var_ne_id {α} : ∀ {xs : List α} (i : Index xs), CommMonoid.Expr.var i ≠ .id
| _::_, .head => fun h => by rw [CommMonoid.Expr.var, CommMonoid.Expr.id] at h; injection h; contradiction
| _::_, .tail i => lift_ne_id _ (var_ne_id i)

/-- The same expression over a longer list. -/
@[expose] public def lift {α} (x : α) {xs : List α} (a : Expr xs) : Expr (x :: xs) where
  val := a.val.lift x
  ne_id := lift_ne_id x a.ne_id

/-- The generator at a position. -/
@[expose] public def var {α} {xs : List α} (i : Index xs) : Expr xs where
  val := .var i
  ne_id := var_ne_id i

/-- The operation of the free commutative semigroup. -/
@[expose] public protected def op {α} {xs : List α} (a b : Expr xs) : Expr xs where
  val := a.val.op b.val
  ne_id := op_ne_id b.val a.ne_id

section Completeness
variable {α} (xs : List α)

/-- The signature of the free commutative semigroup. -/
@[expose] public def sig : SemigroupSig (Expr xs) where
  op := Expr.op

public instance : CommSemigroup (sig xs) where
  op_assoc a b c := Expr.eq (CommMonoid.Expr.op_assoc a.val b.val c.val)
  op_comm a b := Expr.eq (CommMonoid.Expr.op_comm a.val b.val)

public instance : SemigroupHom (sig xs) (CommMonoid.Expr.sig xs).toSemigroupSig val where
  op_hom _ _ := rfl

public instance : CancelCommSemigroup (sig xs) where
  op_right_cancel a _ _ h := Expr.eq (CommMonoid.Expr.op_right_cancel a.val (congrArg val h))

end Completeness

section EvalAt
variable {α} {β : Type _} {xs : List α} (s : SemigroupSig β)

private theorem isSome_evalAt : ∀ {xs : List α} (f : Index xs → β) {a : CommMonoid.Expr xs},
    a ≠ .id → (a.evalAt (withId s) fun i => some (f i)).isSome
| [], _, .nil, h => absurd rfl h
| _::_, f, .cons 0 a, h => by
  rw [CommMonoid.Expr.evalAt_cons_zero]
  exact isSome_evalAt (fun i => f i.tail) fun e => h (by rw [e, CommMonoid.Expr.id])
| _::_, f, .cons (n+1) a, _ => by
  rw [CommMonoid.Expr.evalAt_cons_succ]
  generalize CommMonoid.Expr.evalAt _ _ _ = b
  cases b <;> rfl

/-- Evaluation with any values for the generators. -/
public def evalAt (f : Index xs → β) (a : Expr xs) : β :=
  (a.val.evalAt (withId s) fun i => some (f i)).get (isSome_evalAt s f a.ne_id)

private theorem some_evalAt (f : Index xs → β) (a : Expr xs) :
    some (evalAt s f a) = a.val.evalAt (withId s) fun i => some (f i) := by
  rw [evalAt, Option.some_get]

@[simp] public theorem evalAt_lift {x : α} (f : Index (x :: xs) → β) (a : Expr xs) :
    evalAt s f (lift x a) = evalAt s (fun i => f i.tail) a := by
  apply Option.some.inj
  rw [some_evalAt, some_evalAt, lift, CommMonoid.Expr.evalAt_cons_zero]

@[simp] public theorem evalAt_var [CommSemigroup s] (f : Index xs → β) (i : Index xs) : evalAt s f (var i) = f i := by
  apply Option.some.inj
  rw [some_evalAt, var, CommMonoid.Expr.evalAt_var]

@[simp] public theorem evalAt_op [CommSemigroup s] (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.op a b) = s.op (evalAt s f a) (evalAt s f b) := by
  apply Option.some.inj
  rw [some_evalAt, Expr.op, CommMonoid.Expr.evalAt_op, ← some_evalAt, ← some_evalAt]
  rfl

end EvalAt

section Eval
variable {α} {xs : List α} (s : SemigroupSig α)

/-- Evaluation at the values in the list. -/
public def eval : Expr xs → α := evalAt s Index.val

public theorem eval_eq_evalAt (a : Expr xs) : eval s a = evalAt s Index.val a := by rfl

@[simp] public theorem eval_lift {x : α} (a : Expr xs) : eval s (lift x a) = eval s a := by
  simp only [eval, evalAt_lift, Index.val_tail]

@[simp] public theorem eval_var [CommSemigroup s] (i : Index xs) : eval s (var i) = i.val :=
  evalAt_var s Index.val i

@[simp] public theorem eval_op [CommSemigroup s] (a b : Expr xs) : eval s (Expr.op a b) = s.op (eval s a) (eval s b) :=
  evalAt_op s Index.val a b

end Eval

section Universal
variable {α} {β γ : Type _} {xs : List α} (s : SemigroupSig β) (t : SemigroupSig γ)

public instance [CommSemigroup s] (f : Index xs → β) : SemigroupHom (sig xs) s (evalAt s f) where
  op_hom := evalAt_op s f

/-- A homomorphism after evaluation is evaluation at the images of the values. -/
public theorem hom_evalAt (h : β → γ) [SemigroupHom s t h] (f : Index xs → β) (a : Expr xs) :
    h (evalAt s f a) = evalAt t (fun i => h (f i)) a := by
  apply Option.some.inj
  rw [some_evalAt, ← Option.map_some, some_evalAt, CommMonoid.Expr.hom_evalAt (withId s) (withId t) (Option.map h)]
  rfl

/-- The free commutative monoid is the free commutative semigroup with an identity. -/
private def ofOption : Option (Expr xs) → CommMonoid.Expr xs
| none => .id
| some a => a.val

private instance : MonoidHom (withId (sig xs)) (CommMonoid.Expr.sig xs) ofOption where
  op_hom
  | none, _ => (op_left_id (CommMonoid.Expr.sig xs).op _).symm
  | some a, none => (CommMonoid.Expr.op_right_id a.val).symm
  | some _, some _ => rfl
  id_hom := rfl

private theorem val_evalAt_sig {ys : List β} (f : Index xs → Index ys) (a : Expr xs) :
    (evalAt (sig ys) (fun i => var (f i)) a).val = a.val.map f := by
  show ofOption (some _) = _
  rw [some_evalAt, CommMonoid.Expr.hom_evalAt (withId (sig ys)) (CommMonoid.Expr.sig ys) ofOption]
  rfl

/-- Evaluation at the generators changes nothing. -/
@[simp] public theorem evalAt_sig_var (a : Expr xs) : evalAt (sig xs) var a = a :=
  Expr.eq <| (val_evalAt_sig id a).trans (CommMonoid.Expr.map_id a.val)

/-- The universal property: a homomorphism is evaluation at its values on the generators. -/
public theorem hom_eq_evalAt (h : Expr xs → β) [SemigroupHom (sig xs) s h] (a : Expr xs) : h a = evalAt s (fun i => h (var i)) a := by
  rw [← hom_evalAt (sig xs) s h var a, evalAt_sig_var]

public instance (x : α) : SemigroupHom (sig xs) (sig (x :: xs)) (lift x) where
  op_hom _ _ := rfl

end Universal

section Functor
variable {α β γ : Type _} {xs : List α} {ys : List β} {zs : List γ}

/-- Send each generator to its image. The exponents of generators with the same image are added. -/
@[expose] public def map (f : Index.Map xs ys) : Expr xs → Expr ys := evalAt (sig ys) fun i => var (f i)

@[simp] public theorem map_var (f : Index.Map xs ys) (i : Index xs) : map f (var i) = var (f i) :=
  evalAt_var (sig ys) ..

public instance (f : Index.Map xs ys) : SemigroupHom (sig xs) (sig ys) (map f) :=
  inferInstanceAs (SemigroupHom (sig xs) (sig ys) (evalAt (sig ys) fun i => var (f i)))

public theorem map_op (f : Index.Map xs ys) (a b : Expr xs) : map f (Expr.op a b) = Expr.op (map f a) (map f b) :=
  evalAt_op (sig ys) ..

/-- The map on free commutative semigroups is the one on free commutative monoids. -/
public theorem val_map (f : Index.Map xs ys) (a : Expr xs) : (map f a).val = a.val.map f :=
  val_evalAt_sig ..

public theorem evalAt_map (s : SemigroupSig γ) [CommSemigroup s] (g : Index ys → γ) (f : Index.Map xs ys) (a : Expr xs) :
    evalAt s g (map f a) = evalAt s (fun i => g (f i)) a := by
  simp only [map, hom_evalAt (sig ys) s (evalAt s g), evalAt_var]

/-- Evaluation is natural: a map that keeps the values does not change the result. -/
public theorem eval_map (s : SemigroupSig α) [CommSemigroup s] {xs ys : List α} (f : Index.Over xs ys) (a : Expr xs) :
    eval s (map f.val a) = eval s a := by
  simp only [eval_eq_evalAt, evalAt_map, f.property]

public theorem lift_eq_map (x : α) (a : Expr xs) : lift x a = map Index.tail a :=
  hom_eq_evalAt (sig (x :: xs)) (lift x) a

public theorem map_id (a : Expr xs) : map id a = a := evalAt_sig_var a

public theorem map_map (g : Index.Map ys zs) (f : Index.Map xs ys) (a : Expr xs) : map g (map f a) = map (g ∘ f) a :=
  evalAt_map (sig zs) ..

/-- The free commutative semigroup is a functor on lists. -/
public instance : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => map where
  dop_hom _ _ _ g f := funext fun a => (map_map g f a).symm
  did_hom _ := funext map_id

/-- A bijection between the generators extends to the free commutative semigroups. -/
@[expose] public def mapEquiv (e : Index xs ≃ Index ys) : Expr xs ≃ Expr ys where
  toFun := map e.toFun
  invFun := map e.invFun
  left_inv a := by rw [map_map, e.invFun_comp_toFun, map_id]
  right_inv a := by rw [map_map, e.toFun_comp_invFun, map_id]

public instance (e : Index xs ≃ Index ys) : SemigroupHom (sig xs) (sig ys) (mapEquiv e).toFun :=
  inferInstanceAs (SemigroupHom (sig xs) (sig ys) (map e.toFun))

public instance (e : Index xs ≃ Index ys) : SemigroupHom (sig ys) (sig xs) (mapEquiv e).invFun :=
  inferInstanceAs (SemigroupHom (sig ys) (sig xs) (map e.invFun))

/-- Free commutative semigroups with the same number of generators are isomorphic. -/
public abbrev equiv (h : xs.length = ys.length) : Expr xs ≃ Expr ys := mapEquiv (Index.equiv h)

end Functor

end Expr

/-- `Reflect s x xs` gives a normal form for `x` over the atoms `xs`. -/
public class Reflect {α} (s : SemigroupSig α) (x : α) (xs : List α) where
  /-- The normal form. -/
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq {α} (s : SemigroupSig α) (x xs) [inst : Reflect s x xs] : inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable {α} (s : SemigroupSig α) [CommSemigroup s]

/-- `Var s x xs` finds the atom `x` in the list `xs`. -/
public class Var (x : α) (xs : List α) extends Reflect s x xs

public instance (priority:=low) instVarLift (x y : α) (xs : List α) [Var s y xs] : Var s y (x :: xs) where
  expr := Expr.lift x (expr s y)
  eval_eq := by simp [eval_eq]

public instance instVarSelf (x : α) (xs : List α) : Var s x (x :: xs) where
  expr := Expr.var Index.head
  eval_eq := by simp

public instance instOp (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] : Reflect s (no_index (s.op x y)) xs where
  expr := Expr.op (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

end Reflect

@[reflect, nolint unusedArguments] public theorem reflect {α} (s : SemigroupSig α) [CommSemigroup s] (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] : Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [←Reflect.eq s a xs, ←Reflect.eq s b xs, h]

public meta section

/-- `comm_semigroup s` proves an equation that holds in all commutative semigroups, where `s` is the signature.
It is `reflect s using CommSemigroup`, and it is available after `open CommSemigroup`. -/
scoped macro "comm_semigroup " s:term : tactic => `(tactic| reflect $s:term using CommSemigroup)

end

end Equational.CommSemigroup
