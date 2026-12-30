/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
public meta import BatteriesEquational.Reflection.Tactic
public import BatteriesEquational.Theories.Monoid
public import BatteriesEquational.Reflection.Semigroup

namespace Equational.Monoid

public inductive Expr {α} (xs : List α)
| ofSemigroup : Semigroup.Expr xs → Expr xs
| id : Expr xs

namespace Expr
variable {α} {xs : List α}

public instance instDecidableEq : DecidableEq (Expr xs)
| ofSemigroup a, ofSemigroup b =>
  match (inferInstance : Decidable (a = b)) with
  | isTrue h => isTrue (by rw [h])
  | isFalse h => isFalse fun | rfl => h rfl
| ofSemigroup _, id => Decidable.isFalse (by grind only)
| id, ofSemigroup _ => Decidable.isFalse (by grind only)
| id, id => Decidable.isTrue rfl

/-- Replace each position by its image. -/
@[expose] public def map {β : Type _} {ys : List β} (f : Index.Map xs ys) : Expr xs → Expr ys
| ofSemigroup a => ofSemigroup (a.map f)
| id => id

@[expose] public def lift (x : α) {xs : List α} : Expr xs → Expr (x :: xs) := map Index.tail

@[expose] public def op : Expr xs → Expr xs → Expr xs
| ofSemigroup a, ofSemigroup b => ofSemigroup (Semigroup.Expr.op a b)
| id, b => b
| a, id => a

section Eval
variable (s : MonoidSig α)

public def eval {xs : List α} : Expr xs → α
| ofSemigroup e => e.eval s.toSemigroupSig
| id => s.id

/-- Evaluation is natural: a map that keeps the values does not change the result. -/
public theorem eval_map {xs ys : List α} (f : Index.Over xs ys) : ∀ (a : Expr xs), (map f.val a).eval s = a.eval s
| ofSemigroup a => Semigroup.Expr.eval_map s.toSemigroupSig f a
| id => rfl

@[simp] public theorem eval_lift (x) {xs} (a : Expr xs) : (Expr.lift x a).eval s = a.eval s :=
  eval_map s (Index.Over.tail x xs) a

@[simp] public theorem eval_ofSemigroup {xs} (a : Semigroup.Expr xs) : (ofSemigroup a).eval s = a.eval s.toSemigroupSig := by rfl

@[simp] public theorem eval_id {xs} : (Expr.id : Expr xs).eval s = s.id := by rfl

@[simp] public theorem eval_op [Monoid s] {xs} : ∀ (a b : Expr xs), (Expr.op a b).eval s = s.op (a.eval s) (b.eval s)
| ofSemigroup a, ofSemigroup b => by simp [eval, op]
| id, ofSemigroup b => by simp [eval, op, Equational.op_left_id s.op]
| ofSemigroup a, id => by simp [eval, op, Equational.op_right_id s.op]
| id, id => by simp [eval, op, Equational.op_right_id s.op s.id]

end Eval

section Completeness
variable (xs : List α)

@[expose] public def sig : MonoidSig (Expr xs) where
  op := Expr.op
  id := Expr.id

public protected theorem op_assoc : ∀ (x y z : Expr xs), op (op x y) z = op x (op y z)
| id, id, id => rfl
| id, id, ofSemigroup _ => rfl
| id, ofSemigroup _, id => rfl
| id, ofSemigroup _, ofSemigroup _ => rfl
| ofSemigroup _, id, id => rfl
| ofSemigroup _, id, ofSemigroup _ => rfl
| ofSemigroup _, ofSemigroup _, id => rfl
| ofSemigroup x, ofSemigroup y, ofSemigroup z => by simp only [op, Semigroup.Expr.op_assoc xs x y z]

public instance : Monoid (Expr.sig xs) where
  op_assoc := Expr.op_assoc xs
  op_right_id (x) := match x with
  | Expr.ofSemigroup _ => rfl
  | Expr.id => rfl
  op_left_id (x) := match x with
  | Expr.ofSemigroup _ => rfl
  | Expr.id => rfl

end Completeness

section Functor
variable {β γ : Type _} {ys : List β} {zs : List γ}

public theorem map_id : ∀ (a : Expr xs), map _root_.id a = a
| ofSemigroup a => by rw [map, Semigroup.Expr.map_id]
| id => rfl

public theorem map_map (g : Index.Map ys zs) (f : Index.Map xs ys) : ∀ (a : Expr xs), map g (map f a) = map (g ∘ f) a
| ofSemigroup a => by simp only [map, Semigroup.Expr.map_map]
| id => rfl

public theorem map_op (f : Index.Map xs ys) : ∀ (a b : Expr xs), map f (op a b) = op (map f a) (map f b)
| ofSemigroup a, ofSemigroup b => by simp only [map, op, Semigroup.Expr.map_op]
| id, ofSemigroup _ => rfl
| ofSemigroup _, id => rfl
| id, id => rfl

public instance (f : Index.Map xs ys) : MonoidHom (sig xs) (sig ys) (map f) where
  op_hom := map_op f
  id_hom := rfl

/-- The free monoid is a functor on lists. -/
public instance : CategoryHom (Index.Map.sig α) Function.sig (fun xs => Expr xs) fun _ _ => map where
  dop_hom _ _ _ g f := funext fun a => (map_map g f a).symm
  did_hom _ := funext map_id

/-- A bijection between the generators extends to the free monoids. -/
@[expose] public def mapEquiv (e : Index xs ≃ Index ys) : Expr xs ≃ Expr ys where
  toFun := map e.toFun
  invFun := map e.invFun
  left_inv a := by rw [map_map, e.invFun_comp_toFun, map_id]
  right_inv a := by rw [map_map, e.toFun_comp_invFun, map_id]

public instance (e : Index xs ≃ Index ys) : MonoidHom (sig xs) (sig ys) (mapEquiv e).toFun where
  op_hom := map_op e.toFun
  id_hom := rfl

public instance (e : Index xs ≃ Index ys) : MonoidHom (sig ys) (sig xs) (mapEquiv e).invFun where
  op_hom := map_op e.invFun
  id_hom := rfl

/-- Free monoids with the same number of generators are isomorphic. -/
public abbrev equiv (h : xs.length = ys.length) : Expr xs ≃ Expr ys := mapEquiv (Index.equiv h)

end Functor

end Expr

public class Reflect (s : MonoidSig α) (x : α) (xs : List α) where
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq {α} (s : MonoidSig α) (x xs) [inst : Reflect s x xs] : inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable {α} (s : MonoidSig α) [Monoid s]

public class Var (x : α) (xs : List α) extends Reflect s x xs

public instance (priority:=low) instVarLift (x y : α) (xs : List α) [Var s y xs] : Var s y (x :: xs) where
  expr := Expr.lift x (expr s y)
  eval_eq := by simp [eval_eq]

public instance instVarSelf (x : α) (xs : List α) : Var s x (x :: xs) where
  expr := Expr.ofSemigroup (Semigroup.Expr.var Index.head)
  eval_eq := by simp

public instance instId {xs : List α} : Reflect s (no_index s.id) xs where
  expr := Expr.id
  eval_eq := by simp

public instance instOp (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] : Reflect s (no_index (s.op x y)) xs where
  expr := Expr.op (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

end Reflect

@[reflect, nolint unusedArguments] public theorem reflect {α} (s : MonoidSig α) [Monoid s] (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] : Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [←Reflect.eq s a xs, ←Reflect.eq s b xs, h]

public meta section

/-- `monoid s` proves an equation that holds in all monoids, where `s` is the signature.
It is `reflect s using Monoid`, and it is available after `open Monoid`. -/
scoped macro "monoid " s:term : tactic => `(tactic| reflect $s using Monoid)

end

end Equational.Monoid
