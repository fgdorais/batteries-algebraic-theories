/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
public meta import BatteriesAlgebraicTheories.Reflection.Tactic
public import BatteriesAlgebraicTheories.Theories.Monoid
public import BatteriesAlgebraicTheories.Reflection.Semigroup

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

@[expose] public def lift (x : α) {xs : List α} : Expr xs → Expr (x :: xs)
| ofSemigroup e => ofSemigroup (e.lift x)
| id => id

@[expose] public def op : Expr xs → Expr xs → Expr xs
| ofSemigroup a, ofSemigroup b => ofSemigroup (Semigroup.Expr.op a b)
| id, b => b
| a, id => a

section Eval
variable (s : MonoidSig α)

public def eval {xs : List α} : Expr xs → α
| ofSemigroup e => e.eval s.toSemigroupSig
| id => s.id

@[simp] public theorem eval_lift (x) {xs} : ∀ (a : Expr xs), (Expr.lift x a).eval s = a.eval s
| ofSemigroup _ => Semigroup.Expr.eval_lift _ _ _
| id => rfl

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
