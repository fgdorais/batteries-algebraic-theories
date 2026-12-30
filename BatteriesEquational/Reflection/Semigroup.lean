/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Categories
import Batteries.Linter.Misc
public meta import BatteriesEquational.Reflection.Tactic
public import BatteriesEquational.Reflection.Index
public import BatteriesEquational.Theories.Semigroup

namespace Equational

namespace Semigroup

public inductive Expr {α} (xs : List α)
| var : Index xs → Expr xs
| app : Expr xs → Index xs → Expr xs

namespace Expr
variable {α} {xs : List α}

public instance instDecidableEq : DecidableEq (Expr xs)
| var i, var j =>
  match (inferInstance : Decidable (i = j)) with
  | isTrue h => isTrue (by rw [h])
  | isFalse h => isFalse fun | rfl => h rfl
| var _, app _ _ => isFalse (by grind only)
| app _ _, var _ => isFalse (by grind only)
| app a i, app b j =>
  match instDecidableEq a b, (inferInstance : Decidable (i = j)) with
  | isTrue h, isTrue k => isTrue (by rw [h, k])
  | _, isFalse h => isFalse fun | rfl => h rfl
  | isFalse h, _ => isFalse fun | rfl => h rfl

/-- Replace each position by its image. -/
@[expose] public def map {β : Type _} {ys : List β} (f : Index.Map xs ys) : Expr xs → Expr ys
| var i => var (f i)
| app a i => app (map f a) (f i)

@[expose] public def lift (x : α) : Expr xs → Expr (x :: xs) := map Index.tail

@[expose] public def op : Expr xs → Expr xs → Expr xs
| a, var i => app a i
| a, app b i => app (op a b) i

section Eval
variable (s : SemigroupSig α)

public def eval {xs : List α} : Expr xs → α
| var i => i.val
| app a i => s.op (eval a) i.val

/-- Evaluation is natural: a map that keeps the values does not change the result. -/
public theorem eval_map {xs ys : List α} (f : Index.Over xs ys) : ∀ (a : Expr xs), eval s (map f.val a) = eval s a
| var i => f.property i
| app a i => by simp only [map, eval, eval_map f a, f.property i]

@[simp] public theorem eval_lift (x) {xs} (a : Expr xs) : eval s (lift x a) = eval s a :=
  eval_map s (Index.Over.tail x xs) a

@[simp] public theorem eval_app {xs} (a : Expr xs) (i : Index xs) : eval s (app a i) = s.op (eval s a) i.val := by rfl

@[simp] public theorem eval_var {xs} (i : Index xs) : eval s (var i) = i.val := by rfl

@[simp] public theorem eval_op [Semigroup s] {xs} : ∀ (a b : Expr xs), eval s (op a b) = s.op (eval s a) (eval s b)
| a, var i => rfl
| a, app b i => by simp only [eval, op, eval_op, op_assoc s.op]

end Eval

section Completeness
variable (xs : List α)

@[expose] public def sig : SemigroupSig (Expr xs) where
  op := Expr.op

public protected theorem op_assoc : ∀ (a b c : Expr xs), op (op a b) c = op a (op b c)
| _, _, var _ => rfl
| a, b, app c k => by simp [op, Expr.op_assoc a b c]

public instance : Semigroup (Expr.sig xs) where
  op_assoc := Expr.op_assoc xs

end Completeness

section Functor
variable {β γ : Type _} {ys : List β} {zs : List γ}

public theorem map_id : ∀ (a : Expr xs), map id a = a
| var _ => rfl
| app a i => by simp only [map, map_id a, id]

public theorem map_map (g : Index.Map ys zs) (f : Index.Map xs ys) : ∀ (a : Expr xs), map g (map f a) = map (g ∘ f) a
| var _ => rfl
| app a i => by simp only [map, map_map g f a, Function.comp]

public theorem map_op (f : Index.Map xs ys) : ∀ (a b : Expr xs), map f (op a b) = op (map f a) (map f b)
| _, var _ => rfl
| a, app b i => by simp only [map, op, map_op f a b]

public instance (f : Index.Map xs ys) : SemigroupHom (sig xs) (sig ys) (map f) where
  op_hom := map_op f

/-- The free semigroup is a functor on lists. -/
public instance : CategoryHom (Index.Map.sig α) Function.sig (fun xs => Expr xs) fun _ _ => map where
  dop_hom _ _ _ g f := funext fun a => (map_map g f a).symm
  did_hom _ := funext map_id

/-- A bijection between the generators extends to the free semigroups. -/
@[expose] public def mapEquiv (e : Index xs ≃ Index ys) : Expr xs ≃ Expr ys where
  toFun := map e.toFun
  invFun := map e.invFun
  left_inv a := by rw [map_map, e.invFun_comp_toFun, map_id]
  right_inv a := by rw [map_map, e.toFun_comp_invFun, map_id]

public instance (e : Index xs ≃ Index ys) : SemigroupHom (sig xs) (sig ys) (mapEquiv e).toFun where
  op_hom := map_op e.toFun

public instance (e : Index xs ≃ Index ys) : SemigroupHom (sig ys) (sig xs) (mapEquiv e).invFun where
  op_hom := map_op e.invFun

/-- Free semigroups with the same number of generators are isomorphic. -/
public abbrev equiv (h : xs.length = ys.length) : Expr xs ≃ Expr ys := mapEquiv (Index.equiv h)

end Functor

end Expr

public class Reflect (s : SemigroupSig α) (x : α) (xs : List α) where
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq (s : SemigroupSig α) (x xs) [inst : Reflect s x xs] : inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable (s : SemigroupSig α) [Semigroup s]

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

@[reflect, nolint unusedArguments] public theorem reflect {α} (s : SemigroupSig α) [Semigroup s] (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] : Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [←Reflect.eq s a xs, ←Reflect.eq s b xs, h]

public meta section

/-- `semigroup s` proves an equation that holds in all semigroups, where `s` is the signature.
It is `reflect s using Semigroup`, and it is available after `open Semigroup`. -/
scoped macro "semigroup " s:term : tactic => `(tactic| reflect $s using Semigroup)

end

end Semigroup

end Equational
