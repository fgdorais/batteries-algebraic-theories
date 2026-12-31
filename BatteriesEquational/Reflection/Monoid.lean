/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
public meta import BatteriesEquational.Reflection.Tactic
public import BatteriesEquational.Theories.Monoid
public import BatteriesEquational.Reflection.Semigroup

/-! The free monoid is the free semigroup with an identity added. -/

namespace Equational.Monoid

/-- The free monoid: the elements of the free semigroup and an identity, the empty word. -/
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

/-- The same word, with one more generator available in front of the list. -/
@[expose] public def lift (x : α) {xs : List α} : Expr xs → Expr (x :: xs) := map Index.tail

/-- The product of two words, by concatenation. -/
@[expose] public def op : Expr xs → Expr xs → Expr xs
| ofSemigroup a, ofSemigroup b => ofSemigroup (Semigroup.Expr.op a b)
| id, b => b
| a, id => a

/-- The generator at a position. -/
@[expose] public def var (i : Index xs) : Expr xs := ofSemigroup (.var i)

section EvalAt
variable {β : Type _} (s : MonoidSig β)

/-- Evaluation with any values for the generators. -/
public def evalAt (f : Index xs → β) : Expr xs → β
| ofSemigroup a => a.evalAt s.toSemigroupSig f
| id => s.id

@[simp] public theorem evalAt_ofSemigroup (f : Index xs → β) (a : Semigroup.Expr xs) :
    evalAt s f (ofSemigroup a) = a.evalAt s.toSemigroupSig f := by rfl

@[simp] public theorem evalAt_id (f : Index xs → β) : evalAt s f id = s.id := by rfl

@[simp] public theorem evalAt_var (f : Index xs → β) (i : Index xs) : evalAt s f (var i) = f i :=
  Semigroup.Expr.evalAt_var s.toSemigroupSig f i

@[simp] public theorem evalAt_op [Monoid s] (f : Index xs → β) :
    ∀ (a b : Expr xs), evalAt s f (op a b) = s.op (evalAt s f a) (evalAt s f b)
| ofSemigroup a, ofSemigroup b => Semigroup.Expr.evalAt_op s.toSemigroupSig f a b
| id, b => by rw [op, evalAt_id, Equational.op_left_id s.op]
| ofSemigroup a, id => by rw [op, evalAt_id, Equational.op_right_id s.op]; nofun

end EvalAt

section Eval
variable (s : MonoidSig α)

/-- Evaluation at the values in the list. -/
public def eval {xs : List α} : Expr xs → α := evalAt s Index.val

public theorem eval_eq_evalAt {xs : List α} (a : Expr xs) : eval s a = evalAt s Index.val a := by
  rfl

@[simp] public theorem eval_ofSemigroup {xs} (a : Semigroup.Expr xs) :
    (ofSemigroup a).eval s = a.eval s.toSemigroupSig :=
  (Semigroup.Expr.eval_eq_evalAt s.toSemigroupSig a).symm

/-- Evaluation is natural: a map that keeps the values does not change the result. -/
public theorem eval_map {xs ys : List α} (f : Index.Over xs ys) :
    ∀ (a : Expr xs), (map f.val a).eval s = a.eval s
| ofSemigroup a => by rw [map, eval_ofSemigroup, eval_ofSemigroup, Semigroup.Expr.eval_map]
| id => rfl

@[simp] public theorem eval_lift (x) {xs} (a : Expr xs) : (Expr.lift x a).eval s = a.eval s :=
  eval_map s (Index.Over.tail x xs) a

@[simp] public theorem eval_id {xs} : (Expr.id : Expr xs).eval s = s.id := by rfl

@[simp] public theorem eval_var {xs : List α} (i : Index xs) : (var i).eval s = i.val :=
  evalAt_var s Index.val i

@[simp] public theorem eval_op [Monoid s] {xs} (a b : Expr xs) :
    (Expr.op a b).eval s = s.op (a.eval s) (b.eval s) :=
  evalAt_op s Index.val a b

end Eval

section Completeness
variable (xs : List α)

/-- The signature of the free monoid. -/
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

/-- The free monoid is a monoid. So if the two sides of an equation have different normal forms,
then the equation fails here, and it is not a law of monoids. This is why `reflect` is complete. -/
public instance : Monoid (Expr.sig xs) where
  op_assoc := Expr.op_assoc xs
  op_right_id (x) := match x with
  | Expr.ofSemigroup _ => rfl
  | Expr.id => rfl
  op_left_id (x) := match x with
  | Expr.ofSemigroup _ => rfl
  | Expr.id => rfl

public protected theorem op_left_cancel {xs : List α} :
    ∀ (a : Expr xs) {b c : Expr xs}, op a b = op a c → b = c
| id, _, _, h => h
| ofSemigroup _, id, id, _ => rfl
| ofSemigroup a, id, ofSemigroup c, h => by
  injection h with h; exact absurd h.symm (Semigroup.Expr.op_ne_left a c)
| ofSemigroup a, ofSemigroup b, id, h => by
  injection h with h; exact absurd h (Semigroup.Expr.op_ne_left a b)
| ofSemigroup a, ofSemigroup _, ofSemigroup _, h => by
  injection h with h; rw [Semigroup.Expr.op_left_cancel a h]

public protected theorem op_right_cancel {xs : List α} :
    ∀ (a : Expr xs) {b c : Expr xs}, op b a = op c a → b = c
| id, b, c, h => by cases b <;> cases c <;> exact h
| ofSemigroup _, id, id, _ => rfl
| ofSemigroup a, id, ofSemigroup c, h => by
  injection h with h; exact absurd h.symm (Semigroup.Expr.op_ne_right c a)
| ofSemigroup a, ofSemigroup b, id, h => by
  injection h with h; exact absurd h (Semigroup.Expr.op_ne_right b a)
| ofSemigroup a, ofSemigroup _, ofSemigroup _, h => by
  injection h with h; rw [Semigroup.Expr.op_right_cancel a h]

/-- The free monoid is cancellative, so `reflect` is complete for cancellative monoids too. -/
public instance : CancelMonoid (Expr.sig xs) where
  op_left_cancel := Expr.op_left_cancel
  op_right_cancel := Expr.op_right_cancel

end Completeness

section Universal
variable {β γ : Type _} (s : MonoidSig β) (t : MonoidSig γ)

public instance [Monoid s] (f : Index xs → β) : MonoidHom (sig xs) s (evalAt s f) where
  op_hom := evalAt_op s f
  id_hom := evalAt_id s f

/-- A homomorphism after evaluation is evaluation at the images of the values. -/
public theorem hom_evalAt (h : β → γ) [MonoidHom s t h] (f : Index xs → β) : ∀ (a : Expr xs),
    h (evalAt s f a) = evalAt t (fun i => h (f i)) a
| ofSemigroup a => Semigroup.Expr.hom_evalAt s.toSemigroupSig t.toSemigroupSig h f a
| id => id_hom (s:=s) (t:=t) (h:=h)

/-- Evaluation at the generators changes nothing. -/
@[simp] public theorem evalAt_sig_var : ∀ (a : Expr xs), evalAt (sig xs) var a = a
| ofSemigroup a => by
  have : SemigroupHom (Semigroup.Expr.sig xs) (sig xs).toSemigroupSig ofSemigroup :=
    ⟨fun _ _ => rfl⟩
  exact (Semigroup.Expr.hom_eq_evalAt (sig xs).toSemigroupSig ofSemigroup a).symm
| id => rfl

/-- The universal property: a homomorphism is evaluation at its values on the generators. -/
public theorem hom_eq_evalAt (h : Expr xs → β) [MonoidHom (sig xs) s h] (a : Expr xs) :
    h a = evalAt s (fun i => h (var i)) a := by
  rw [← hom_evalAt (sig xs) s h var a, evalAt_sig_var]

end Universal

section Functor
variable {β γ : Type _} {ys : List β} {zs : List γ}

@[simp] public theorem map_var (f : Index.Map xs ys) (i : Index xs) : map f (var i) = var (f i) :=
  rfl

public theorem evalAt_map (s : MonoidSig γ) (g : Index ys → γ) (f : Index.Map xs ys) :
    ∀ (a : Expr xs),
    evalAt s g (map f a) = evalAt s (fun i => g (f i)) a
| ofSemigroup a => Semigroup.Expr.evalAt_map s.toSemigroupSig g f a
| id => rfl

public theorem map_eq_evalAt (f : Index.Map xs ys) (a : Expr xs) :
    map f a = evalAt (sig ys) (fun i => var (f i)) a := by
  rw [← evalAt_map, evalAt_sig_var]

public theorem map_id : ∀ (a : Expr xs), map _root_.id a = a
| ofSemigroup a => by rw [map, Semigroup.Expr.map_id]
| id => rfl

public theorem map_map (g : Index.Map ys zs) (f : Index.Map xs ys) :
    ∀ (a : Expr xs), map g (map f a) = map (g ∘ f) a
| ofSemigroup a => by simp only [map, Semigroup.Expr.map_map]
| id => rfl

public theorem map_op (f : Index.Map xs ys) :
    ∀ (a b : Expr xs), map f (op a b) = op (map f a) (map f b)
| ofSemigroup a, ofSemigroup b => by simp only [map, op, Semigroup.Expr.map_op]
| id, ofSemigroup _ => rfl
| ofSemigroup _, id => rfl
| id, id => rfl

public instance (f : Index.Map xs ys) : MonoidHom (sig xs) (sig ys) (map f) where
  op_hom := map_op f
  id_hom := rfl

/-- The free monoid is a functor on lists. -/
public instance : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => map :=
  ListFunctor.categoryHom map map_id map_map α

/-- A bijection between the generators extends to the free monoids. -/
public abbrev mapEquiv (e : Index xs ≃ Index ys) : Expr xs ≃ Expr ys :=
  ListFunctor.mapEquiv map map_id map_map e

/-- Free monoids with the same number of generators are isomorphic. -/
public abbrev equiv (h : xs.length = ys.length) : Expr xs ≃ Expr ys := mapEquiv (Index.equiv h)

end Functor

end Expr

/-- `Reflect s x xs` gives a normal form for `x` over the atoms `xs`. -/
public class Reflect (s : MonoidSig α) (x : α) (xs : List α) where
  /-- The normal form. -/
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq {α} (s : MonoidSig α) (x xs) [inst : Reflect s x xs] :
    inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable {α} (s : MonoidSig α) [Monoid s]

/-- `Var s x xs` finds the atom `x` in the list `xs`. -/
public class Var (x : α) (xs : List α) extends Reflect s x xs

public instance (priority:=low) instVarLift (x y : α) (xs : List α) [Var s y xs] :
    Var s y (x :: xs) where
  expr := Expr.lift x (expr s y)
  eval_eq := by simp [eval_eq]

public instance instVarSelf (x : α) (xs : List α) : Var s x (x :: xs) where
  expr := Expr.ofSemigroup (Semigroup.Expr.var Index.head)
  eval_eq := by simp

public instance instId {xs : List α} : Reflect s (no_index s.id) xs where
  expr := Expr.id
  eval_eq := by simp

public instance instOp (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] :
    Reflect s (no_index (s.op x y)) xs where
  expr := Expr.op (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

end Reflect

/-- If `a` and `b` have the same normal form over the atoms `xs`, then they are equal in the monoid
`s`. For example, `Monoid.reflect s [x, y] rfl` proves an equation with the atoms `x` and `y`. The
tactic `eq_monoid s` finds the atoms by itself. -/
@[reflect, nolint unusedArguments] public theorem reflect {α} (s : MonoidSig α) [Monoid s]
    (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] :
    Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [← Reflect.eq s a xs, ← Reflect.eq s b xs, h]

end Equational.Monoid
