/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
public meta import BatteriesEquational.Reflection.Tactic
public import BatteriesEquational.ListFunctor
public import BatteriesEquational.Theories.Monoid

/-! The free commutative monoid consists of the lists of exponents, one natural number for each
generator. -/

namespace Equational.CommMonoid

/-- The free commutative monoid: a natural number for each position of the list, the exponent of
that generator. -/
public inductive Expr {α : Type _} : List α → Type _
| nil : Expr []
| cons (n : Nat) {x : α} {xs : List α} : Expr xs → Expr (x :: xs)

namespace Expr

public instance instDecidableEq {α} : {xs : List α} → DecidableEq (Expr xs)
| [], nil, nil => Decidable.isTrue rfl
| _::_, cons m a, cons n b =>
  match instDecidableEq a b, (inferInstance : Decidable (m = n)) with
  | isTrue h, isTrue k => isTrue (by rw [h, k])
  | isFalse h, _ => isFalse fun | rfl => h rfl
  | _, isFalse h => isFalse fun | rfl => h rfl

/-- Add a generator in front, with exponent zero. -/
public abbrev lift {α} (x : α) {xs : List α} : Expr xs → Expr (x :: xs) := cons 0

/-- The identity: every exponent is zero. -/
@[expose] public protected def id {α} : {xs : List α} → Expr xs
| [] => nil
| _::_ => cons 0 Expr.id

/-- The product of two elements, which adds the exponents. -/
@[expose] public protected def op {α} : {xs : List α} → Expr xs → Expr xs → Expr xs
| [], _, _ => nil
| _::_, cons m a, cons n b => cons (m + n) (Expr.op a b)

/-- The generator at a position. -/
@[expose] public def var {α} : {xs : List α} → Index xs → Expr xs
| _::_, .head => cons 1 Expr.id
| _::_, .tail i => cons 0 (var i)

section EvalAt
variable {β : Type _} (s : MonoidSig β)

/-- Evaluation with any values for the generators. -/
public def evalAt {α} : {xs : List α} → (Index xs → β) → Expr xs → β
| [], _, _ => s.id
| _::_, f, cons 0 a => evalAt (fun i => f i.tail) a
| _::_, f, cons (n+1) a => s.op (f .head) (evalAt f (cons n a))

@[simp] public theorem evalAt_nil (f : Index ([] : List α) → β) (a : Expr []) :
    evalAt s f a = s.id := by
  simp only [evalAt]

@[simp] public theorem evalAt_cons_zero {x : α} {xs : List α} (f : Index (x :: xs) → β)
    (a : Expr xs) :
    evalAt s f (cons 0 a) = evalAt s (fun i => f i.tail) a := by
  simp only [evalAt]

@[simp] public theorem evalAt_cons_succ {x : α} {xs : List α} (f : Index (x :: xs) → β) (n : Nat)
    (a : Expr xs) :
    evalAt s f (cons (n+1) a) = s.op (f .head) (evalAt s f (cons n a)) := by
  simp only [evalAt]

@[simp] public theorem evalAt_id : ∀ {xs : List α} (f : Index xs → β), evalAt s f Expr.id = s.id
| [], _ => evalAt_nil ..
| _::_, _ => by rw [Expr.id, evalAt_cons_zero, evalAt_id]

@[simp] public theorem evalAt_var [CommMonoid s] :
    ∀ {xs : List α} (f : Index xs → β) (i : Index xs), evalAt s f (var i) = f i
| _::_, f, .head => by
  rw [var, evalAt_cons_succ, evalAt_cons_zero, evalAt_id, Equational.op_right_id s.op]
| _::_, f, .tail i => by rw [var, evalAt_cons_zero, evalAt_var]

@[simp] public theorem evalAt_op [CommMonoid s] :
    ∀ {xs : List α} (f : Index xs → β) (a b : Expr xs),
    evalAt s f (Expr.op a b) = s.op (evalAt s f a) (evalAt s f b)
| [], _, _, _ => by simp only [evalAt_nil, Equational.op_left_id s.op]
| _::_, f, cons m a, cons n b => by
  rw [Expr.op]
  induction m with
  | zero =>
    rw [Nat.zero_add]
    induction n with
    | zero => simp only [evalAt_cons_zero, evalAt_op]
    | succ n ih => rw [evalAt_cons_succ, evalAt_cons_succ, ih, Equational.op_left_comm s.op]
  | succ m ih => rw [Nat.succ_add, evalAt_cons_succ, evalAt_cons_succ, ih, Equational.op_assoc s.op]

end EvalAt

section Eval
variable (s : MonoidSig α)

/-- Evaluation at the values in the list. -/
public def eval {xs : List α} : Expr xs → α := evalAt s Index.val

public theorem eval_eq_evalAt {xs : List α} (a : Expr xs) : eval s a = evalAt s Index.val a := by
  rfl

@[simp] public theorem eval_lift {x : α} {xs : List α} (a : Expr xs) :
    eval s (Expr.lift x a) = eval s a := by
  simp only [eval, evalAt_cons_zero, Index.val_tail]

public theorem eval_cons_zero {x : α} {xs : List α} (a : Expr xs) :
    eval s (Expr.cons (x:=x) 0 a) = eval s a :=
  eval_lift s a

@[simp] public theorem eval_cons_succ {x : α} {xs : List α} (a : Expr xs) :
    eval s (Expr.cons (x:=x) (n+1) a) = s.op x (eval s (cons (x:=x) n a)) :=
  evalAt_cons_succ s Index.val n a

@[simp] public theorem eval_id {xs : List α} : eval s (Expr.id (xs:=xs)) = s.id :=
  evalAt_id s Index.val

@[simp] public theorem eval_var [CommMonoid s] {xs : List α} (i : Index xs) :
    eval s (var i) = i.val :=
  evalAt_var s Index.val i

@[simp] public theorem eval_op [CommMonoid s] {xs : List α} (a b : Expr xs) :
    eval s (Expr.op a b) = s.op (eval s a) (eval s b) :=
  evalAt_op s Index.val a b

end Eval

section Completeness

public theorem op_assoc {α} :
    ∀ {xs : List α} (a b c : Expr xs), Expr.op (Expr.op a b) c = Expr.op a (Expr.op b c)
| [], _, _, _ => by simp only [Expr.op]
| _::_, cons l a, cons m b, cons n c => by simp only [Expr.op, Nat.add_assoc l m n, op_assoc a b c]

public theorem op_comm {α} : ∀ {xs : List α} (a b : Expr xs), Expr.op a b = Expr.op b a
| [], _, _ => by simp only [Expr.op]
| _::_, cons m a, cons n b => by simp only [Expr.op, Nat.add_comm m n, op_comm a b]

public theorem op_right_id {α} : ∀ {xs : List α} (a : Expr xs), Expr.op a Expr.id = a
| [], nil => by simp only [Expr.op]
| _::_, cons n a => by simp only [Expr.id, Expr.op, Nat.add_zero, op_right_id a]

/-- The signature of the free commutative monoid. -/
@[expose] public def sig {α} (xs : List α) : MonoidSig (Expr xs) where
  op := Expr.op
  id := Expr.id

/-- The free commutative monoid is a commutative monoid. So if the two sides of an equation have
different normal forms, then the equation fails here, and it is not a law of commutative monoids.
This is why `reflect` is complete. -/
public instance {α} (xs : List α) : CommMonoid (sig xs) where
  op_assoc := op_assoc
  op_comm := op_comm
  op_right_id := op_right_id

public theorem op_right_cancel {α} :
    ∀ {xs : List α} (a : Expr xs) {b c : Expr xs}, Expr.op b a = Expr.op c a → b = c
| [], _, nil, nil, _ => rfl
| _::_, cons _ a, cons _ _, cons _ _, h => by
  simp only [Expr.op] at h
  injection h with h _ _ h'
  rw [Nat.add_right_cancel h, op_right_cancel a h']

/-- The free commutative monoid is cancellative, so `reflect` is complete for cancellative
commutative monoids too. -/
public instance {α} (xs : List α) : CancelCommMonoid (sig xs) where
  op_right_cancel := op_right_cancel

end Completeness

section Universal
variable {β γ : Type _} {xs : List α} (s : MonoidSig β) (t : MonoidSig γ)

public instance [CommMonoid s] (f : Index xs → β) : MonoidHom (sig xs) s (evalAt s f) where
  op_hom := evalAt_op s f
  id_hom := evalAt_id s f

/-- A homomorphism after evaluation is evaluation at the images of the values. -/
public theorem hom_evalAt (h : β → γ) [MonoidHom s t h] :
    ∀ {xs : List α} (f : Index xs → β) (a : Expr xs),
    h (evalAt s f a) = evalAt t (fun i => h (f i)) a
| [], _, _ => by rw [evalAt_nil, evalAt_nil, id_hom (s:=s) (t:=t) (h:=h)]
| _::_, f, cons n a => by
  induction n with
  | zero => rw [evalAt_cons_zero, evalAt_cons_zero, hom_evalAt h]
  | succ n ih =>
    rw [evalAt_cons_succ, evalAt_cons_succ,
      op_hom (s:=s.toSemigroupSig) (t:=t.toSemigroupSig) (h:=h), ih]

public instance (x : α) : MonoidHom (sig xs) (sig (x :: xs)) (lift x) where
  op_hom _ _ := rfl
  id_hom := rfl

/-- Evaluation at the generators changes nothing. -/
@[simp] public theorem evalAt_sig_var : ∀ {xs : List α} (a : Expr xs), evalAt (sig xs) var a = a
| [], nil => evalAt_nil ..
| x::xs, cons n a => by
  induction n with
  | zero =>
    exact (evalAt_cons_zero ..).trans <|
      (hom_evalAt (sig xs) (sig (x::xs)) (lift x) var a).symm.trans <|
      congrArg (lift x) (evalAt_sig_var a)
  | succ n ih =>
    rw [evalAt_cons_succ, ih]
    show Expr.op (cons 1 Expr.id) (cons n a) = cons (n+1) a
    rw [Expr.op, Nat.add_comm, op_comm, op_right_id]

/-- The universal property: a homomorphism is evaluation at its values on the generators. -/
public theorem hom_eq_evalAt (h : Expr xs → β) [MonoidHom (sig xs) s h] (a : Expr xs) :
    h a = evalAt s (fun i => h (var i)) a := by
  rw [← hom_evalAt (sig xs) s h var a, evalAt_sig_var]

end Universal

section Functor
variable {β γ : Type _} {xs : List α} {ys : List β} {zs : List γ}

/-- Send each generator to its image. The exponents of generators with the same image are added. -/
@[expose] public def map (f : Index.Map xs ys) : Expr xs → Expr ys :=
  evalAt (sig ys) fun i => var (f i)

@[simp] public theorem map_var (f : Index.Map xs ys) (i : Index xs) : map f (var i) = var (f i) :=
  evalAt_var (sig ys) ..

public instance (f : Index.Map xs ys) : MonoidHom (sig xs) (sig ys) (map f) :=
  inferInstanceAs (MonoidHom (sig xs) (sig ys) (evalAt (sig ys) fun i => var (f i)))

public theorem map_op (f : Index.Map xs ys) (a b : Expr xs) :
    map f (Expr.op a b) = Expr.op (map f a) (map f b) :=
  evalAt_op (sig ys) ..

public theorem evalAt_map (s : MonoidSig γ) [CommMonoid s] (g : Index ys → γ) (f : Index.Map xs ys)
    (a : Expr xs) :
    evalAt s g (map f a) = evalAt s (fun i => g (f i)) a := by
  simp only [map, hom_evalAt (sig ys) s (evalAt s g), evalAt_var]

/-- Evaluation is natural: a map that keeps the values does not change the result. -/
public theorem eval_map (s : MonoidSig α) [CommMonoid s] {xs ys : List α} (f : Index.Over xs ys)
    (a : Expr xs) :
    eval s (map f.val a) = eval s a := by
  simp only [eval_eq_evalAt, evalAt_map, f.property]

public theorem lift_eq_map (x : α) (a : Expr xs) : lift x a = map Index.tail a :=
  hom_eq_evalAt (sig (x :: xs)) (lift x) a

public theorem map_id (a : Expr xs) : map id a = a := evalAt_sig_var a

public theorem map_map (g : Index.Map ys zs) (f : Index.Map xs ys) (a : Expr xs) :
    map g (map f a) = map (g ∘ f) a :=
  evalAt_map (sig zs) ..

/-- The free commutative monoid is a functor on lists. -/
public instance : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => map :=
  ListFunctor.categoryHom map map_id map_map α

/-- A bijection between the generators extends to the free commutative monoids. -/
public abbrev mapEquiv (e : Index xs ≃ Index ys) : Expr xs ≃ Expr ys :=
  ListFunctor.mapEquiv map map_id map_map e

/-- Free commutative monoids with the same number of generators are isomorphic. -/
public abbrev equiv (h : xs.length = ys.length) : Expr xs ≃ Expr ys := mapEquiv (Index.equiv h)

end Functor

end Expr

/-- `Reflect s x xs` gives a normal form for `x` over the atoms `xs`. -/
public class Reflect {α} (s : MonoidSig α) (x : α) (xs : List α) where
  /-- The normal form. -/
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq {α} (s : MonoidSig α) (x xs) [inst : Reflect s x xs] :
    inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable {α} (s : MonoidSig α) [CommMonoid s]

/-- `Var s x xs` finds the atom `x` in the list `xs`. -/
public class Var (x : α) (xs : List α) extends Reflect s x xs

public instance (priority:=low) instVarLift (x y : α) (xs : List α) [Var s y xs] :
    Var s y (x :: xs) where
  expr := Expr.lift x (expr s y)
  eval_eq := by simp [eval_eq]

public instance instVarSelf (x : α) (xs : List α) : Var s x (x :: xs) where
  expr := Expr.cons 1 Expr.id
  eval_eq := by simp; rw [Equational.op_right_id s.op]

public instance instId {xs : List α} : Reflect s (no_index (s.id)) xs where
  expr := Expr.id
  eval_eq := by simp

public instance instOp (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] :
    Reflect s (no_index (s.op x y)) xs where
  expr := Expr.op (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

end Reflect

/-- If `a` and `b` have the same normal form over the atoms `xs`, then they are equal in the
commutative monoid `s`. For example, `CommMonoid.reflect s [x, y] rfl` proves an equation with the
atoms `x` and `y`. The tactic `eq_monoid +comm s` finds the atoms by itself. -/
@[reflect, nolint unusedArguments] public theorem reflect {α} (s : MonoidSig α) [CommMonoid s]
    (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] :
    Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [← Reflect.eq s a xs, ← Reflect.eq s b xs, h]

end Equational.CommMonoid
