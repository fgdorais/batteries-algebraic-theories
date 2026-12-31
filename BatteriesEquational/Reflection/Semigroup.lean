/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.ListFunctor
import Batteries.Linter.Misc
public meta import BatteriesEquational.Reflection.Tactic
public import BatteriesEquational.Theories.Semigroup

/-! The free semigroup consists of the nonempty words in the generators. -/

namespace Equational

namespace Semigroup

/-- The free semigroup: nonempty words in the generators, one for each position of the list. A word
is a single generator, or a shorter word followed by a generator. -/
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

/-- The same word, with one more generator available in front of the list. -/
@[expose] public def lift (x : α) : Expr xs → Expr (x :: xs) := map Index.tail

/-- The product of two words, by concatenation. -/
@[expose] public def op : Expr xs → Expr xs → Expr xs
| a, var i => app a i
| a, app b i => app (op a b) i

section EvalAt
variable {β : Type _} (s : SemigroupSig β)

/-- Evaluation with any values for the generators. -/
public def evalAt (f : Index xs → β) : Expr xs → β
| var i => f i
| app a i => s.op (evalAt f a) (f i)

@[simp] public theorem evalAt_var (f : Index xs → β) (i : Index xs) : evalAt s f (var i) = f i := by
  rfl

@[simp] public theorem evalAt_app (f : Index xs → β) (a : Expr xs) (i : Index xs) :
    evalAt s f (app a i) = s.op (evalAt s f a) (f i) := by rfl

@[simp] public theorem evalAt_op [Semigroup s] (f : Index xs → β) :
    ∀ (a b : Expr xs), evalAt s f (op a b) = s.op (evalAt s f a) (evalAt s f b)
| _, var _ => rfl
| a, app b i => by simp only [evalAt, op, evalAt_op f a b, op_assoc s.op]

end EvalAt

section Eval
variable (s : SemigroupSig α)

/-- Evaluation at the values in the list. -/
public def eval {xs : List α} : Expr xs → α := evalAt s Index.val

public theorem eval_eq_evalAt {xs : List α} (a : Expr xs) : eval s a = evalAt s Index.val a := by
  rfl

/-- Evaluation is natural: a map that keeps the values does not change the result. -/
public theorem eval_map {xs ys : List α} (f : Index.Over xs ys) :
    ∀ (a : Expr xs), eval s (map f.val a) = eval s a
| var i => f.property i
| app a i => congr (congrArg s.op (eval_map f a)) (f.property i)

@[simp] public theorem eval_lift (x) {xs} (a : Expr xs) : eval s (lift x a) = eval s a :=
  eval_map s (Index.Over.tail x xs) a

@[simp] public theorem eval_app {xs} (a : Expr xs) (i : Index xs) :
    eval s (app a i) = s.op (eval s a) i.val := by rfl

@[simp] public theorem eval_var {xs} (i : Index xs) : eval s (var i) = i.val := by rfl

@[simp] public theorem eval_op [Semigroup s] {xs} (a b : Expr xs) :
    eval s (op a b) = s.op (eval s a) (eval s b) :=
  evalAt_op s Index.val a b

end Eval

section Completeness
variable (xs : List α)

/-- The signature of the free semigroup. -/
@[expose] public def sig : SemigroupSig (Expr xs) where
  op := Expr.op

public protected theorem op_assoc : ∀ (a b c : Expr xs), op (op a b) c = op a (op b c)
| _, _, var _ => rfl
| a, b, app c k => by simp [op, Expr.op_assoc a b c]

/-- The free semigroup is a semigroup. So if the two sides of an equation have different normal
forms, then the equation fails here, and it is not a law of semigroups. This is why `reflect` is
complete. -/
public instance : Semigroup (Expr.sig xs) where
  op_assoc := Expr.op_assoc xs

/-- The length of a product of generators. -/
private def length {xs : List α} : Expr xs → Nat
| var _ => 1
| app a _ => length a + 1

private theorem length_pos {xs : List α} : ∀ (a : Expr xs), 0 < length a
| var _ => Nat.one_pos
| app _ _ => Nat.succ_pos _

private theorem length_op {xs : List α} (a : Expr xs) :
    ∀ (b : Expr xs), length (op a b) = length a + length b
| var _ => rfl
| app b _ => congrArg (· + 1) (length_op a b)

/-- The free semigroup has no right identity, not even for one element. -/
public theorem op_ne_left {xs : List α} (a b : Expr xs) : op a b ≠ a := fun h => by
  have := congrArg length h
  have := length_pos b
  rw [length_op] at *
  lia

/-- The free semigroup has no left identity, not even for one element. -/
public theorem op_ne_right {xs : List α} (a b : Expr xs) : op a b ≠ b := fun h => by
  have := congrArg length h
  have := length_pos a
  rw [length_op] at *
  lia

public protected theorem op_left_cancel {xs : List α} (a : Expr xs) :
    ∀ {b c : Expr xs}, op a b = op a c → b = c
| var _, var _, h => by injection h with _ h; rw [h]
| var _, app c _, h => by injection h with h; exact absurd h.symm (op_ne_left a c)
| app b _, var _, h => by injection h with h; exact absurd h (op_ne_left a b)
| app _ _, app _ _, h => by injection h with h h'; rw [Expr.op_left_cancel a h, h']

public protected theorem op_right_cancel {xs : List α} :
    ∀ (a : Expr xs) {b c : Expr xs}, op b a = op c a → b = c
| var _, _, _, h => by injection h
| app a _, _, _, h => by injection h with h; exact Expr.op_right_cancel a h

/-- The free semigroup is cancellative, so `reflect` is complete for cancellative semigroups too. -/
public instance : CancelSemigroup (Expr.sig xs) where
  op_left_cancel := Expr.op_left_cancel
  op_right_cancel := Expr.op_right_cancel

end Completeness

section Universal
variable {β γ : Type _} (s : SemigroupSig β) (t : SemigroupSig γ)

public instance [Semigroup s] (f : Index xs → β) : SemigroupHom (sig xs) s (evalAt s f) where
  op_hom := evalAt_op s f

/-- A homomorphism after evaluation is evaluation at the images of the values. -/
public theorem hom_evalAt (h : β → γ) [SemigroupHom s t h] (f : Index xs → β) : ∀ (a : Expr xs),
    h (evalAt s f a) = evalAt t (fun i => h (f i)) a
| var _ => rfl
| app a i => by rw [evalAt_app, evalAt_app, op_hom (s:=s) (t:=t) (h:=h), hom_evalAt h f a]

/-- Evaluation at the generators changes nothing. -/
@[simp] public theorem evalAt_sig_var : ∀ (a : Expr xs), evalAt (sig xs) var a = a
| var _ => rfl
| app a i => congrArg (app · i) (evalAt_sig_var a)

/-- The universal property: a homomorphism is evaluation at its values on the generators. -/
public theorem hom_eq_evalAt (h : Expr xs → β) [SemigroupHom (sig xs) s h] (a : Expr xs) :
    h a = evalAt s (fun i => h (var i)) a := by
  rw [← hom_evalAt (sig xs) s h var a, evalAt_sig_var]

end Universal

section Functor
variable {β γ : Type _} {ys : List β} {zs : List γ}

public theorem map_eq_evalAt (f : Index.Map xs ys) :
    ∀ (a : Expr xs), map f a = evalAt (sig ys) (fun i => var (f i)) a
| var _ => rfl
| app a i => congrArg (app · (f i)) (map_eq_evalAt f a)

public theorem evalAt_map (s : SemigroupSig γ) (g : Index ys → γ) (f : Index.Map xs ys) :
    ∀ (a : Expr xs),
    evalAt s g (map f a) = evalAt s (fun i => g (f i)) a
| var _ => rfl
| app a i => congrArg (s.op · (g (f i))) (evalAt_map s g f a)

public theorem map_id : ∀ (a : Expr xs), map id a = a
| var _ => rfl
| app a i => by simp only [map, map_id a, id]

public theorem map_map (g : Index.Map ys zs) (f : Index.Map xs ys) :
    ∀ (a : Expr xs), map g (map f a) = map (g ∘ f) a
| var _ => rfl
| app a i => by simp only [map, map_map g f a, Function.comp]

public theorem map_op (f : Index.Map xs ys) :
    ∀ (a b : Expr xs), map f (op a b) = op (map f a) (map f b)
| _, var _ => rfl
| a, app b i => by simp only [map, op, map_op f a b]

public instance (f : Index.Map xs ys) : SemigroupHom (sig xs) (sig ys) (map f) where
  op_hom := map_op f

/-- The free semigroup is a functor on lists. -/
public instance : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => map :=
  ListFunctor.categoryHom map map_id map_map α

/-- A bijection between the generators extends to the free semigroups. -/
public abbrev mapEquiv (e : Index xs ≃ Index ys) : Expr xs ≃ Expr ys :=
  ListFunctor.mapEquiv map map_id map_map e

/-- Free semigroups with the same number of generators are isomorphic. -/
public abbrev equiv (h : xs.length = ys.length) : Expr xs ≃ Expr ys := mapEquiv (Index.equiv h)

end Functor

end Expr

/-- `Reflect s x xs` gives a normal form for `x` over the atoms `xs`. -/
public class Reflect (s : SemigroupSig α) (x : α) (xs : List α) where
  /-- The normal form. -/
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq (s : SemigroupSig α) (x xs) [inst : Reflect s x xs] :
    inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable (s : SemigroupSig α) [Semigroup s]

/-- `Var s x xs` finds the atom `x` in the list `xs`. -/
public class Var (x : α) (xs : List α) extends Reflect s x xs

public instance (priority:=low) instVarLift (x y : α) (xs : List α) [Var s y xs] :
    Var s y (x :: xs) where
  expr := Expr.lift x (expr s y)
  eval_eq := by simp [eval_eq]

public instance instVarSelf (x : α) (xs : List α) : Var s x (x :: xs) where
  expr := Expr.var Index.head
  eval_eq := by simp

public instance instOp (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] :
    Reflect s (no_index (s.op x y)) xs where
  expr := Expr.op (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

end Reflect

/-- If `a` and `b` have the same normal form over the atoms `xs`, then they are equal in the
semigroup `s`. For example, `Semigroup.reflect s [x, y] rfl` proves an equation with the atoms `x`
and `y`. The tactic `eq_semigroup s` finds the atoms by itself. -/
@[reflect, nolint unusedArguments] public theorem reflect {α} (s : SemigroupSig α) [Semigroup s]
    (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] :
    Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [← Reflect.eq s a xs, ← Reflect.eq s b xs, h]

end Semigroup

end Equational
