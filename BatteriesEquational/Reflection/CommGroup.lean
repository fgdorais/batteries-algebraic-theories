/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
public meta import BatteriesEquational.Reflection.Tactic
import Batteries.Data.Nat.Basic
public import BatteriesEquational.ListFunctor
public import BatteriesEquational.Theories.Group
import BatteriesEquational.Reflection.CommMonoid

/-! The free commutative group consists of the lists of exponents, one integer for each generator.
Its laws are proved by writing each element as a difference of two elements of the free commutative
monoid. -/

namespace Equational.CommGroup

/-- The free commutative group: an integer for each position of the list, the exponent of that
generator. -/
public inductive Expr {α : Type _} : List α → Type _
| nil : Expr []
| cons (n : Int) {x : α} {xs : List α} : Expr xs → Expr (x :: xs)

namespace Expr

section SubNatNat

private theorem subNatNat_zero_zero : Int.subNatNat 0 0 = 0 := rfl

private theorem subNatNat_zero_succ (n) : Int.subNatNat 0 (n + 1) = Int.negSucc n := rfl

private theorem subNatNat_zero_right (m) : Int.subNatNat m 0 = Int.ofNat m := by
  rw [Int.subNatNat_of_le (Nat.zero_le m)]; rfl

private theorem subNatNat_succ_zero (m) : Int.subNatNat (m + 1) 0 = Int.ofNat (m + 1) :=
  subNatNat_zero_right (m + 1)

private theorem subNatNat_zero_left (n) : Int.subNatNat 0 n = Int.negOfNat n := by
  cases n <;> rfl

private theorem subNatNat_succ_succ (m n) :
    Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n := Int.subNatNat_add_add m n 1

private theorem subNatNat_add (m₁ n₁ m₂ n₂) :
    Int.subNatNat m₁ n₁ + Int.subNatNat m₂ n₂ = Int.subNatNat (m₁ + m₂) (n₁ + n₂) := by
  simp only [Int.subNatNat_eq_coe]; lia

private theorem subNatNat_neg (m n) : -Int.subNatNat m n = Int.subNatNat n m := by
  simp only [Int.subNatNat_eq_coe]; lia

end SubNatNat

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

/-- The generator at a position. -/
@[expose] public def var {α} : {xs : List α} → Index xs → Expr xs
| _::_, .head => cons 1 Expr.id
| _::_, .tail i => cons 0 (var i)

/-- The inverse of an element, which negates the exponents. -/
@[expose] public protected def inv {α} : {xs : List α} → Expr xs → Expr xs
| [], _ => nil
| _::_, cons n a => cons (-n) (Expr.inv a)

/-- The product of two elements, which adds the exponents. -/
@[expose] public protected def op {α} : {xs : List α} → Expr xs → Expr xs → Expr xs
| [], _, _ => nil
| _::_, cons m a, cons n b => cons (m + n) (Expr.op a b)

private def mk {α} : {xs : List α} → CommMonoid.Expr xs → CommMonoid.Expr xs → Expr xs
| [], .nil, .nil => nil
| _::_, .cons m a, .cons n b => cons (Int.subNatNat m n) (mk a b)

private def split {α} : {xs : List α} → Expr xs → CommMonoid.Expr xs × CommMonoid.Expr xs
| [], _ => (.nil,.nil)
| _::_, cons m a =>
  match m, split a with
  | .ofNat m, (ap, an) => (.cons m ap, .cons 0 an)
  | .negSucc m, (ap, an) => (.cons 0 ap, .cons (m+1) an)

@[simp] private theorem split_nil : (Expr.nil : Expr (α:=α) []).split = (.nil, .nil) := by rfl

private theorem split_cons {x : α} {xs : List α} (a : Expr xs) (m) :
    (Expr.cons m a : Expr (x :: xs)).split =
  match m, split a with
  | .ofNat m, (ap, an) => (.cons m ap, .cons 0 an)
  | .negSucc m, (ap, an) => (.cons 0 ap, .cons (m+1) an) := rfl

private theorem inv_mk {α} {xs : List α} (a b : CommMonoid.Expr xs) : .inv (mk a b) = mk b a := by
  induction xs with
  | nil =>
    match a, b with
    | .nil, .nil => rfl
  | cons x xs ih =>
    match a, b with
    | .cons m a, .cons n b =>
      rw [Expr.mk]
      rw [Expr.mk]
      rw [Expr.inv]
      rw [subNatNat_neg]
      rw [ih]

private theorem mk_op_mk {α} {xs : List α} (a₁ b₁ a₂ b₂ : CommMonoid.Expr xs) :
    .op (mk a₁ b₁) (mk a₂ b₂) = mk (.op a₁ a₂) (.op b₁ b₂) := by
  induction xs with
  | nil =>
    match a₁, a₂, b₁, b₂ with
    | .nil, .nil, .nil, .nil => rfl
  | cons x xs ih =>
    match a₁, a₂, b₁, b₂ with
    | .cons m₁ a₁, .cons m₂ a₂, .cons n₁ b₁, .cons n₂ b₂ =>
      rw [Expr.mk]
      rw [CommMonoid.Expr.op]
      rw [CommMonoid.Expr.op]
      rw [Expr.mk]
      rw [Expr.mk]
      rw [Expr.op]
      rw [subNatNat_add]
      rw [ih]

private theorem mk_id_id {α} : ∀ {xs : List α}, mk (.id : CommMonoid.Expr xs) .id = .id
| [] => rfl
| _::_ => congrArg (cons 0) mk_id_id

private theorem mk_var_id {α} : ∀ {xs : List α} (i : Index xs), mk (.var i) .id = var i
| _::_, .head => congrArg (cons 1) mk_id_id
| _::_, .tail i => congrArg (cons 0) (mk_var_id i)

private theorem mk_split {α} {xs : List α} (a : Expr xs) : mk a.split.fst a.split.snd = a := by
  induction xs with
  | nil =>
    match a with
    | .nil => rfl
  | cons x xs ih =>
    match a with
    | .cons (.ofNat n) a =>
      rw [split_cons]
      rw [Expr.mk]
      rw [subNatNat_zero_right]
      rw [ih]
    | .cons (.negSucc n) a =>
      rw [split_cons]
      rw [Expr.mk]
      rw [subNatNat_zero_succ]
      rw [ih]

section EvalAt
variable {α} {β : Type _} (s : GroupSig β)

/-- Evaluation with any values for the generators. -/
public def evalAt {xs : List α} (f : Index xs → β) (a : Expr xs) : β :=
  match a.split with
  | (ap, an) => s.op (ap.evalAt s.toMonoidSig f) (s.inv (an.evalAt s.toMonoidSig f))

@[simp] public theorem evalAt_cons_zero {x : α} {xs : List α} (f : Index (x :: xs) → β)
    (a : Expr xs) : evalAt s f (cons 0 a) = evalAt s (fun i => f i.tail) a := by
  simp only [evalAt, split_cons]
  match a.split with
  | (ap, an) =>
    rw [CommMonoid.Expr.evalAt_cons_zero]
    rw [CommMonoid.Expr.evalAt_cons_zero]

@[simp] public theorem evalAt_cons_pos_succ [CommGroup s] {x : α} {xs : List α}
    (f : Index (x :: xs) → β) (a : Expr xs) (n : Nat) :
    evalAt s f (Expr.cons (x:=x) (n+1) a) = s.op (f .head) (evalAt s f (cons (x:=x) n a)) := by
  change evalAt s f (cons (Int.ofNat (n+1)) a) = s.op (f .head) (evalAt s f (cons (Int.ofNat n) a))
  simp only [evalAt, split_cons]
  match a.split with
  | (ap, an) =>
    rw [CommMonoid.Expr.evalAt_cons_succ]
    rw [Equational.op_assoc s.op]

@[simp] public theorem evalAt_cons_neg_succ [CommGroup s] {x : α} {xs : List α}
    (f : Index (x :: xs) → β) (a : Expr xs) (n : Nat) :
    evalAt s f (Expr.cons (x:=x) (Int.negSucc n) a) =
      s.op (s.inv (f .head)) (evalAt s f (cons (x:=x) (Int.negOfNat n) a)) := by
  simp only [evalAt, split_cons, Int.negOfNat]
  match a.split, n with
  | (ap, an), 0 =>
    rw [CommMonoid.Expr.evalAt_cons_succ]
    rw [Equational.inv_hom s.inv]
    rw [Equational.op_left_comm s.op]
  | (ap, an), Nat.succ n =>
    rw [CommMonoid.Expr.evalAt_cons_succ]
    rw [Equational.inv_hom s.inv]
    rw [Equational.op_left_comm s.op]

private theorem evalAt_mk [CommGroup s] {xs : List α} (f : Index xs → β)
    (a b : CommMonoid.Expr xs) :
    evalAt s f (mk a b) = s.op (a.evalAt s.toMonoidSig f) (s.inv (b.evalAt s.toMonoidSig f)) := by
  induction xs with
  | nil =>
    match a, b with
    | .nil, .nil => rfl
  | cons x xs ih =>
    match a, b with
    | .cons m a, .cons n b =>
      induction m, n using Nat.recDiagOn with simp_all only [Expr.mk]
      | zero_zero =>
        rw [CommMonoid.Expr.evalAt_cons_zero]
        rw [subNatNat_zero_zero, evalAt_cons_zero]
        rw [ih]
        rw [CommMonoid.Expr.evalAt_cons_zero]
      | zero_succ n ih' =>
        rw [CommMonoid.Expr.evalAt_cons_succ]
        rw [CommMonoid.Expr.evalAt_cons_zero]
        rw [subNatNat_zero_succ, evalAt_cons_neg_succ]
        rw [← subNatNat_zero_left n, ih']
        rw [CommMonoid.Expr.evalAt_cons_zero]
        rw [Equational.inv_hom s.inv]
        rw [Equational.op_left_comm s.op]
      | succ_zero m ih' =>
        rw [CommMonoid.Expr.evalAt_cons_succ]
        rw [CommMonoid.Expr.evalAt_cons_zero]
        rw [subNatNat_succ_zero, Int.ofNat_eq_natCast, Int.natCast_succ, evalAt_cons_pos_succ]
        rw [← Int.ofNat_eq_natCast, ← subNatNat_zero_right m, ih']
        rw [CommMonoid.Expr.evalAt_cons_zero]
        rw [Equational.op_assoc s.op]
      | succ_succ m n ih' =>
        rw [CommMonoid.Expr.evalAt_cons_succ]
        rw [CommMonoid.Expr.evalAt_cons_succ]
        rw [subNatNat_succ_succ, ih']
        rw [Equational.inv_hom s.inv]
        rw [Equational.op_cross_comm s.op]
        rw [Equational.op_right_inv s.op]
        rw [Equational.op_left_id s.op]

@[simp] public theorem evalAt_id [CommGroup s] :
    ∀ {xs : List α} (f : Index xs → β), evalAt s f Expr.id = s.id
| [], _ => by
  simp only [Expr.id, evalAt, split_nil, CommMonoid.Expr.evalAt_nil]
  rw [Equational.op_right_inv s.op]
| _::_, _ => by rw [Expr.id, evalAt_cons_zero, evalAt_id]

@[simp] public theorem evalAt_var [CommGroup s] :
    ∀ {xs : List α} (f : Index xs → β) (i : Index xs), evalAt s f (var i) = f i
| _::_, f, .head => by
  rw [var]
  refine (evalAt_cons_pos_succ s f Expr.id 0).trans ?_
  exact (congrArg (s.op (f .head)) ((evalAt_cons_zero s f Expr.id).trans (evalAt_id s _))).trans
    (Equational.op_right_id s.op _)
| _::_, f, .tail i => by rw [var, evalAt_cons_zero, evalAt_var]

@[simp] public theorem evalAt_inv [CommGroup s] {xs : List α} (f : Index xs → β) (a : Expr xs) :
    evalAt s f (Expr.inv a) = s.inv (evalAt s f a) := by
  rw [← mk_split a]
  rw [inv_mk]
  rw [evalAt_mk]
  rw [evalAt_mk]
  rw [Equational.inv_op s.inv]
  rw [Equational.inv_invol s.inv]

@[simp] public theorem evalAt_op [CommGroup s] {xs : List α} (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.op a b) = s.op (evalAt s f a) (evalAt s f b) := by
  rw [← mk_split a, ← mk_split b]
  rw [mk_op_mk]
  rw [evalAt_mk]
  rw [evalAt_mk]
  rw [evalAt_mk]
  rw [CommMonoid.Expr.evalAt_op]
  rw [CommMonoid.Expr.evalAt_op]
  rw [Equational.op_cross_comm s.op]
  rw [Equational.inv_hom s.inv]

end EvalAt

section Eval
variable {α} (s : GroupSig α)

/-- Evaluation at the values in the list. -/
public def eval {xs : List α} : Expr xs → α := evalAt s Index.val

public theorem eval_eq_evalAt {xs : List α} (a : Expr xs) : eval s a = evalAt s Index.val a := by
  rfl

@[simp] public theorem eval_cons_zero {x : α} {xs : List α} (a : Expr xs) :
    eval s (Expr.cons (x:=x) 0 a) = eval s a := by
  simp only [eval, evalAt_cons_zero, Index.val_tail]

@[simp] public theorem eval_cons_pos_succ [CommGroup s] {x : α} {xs : List α} (a : Expr xs)
    (n : Nat) : eval s (Expr.cons (x:=x) (n+1) a) = s.op x (eval s (cons (x:=x) n a)) :=
  evalAt_cons_pos_succ s Index.val a n

@[simp] public theorem eval_cons_one [CommGroup s] {x : α} {xs : List α} (a : Expr xs) :
    eval s (Expr.cons (x:=x) 1 a) = s.op x (eval s a) :=
  (eval_cons_pos_succ s a 0).trans (congrArg (s.op x) (eval_cons_zero s a))

@[simp] public theorem eval_cons_neg_succ [CommGroup s] {x : α} {xs : List α} (a : Expr xs)
    (n : Nat) :
    eval s (Expr.cons (x:=x) (Int.negSucc n) a) =
      s.op (s.inv x) (eval s (cons (x:=x) (Int.negOfNat n) a)) :=
  evalAt_cons_neg_succ s Index.val a n

public theorem eval_lift {x : α} {xs : List α} (a : Expr xs) :
    eval s (Expr.lift x a) = eval s a := by
  rw [eval_cons_zero]

public theorem eval_id [CommGroup s] {xs : List α} : eval s (Expr.id (xs:=xs)) = s.id :=
  evalAt_id s Index.val

@[simp] public theorem eval_var [CommGroup s] {xs : List α} (i : Index xs) :
    eval s (var i) = i.val :=
  evalAt_var s Index.val i

public theorem eval_inv [CommGroup s] {xs : List α} (a : Expr xs) :
    eval s (Expr.inv a) = s.inv (eval s a) :=
  evalAt_inv s Index.val a

@[simp] public theorem eval_op [CommGroup s] {xs : List α} (a b : Expr xs) :
    eval s (Expr.op a b) = s.op (eval s a) (eval s b) :=
  evalAt_op s Index.val a b

end Eval

section Completeness

public theorem op_assoc {α} :
    ∀ {xs : List α} (a b c : Expr xs), Expr.op (Expr.op a b) c = Expr.op a (Expr.op b c)
| [], _, _, _ => by simp only [Expr.op]
| _::_, cons l a, cons m b, cons n c => by simp only [Expr.op, Int.add_assoc l m n, op_assoc a b c]

public theorem op_comm {α} : ∀ {xs : List α} (a b : Expr xs), Expr.op a b = Expr.op b a
| [], _, _ => by simp only [Expr.op]
| _::_, cons m a, cons n b => by simp only [Expr.op, Int.add_comm m n, op_comm a b]

public theorem op_right_id {α} : ∀ {xs : List α} (a : Expr xs), Expr.op a Expr.id = a
| [], nil => by simp only [Expr.op]
| _::_, cons n a => by simp only [Expr.id, Expr.op, Int.add_zero n, op_right_id a]

public theorem op_right_inv {α} : ∀ {xs : List α} (a : Expr xs), Expr.op a (Expr.inv a) = Expr.id
| [], nil => by simp only [Expr.id, Expr.op]
| _::_, cons n a => by simp only [Expr.id, Expr.op, Expr.inv, Int.add_right_neg, op_right_inv a]

/-- The signature of the free commutative group. -/
@[expose] public def sig {α} (xs : List α) : GroupSig (Expr xs) where
  op := Expr.op
  id := Expr.id
  inv := Expr.inv

/-- The free commutative group is a commutative group. So if the two sides of an equation have
different normal forms, then the equation fails here, and it is not a law of commutative groups.
This is why `reflect` is complete. -/
public instance {α} (xs : List α) : CommGroup (sig xs) where
  op_assoc := op_assoc
  op_comm := op_comm
  op_right_id := op_right_id
  op_right_inv := op_right_inv

end Completeness

section Universal
variable {α} {β γ : Type _} {xs : List α} (s : GroupSig β) (t : GroupSig γ)

public instance [CommGroup s] (f : Index xs → β) : GroupHom (sig xs) s (evalAt s f) where
  op_hom := evalAt_op s f
  id_hom := evalAt_id s f
  inv_hom := evalAt_inv s f

/-- A homomorphism after evaluation is evaluation at the images of the values. -/
public theorem hom_evalAt (h : β → γ) [GroupHom s t h] (f : Index xs → β) (a : Expr xs) :
    h (evalAt s f a) = evalAt t (fun i => h (f i)) a := by
  simp only [evalAt]
  rw [op_hom (s:=s.toSemigroupSig) (t:=t.toSemigroupSig) (h:=h),
    GroupHom.inv_hom (s:=s) (t:=t) (h:=h),
    CommMonoid.Expr.hom_evalAt s.toMonoidSig t.toMonoidSig h,
    CommMonoid.Expr.hom_evalAt s.toMonoidSig t.toMonoidSig h]

public instance (x : α) : GroupHom (sig xs) (sig (x :: xs)) (lift x) where
  op_hom _ _ := rfl
  id_hom := rfl
  inv_hom _ := rfl

private theorem evalAt_sig_var_monoid (a : CommMonoid.Expr xs) :
    a.evalAt (sig xs).toMonoidSig var = mk a .id := by
  have : MonoidHom (CommMonoid.Expr.sig xs) (sig xs).toMonoidSig (mk · .id) := {
    op_hom a b :=
      ((mk_op_mk a .id b .id).trans (congrArg (mk _) (CommMonoid.Expr.op_right_id _))).symm
    id_hom := mk_id_id }
  rw [CommMonoid.Expr.hom_eq_evalAt (sig xs).toMonoidSig (mk · .id) a]
  simp only [mk_var_id]

/-- Evaluation at the generators changes nothing. -/
@[simp] public theorem evalAt_sig_var (a : Expr xs) : evalAt (sig xs) var a = a := by
  simp only [evalAt, evalAt_sig_var_monoid]
  show Expr.op (mk a.split.fst .id) (Expr.inv (mk a.split.snd .id)) = a
  rw [inv_mk, mk_op_mk, CommMonoid.Expr.op_right_id, CommMonoid.Expr.op_comm,
    CommMonoid.Expr.op_right_id, mk_split]

/-- The universal property: a homomorphism is evaluation at its values on the generators. -/
public theorem hom_eq_evalAt (h : Expr xs → β) [GroupHom (sig xs) s h] (a : Expr xs) :
    h a = evalAt s (fun i => h (var i)) a := by
  rw [← hom_evalAt (sig xs) s h var a, evalAt_sig_var]

end Universal

section Functor
variable {α} {β γ : Type _} {xs : List α} {ys : List β} {zs : List γ}

/-- Send each generator to its image. The exponents of generators with the same image are added. -/
@[expose] public def map (f : Index.Map xs ys) : Expr xs → Expr ys :=
  evalAt (sig ys) fun i => var (f i)

@[simp] public theorem map_var (f : Index.Map xs ys) (i : Index xs) : map f (var i) = var (f i) :=
  evalAt_var (sig ys) ..

public instance (f : Index.Map xs ys) : GroupHom (sig xs) (sig ys) (map f) :=
  inferInstanceAs (GroupHom (sig xs) (sig ys) (evalAt (sig ys) fun i => var (f i)))

public theorem map_op (f : Index.Map xs ys) (a b : Expr xs) :
    map f (Expr.op a b) = Expr.op (map f a) (map f b) :=
  evalAt_op (sig ys) ..

public theorem map_inv (f : Index.Map xs ys) (a : Expr xs) :
    map f (Expr.inv a) = Expr.inv (map f a) :=
  evalAt_inv (sig ys) ..

public theorem evalAt_map (s : GroupSig γ) [CommGroup s] (g : Index ys → γ) (f : Index.Map xs ys)
    (a : Expr xs) :
    evalAt s g (map f a) = evalAt s (fun i => g (f i)) a := by
  simp only [map, hom_evalAt (sig ys) s (evalAt s g), evalAt_var]

/-- Evaluation is natural: a map that keeps the values does not change the result. -/
public theorem eval_map (s : GroupSig α) [CommGroup s] {xs ys : List α} (f : Index.Over xs ys)
    (a : Expr xs) :
    eval s (map f.val a) = eval s a := by
  simp only [eval_eq_evalAt, evalAt_map, f.property]

public theorem lift_eq_map (x : α) (a : Expr xs) : lift x a = map Index.tail a :=
  hom_eq_evalAt (sig (x :: xs)) (lift x) a

public theorem map_id (a : Expr xs) : map id a = a := evalAt_sig_var a

public theorem map_map (g : Index.Map ys zs) (f : Index.Map xs ys) (a : Expr xs) :
    map g (map f a) = map (g ∘ f) a :=
  evalAt_map (sig zs) ..

/-- The free commutative group is a functor on lists. -/
public instance : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => map :=
  ListFunctor.categoryHom map map_id map_map α

/-- A bijection between the generators extends to the free commutative groups. -/
public abbrev mapEquiv (e : Index xs ≃ Index ys) : Expr xs ≃ Expr ys :=
  ListFunctor.mapEquiv map map_id map_map e

/-- Free commutative groups with the same number of generators are isomorphic. -/
public abbrev equiv (h : xs.length = ys.length) : Expr xs ≃ Expr ys := mapEquiv (Index.equiv h)

end Functor

end Expr

/-- `Reflect s x xs` gives a normal form for `x` over the atoms `xs`. -/
public class Reflect {α} (s : GroupSig α) (x : α) (xs : List α) where
  /-- The normal form. -/
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq {α} (s : GroupSig α) (x xs) [inst : Reflect s x xs] :
    inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable {α} (s : GroupSig α) [CommGroup s]

/-- `Var s x xs` finds the atom `x` in the list `xs`. -/
public class Var (x : α) (xs : List α) extends Reflect s x xs

public instance (priority:=low) instVarLift (x y : α) (xs : List α) [Var s y xs] :
    Var s y (x :: xs) where
  expr := Expr.lift x (expr s y)
  eval_eq := by simp [eval_eq]

public instance instVarSelf (x : α) (xs : List α) : Var s x (x :: xs) where
  expr := Expr.cons 1 Expr.id
  eval_eq := by rw [Expr.eval_cons_one, Expr.eval_id, Equational.op_right_id s.op]

public instance instOp (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] :
    Reflect s (no_index (s.op x y)) xs where
  expr := Expr.op (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

public instance instInv (x : α) {xs : List α} [Reflect s x xs] :
    Reflect s (no_index (s.inv x)) xs where
  expr := Expr.inv (expr s x)
  eval_eq := by rw [Expr.eval_inv, eval_eq]

public instance instId {xs : List α} : Reflect s (no_index s.id) xs where
  expr := Expr.id
  eval_eq := by rw [Expr.eval_id]

end Reflect

/-- If `a` and `b` have the same normal form over the atoms `xs`, then they are equal in the
commutative group `s`. For example, `CommGroup.reflect s [x, y] rfl` proves an equation with the
atoms `x` and `y`. The tactic `eq_group +comm s` finds the atoms by itself. -/
@[reflect, nolint unusedArguments] public theorem reflect {α} (s : GroupSig α) [CommGroup s]
    (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] :
    Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [← Reflect.eq s a xs, ← Reflect.eq s b xs, h]

end Equational.CommGroup
