/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
public meta import BatteriesAlgebraicTheories.Reflection.Tactic
public import Batteries.Data.Nat.Basic
public import BatteriesAlgebraicTheories.Theories.Group
public import BatteriesAlgebraicTheories.Reflection.CommMonoid

namespace Equational.CommGroup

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
  simp only [Int.subNatNat_eq_coe]; omega

private theorem subNatNat_neg (m n) : -Int.subNatNat m n = Int.subNatNat n m := by
  simp only [Int.subNatNat_eq_coe]; omega

end SubNatNat

public instance instDecidableEq {α} : {xs : List α} → DecidableEq (Expr xs)
| [], nil, nil => Decidable.isTrue rfl
| _::_, cons m a, cons n b =>
  match instDecidableEq a b, (inferInstance : Decidable (m = n)) with
  | isTrue h, isTrue k => isTrue (by rw [h, k])
  | isFalse h, _ => isFalse fun | rfl => h rfl
  | _, isFalse h => isFalse fun | rfl => h rfl

public abbrev lift {α} (x : α) {xs : List α} : Expr xs → Expr (x :: xs) := cons 0

@[expose] public protected def id {α} : {xs : List α} → Expr xs
| [] => nil
| _::_ => cons 0 Expr.id

@[expose] public protected def inv {α} : {xs : List α} → Expr xs → Expr xs
| [], _ => nil
| _::_, cons n a => cons (-n) (Expr.inv a)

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

private theorem split_cons {x : α} {xs : List α} (a : Expr xs) (m) : (Expr.cons m a : Expr (x :: xs)).split =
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

private theorem mk_op_mk {α} {xs : List α} (a₁ b₁ a₂ b₂ : CommMonoid.Expr xs) : .op (mk a₁ b₁) (mk a₂ b₂) = mk (.op a₁ a₂) (.op b₁ b₂) := by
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

section Eval
variable {α} (s : GroupSig α)

public def eval {xs : List α} (a : Expr xs) : α :=
  match a.split with
  | (ap, an) => s.op (ap.eval s.toMonoidSig) (s.inv (an.eval s.toMonoidSig))

@[simp] public theorem eval_cons_zero {x : α} {xs : List α} (a : Expr xs) : eval s (Expr.cons (x:=x) 0 a) = eval s a := by
  simp only [eval, split_cons]
  match a.split with
  | (ap, an) =>
    rw [CommMonoid.Expr.eval_cons_zero]
    rw [CommMonoid.Expr.eval_cons_zero]

@[simp] public theorem eval_cons_one [CommGroup s] {x : α} {xs : List α} (a : Expr xs) : eval s (Expr.cons (x:=x) 1 a) = s.op x (eval s a) := by
  simp only [eval, split_cons]
  match a.split with
  | (ap, an) =>
    rw [CommMonoid.Expr.eval_cons_zero]
    rw [CommMonoid.Expr.eval_cons_succ]
    rw [CommMonoid.Expr.eval_cons_zero]
    rw [Equational.op_assoc s.op]

@[simp] public theorem eval_cons_pos_succ [CommGroup s] {x : α} {xs : List α} (a : Expr xs) (n : Nat) : eval s (Expr.cons (x:=x) (n+1) a) = s.op x (eval s (cons (x:=x) n a)) := by
  change eval s (cons (Int.ofNat (n+1)) a) = s.op x (eval s (cons (Int.ofNat n) a))
  simp only [eval, split_cons]
  match a.split with
  | (ap, an) =>
    rw [CommMonoid.Expr.eval_cons_succ]
    rw [Equational.op_assoc s.op]

@[simp] public theorem eval_cons_neg_succ [CommGroup s] {x : α} {xs : List α} (a : Expr xs) (n : Nat) : eval s (Expr.cons (x:=x) (Int.negSucc n) a) = s.op (s.inv x) (eval s (cons (x:=x) (Int.negOfNat n) a)) := by
  simp only [eval, split_cons, Int.negOfNat]
  match a.split, n with
  | (ap, an), 0 =>
    rw [CommMonoid.Expr.eval_cons_succ]
    rw [Equational.inv_hom s.inv]
    rw [Equational.op_left_comm s.op]
  | (ap, an), Nat.succ n =>
    rw [CommMonoid.Expr.eval_cons_succ]
    rw [Equational.inv_hom s.inv]
    rw [Equational.op_left_comm s.op]

private theorem eval_mk [CommGroup s] {xs : List α} (a b : CommMonoid.Expr xs) : eval s (mk a b) = s.op (a.eval s.toMonoidSig) (s.inv (b.eval s.toMonoidSig)) := by
  induction xs with
  | nil =>
    match a, b with
    | .nil, .nil => rfl
  | cons x xs ih =>
    match a, b with
    | .cons m a, .cons n b =>
      induction m, n using Nat.recDiagOn with simp_all only [Expr.mk]
      | zero_zero =>
        rw [CommMonoid.Expr.eval_cons_zero]
        rw [subNatNat_zero_zero, eval_cons_zero]
        rw [ih]
        rw [CommMonoid.Expr.eval_cons_zero]
      | zero_succ n ih' =>
        rw [CommMonoid.Expr.eval_cons_succ]
        rw [CommMonoid.Expr.eval_cons_zero]
        rw [subNatNat_zero_succ, eval_cons_neg_succ]
        rw [←subNatNat_zero_left n, ih']
        rw [CommMonoid.Expr.eval_cons_zero]
        rw [Equational.inv_hom s.inv]
        rw [Equational.op_left_comm s.op]
      | succ_zero m ih' =>
        rw [CommMonoid.Expr.eval_cons_succ]
        rw [CommMonoid.Expr.eval_cons_zero]
        rw [subNatNat_succ_zero, Int.ofNat_eq_natCast, Int.natCast_succ, eval_cons_pos_succ]
        rw [←Int.ofNat_eq_natCast, ←subNatNat_zero_right m, ih']
        rw [CommMonoid.Expr.eval_cons_zero]
        rw [Equational.op_assoc s.op]
      | succ_succ m n ih' =>
        rw [CommMonoid.Expr.eval_cons_succ]
        rw [CommMonoid.Expr.eval_cons_succ]
        rw [subNatNat_succ_succ, ih']
        rw [Equational.inv_hom s.inv]
        rw [Equational.op_cross_comm s.op]
        rw [Equational.op_right_inv s.op]
        rw [Equational.op_left_id s.op]

public theorem eval_lift {x : α} {xs : List α} (a : Expr xs) : eval s (Expr.lift x a) = eval s a := by
  rw [eval_cons_zero]

public theorem eval_id [CommGroup s] : ∀ {xs : List α}, eval s (Expr.id (xs:=xs)) = s.id
| [] => by
  simp only [Expr.id, eval, split_nil]
  rw [Equational.op_right_inv s.op]
| _::_ => by
  unfold Expr.id
  rw [eval_cons_zero]
  rw [eval_id]

public theorem eval_inv [CommGroup s] {xs : List α}  (a : Expr xs) : eval s (Expr.inv a) = s.inv (eval s a) := by
  rw [←mk_split a]
  rw [inv_mk]
  rw [eval_mk]
  rw [eval_mk]
  rw [Equational.inv_op s.inv]
  rw [Equational.inv_invol s.inv]

@[simp] public theorem eval_op [CommGroup s] {xs : List α} (a b : Expr xs) : eval s (Expr.op a b) = s.op (eval s a) (eval s b) := by
  rw [←mk_split a, ←mk_split b]
  rw [mk_op_mk]
  rw [eval_mk]
  rw [eval_mk]
  rw [eval_mk]
  rw [CommMonoid.Expr.eval_op]
  rw [CommMonoid.Expr.eval_op]
  rw [Equational.op_cross_comm s.op]
  rw [Equational.inv_hom s.inv]

end Eval

section Completeness

public theorem op_assoc {α} : ∀ {xs : List α} (a b c : Expr xs), Expr.op (Expr.op a b) c = Expr.op a (Expr.op b c)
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

@[expose] public def sig {α} (xs : List α) : GroupSig (Expr xs) where
  op := Expr.op
  id := Expr.id
  inv := Expr.inv

public instance {α} (xs : List α) : CommGroup (sig xs) where
  op_assoc := op_assoc
  op_comm := op_comm
  op_right_id := op_right_id
  op_right_inv := op_right_inv

end Completeness

end Expr

public class Reflect {α} (s : GroupSig α) (x : α) (xs : List α) where
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq {α} (s : GroupSig α) (x xs) [inst : Reflect s x xs] : inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable {α} (s : GroupSig α) [CommGroup s]

public class Var (x : α) (xs : List α) extends Reflect s x xs

public instance (priority:=low) instVarLift (x y : α) (xs : List α) [Var s y xs] : Var s y (x :: xs) where
  expr := Expr.lift x (expr s y)
  eval_eq := by simp [eval_eq]

public instance instVarSelf (x : α) (xs : List α) : Var s x (x :: xs) where
  expr := Expr.cons 1 Expr.id
  eval_eq := by rw [Expr.eval_cons_one, Expr.eval_id, Equational.op_right_id s.op]

public instance instOp (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] : Reflect s (no_index (s.op x y)) xs where
  expr := Expr.op (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

public instance instInv (x : α) {xs : List α} [Reflect s x xs] : Reflect s (no_index (s.inv x)) xs where
  expr := Expr.inv (expr s x)
  eval_eq := by rw [Expr.eval_inv, eval_eq]

public instance instId {xs : List α} : Reflect s (no_index s.id) xs where
  expr := Expr.id
  eval_eq := by rw [Expr.eval_id]

end Reflect

@[reflect, nolint unusedArguments] public theorem reflect {α} (s : GroupSig α) [CommGroup s] (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] : Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [←Reflect.eq s a xs, ←Reflect.eq s b xs, h]

public meta section

/-- `comm_group s` proves an equation that holds in all commutative groups, where `s` is the signature.
It is `reflect s using CommGroup`, and it is available after `open CommGroup`. -/
scoped macro "comm_group " s:term : tactic => `(tactic| reflect $s using CommGroup)

end

end Equational.CommGroup
