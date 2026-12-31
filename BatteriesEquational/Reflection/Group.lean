/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
public meta import BatteriesEquational.Reflection.Tactic
public import BatteriesEquational.ListFunctor
public import BatteriesEquational.Theories.Group

/-! The free group consists of the reduced words in the generators and their inverses, those where
no generator is next to its own inverse. The operations work on reduced words and cancel as they go.
-/

namespace Equational

namespace Group

/-- Words in the generators and their inverses, not necessarily reduced. A word is the identity
`id`, or a generator (`pos`) or its inverse (`neg`) followed by a word. -/
public inductive Word {α} (xs : List α)
| id : Word xs
| pos : Index xs → Word xs → Word xs
| neg : Index xs → Word xs → Word xs

namespace Word
variable {α} {xs : List α} {u v w : Word xs}

public instance instDecidableEq (xs : List α) : DecidableEq (Word xs)
| id, id => isTrue rfl
| id, pos _ _ => isFalse (by grind only)
| id, neg _ _ => isFalse (by grind only)
| pos _ _, id => isFalse (by grind only)
| pos i a, pos j b =>
  match (inferInstance : Decidable (i = j)), instDecidableEq xs a b with
  | isTrue h, isTrue k => isTrue (by rw [h, k])
  | isFalse h, _ => isFalse fun | rfl => h rfl
  | _, isFalse h => isFalse fun | rfl => h rfl
| pos _ _, neg _ _ => isFalse (by grind only)
| neg _ _, id => isFalse (by grind only)
| neg _ _, pos _ _ => isFalse (by grind only)
| neg i a, neg j b =>
  match (inferInstance : Decidable (i = j)), instDecidableEq xs a b with
  | isTrue h, isTrue k => isTrue (by rw [h, k])
  | isFalse h, _ => isFalse fun | rfl => h rfl
  | _, isFalse h => isFalse fun | rfl => h rfl

/-- The same word, with one more generator available in front of the list. -/
@[expose] public def lift (x : α) : Word xs → Word (x :: xs)
| id => id
| pos i a => pos (Index.tail i) (lift x a)
| neg i a => neg (Index.tail i) (lift x a)

/-- Multiply by a generator on the left. If the word starts with its inverse, the two cancel. -/
@[expose] public def rpos : Index xs → Word xs → Word xs
| i, neg j w => if i = j then w else pos i (neg j w)
| i, w => pos i w

/-- Multiply by the inverse of a generator on the left. If the word starts with the generator, the
two cancel. -/
@[expose] public def rneg : Index xs → Word xs → Word xs
| i, pos j w => if i = j then w else neg i (pos j w)
| i, w => neg i w

private def rapp : Word xs → Word xs → Word xs
| id, w => w
| pos i v, w => rpos i (rapp v w)
| neg i v, w => rneg i (rapp v w)

/-- The product of the inverse of the first word and the second word. It moves the letters of the
first word over one at a time. -/
@[expose] public def raux : Word xs → Word xs → Word xs
| id, w => w
| pos i v, w => raux v (rneg i w)
| neg i v, w => raux v (rpos i w)

/-- The inverse of a word: the inverses of its letters in the opposite order, with cancellation. -/
public abbrev rinv : Word xs → Word xs := (raux . id)

/-- Whether a word is reduced: no generator is next to its own inverse. -/
public def isReduced : Word xs → Bool
| pos _ (pos j w) => isReduced (pos j w)
| pos i (neg j w) => i ≠ j && isReduced (neg j w)
| neg i (pos j w) => i ≠ j && isReduced (pos j w)
| neg _ (neg j w) => isReduced (neg j w)
| _ => true

public theorem isReduced_id : (id (xs:=xs)).isReduced := by rfl

private theorem isReduced_pos_tail {i : Index xs} : (pos i w).isReduced → w.isReduced := by
  intro h
  match w with
  | id => rfl
  | pos _ _ => exact h
  | neg _ _ => rw [isReduced, Bool.and_eq_true_iff] at h; exact h.2

private theorem isReduced_neg_tail {i : Index xs} : (neg i w).isReduced → w.isReduced := by
  intro h
  match w with
  | id => rfl
  | pos _ _ => rw [isReduced, Bool.and_eq_true_iff] at h; exact h.2
  | neg _ _ => exact h

public theorem isReduced_lift {x : α} (h : w.isReduced) : (w.lift x).isReduced := by
  induction w with
  | id => rfl
  | pos i w ih =>
    match w with
    | id => rfl
    | pos _ _ => rw [lift, lift, isReduced]; exact ih (isReduced_pos_tail h)
    | neg j _ =>
      match (inferInstance : Decidable (i = j)) with
      | isTrue rfl => simp [isReduced] at h
      | isFalse hne =>
        rw [lift, lift, isReduced, Bool.and_eq_true]
        constructor
        · apply decide_eq_true; intro | rfl => contradiction
        · exact ih (isReduced_pos_tail h)
  | neg i w ih =>
    match w with
    | id => rfl
    | pos j _ =>
      match (inferInstance : Decidable (i = j)) with
      | isTrue rfl => simp [isReduced] at h
      | isFalse hne =>
        rw [lift, lift, isReduced, Bool.and_eq_true]
        constructor
        · apply decide_eq_true; intro | rfl => contradiction
        · exact ih (isReduced_neg_tail h)
    | neg _ _ => rw [lift, lift, isReduced]; exact ih (isReduced_neg_tail h)

public theorem isReduced_rpos (h : w.isReduced) : (w.rpos i).isReduced := by
  match w with
  | id => exact h
  | pos _ _ => exact h
  | neg j _ =>
    match (inferInstance : Decidable (i = j)) with
    | isTrue hij => simp only [rpos]; rw [ite_eq_left hij, isReduced_neg_tail h]
    | isFalse hij => simp only [rpos]; rw [ite_eq_right hij, isReduced, decide_eq_true hij, h]; rfl

public theorem isReduced_rneg (h : w.isReduced) : (w.rneg i).isReduced := by
  match w with
  | id => exact h
  | pos j _ =>
    match (inferInstance : Decidable (i = j)) with
    | isTrue hij => simp only [rneg]; rw [ite_eq_left hij, isReduced_pos_tail h]
    | isFalse hij => simp only [rneg]; rw [ite_eq_right hij, isReduced, decide_eq_true hij, h]; rfl
  | neg _ _ => exact h

private theorem isReduced_rapp (h : w.isReduced) : (rapp v w).isReduced := by
  induction v with
  | id => exact h
  | pos _ _ ih => unfold rapp; apply isReduced_rpos; exact ih
  | neg _ _ ih => unfold rapp; apply isReduced_rneg; exact ih

public theorem isReduced_raux (h : w.isReduced) : (raux v w).isReduced := by
  induction v generalizing w with
  | id => exact h
  | pos _ _ ih => unfold raux; apply ih; apply isReduced_rneg h
  | neg _ _ ih => unfold raux; apply ih; apply isReduced_rpos h

public theorem isReduced_rinv : w.rinv.isReduced := isReduced_raux isReduced_id

private theorem rinv_eq : rinv w = raux w id := rfl

private theorem rpos_rneg_cancel (h : w.isReduced) : rpos i (rneg i w) = w := by
  match w with
  | id => simp [rneg, rpos]
  | pos k w =>
    unfold rneg rpos
    match (inferInstance : Decidable (i = k)), w with
    | isTrue rfl, id => simp
    | isTrue rfl, pos k w => simp
    | isTrue rfl, neg k w =>
      match (inferInstance : Decidable (i = k)) with
      | isTrue rfl => simp [isReduced] at h
      | isFalse hne => simp [hne]
    | isFalse hne, _ => simp [hne]
  | neg k w => simp [rneg, rpos]

private theorem rneg_rpos_cancel (h : w.isReduced) : rneg i (rpos i w) = w := by
  match w with
  | id => simp [rneg, rpos]
  | pos k w => simp [rneg, rpos]
  | neg k w =>
    unfold rneg rpos
    match (inferInstance : Decidable (i = k)), w with
    | isTrue rfl, id => simp
    | isTrue rfl, pos k w =>
      match (inferInstance : Decidable (i = k)) with
      | isTrue rfl => simp [isReduced] at h
      | isFalse hne => simp [hne]
    | isTrue rfl, neg k w => simp
    | isFalse hne, _ => simp [hne]

private theorem rapp_rpos_left (h : w.isReduced) : rapp (rpos i v) w = rpos i (rapp v w) := by
  match v with
  | id => rfl
  | pos j v => rfl
  | neg j v =>
    rw [rapp]
    match (inferInstance : Decidable (i = j)) with
    | isTrue rfl =>
      rw [rpos_rneg_cancel]
      simp only [rpos]
      rw [ite_eq_left trivial]
      exact isReduced_rapp h
    | isFalse hne =>
      simp only [rpos]
      rw [ite_eq_right hne, rapp, rapp]
      rfl

private theorem rapp_rneg_left (h : w.isReduced) : rapp (rneg i v) w = rneg i (rapp v w) := by
  match v with
  | id => rfl
  | pos j v =>
    rw [rapp]
    match (inferInstance : Decidable (i = j)) with
    | isTrue rfl =>
      rw [rneg_rpos_cancel (isReduced_rapp h)]
      simp only [rneg]
      rw [ite_eq_left trivial]
    | isFalse hne =>
      simp only [rneg]
      rw [ite_eq_right hne, rapp, rapp]
      rfl
  | neg j v => rfl

private theorem raux_rpos_left (h : w.isReduced) : raux (rpos i v) w = raux v (rneg i w) := by
  match v with
  | id => rfl
  | pos j v => rfl
  | neg j v =>
    rw [raux]
    match (inferInstance : Decidable (i = j)) with
    | isTrue rfl =>
      rw [rpos_rneg_cancel h]
      simp only [rpos]
      rw [ite_eq_left trivial]
    | isFalse hne =>
      simp only [rpos]
      rw [ite_eq_right hne, raux, raux]
      rfl

private theorem raux_rneg_left (h : w.isReduced) : raux (rneg i v) w = raux v (rpos i w) := by
  match v with
  | id => rfl
  | pos j v =>
    rw [raux]
    match (inferInstance : Decidable (i = j)) with
    | isTrue rfl =>
      rw [rneg_rpos_cancel h]
      simp only [rneg]
      rw [ite_eq_left trivial]
    | isFalse hne =>
      simp only [rneg]
      rw [ite_eq_right hne, raux, raux]
      rfl
  | neg j v => rfl

private theorem rapp_id (h : w.isReduced) : rapp w id = w := by
  induction w with
  | id => rfl
  | pos i w ih =>
    rw [rapp, ih (isReduced_pos_tail h)]
    match w with
    | id => rfl
    | pos j w => rfl
    | neg j w =>
      match (inferInstance : Decidable (i = j)) with
      | isTrue rfl => simp [isReduced] at h
      | isFalse hne => simp only [rpos]; rw [ite_eq_right hne]
  | neg i w ih =>
    rw [rapp, ih (isReduced_neg_tail h)]
    match w with
    | id => rfl
    | pos j w =>
      match (inferInstance : Decidable (i = j)) with
      | isTrue rfl => simp [isReduced] at h
      | isFalse hne => simp only [rneg]; rw [ite_eq_right hne]
    | neg j w => rfl

private theorem raux_id : raux w id = rinv w := rfl

private theorem rapp_assoc (h : w.isReduced) : rapp (rapp u v) w = rapp u (rapp v w) := by
  induction u with
  | id => rfl
  | pos i u ih => rw [rapp, rapp, rapp_rpos_left h, ih]
  | neg i u ih => rw [rapp, rapp, rapp_rneg_left h, ih]

private theorem raux_raux_compat (h : w.isReduced) : raux (raux u v) w = raux v (rapp u w) := by
  induction u generalizing v w with
  | id => rfl
  | pos i u ih => rw [raux, rapp, ih h, raux_rneg_left (isReduced_rapp h)]; done
  | neg i u ih => rw [raux, rapp, ih h, raux_rpos_left (isReduced_rapp h)]

private theorem rapp_raux_compat (h : w.isReduced) : rapp (raux u v) w = raux u (rapp v w) := by
  induction u generalizing v w with
  | id => rfl
  | pos i u ih => rw [raux, raux, ih h, rapp_rneg_left h]
  | neg i u ih => rw [raux, raux, ih h, rapp_rpos_left h]

private theorem raux_rapp_compat (h : w.isReduced) : raux (rapp v u) w = raux u (raux v w) := by
  induction v generalizing u w with
  | id => rfl
  | pos j v ih => rw [raux, rapp, ← ih (isReduced_rneg h), raux_rpos_left h]
  | neg j v ih => rw [raux, rapp, ← ih (isReduced_rpos h), raux_rneg_left h]

private theorem rinv_raux (h : w.isReduced) : rinv (raux w v) = raux v w := by
  rw [rinv, raux_raux_compat isReduced_id, rapp_id h]

private theorem rinv_rinv (h : w.isReduced) : rinv (rinv w) = w := rinv_raux (v:=id) h

private theorem rapp_eq (hv : v.isReduced) (hw : w.isReduced) : rapp v w  = raux (rinv v) w :=
  show rapp v w = raux (rinv v) (rapp id w) by rw [← rapp_raux_compat hw, ← rinv_eq, rinv_rinv hv]

private theorem raux_eq (h : w.isReduced) : raux v w = rapp (rinv v) w :=
  (rapp_raux_compat (v:=id) h).symm

private theorem raux_self : raux w w = id := by
  induction w with
  | id => rfl
  | pos i w ih => simp only [raux, rneg]; rw [ite_eq_left trivial, ih]
  | neg i w ih => simp only [raux, rpos]; rw [ite_eq_left trivial, ih]

section EvalAt
variable {β : Type _} (s : GroupSig β) (f : Index xs → β)

/-- Evaluation with any values for the generators. -/
public def evalAt : Word xs → β
| id => s.id
| pos i a => s.op (f i) (evalAt a)
| neg i a => s.op (s.inv (f i)) (evalAt a)

public theorem evalAt_id : evalAt s f (id (xs:=xs)) = s.id := by rfl

public theorem evalAt_pos (i : Index xs) (a : Word xs) :
    evalAt s f (pos i a) = s.op (f i) (evalAt s f a) := by rfl

public theorem evalAt_neg (i : Index xs) (a : Word xs) :
    evalAt s f (neg i a) = s.op (s.inv (f i)) (evalAt s f a) := by rfl

public theorem evalAt_lift {x : α} (f : Index (x :: xs) → β) (a : Word xs) :
    evalAt s f (lift x a) = evalAt s (fun i => f i.tail) a := by
  induction a with
  | id => rfl
  | pos i a ih => rw [lift, evalAt_pos, evalAt_pos, ih]
  | neg i a ih => rw [lift, evalAt_neg, evalAt_neg, ih]

public theorem evalAt_rpos [Group s] (i : Index xs) (a : Word xs) :
    evalAt s f (rpos i a) = s.op (f i) (evalAt s f a) := by
  match a with
  | id => rfl
  | pos j a => rfl
  | neg j a =>
    match (inferInstance : Decidable (i = j)) with
    | isTrue rfl =>
      simp only [rpos]
      rw [ite_eq_left trivial, evalAt_neg, ← op_assoc s.op, op_right_inv s.op, op_left_id s.op]
    | isFalse hne =>
      simp only [rpos]
      rw [ite_eq_right hne, evalAt_pos]

public theorem evalAt_rneg [Group s] (i : Index xs) (a : Word xs) :
    evalAt s f (rneg i a) = s.op (s.inv (f i)) (evalAt s f a) := by
  match a with
  | id => rfl
  | pos j a =>
    match (inferInstance : Decidable (i = j)) with
    | isTrue rfl =>
      simp only [rneg]
      rw [ite_eq_left trivial, evalAt_pos, ← op_assoc s.op, op_left_inv s.op, op_left_id s.op]
    | isFalse hne =>
      simp only [rneg]
      rw [ite_eq_right hne, evalAt_neg]
  | neg j a => rfl

private theorem evalAt_rapp [Group s] (a b : Word xs) :
    evalAt s f (rapp a b) = s.op (evalAt s f a) (evalAt s f b) := by
  induction a with
  | id => rw [rapp, evalAt_id, op_left_id s.op]
  | pos i a ih => rw [rapp, evalAt_pos, evalAt_rpos, ih, op_assoc s.op]
  | neg i a ih => rw [rapp, evalAt_neg, evalAt_rneg, ih, op_assoc s.op]

public theorem evalAt_raux [Group s] (a b : Word xs) :
    evalAt s f (raux a b) = s.op (s.inv (evalAt s f a)) (evalAt s f b) := by
  induction a generalizing b with
  | id => rw [raux, evalAt_id, inv_id s.inv, op_left_id s.op]
  | pos i a ih => rw [raux, evalAt_pos, ih, evalAt_rneg, inv_op s.inv, op_assoc s.op]
  | neg i a ih =>
    rw [raux, evalAt_neg, ih, evalAt_rpos, inv_op s.inv, op_assoc s.op, inv_invol s.inv]

public theorem evalAt_rinv [Group s] (a : Word xs) :
    evalAt s f (rinv a) = s.inv (evalAt s f a) := by
  rw [rinv, evalAt_raux, evalAt_id, op_right_id s.op]

public theorem hom_evalAt {γ : Type _} (t : GroupSig γ) (h : β → γ) [GroupHom s t h] (a : Word xs) :
    h (evalAt s f a) = evalAt t (fun i => h (f i)) a := by
  induction a with
  | id => exact id_hom (s:=s.toMonoidSig) (t:=t.toMonoidSig) (h:=h)
  | pos i a ih =>
    rw [evalAt_pos, evalAt_pos, op_hom (s:=s.toSemigroupSig) (t:=t.toSemigroupSig) (h:=h), ih]
  | neg i a ih =>
    rw [evalAt_neg, evalAt_neg, op_hom (s:=s.toSemigroupSig) (t:=t.toSemigroupSig) (h:=h),
      inv_hom (s:=s) (t:=t) (h:=h), ih]

end EvalAt

end Word

/-- The free group: reduced words in the generators and their inverses, with one generator for each
position of the list. -/
public structure Expr (xs : List α) where
  /-- The underlying word. -/
  word : Word xs
  isReduced : word.isReduced

namespace Expr
variable {α} {xs : List α}

public protected theorem eq : {a b : Expr xs} → a.word = b.word → a = b
| ⟨_,_⟩, ⟨_,_⟩, rfl => rfl

public instance (xs : List α) : DecidableEq (Expr xs)
| ⟨a,_⟩, ⟨b,_⟩ =>
  match (inferInstance : Decidable (a = b)) with
  | isTrue h => isTrue (Expr.eq h)
  | isFalse h => isFalse fun | rfl => h rfl

/-- The same element, with one more generator available in front of the list. -/
@[expose] public protected def lift (x : α) (a : Expr xs) : Expr (x :: xs) where
  word := a.word.lift x
  isReduced := Word.isReduced_lift a.isReduced

/-- The identity: the empty word. -/
@[expose] public protected def id : Expr xs where
  word := Word.id
  isReduced := Word.isReduced_id

/-- Multiply by a generator on the left. -/
@[expose] public protected def pos (i : Index xs) (a : Expr xs) : Expr xs where
  word := a.word.rpos i
  isReduced := Word.isReduced_rpos a.isReduced

/-- Multiply by the inverse of a generator on the left. -/
@[expose] public protected def neg (i : Index xs) (a : Expr xs) : Expr xs where
  word := a.word.rneg i
  isReduced := Word.isReduced_rneg a.isReduced

/-- The generator at a position. -/
public protected abbrev var (i : Index xs) : Expr xs := Expr.pos i Expr.id

/-- The inverse of an element: the inverses of its letters in the opposite order. -/
@[expose] public protected def inv (a : Expr xs) : Expr xs where
  word := a.word.rinv
  isReduced := Word.isReduced_rinv

/-- The product of two elements. It inverts the first word twice, so that the two words can be
joined with `Word.raux`. -/
@[expose] public protected def op (a b : Expr xs) : Expr xs where
  word := a.word.rinv.raux b.word
  isReduced := Word.isReduced_raux b.isReduced

private theorem op_word_eq_rapp (a b : Expr xs) : (Expr.op a b).word = Word.rapp a.word b.word := by
  rw [Expr.op, Word.rapp_eq a.isReduced b.isReduced]

section Completeness
variable (xs : List α)

/-- The signature of the free group. -/
@[reducible, expose] public def sig : GroupSig (Expr xs) where
  op := Expr.op
  inv := Expr.inv
  id := Expr.id

/-- The free group is a group. So if the two sides of an equation have different normal forms, then
the equation fails here, and it is not a law of groups. This is why `reflect` is complete. -/
public instance : Group (sig xs) where
  op_assoc (a b c) := by
    apply Expr.eq; simp only [op_word_eq_rapp]; exact Word.rapp_assoc c.isReduced
  op_right_id (a) := by apply Expr.eq; exact Word.rinv_rinv a.isReduced
  op_right_inv (a) := by apply Expr.eq; exact Word.raux_self

end Completeness

section EvalAt
variable {β : Type _} (s : GroupSig β)

/-- Evaluation with any values for the generators. -/
public def evalAt (f : Index xs → β) : Expr xs → β | ⟨a,_⟩ => Word.evalAt s f a

@[simp] public theorem evalAt_lift {x : α} (f : Index (x :: xs) → β) (a : Expr xs) :
    evalAt s f (Expr.lift x a) = evalAt s (fun i => f i.tail) a := by
  simp only [Expr.lift, evalAt]; rw [Word.evalAt_lift]

@[simp] public theorem evalAt_id (f : Index xs → β) : evalAt s f Expr.id = s.id := by
  simp only [Expr.id, evalAt]; rw [Word.evalAt_id]

@[simp] public theorem evalAt_var [Group s] (f : Index xs → β) (i : Index xs) :
    evalAt s f (Expr.var i) = f i := by
  simp only [Expr.pos, Expr.id, evalAt]; rw [Word.evalAt_rpos, Word.evalAt_id, op_right_id s.op]

@[simp] public theorem evalAt_inv [Group s] (f : Index xs → β) (a : Expr xs) :
    evalAt s f (Expr.inv a) = s.inv (evalAt s f a) := by
  simp only [Expr.inv, evalAt]; rw [Word.evalAt_rinv]

@[simp] public theorem evalAt_op [Group s] (f : Index xs → β) (a b : Expr xs) :
    evalAt s f (Expr.op a b) = s.op (evalAt s f a) (evalAt s f b) := by
  simp only [Expr.op, evalAt]; rw [Word.evalAt_raux, Word.evalAt_rinv, inv_invol s.inv]

end EvalAt

section Eval
variable (s : GroupSig α)

/-- Evaluation at the values in the list. -/
public def eval : Expr xs → α := evalAt s Index.val

public theorem eval_eq_evalAt (a : Expr xs) : eval s a = evalAt s Index.val a := by rfl

@[simp] public theorem eval_lift (a : Expr xs) : eval s (Expr.lift x a) = eval s a := by
  simp only [eval, evalAt_lift, Index.val_tail]

@[simp] public theorem eval_var [Group s] (i : Index xs) : eval s (Expr.var i) = i.val :=
  evalAt_var s Index.val i

@[simp] public theorem eval_id : eval s (Expr.id (xs:=xs)) = s.id :=
  evalAt_id s Index.val

@[simp] public theorem eval_inv [Group s] (a : Expr xs) : eval s (Expr.inv a) = s.inv (eval s a) :=
  evalAt_inv s Index.val a

@[simp] public theorem eval_op [Group s] (a b : Expr xs) :
    eval s (Expr.op a b) = s.op (eval s a) (eval s b) :=
  evalAt_op s Index.val a b

end Eval

section Universal
variable {β γ : Type _} (s : GroupSig β) (t : GroupSig γ)

public instance [Group s] (f : Index xs → β) : GroupHom (sig xs) s (evalAt s f) where
  op_hom := evalAt_op s f
  id_hom := evalAt_id s f
  inv_hom := evalAt_inv s f

/-- A homomorphism after evaluation is evaluation at the images of the values. -/
public theorem hom_evalAt (h : β → γ) [GroupHom s t h] (f : Index xs → β) (a : Expr xs) :
    h (evalAt s f a) = evalAt t (fun i => h (f i)) a :=
  Word.hom_evalAt s f t h a.word

private theorem evalAt_sig_var_word (w : Word xs) :
    (Word.evalAt (sig xs) Expr.var w).word = Word.rapp w Word.id := by
  induction w with
  | id => rfl
  | pos i w ih => rw [Word.evalAt_pos, op_word_eq_rapp, ih]; rfl
  | neg i w ih => rw [Word.evalAt_neg, op_word_eq_rapp, ih]; rfl

/-- Evaluation at the generators changes nothing. -/
@[simp] public theorem evalAt_sig_var (a : Expr xs) : evalAt (sig xs) Expr.var a = a :=
  Expr.eq <| (evalAt_sig_var_word a.word).trans (Word.rapp_id a.isReduced)

/-- The universal property: a homomorphism is evaluation at its values on the generators. -/
public theorem hom_eq_evalAt (h : Expr xs → β) [GroupHom (sig xs) s h] (a : Expr xs) :
    h a = evalAt s (fun i => h (Expr.var i)) a := by
  rw [← hom_evalAt (sig xs) s h Expr.var a, evalAt_sig_var]

end Universal

section Functor
variable {β γ : Type _} {ys : List β} {zs : List γ}

/-- Send each generator to its image. A generator cancels against the inverse of one with the same
image. -/
@[expose] public def map (f : Index.Map xs ys) : Expr xs → Expr ys :=
  evalAt (sig ys) fun i => Expr.var (f i)

@[simp] public theorem map_var (f : Index.Map xs ys) (i : Index xs) :
    map f (Expr.var i) = Expr.var (f i) :=
  evalAt_var (sig ys) ..

public instance (f : Index.Map xs ys) : GroupHom (sig xs) (sig ys) (map f) :=
  inferInstanceAs (GroupHom (sig xs) (sig ys) (evalAt (sig ys) fun i => Expr.var (f i)))

public theorem map_op (f : Index.Map xs ys) (a b : Expr xs) :
    map f (Expr.op a b) = Expr.op (map f a) (map f b) :=
  evalAt_op (sig ys) ..

public theorem map_inv (f : Index.Map xs ys) (a : Expr xs) :
    map f (Expr.inv a) = Expr.inv (map f a) :=
  evalAt_inv (sig ys) ..

public theorem evalAt_map (s : GroupSig γ) [Group s] (g : Index ys → γ) (f : Index.Map xs ys)
    (a : Expr xs) :
    evalAt s g (map f a) = evalAt s (fun i => g (f i)) a := by
  simp only [map, hom_evalAt (sig ys) s (evalAt s g), evalAt_var]

/-- Evaluation is natural: a map that keeps the values does not change the result. -/
public theorem eval_map (s : GroupSig α) [Group s] {xs ys : List α} (f : Index.Over xs ys)
    (a : Expr xs) :
    eval s (map f.val a) = eval s a := by
  simp only [eval_eq_evalAt, evalAt_map, f.property]

public theorem lift_eq_map (x : α) (a : Expr xs) : Expr.lift x a = map Index.tail a := by
  rw [← evalAt_sig_var (Expr.lift x a), evalAt_lift]; rfl

public instance (x : α) : GroupHom (sig xs) (sig (x :: xs)) (Expr.lift x) := by
  rw [show Expr.lift x = map (xs:=xs) Index.tail from funext (lift_eq_map x)]; infer_instance

public theorem map_id (a : Expr xs) : map id a = a := evalAt_sig_var a

public theorem map_map (g : Index.Map ys zs) (f : Index.Map xs ys) (a : Expr xs) :
    map g (map f a) = map (g ∘ f) a :=
  evalAt_map (sig zs) ..

/-- The free group is a functor on lists. -/
public instance : CategoryHom (Index.Map.sig α) Function.sig Expr fun _ _ => map :=
  ListFunctor.categoryHom map map_id map_map α

/-- A bijection between the generators extends to the free groups. -/
public abbrev mapEquiv (e : Index xs ≃ Index ys) : Expr xs ≃ Expr ys :=
  ListFunctor.mapEquiv map map_id map_map e

/-- Free groups with the same number of generators are isomorphic. -/
public abbrev equiv (h : xs.length = ys.length) : Expr xs ≃ Expr ys := mapEquiv (Index.equiv h)

end Functor

end Expr

/-- `Reflect s x xs` gives a normal form for `x` over the atoms `xs`. -/
public class Reflect (s : GroupSig α) (x : α) (xs : List α) where
  /-- The normal form. -/
  expr : Expr xs
  eval_eq : expr.eval s = x

public protected theorem Reflect.eq (s : GroupSig α) (x xs) [inst : Reflect s x xs] :
    inst.expr.eval s = x := inst.eval_eq

namespace Reflect
variable (s : GroupSig α) [Group s]

/-- `Var s x xs` finds the atom `x` in the list `xs`. -/
public class Var (x : α) (xs : List α) extends Reflect s x xs

@[simp] public instance (priority:=low) instVarLift (x y : α) (xs : List α) [Var s y xs] :
    Var s y (x :: xs) where
  expr := Expr.lift x (expr s y)
  eval_eq := by simp [eval_eq]

@[simp] public instance instVarSelf (x : α) (xs : List α) : Var s x (x :: xs) where
  expr := Expr.var Index.head
  eval_eq := by simp

@[simp] public instance instId {xs : List α} : Reflect s (no_index s.id) xs where
  expr := Expr.id
  eval_eq := by simp

@[simp] public instance instInv (x : α) {xs : List α} [Reflect s x xs] :
    Reflect s (no_index (s.inv x)) xs where
  expr := Expr.inv (expr s x)
  eval_eq := by simp [eval_eq]

@[simp] public instance instOp (x y : α) {xs : List α} [Reflect s x xs] [Reflect s y xs] :
    Reflect s (no_index (s.op x y)) xs where
  expr := Expr.op (expr s x) (expr s y)
  eval_eq := by simp [eval_eq]

end Reflect

/-- If `a` and `b` have the same normal form over the atoms `xs`, then they are equal in the group
`s`. For example, `Group.reflect s [x, y] rfl` proves an equation with the atoms `x` and `y`. The
tactic `eq_group s` finds the atoms by itself. -/
@[reflect, nolint unusedArguments] public theorem reflect {α} (s : GroupSig α) [Group s]
    (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] :
    Reflect.expr s a (xs:=xs) = Reflect.expr s b → a = b := by
  intro h
  rw [← Reflect.eq s a xs, ← Reflect.eq s b xs, h]

end Group

end Equational
