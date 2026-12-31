/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Batteries.Linter.Misc
import BatteriesEquational.Instances
import BatteriesEquational.Reflection

/-! The `reflect` tactic knows no theories. These examples add new ones, with new operations. -/

open Equational

section LeftZero
variable {α : Type _}

/-! ## Left zero semigroups: `x ⋆ y = x`. The normal form is the first atom. -/

class LeftZero (s : SemigroupSig α) : Prop where
  left_zero (x y) : s.op x y = x

namespace LeftZero

class Reflect (s : SemigroupSig α) (x : α) (xs : List α) where
  expr : Index xs
  val_eq : expr.val = x

class Var (s : SemigroupSig α) (x : α) (xs : List α) extends Reflect s x xs

instance (priority := low) lift (s : SemigroupSig α) (x y : α) (xs : List α) [v : Var s y xs] :
    Var s y (x :: xs) := { expr := .tail v.expr, val_eq := v.val_eq }
instance here (s : SemigroupSig α) (x : α) (xs : List α) : Var s x (x :: xs) :=
  { expr := .head, val_eq := rfl }
@[nolint unusedArguments] instance mulLeft (s : SemigroupSig α) [LeftZero s] (x y : α) {xs : List α}
    [a : Reflect s x xs] [Reflect s y xs] : Reflect s (no_index (s.op x y)) xs where
  expr := a.expr
  val_eq := a.val_eq.trans (left_zero x y).symm

@[reflect, nolint unusedArguments] theorem reflect {α : Type _} (s : SemigroupSig α) [LeftZero s]
    (xs : List α) {a b : α} [i : Reflect s a xs] [j : Reflect s b xs] :
    Reflect.expr s a (xs := xs) = Reflect.expr s b → a = b :=
  fun h => by rw [← i.val_eq, ← j.val_eq, h]

end LeftZero

example (s : SemigroupSig α) [LeftZero s] (a b c : α) : s.op (s.op a b) c = s.op a (s.op b b) := by
  reflect s

/-! Neither theory implies the other, so both are tried. -/

example (s : SemigroupSig α) [LeftZero s] [Semigroup s] (a b c : α) :
    s.op (s.op a b) c = s.op a (s.op b c) := by
  reflect s

example (s : SemigroupSig α) [LeftZero s] [Semigroup s] (a b c : α) :
    s.op (s.op a b) c = s.op a b := by
  reflect s

/--
error: `reflect` can't prove
  s.op a b = s.op b a
it is not a law of Semigroup for the atoms
  [a, b]
it is not a law of LeftZero for the atoms
  [a, b]
-/
#guard_msgs in
example (s : SemigroupSig α) [LeftZero s] [Semigroup s] (a b : α) : s.op a b = s.op b a := by
  reflect s

end LeftZero

/-! ## A new signature, with a ternary operation and a constant -/

section Middle
variable {α : Type _}

structure TernarySig (α : Type _) where
  t : α → α → α → α
  e : α

class Middle (s : TernarySig α) : Prop where
  middle (x y z) : s.t x y z = y

namespace Middle

class Reflect (s : TernarySig α) (x : α) (xs : List α) where
  expr : Option (Index xs)
  eq : (match expr with | some i => i.val | none => s.e) = x

class Var (s : TernarySig α) (x : α) (xs : List α) extends Reflect s x xs where
  idx : Index xs
  expr_eq : expr = some idx

instance (priority := low) lift (s : TernarySig α) (x y : α) (xs : List α) [v : Var s y xs] :
    Var s y (x :: xs) :=
  { expr := some (.tail v.idx), idx := .tail v.idx, expr_eq := rfl,
    eq := by have := v.eq; rw [v.expr_eq] at this; exact this }
instance here (s : TernarySig α) (x : α) (xs : List α) : Var s x (x :: xs) :=
  { expr := some .head, idx := .head, expr_eq := rfl, eq := rfl }
@[nolint unusedArguments] instance tern (s : TernarySig α) [Middle s] (x y z : α) {xs : List α}
    [Reflect s x xs] [b : Reflect s y xs] [Reflect s z xs] :
    Reflect s (no_index (s.t x y z)) xs where
  expr := b.expr
  eq := b.eq.trans (middle x y z).symm
instance const (s : TernarySig α) {xs : List α} : Reflect s (no_index s.e) xs := ⟨none, rfl⟩

@[reflect, nolint unusedArguments] theorem reflect {α : Type _} (s : TernarySig α) [Middle s]
    (xs : List α) {a b : α} [i : Reflect s a xs] [j : Reflect s b xs] :
    Reflect.expr s a (xs := xs) = Reflect.expr s b → a = b := fun h => by rw [← i.eq, ← j.eq, h]

end Middle

example (s : TernarySig α) [Middle s] (a b : α) : s.t a (s.t b s.e b) (s.t a b a) = s.e := by
  reflect s

/--
error: `reflect` can't prove
  s.t a b b = a
it is not a law of Middle for the atoms
  [a, b]
-/
#guard_msgs in
example (s : TernarySig α) [Middle s] (a b : α) : s.t a b b = a := by
  reflect s

end Middle

/-! ## Two operations at once: ring signatures with no laws -/

section Lawless
variable {α : Type _}

class Lawless (s : UnitalRingSig α) : Prop

namespace Lawless

inductive Term {α : Type _} (xs : List α)
| var (i : Index xs) | add (a b : Term xs) | mul (a b : Term xs) | neg (a : Term xs) | zero | one
deriving DecidableEq

def Term.eval (s : UnitalRingSig α) {xs : List α} : Term xs → α
| var i => i.val | add a b => s.add (a.eval s) (b.eval s) | mul a b => s.mul (a.eval s) (b.eval s)
| neg a => s.neg (a.eval s) | zero => s.zero | one => s.one

class Reflect (s : UnitalRingSig α) (x : α) (xs : List α) where
  expr : Term xs
  eq : expr.eval s = x

class Var (s : UnitalRingSig α) (x : α) (xs : List α) extends Reflect s x xs where
  idx : Index xs
  expr_eq : expr = .var idx

instance (priority := low) lift (s : UnitalRingSig α) (x y : α) (xs : List α) [v : Var s y xs] :
    Var s y (x :: xs) :=
  { expr := .var (.tail v.idx), idx := .tail v.idx, expr_eq := rfl,
    eq := by have := v.eq; rw [v.expr_eq] at this; exact this }
instance here (s : UnitalRingSig α) (x : α) (xs : List α) : Var s x (x :: xs) :=
  { expr := .var .head, idx := .head, expr_eq := rfl, eq := rfl }

section Operations
variable (s : UnitalRingSig α) (x y : α) {xs : List α}

instance [a : Reflect s x xs] [b : Reflect s y xs] : Reflect s (no_index (s.add x y)) xs :=
  ⟨.add a.expr b.expr, by rw [Term.eval, a.eq, b.eq]⟩
instance [a : Reflect s x xs] [b : Reflect s y xs] : Reflect s (no_index (s.mul x y)) xs :=
  ⟨.mul a.expr b.expr, by rw [Term.eval, a.eq, b.eq]⟩
instance [a : Reflect s x xs] : Reflect s (no_index (s.neg x)) xs :=
  ⟨.neg a.expr, by rw [Term.eval, a.eq]⟩
instance : Reflect s (no_index s.zero) xs := ⟨.zero, rfl⟩
instance : Reflect s (no_index s.one) xs := ⟨.one, rfl⟩

end Operations

@[reflect, nolint unusedArguments] theorem reflect {α : Type _} (s : UnitalRingSig α) [Lawless s]
    (xs : List α) {a b : α} [i : Reflect s a xs] [j : Reflect s b xs] :
    Reflect.expr s a (xs := xs) = Reflect.expr s b → a = b := fun h => by rw [← i.eq, ← j.eq, h]

end Lawless

instance : Lawless Int.sig := ⟨⟩

example (x y : Int) : x * (y - x) + 0 = x * (y + -x) + 0 := by
  reflect Int.sig using Lawless

/--
error: `reflect` can't prove
  x * y + 1 * 0 = y * x + 1 * 0
it is not a law of Lawless for the atoms
  [x, y]
it would follow from
  x * y = y * x
-/
#guard_msgs in
example (x y : Int) : x * y + 1 * 0 = y * x + 1 * 0 := by
  reflect Int.sig using Lawless

end Lawless
