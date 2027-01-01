/-
Copyright © 2027 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.GenericPoint.Point
public import BatteriesEquational.Reflection.Polynomial
import all BatteriesEquational.GenericPoint.Point
import all BatteriesEquational.Reflection.Polynomial

/-! Points where the first coordinates are numbers and the others are symbols, that is, the
variables of a ring of polynomials. Numbers are fast when both sides of an equation have most of the
possible monomials, and symbols are fast when they have few.

This module is internal. It only serves to define the checks for unital commutative rigs and
rings. -/

namespace Equational.Internal
variable {α : Type _} [DecidableEq α] (s : UnitalRigSig α)

/-- Polynomials in `k` variables, the symbols. -/
public abbrev Symbols (k : Nat) := MPoly s (List.replicate k ())

/-- The symbols, and `1` after the last one. -/
@[expose] public def symbol : (k : Nat) → Nat → Symbols s k
| 0, _ => (MPoly.sig s []).one
| k+1, 0 => MPoly.var (xs := () :: List.replicate k ()) s .head
| k+1, i+1 => MPoly.lift (xs := List.replicate k ()) s () (symbol k i)

/-- The point whose first `n` coordinates are the numbers `g` and whose others are `k` symbols. The
function `c` turns numbers into coefficients. -/
@[expose] public noncomputable def mixed (c : Nat → α) (n k : Nat) (g : Nat → Nat) (i : Nat) :
    Symbols s k :=
  (Nat.ble (Nat.succ i) n).rec (symbol s k (Nat.sub i n)) (MPoly.const s (c (g i)))

/-- Values for the symbols. -/
def symbolValues (g : Nat → α) : (k : Nat) → Index (List.replicate k ()) → α
| _+1, .head => g 0
| k+1, .tail i => symbolValues (fun i => g (i + 1)) k i

instance : UnitalRigHom s s id where
  add_hom _ _ := rfl
  mul_hom _ _ := rfl
  zero_hom := rfl
  one_hom := rfl

section Laws
variable [UnitalCommRig s]

theorem evalAt_symbol (g : Nat → α) (k i : Nat) :
    MPoly.evalAt s id (symbolValues g k) (symbol s k i) = if i < k then g i else s.one := by
  induction k generalizing g i with
  | zero => rfl
  | succ k ih =>
    cases i with
    | zero => exact MPoly.evalAt_var (xs := () :: List.replicate k ()) s id _ .head
    | succ i =>
      refine (MPoly.evalAt_lift (xs := List.replicate k ()) (x := ()) s id _ _).trans ?_
      refine (ih (fun i => g (i + 1)) i).trans ?_
      simp only [Nat.add_lt_add_iff_right]

/-- With the right values for the symbols, a point with `n` numbers and `k` symbols becomes the
point with `n + k` numbers. -/
public theorem exists_hom_mixed {c : Nat → α} (hc : c 1 = s.one) (size : (Nat → Nat) → Nat)
    (n k : Nat) : ∃ h : Symbols s k → α, UnitalRigHom (MPoly.sig s _) s h ∧
      ∀ i, h (mixed s c n k (point size n) i) = c (point size (n + k) i) := by
  refine ⟨MPoly.evalAt s id (symbolValues (fun i => c (point size (n + k) (n + i))) k),
    MPoly.instHom s id _, fun i => ?_⟩
  rw [mixed]
  cases hi : Nat.ble (Nat.succ i) n with
  | true =>
    have hi : i < n := Nat.le_of_ble_eq_true hi
    refine (MPoly.evalAt_const s id _ _).trans ?_
    rw [← first_point (Nat.le_add_right n k), first_lt hi, id]
  | false =>
    have hi : n ≤ i := Nat.le_of_not_lt fun h' => by simp [Nat.ble_eq.mpr h'] at hi
    refine (evalAt_symbol ..).trans ?_
    rw [Nat.sub_eq, Nat.add_sub_cancel' hi]
    split
    · rfl
    · rw [point_of_le (by lia), hc]

end Laws

end Equational.Internal
