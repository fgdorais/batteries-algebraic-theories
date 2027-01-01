/-
Copyright © 2027 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-! Points of `ℕ` whose coordinates are chosen one at a time. Each coordinate is larger than a given
function of the ones before it. -/

namespace Equational

/-- A point with small coordinates: `2, 3, 10, 29, ...`. It is not generic, but the values there are
fast to compute. The cubes avoid the coincidences of an arithmetic progression. -/
@[expose] public def small (i : Nat) : Nat := Nat.add (Nat.mul (Nat.mul i i) i) 2

/-- The point `g` with the coordinates from `k` on set to `1`. -/
@[expose] public def first (g : Nat → Nat) (k : Nat) : Nat → Nat :=
  fun i => if i < k then g i else 1

public theorem first_lt {g : Nat → Nat} {i k : Nat} (h : i < k) : first g k i = g i := by
  simp [first, h]

public theorem first_self {g : Nat → Nat} {k n : Nat} (h : k ≤ n) : first g k n = 1 := by
  simp [first, Nat.not_lt.mpr h]

/-- The point where the first `n` coordinates are one more than the size of the point with that
coordinate and the later ones set to `1`. The other coordinates are `1`. -/
public def point (size : (Nat → Nat) → Nat) : Nat → Nat → Nat
| 0 => fun _ => 1
| n+1 => fun i => if i = n then size (point size n) + 1 else point size n i

theorem point_succ_self {size : (Nat → Nat) → Nat} {n : Nat} :
    point size (n + 1) n = size (point size n) + 1 := by
  simp [point]

theorem point_succ_ne {size : (Nat → Nat) → Nat} {n i : Nat} (h : i ≠ n) :
    point size (n + 1) i = point size n i := by
  simp [point, h]

theorem point_of_le {size : (Nat → Nat) → Nat} {n i : Nat} (h : n ≤ i) : point size n i = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [point_succ_ne (by lia), ih (by lia)]

public theorem first_point {size : (Nat → Nat) → Nat} {k n : Nat} (h : k ≤ n) :
    first (point size n) k = point size k := by
  funext i
  by_cases hi : i < k
  · rw [first_lt hi]
    induction h with
    | refl => rfl
    | step h ih =>
      have := Nat.lt_of_lt_of_le hi h
      rw [point_succ_ne (by lia), ih]
  · rw [first_self (by lia), point_of_le (by lia)]

public theorem point_self {size : (Nat → Nat) → Nat} {k n : Nat} (h : k < n) :
    point size n k = size (point size k) + 1 := by
  rw [← first_lt (g:=point size n) (Nat.lt_succ_self k), first_point h, point_succ_self]

/-- Compute a number before passing it on. -/
@[expose] public noncomputable def force {α : Type} (n : Nat) (k : Nat → α) : α :=
  n.rec (k 0) (fun n _ => k (Nat.succ n))

public theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by
  cases n <;> rfl

/-- Pass on the point `point size n`, in a form that the kernel reduces fast. -/
@[expose] public noncomputable def withPoint (n : Nat) (size : (Nat → Nat) → Nat)
    (k : (Nat → Nat) → Bool) : Bool :=
  n.rec (motive := fun _ => Nat → (Nat → Nat) → Bool) (fun _ g => k g)
    (fun _ ih m g => force (Nat.succ (size g)) fun x =>
      ih (Nat.succ m) fun i => (Nat.beq i m).rec (g i) x)
    0 fun _ => 1

public theorem withPoint_eq (n : Nat) (size : (Nat → Nat) → Nat) (k : (Nat → Nat) → Bool) :
    withPoint n size k = k (point size n) := by
  suffices h : ∀ m, Nat.rec (motive := fun _ => Nat → (Nat → Nat) → Bool) (fun _ g => k g)
      (fun _ ih m g => force (Nat.succ (size g)) fun x =>
        ih (Nat.succ m) fun i => (Nat.beq i m).rec (g i) x) n m (point size m) =
      k (point size (m + n)) from (h 0).trans (by rw [Nat.zero_add])
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro m
    rw [show m + (n + 1) = m + 1 + n by lia, ← ih (m + 1)]
    show force _ _ = _
    rw [force_eq]
    refine congrArg (Nat.rec _ _ n (m + 1)) (funext fun i => ?_)
    by_cases h : i = m
    · subst h; rw [point_succ_self, Nat.beq_refl]
    · rw [point_succ_ne h, show Nat.beq i m = false from
        Bool.eq_false_iff.mpr fun h' => h (Nat.eq_of_beq_eq_true h')]

end Equational
