/-
Copyright © 2027 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import BatteriesEquational.GenericPoint.Attr
public import BatteriesEquational.GenericPoint.UnitalCommRig
public import BatteriesEquational.Reflection.UnitalCommRing
import all BatteriesEquational.Reflection.Polynomial
import all BatteriesEquational.Reflection.UnitalCommRing

/-! Generic points for unital commutative rings. Each term is the difference of two terms without
negation, so this follows from the result for rigs. -/

namespace Equational.UnitalCommRing

/-- Terms in the language of unital rings, with numbered variables. -/
public inductive Term
/-- A variable. -/
| var (i : Nat)
/-- Zero. -/
| zero
/-- One. -/
| one
/-- A sum. -/
| add (a b : Term)
/-- A product. -/
| mul (a b : Term)
/-- A negation. -/
| neg (a : Term)

namespace Term

/-- The value of a term in a ring, with any values for the variables. -/
@[expose] public def eval {α : Type _} (s : UnitalRingSig α) (f : Nat → α) : Term → α
| var i => f i
| zero => s.zero
| one => s.one
| add a b => s.add (a.eval s f) (b.eval s f)
| mul a b => s.mul (a.eval s f) (b.eval s f)
| neg a => s.neg (a.eval s f)

/-- One more than the largest number of a variable, or `0` if there are none. -/
@[expose] public noncomputable def bound (a : Term) : Nat :=
  a.rec (fun i => Nat.succ i) 0 0 (fun _ _ m n => Nat.max m n) (fun _ _ m n => Nat.max m n)
    (fun _ m => m)

/-- The value of a term in the integers, in a form that the kernel reduces fast. -/
@[expose] public noncomputable def value (g : Nat → Nat) (a : Term) : Int :=
  a.rec (fun i => Int.ofNat (g i)) (Int.ofNat 0) (Int.ofNat 1) (fun _ _ m n => Int.add m n)
    (fun _ _ m n => Int.mul m n) (fun _ m => Int.neg m)

/-- The value of a term in the natural numbers if the negations are left out. -/
@[expose] public noncomputable def size (g : Nat → Nat) (a : Term) : Nat :=
  a.rec g 0 1 (fun _ _ m n => Nat.add m n) (fun _ _ m n => Nat.mul m n) (fun _ m => m)

/-- Whether `a` and `b` have the same value at the point `g`. -/
@[expose] public noncomputable def agree (a b : Term) (g : Nat → Nat) : Bool :=
  Int.beq' (a.value g) (b.value g)

/-- Whether `a` and `b` have the same value at a point that is generic for both, where the first `n`
coordinates are numbers and the others are symbols. The values there can be very large, so `check`
tries the point `small` first. Most equations that are not laws already fail there. -/
@[expose] public noncomputable def check (n : Nat) (a b : Term) : Bool :=
  (agree a b small).rec false <|
    withPoint n (fun g => Nat.add (a.size g) (b.size g)) fun g =>
      let p := Internal.mixed Int.sig.toUnitalRigSig Int.ofNat n
        (Nat.sub (Nat.max a.bound b.bound) n) g
      decide (a.eval (Expr.sig _) p = b.eval (Expr.sig _) p)

/-- Homomorphisms preserve the values of terms. -/
public theorem hom_eval {α β : Type _} (s : UnitalRingSig α) (t : UnitalRingSig β) (h : α → β)
    [hh : UnitalRingHom s t h] (f : Nat → α) (a : Term) :
    h (a.eval s f) = a.eval t fun i => h (f i) := by
  induction a with
  | var => rfl
  | zero => exact hh.zero_hom
  | one => exact hh.one_hom
  | add a b iha ihb => exact (hh.add_hom ..).trans (by rw [iha, ihb]; rfl)
  | mul a b iha ihb => exact (hh.mul_hom ..).trans (by rw [iha, ihb]; rfl)
  | neg a ih => exact (hh.neg_hom _).trans (by rw [ih]; rfl)

/-- If the check succeeds, then the two sides have the same value at a point of `ℤ` that is generic
for both: the symbols become the numbers that would have been chosen next. -/
theorem of_check {n : Nat} {a b : Term} (h : check n a b = true) :
    ∃ m, a.bound ≤ m ∧ b.bound ≤ m ∧
      a.eval Int.sig (fun i => point (fun g => Nat.add (a.size g) (b.size g)) m i) =
        b.eval Int.sig (fun i => point (fun g => Nat.add (a.size g) (b.size g)) m i) := by
  rw [check] at h
  cases hq : agree a b small <;> rw [hq] at h
  · contradiction
  · replace h := of_decide_eq_true ((withPoint_eq ..).symm.trans h)
    have hm : max a.bound b.bound ≤ n + Nat.sub (Nat.max a.bound b.bound) n := by
      show _ ≤ n + (max _ _ - n)
      lia
    refine ⟨n + Nat.sub (Nat.max a.bound b.bound) n, Nat.le_trans (Nat.le_max_left ..) hm,
      Nat.le_trans (Nat.le_max_right ..) hm, ?_⟩
    have ⟨e, he, hv⟩ := Internal.exists_hom_mixed Int.sig.toUnitalRigSig (c := Int.ofNat) rfl
      (fun g => Nat.add (a.size g) (b.size g)) n (Nat.sub (Nat.max a.bound b.bound) n)
    have : UnitalRingHom (Expr.sig _) Int.sig e := ofRigHom (Expr.sig _) Int.sig e he
    have key (t : Term) := (hom_eval (Expr.sig _) Int.sig e _ t).trans
      (congrArg (t.eval Int.sig ·) (funext hv))
    exact (key a).symm.trans ((congrArg e h).trans (key b))

theorem value_eq (g : Nat → Nat) (a : Term) : a.value g = a.eval Int.sig fun i => g i := by
  induction a with
  | var | zero | one => rfl
  | add a b iha ihb => show Int.add (a.value g) (b.value g) = _; rw [iha, ihb]; rfl
  | mul a b iha ihb => show Int.mul (a.value g) (b.value g) = _; rw [iha, ihb]; rfl
  | neg a ih => exact congrArg Int.neg ih

/-- Two terms without negation whose difference is the given term. -/
def split : Term → UnitalCommRig.Term × UnitalCommRig.Term
| var i => (.var i, .zero)
| zero => (.zero, .zero)
| one => (.one, .zero)
| add a b => (.add a.split.1 b.split.1, .add a.split.2 b.split.2)
| mul a b =>
  (.add (.mul a.split.1 b.split.1) (.mul a.split.2 b.split.2),
    .add (.mul a.split.1 b.split.2) (.mul a.split.2 b.split.1))
| neg a => (a.split.2, a.split.1)

theorem eval_split {α : Type _} (s : UnitalRingSig α) [UnitalCommRing s] (f : Nat → α) (a : Term) :
    s.add (a.eval s f) (a.split.2.eval s.toUnitalRigSig f) = a.split.1.eval s.toUnitalRigSig f := by
  -- the laws of rigs needed here are proved with a generic point
  let vars (w x y z : α) : Nat → α
  | 0 => w
  | 1 => x
  | 2 => y
  | _ => z
  induction a with
  | var | zero | one => exact op_right_id s.add _
  | add a b iha ihb =>
    simp only [split, eval, UnitalCommRig.Term.eval, ← iha, ← ihb]
    generalize a.eval s f = x, a.split.2.eval _ f = x', b.eval s f = y, b.split.2.eval _ f = y'
    exact UnitalCommRig.generic_point s.toUnitalRigSig (vars x x' y y') (n:=4)
      (a:=.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))
      (b:=.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (by rfl)
  | mul a b iha ihb =>
    simp only [split, eval, UnitalCommRig.Term.eval, ← iha, ← ihb]
    generalize a.eval s f = x, a.split.2.eval _ f = x', b.eval s f = y, b.split.2.eval _ f = y'
    exact UnitalCommRig.generic_point s.toUnitalRigSig (vars x x' y y') (n:=4)
      (a:=.add (.mul (.var 0) (.var 2)) (.add (.mul (.add (.var 0) (.var 1)) (.var 3))
        (.mul (.var 1) (.add (.var 2) (.var 3)))))
      (b:=.add (.mul (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
        (.mul (.var 1) (.var 3))) (by rfl)
  | neg a ih =>
    simp only [split, eval, ← ih]
    rw [← op_assoc s.add, op_left_inv s.add, op_left_id s.add]

theorem eval_natCast (g : Nat → Nat) (a : UnitalCommRig.Term) :
    a.eval Int.sig.toUnitalRigSig (fun i => g i) = a.eval Nat.sig g := by
  induction a with
  | var | zero | one => rfl
  | add a b iha ihb =>
    show Int.add (a.eval _ _) (b.eval _ _) = _
    rw [iha, ihb]; exact (Int.natCast_add ..).symm
  | mul a b iha ihb =>
    show Int.mul (a.eval _ _) (b.eval _ _) = _
    rw [iha, ihb]; exact (Int.natCast_mul ..).symm

theorem size_split (g : Nat → Nat) (a : Term) :
    a.split.1.eval Nat.sig g + a.split.2.eval Nat.sig g = a.size g := by
  induction a with
  | var | zero | one => rfl
  | add a b iha ihb =>
    show _ + _ + (_ + _) = a.size g + b.size g
    rw [← iha, ← ihb]; lia
  | mul a b iha ihb =>
    show _ * _ + _ * _ + (_ * _ + _ * _) = a.size g * b.size g
    rw [← iha, ← ihb]; grind
  | neg a ih => exact (Nat.add_comm ..).trans ih

theorem below_split : (a : Term) → a.split.1.Below a.bound ∧ a.split.2.Below a.bound
| .var i => ⟨Nat.lt_succ_self i, trivial⟩
| .zero => ⟨trivial, trivial⟩
| .one => ⟨trivial, trivial⟩
| .add a b =>
  have ha := Nat.le_max_left a.bound b.bound
  have hb := Nat.le_max_right a.bound b.bound
  let ⟨a1, a2⟩ := a.below_split
  let ⟨b1, b2⟩ := b.below_split
  ⟨⟨a1.mono ha, b1.mono hb⟩, ⟨a2.mono ha, b2.mono hb⟩⟩
| .mul a b =>
  have ha := Nat.le_max_left a.bound b.bound
  have hb := Nat.le_max_right a.bound b.bound
  let ⟨a1, a2⟩ := a.below_split
  let ⟨b1, b2⟩ := b.below_split
  ⟨⟨⟨a1.mono ha, b1.mono hb⟩, ⟨a2.mono ha, b2.mono hb⟩⟩,
    ⟨⟨a1.mono ha, b2.mono hb⟩, ⟨a2.mono ha, b1.mono hb⟩⟩⟩
| .neg a => a.below_split.symm

end Term

/-- If both sides of an equation have the same value at a generic point, then it holds in every
unital commutative ring. Any number `n` of coordinates can be numbers. -/
@[generic_point] public theorem generic_point {α : Type _} (s : UnitalRingSig α) [UnitalCommRing s]
    (f : Nat → α) {n : Nat} {a b : Term} (h : Term.check n a b = true) :
    a.eval s f = b.eval s f := by
  have ⟨m, la, lb, h⟩ := Term.of_check h
  have ha := a.below_split
  have hb := b.below_split
  -- move the negative parts to the other side
  have key : (UnitalCommRig.Term.add a.split.1 b.split.2).eval s.toUnitalRigSig f =
      (UnitalCommRig.Term.add b.split.1 a.split.2).eval s.toUnitalRigSig f := by
    refine UnitalCommRig.Term.eq_of_generic (a:=.add _ _) (b:=.add _ _) (n:=m)
      (g:=point (fun g => Nat.add (a.size g) (b.size g)) m)
      ⟨ha.1.mono la, hb.2.mono lb⟩ ⟨hb.1.mono lb, ha.2.mono la⟩ ?_ ?_ ?_ s.toUnitalRigSig f
    · intro k hk
      rw [first_point (Nat.le_of_lt hk), point_self hk]
      show _ + _ < a.size _ + b.size _ + 1
      rw [← Term.size_split, ← Term.size_split]; lia
    · intro k hk
      rw [first_point (Nat.le_of_lt hk), point_self hk]
      show _ + _ < a.size _ + b.size _ + 1
      rw [← Term.size_split, ← Term.size_split]; lia
    · generalize point _ _ = g at h
      have h1 := Term.eval_split Int.sig (fun i => g i) a
      have h2 := Term.eval_split Int.sig (fun i => g i) b
      rw [Term.eval_natCast, Term.eval_natCast] at h1 h2
      have h1 : a.eval Int.sig (fun i => g i) + (_ : Int) = _ := h1
      have h2 : b.eval Int.sig (fun i => g i) + (_ : Int) = _ := h2
      show Nat.add _ _ = Nat.add _ _
      rw [Nat.add_eq, Nat.add_eq]
      have h : a.eval Int.sig (fun i => g i) = b.eval Int.sig (fun i => g i) := h
      lia
  simp only [UnitalCommRig.Term.eval, ← Term.eval_split] at key
  generalize a.split.2.eval _ f = x, b.split.2.eval _ f = y at key
  apply op_right_cancel s.add (s.add x y)
  rw [← op_assoc s.add, key, op_assoc s.add, op_comm s.add y x]

/-- The check decides which equations are laws of unital commutative rings, for any number of
coordinates that are numbers. Without numbers, it compares normal forms. -/
public theorem check_iff (n : Nat) (a b : Term) : Term.check n a b = true ↔
    ∀ {α : Type} (s : UnitalRingSig α) [UnitalCommRing s] (f : Nat → α), a.eval s f = b.eval s f :=
  ⟨fun h _ s _ f => generic_point s f h, fun h => by
    have agree : Term.agree a b small = true := by
      rw [Term.agree, Int.beq'_eq, Term.value_eq, Term.value_eq, h Int.sig]
    rw [Term.check, agree, withPoint_eq]
    exact decide_eq_true (h ..)⟩

end Equational.UnitalCommRing
