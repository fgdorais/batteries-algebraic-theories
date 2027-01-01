/-
Copyright © 2027 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Theories.Group
public import Batteries.Logic.Equiv
import all BatteriesEquational.Reflection.Group
public meta import BatteriesEquational.GenericPoint.Attr

/-! A generic point for groups: the vector `(0, 1)` in `ℤ × ℤ`, where the variable `i` acts as the
matrix `bⁱ a b⁻ⁱ`, for `a = [1 2; 0 1]` and `b = [1 0; 2 1]`.

These matrices generate a free group. The proof is ping-pong: a power of `bⁱ a b⁻ⁱ` moves everything
that is not near its axis, the line through `(1, 2 i)`, to near that axis. So each letter of a
reduced word moves the vector near a new axis, and away from `(0, 1)`. -/

namespace Equational.Group

local instance {V W : Type _} : CoeFun (V ≃ W) fun _ => V → W := ⟨Equiv.toFun⟩

/-- The group of permutations of a type. -/
@[reducible] def permSig (V : Type _) : GroupSig (V ≃ V) where
  op f g := g.trans f
  inv f := f.symm
  id := Equiv.refl V

instance (V : Type _) : Group (permSig V) where
  op_assoc _ _ _ := rfl
  op_right_id _ := rfl
  op_right_inv f := Equiv.ext_toFun fun v => f.right_inv v

section PingPong
variable {α : Type _} {xs : List α} {V : Type _}

/-- The ping-pong lemma, for reduced words. `good i e v` says that `v` is where the letter `i`
(its inverse if `e` is false) sends things. Then every reduced word except the identity sends the
start `v` to a good place. -/
theorem pingPong (f : Index xs → V ≃ V) (v : V) (good : Index xs → Bool → V → Prop)
    (pos_start : ∀ i, good i true (f i v))
    (neg_start : ∀ i, good i false ((f i).symm v))
    (pos_same : ∀ i v, good i true v → good i true (f i v))
    (neg_same : ∀ i v, good i false v → good i false ((f i).symm v))
    (pos_ne : ∀ i j e v, i ≠ j → good j e v → good i true (f i v))
    (neg_ne : ∀ i j e v, i ≠ j → good j e v → good i false ((f i).symm v)) :
    ∀ w : Word xs, w.isReduced → w ≠ Word.id →
      ∃ i e, good i e (Word.evalAt (permSig V) f w v) := by
  suffices h : ∀ w : Word xs, w.isReduced → match w with
      | .id => True
      | .pos i _ => good i true (Word.evalAt (permSig V) f w v)
      | .neg i _ => good i false (Word.evalAt (permSig V) f w v) by
    intro w hw hne
    have := h w hw
    match w with
    | .id => exact absurd rfl hne
    | .pos i _ => exact ⟨i, true, this⟩
    | .neg i _ => exact ⟨i, false, this⟩
  intro w hw
  induction w with
  | id => trivial
  | pos i w ih =>
    rw [Word.evalAt_pos]
    match w with
    | .id => exact pos_start i
    | .pos j w =>
      have h := ih (by simpa [Word.isReduced] using hw)
      by_cases hij : i = j
      · subst hij; exact pos_same _ _ h
      · exact pos_ne _ _ _ _ hij h
    | .neg j w =>
      simp only [Word.isReduced, Bool.and_eq_true, decide_eq_true_eq] at hw
      have h := ih hw.2
      exact pos_ne _ _ _ _ hw.1 h
  | neg i w ih =>
    rw [Word.evalAt_neg]
    match w with
    | .id => exact neg_start i
    | .neg j w =>
      have h := ih (by simpa [Word.isReduced] using hw)
      by_cases hij : i = j
      · subst hij; exact neg_same _ _ h
      · exact neg_ne _ _ _ _ hij h
    | .pos j w =>
      simp only [Word.isReduced, Bool.and_eq_true, decide_eq_true_eq] at hw
      have h := ih hw.2
      exact neg_ne _ _ _ _ hw.1 h

/-- If only the identity fixes `v`, then elements that send `v` to the same place are equal. -/
theorem eq_of_agree (f : Index xs → V ≃ V) (v : V)
    (h : ∀ a : Expr xs, a.evalAt (permSig V) f v = v → a = Expr.id) {a b : Expr xs}
    (hab : a.evalAt (permSig V) f v = b.evalAt (permSig V) f v) : a = b := by
  have h1 : Expr.op (Expr.inv b) a = Expr.id := h _ <| by
    rw [Expr.evalAt_op, Expr.evalAt_inv]
    show (b.evalAt (permSig V) f).symm (a.evalAt (permSig V) f v) = v
    rw [hab]; exact (b.evalAt (permSig V) f).left_inv v
  have h2 : Expr.op (Expr.inv b) b = Expr.id := op_left_inv (Expr.sig xs).op b
  exact op_left_cancel (Expr.sig xs).op (Expr.inv b) (h1.trans h2.symm)

end PingPong

/-- The number of a position. -/
def num : {xs : List α} → Index xs → Nat
| _::_, .head => 0
| _::_, .tail i => num i + 1

theorem num_inj : {xs : List α} → {i j : Index xs} → num i = num j → i = j
| _::_, .head, .head, _ => rfl
| _::_, .tail _, .tail _, h => congrArg _ (num_inj (Nat.succ.inj h))

/-- `bⁱ a b⁻ⁱ = [1-4i 2; -8i² 1+4i]`: add `2 (y - 2 i x)` times the vector `(1, 2 i)`. -/
def conj (i : Int) : Int × Int ≃ Int × Int where
  toFun v := (v.1 + 2 * (v.2 - 2 * i * v.1), v.2 + 4 * i * (v.2 - 2 * i * v.1))
  invFun v := (v.1 - 2 * (v.2 - 2 * i * v.1), v.2 - 4 * i * (v.2 - 2 * i * v.1))
  left_inv v := by ext <;> grind
  right_inv v := by ext <;> grind

/-- The action of a generator: `conj` of its number. -/
def conjGen {α} {xs : List α} (i : Index xs) : Int × Int ≃ Int × Int := conj (num i)

/-- `z = y - 2 i x` is small next to `x`, and the signs tell the letter from its inverse. -/
def Near (e : Bool) (x z : Int) : Prop :=
  if e then (0 < z ∧ z < x) ∨ (z < 0 ∧ x < z) else (0 < z ∧ x < -z) ∨ (z < 0 ∧ -z < x)

/-- The vector `v` is near the axis of `conj i`, on the side of the letter or of its inverse. -/
def Good (i : Int) (e : Bool) (v : Int × Int) : Prop := Near e v.1 (v.2 - 2 * i * v.1)

/-- From near one line to far from every other. -/
theorem far {i j : Int} {e : Bool} {v : Int × Int} (hij : i ≠ j) (h : Good j e v) :
    (v.1 < v.2 - 2 * i * v.1 ∧ -v.1 < v.2 - 2 * i * v.1) ∨
    (v.2 - 2 * i * v.1 < v.1 ∧ v.2 - 2 * i * v.1 < -v.1) := by
  obtain ⟨x, y⟩ := v
  simp only [Good, Near] at *
  have e1 : y - 2 * i * x = (y - 2 * j * x) + 2 * ((j - i) * x) := by grind
  rw [e1]
  generalize y - 2 * j * x = z at *
  have hx : (0 < x ∨ x < 0) ∧ -(x.natAbs : Int) < z ∧ z < x.natAbs := by split at h <;> lia
  have hk : ((j - i) * x).natAbs ≥ x.natAbs := by
    rw [Int.natAbs_mul]; exact Nat.le_mul_of_pos_left _ (by lia)
  generalize (j - i) * x = t at *
  lia

/-- Evaluation at the single point `(0, 1)` decides equality in the free group. -/
theorem generic {α} {xs : List α} {a b : Expr xs}
    (h : a.evalAt (permSig _) conjGen (0, 1) = b.evalAt (permSig _) conjGen (0, 1)) : a = b := by
  refine eq_of_agree conjGen (0, 1) ?_ h
  intro ⟨w, hw⟩ hfix
  apply Expr.eq
  show w = Word.id
  apply Classical.byContradiction
  intro hne
  have pos (i : Int) (e v) : Good i e (conj i v) =
      Near e (v.1 + 2 * (v.2 - 2 * i * v.1)) (v.2 - 2 * i * v.1) := by
    simp only [Good, conj]; congr 1; grind
  have neg (i : Int) (e v) : Good i e ((conj i).symm v) =
      Near e (v.1 - 2 * (v.2 - 2 * i * v.1)) (v.2 - 2 * i * v.1) := by
    simp only [Good, conj, Equiv.symm]; congr 1; grind
  have inj {i j : Index xs} (h : i ≠ j) : (num i : Int) ≠ num j :=
    fun e => h (num_inj (Int.ofNat.inj e))
  obtain ⟨i, e, hg⟩ := pingPong (conjGen (xs:=xs)) (0, 1) (fun i => Good (num i))
    (fun i => by rw [conjGen, pos]; simp [Near])
    (fun i => by rw [conjGen, neg]; simp [Near])
    (fun i v h => by rw [conjGen, pos]; simp only [Good, Near] at *; lia)
    (fun i v h => by rw [conjGen, neg]; simp only [Good, Near] at *; lia)
    (fun i j e v hij h => by
      rw [conjGen, pos]; have := far (inj hij) h; simp only [Near]; lia)
    (fun i j e v hij h => by
      rw [conjGen, neg]; have := far (inj hij) h; simp only [Near]; lia)
    w hw hne
  have hf : Word.evalAt (permSig _) conjGen w (0, 1) = (0, 1) := hfix
  rw [hf] at hg
  cases e <;> simp [Good, Near] at hg

/-- Terms in the language of groups, with numbered variables. -/
public inductive Term
/-- A variable. -/
| var (i : Nat)
/-- The identity. -/
| id
/-- A product. -/
| op (a b : Term)
/-- An inverse. -/
| inv (a : Term)

namespace Term

/-- The value of a term in a group, with any values for the variables. -/
@[expose] public def eval {α : Type _} (s : GroupSig α) (f : Nat → α) : Term → α
| var i => f i
| id => s.id
| op a b => s.op (a.eval s f) (b.eval s f)
| inv a => s.inv (a.eval s f)

/-- Move the vector `(x, y)` by a term (`true`) or by its inverse (`false`), then go on with `k`.
This takes one step for each letter, in a form that the kernel reduces fast. -/
@[expose] public noncomputable def act (a : Term) : Bool → Int → Int → (Int → Int → Bool) → Bool :=
  a.rec
    (fun i e x y k =>
      e.rec (k (x - 2 * (y - 2 * i * x)) (y - 4 * i * (y - 2 * i * x)))
        (k (x + 2 * (y - 2 * i * x)) (y + 4 * i * (y - 2 * i * x))))
    (fun _ x y k => k x y)
    (fun _ _ a b e x y k =>
      e.rec (a false x y fun x y => b false x y k) (b true x y fun x y => a true x y k))
    (fun _ a e => a (e.rec true false))

/-- Whether `a` and `b` move the vector `(0, 1)` to the same place. -/
@[expose] public noncomputable def check (a b : Term) : Bool :=
  a.act true 0 1 fun x y => b.act true 0 1 fun x' y' => (Int.beq' x x').rec false (Int.beq' y y')

/-- The permutation of `ℤ × ℤ` given by a term. -/
def perm (a : Term) : Int × Int ≃ Int × Int := a.eval (permSig _) fun i => conj i

theorem act_eq (a : Term) (e x y k) :
    a.act e x y k = (let v := (if e then a.perm else a.perm.symm) (x, y); k v.1 v.2) := by
  induction a generalizing e x y k with
  | var i => cases e <;> rfl
  | id => cases e <;> rfl
  | op a b iha ihb =>
    cases e
    · show a.act false x y (fun x y => b.act false x y k) = _
      rw [iha]; exact ihb false _ _ k
    · show b.act true x y (fun x y => a.act true x y k) = _
      rw [ihb]; exact iha true _ _ k
  | inv a ih =>
    cases e
    · exact ih true x y k
    · exact ih false x y k

theorem check_iff_perm (a b : Term) : check a b = true ↔ a.perm (0, 1) = b.perm (0, 1) := by
  rw [check, act_eq]
  simp only [act_eq, Prod.ext_iff, ↓reduceIte]
  rw [← Int.beq'_eq, ← Int.beq'_eq]
  generalize Int.beq' (a.perm (0, 1)).1 _ = p, Int.beq' (a.perm (0, 1)).2 _ = q
  cases p <;> simp

/-- A bound for the numbers of the variables. -/
def bound : Term → Nat
| var i => i + 1
| id => 0
| op a b => max a.bound b.bound
| inv a => a.bound

/-- The generator with the given number, or the identity if there is none. -/
def gen : (xs : List α) → Nat → Expr xs
| [], _ => Expr.id
| _::_, 0 => Expr.var .head
| _::xs, i+1 => Expr.lift _ (gen xs i)

theorem evalAt_gen {β} (s : GroupSig β) [Group s] (f : Nat → β) :
    {xs : List α} → {i : Nat} → i < xs.length → (gen xs i).evalAt s (fun i => f (num i)) = f i
| _::_, 0, _ => Expr.evalAt_var s _ _
| _::_, _+1, h => (Expr.evalAt_lift s _ _).trans
  (evalAt_gen s (fun i => f (i + 1)) (Nat.lt_of_succ_lt_succ h))

/-- The normal form of a term. -/
def normal (xs : List α) (a : Term) : Expr xs := a.eval (Expr.sig xs) (gen xs)

theorem evalAt_normal {xs : List α} {β} (s : GroupSig β) [Group s] (f : Nat → β) (a : Term)
    (h : a.bound ≤ xs.length) : (a.normal xs).evalAt s (fun i => f (num i)) = a.eval s f := by
  induction a with
  | var i => exact evalAt_gen s f h
  | id => exact Expr.evalAt_id s _
  | op a b iha ihb =>
    rw [eval, ← iha (Nat.le_trans (Nat.le_max_left ..) h),
      ← ihb (Nat.le_trans (Nat.le_max_right ..) h)]
    exact Expr.evalAt_op s _ _ _
  | inv a ih => rw [eval, ← ih h]; exact Expr.evalAt_inv s _ _

end Term

/-- If both sides of an equation move the vector `(0, 1)` to the same place, then it holds in every
group. -/
@[generic_point] public theorem generic_point {α : Type _} (s : GroupSig α) [Group s] (f : Nat → α)
    {a b : Term} (h : Term.check a b = true) : a.eval s f = b.eval s f := by
  rw [Term.check_iff_perm] at h
  have hl : max a.bound b.bound ≤ (List.replicate (max a.bound b.bound) ()).length := by simp
  generalize List.replicate (max a.bound b.bound) () = xs at hl
  have ha := Nat.le_trans (Nat.le_max_left ..) hl
  have hb := Nat.le_trans (Nat.le_max_right ..) hl
  rw [← Term.evalAt_normal (xs:=xs) s f a ha, ← Term.evalAt_normal (xs:=xs) s f b hb]
  refine congrArg _ (generic ?_)
  rw [Term.perm, Term.perm, ← Term.evalAt_normal _ _ a ha, ← Term.evalAt_normal _ _ b hb] at h
  exact h

/-- The generic point decides which equations are laws of groups. -/
public theorem check_iff (a b : Term) : Term.check a b = true ↔
    ∀ {α : Type} (s : GroupSig α) [Group s] (f : Nat → α), a.eval s f = b.eval s f :=
  ⟨fun h _ s _ f => generic_point s f h, fun h => by
    rw [Term.check_iff_perm, Term.perm, h (permSig _)]; rfl⟩

end Equational.Group
