/-
Copyright © 2027 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import BatteriesEquational.GenericPoint.Attr
public import BatteriesEquational.GenericPoint.Mixed
public import BatteriesEquational.Instances
import all BatteriesEquational.Reflection.Polynomial

/-! Generic points for unital commutative rigs. An equation between two terms is a law if it holds
at one point of `ℕ`, as long as the value of each variable is larger than the values of both sides
with that variable and the later ones set to `1`.

To see why, write both sides as polynomials in the last variable, with coefficients in the others.
The values of the coefficients are then smaller than the value of the last variable, so they are
digits in that base, and digits are unique. So the coefficients have the same values, and by
induction, they are equal by law.

Some variables can also stay symbols. Then the two sides are polynomials in the symbols, and if they
are equal, they remain equal when the symbols get the values that would have been chosen next. -/

namespace Equational.UnitalCommRig

/-- Terms in the language of unital rigs, with numbered variables. -/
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

namespace Term

/-- The value of a term in a rig, with any values for the variables. -/
@[expose] public def eval {α : Type _} (s : UnitalRigSig α) (f : Nat → α) : Term → α
| var i => f i
| zero => s.zero
| one => s.one
| add a b => s.add (a.eval s f) (b.eval s f)
| mul a b => s.mul (a.eval s f) (b.eval s f)

/-- All variables have numbers below `n`. -/
@[expose] public def Below (n : Nat) : Term → Prop
| var i => i < n
| zero => True
| one => True
| add a b => a.Below n ∧ b.Below n
| mul a b => a.Below n ∧ b.Below n

/-- One more than the largest number of a variable, or `0` if there are none. -/
@[expose] public noncomputable def bound (a : Term) : Nat :=
  a.rec (fun i => Nat.succ i) 0 0 (fun _ _ m n => Nat.max m n) (fun _ _ m n => Nat.max m n)

/-- The value of a term in the natural numbers, in a form that the kernel reduces fast. -/
@[expose] public noncomputable def value (g : Nat → Nat) (a : Term) : Nat :=
  a.rec g 0 1 (fun _ _ m n => Nat.add m n) (fun _ _ m n => Nat.mul m n)

public theorem value_eq (g : Nat → Nat) (a : Term) : a.value g = a.eval Nat.sig g := by
  induction a with
  | var | zero | one => rfl
  | add a b iha ihb => show Nat.add (a.value g) (b.value g) = _; rw [iha, ihb]; rfl
  | mul a b iha ihb => show Nat.mul (a.value g) (b.value g) = _; rw [iha, ihb]; rfl

public theorem Below.mono {m n : Nat} (h : m ≤ n) : {a : Term} → a.Below m → a.Below n
| var _, ha => Nat.lt_of_lt_of_le ha h
| zero, _ => trivial
| one, _ => trivial
| add _ _, ⟨ha, hb⟩ => ⟨ha.mono h, hb.mono h⟩
| mul _ _, ⟨ha, hb⟩ => ⟨ha.mono h, hb.mono h⟩

public theorem below_bound : {a : Term} → a.Below a.bound
| var i => Nat.lt_succ_self i
| zero => trivial
| one => trivial
| add _ _ => ⟨below_bound.mono (Nat.le_max_left ..), below_bound.mono (Nat.le_max_right ..)⟩
| mul _ _ => ⟨below_bound.mono (Nat.le_max_left ..), below_bound.mono (Nat.le_max_right ..)⟩

theorem eval_congr {α} (s : UnitalRigSig α) {f g : Nat → α} {n : Nat} (h : ∀ i < n, f i = g i) :
    {a : Term} → a.Below n → a.eval s f = a.eval s g
| var _, ha => h _ ha
| zero, _ => rfl
| one, _ => rfl
| add _ _, ⟨ha, hb⟩ => by rw [eval, eval, eval_congr s h ha, eval_congr s h hb]
| mul _ _, ⟨ha, hb⟩ => by rw [eval, eval, eval_congr s h ha, eval_congr s h hb]

section Closed
variable {α : Type _} (s : UnitalRigSig α)

/-- The multiples of one. -/
def ofNat : Nat → α
| 0 => s.zero
| n+1 => s.add (ofNat n) s.one

theorem ofNat_add [UnitalCommRig s] (m n : Nat) :
    ofNat s (m + n) = s.add (ofNat s m) (ofNat s n) := by
  induction n with
  | zero => exact (op_right_id s.add _).symm
  | succ n ih => rw [← Nat.add_assoc, ofNat, ih, op_assoc s.add, ofNat]

theorem ofNat_mul [UnitalCommRig s] (m n : Nat) :
    ofNat s (m * n) = s.mul (ofNat s m) (ofNat s n) := by
  induction n with
  | zero => exact (op_right_nil s.mul _).symm
  | succ n ih =>
    rw [Nat.mul_succ, ofNat_add, ih, ofNat, op_left_distrib s.mul, op_right_id s.mul]

/-- A term without variables is a multiple of one. -/
theorem eval_closed [UnitalCommRig s] (f : Nat → α) (g : Nat → Nat) :
    {a : Term} → a.Below 0 → a.eval s f = ofNat s (a.eval Nat.sig g)
| zero, _ => rfl
| one, _ => (op_left_id s.add _).symm
| add _ _, ⟨ha, hb⟩ => by
  rw [eval, eval_closed f g ha, eval_closed f g hb, ← ofNat_add]; rfl
| mul _ _, ⟨ha, hb⟩ => by
  rw [eval, eval_closed f g ha, eval_closed f g hb, ← ofNat_mul]; rfl

end Closed

section Polynomial
variable {α : Type _} (s : UnitalRigSig α) (f : Nat → α) (x : α)

/-- The value at `x` of a polynomial whose coefficients are terms. -/
def evalPoly : List Term → α
| [] => s.zero
| a :: p => s.add (a.eval s f) (s.mul x (evalPoly p))

/-- The sum of two polynomials. -/
def addPoly : List Term → List Term → List Term
| [], q => q
| p, [] => p
| a :: p, b :: q => add a b :: addPoly p q

/-- The product of two polynomials. -/
def mulPoly : List Term → List Term → List Term
| [], _ => []
| a :: p, q => addPoly (q.map (mul a)) (zero :: mulPoly p q)

/-- A term as a polynomial in the variable `n`. -/
def toPoly (n : Nat) : Term → List Term
| var i => if i = n then [zero, one] else [var i]
| zero => []
| one => [one]
| add a b => addPoly (a.toPoly n) (b.toPoly n)
| mul a b => mulPoly (a.toPoly n) (b.toPoly n)

theorem evalPoly_addPoly [UnitalCommRig s] (p q : List Term) :
    evalPoly s f x (addPoly p q) = s.add (evalPoly s f x p) (evalPoly s f x q) := by
  fun_induction addPoly p q with
  | case1 q => exact (op_left_id s.add _).symm
  | case2 p => exact (op_right_id s.add _).symm
  | case3 a p b q ih =>
    simp only [evalPoly, eval]
    rw [ih, op_left_distrib s.mul]
    generalize a.eval s f = a, b.eval s f = b, s.mul x (evalPoly s f x p) = p,
      s.mul x (evalPoly s f x q) = q
    rw [op_assoc s.add, op_assoc s.add, ← op_assoc s.add b, op_comm s.add b p, op_assoc s.add]

theorem evalPoly_map_mul [UnitalCommRig s] (a : Term) (p : List Term) :
    evalPoly s f x (p.map (mul a)) = s.mul (a.eval s f) (evalPoly s f x p) := by
  induction p with
  | nil => exact (op_right_nil s.mul _).symm
  | cons b p ih =>
    simp only [List.map, evalPoly, eval]
    rw [ih, op_left_distrib s.mul, ← op_assoc s.mul x, op_comm s.mul x, op_assoc s.mul]

theorem evalPoly_mulPoly [UnitalCommRig s] (p q : List Term) :
    evalPoly s f x (mulPoly p q) = s.mul (evalPoly s f x p) (evalPoly s f x q) := by
  induction p with
  | nil => exact (op_left_nil s.mul _).symm
  | cons a p ih =>
    simp only [mulPoly, evalPoly_addPoly, evalPoly_map_mul, evalPoly, eval]
    rw [ih, op_left_id s.add, op_right_distrib s.mul, op_assoc s.mul]

theorem evalPoly_toPoly [UnitalCommRig s] (n : Nat) (a : Term) :
    evalPoly s f (f n) (a.toPoly n) = a.eval s f := by
  induction a with
  | var i =>
    by_cases h : i = n
    · simp only [toPoly, h, ↓reduceIte, evalPoly, eval]
      rw [op_right_nil s.mul, op_right_id s.add, op_left_id s.add, op_right_id s.mul]
    · simp only [toPoly, h, ↓reduceIte, evalPoly, eval]
      rw [op_right_nil s.mul, op_right_id s.add]
  | zero => rfl
  | one => simp only [toPoly, evalPoly, eval]; rw [op_right_nil s.mul, op_right_id s.add]
  | add a b iha ihb => rw [toPoly, evalPoly_addPoly, iha, ihb, eval]
  | mul a b iha ihb => rw [toPoly, evalPoly_mulPoly, iha, ihb, eval]

theorem below_addPoly {n : Nat} {p q : List Term} (hp : ∀ a ∈ p, a.Below n)
    (hq : ∀ a ∈ q, a.Below n) : ∀ a ∈ addPoly p q, a.Below n := by
  fun_induction addPoly p q with
  | case1 q => exact hq
  | case2 p => exact hp
  | case3 a p b q ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at *
    exact ⟨⟨hp.1, hq.1⟩, ih hp.2 hq.2⟩

theorem below_mulPoly {n : Nat} {p q : List Term} (hp : ∀ a ∈ p, a.Below n)
    (hq : ∀ a ∈ q, a.Below n) : ∀ a ∈ mulPoly p q, a.Below n := by
  induction p with
  | nil => nofun
  | cons a p ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hp
    apply below_addPoly
    · simp only [List.mem_map]
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨hp.1, hq b hb⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨trivial, ih hp.2⟩

theorem below_toPoly {n : Nat} : {a : Term} → a.Below (n + 1) → ∀ b ∈ a.toPoly n, b.Below n
| var i, h => by
  by_cases hi : i = n
  · simp [toPoly, hi, Below]
  · have h : i < n + 1 := h
    simp only [toPoly, hi, ↓reduceIte, List.mem_singleton, forall_eq, Below]; lia
| zero, _ => nofun
| one, _ => by simp [toPoly, Below]
| add _ _, ⟨ha, hb⟩ => below_addPoly (below_toPoly ha) (below_toPoly hb)
| mul _ _, ⟨ha, hb⟩ => below_mulPoly (below_toPoly ha) (below_toPoly hb)

/-- Polynomials with equal coefficients have equal values. -/
theorem evalPoly_congr [UnitalCommRig s] {p q : List Term}
    (h : ∀ i, (p.getD i zero).eval s f = (q.getD i zero).eval s f) :
    evalPoly s f x p = evalPoly s f x q := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons b q ih =>
      have h0 : s.zero = b.eval s f := h 0
      have h1 : evalPoly s f x [] = evalPoly s f x q := ih fun i => h (i + 1)
      simp only [evalPoly] at *
      rw [← h0, ← h1, op_right_nil s.mul, op_right_id s.add]
  | cons a p ih =>
    cases q with
    | nil =>
      have h0 : a.eval s f = s.zero := h 0
      have h1 : evalPoly s f x p = evalPoly s f x [] := ih fun i => h (i + 1)
      simp only [evalPoly] at *
      rw [h0, h1, op_right_nil s.mul, op_right_id s.add]
    | cons b q =>
      have h0 : a.eval s f = b.eval s f := h 0
      rw [evalPoly, evalPoly, h0, ih fun i => h (i + 1)]

end Polynomial

section Digits
variable (g : Nat → Nat)

/-- A coefficient is at most the value of the polynomial at `1`. -/
theorem coeff_le {p : List Term} (i : Nat) :
    (p.getD i zero).eval Nat.sig g ≤ evalPoly Nat.sig g 1 p := by
  induction p generalizing i with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    have h : evalPoly Nat.sig g 1 (a :: p) = a.eval Nat.sig g + 1 * evalPoly Nat.sig g 1 p := rfl
    rw [h]
    cases i with
    | zero => exact Nat.le_add_right ..
    | succ i => have := ih i; simp only [List.getD_cons_succ]; lia

/-- Digits are unique. -/
theorem coeff_eq {x : Nat} {p q : List Term}
    (hp : ∀ i, (p.getD i zero).eval Nat.sig g < x) (hq : ∀ i, (q.getD i zero).eval Nat.sig g < x)
    (h : evalPoly Nat.sig g x p = evalPoly Nat.sig g x q) (i : Nat) :
    (p.getD i zero).eval Nat.sig g = (q.getD i zero).eval Nat.sig g := by
  have cons (a p) : evalPoly Nat.sig g x (a :: p) = a.eval Nat.sig g + x * evalPoly Nat.sig g x p :=
    rfl
  have key {a b m n : Nat} (ha : a < x) (hb : b < x) (h : a + x * m = b + x * n) :
      a = b ∧ m = n := by
    have h1 : a = b := by
      have := congrArg (· % x) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt, ha, hb] using this
    exact ⟨h1, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt ha) (by lia)⟩
  induction i generalizing p q with
  | zero =>
    match p, q with
    | [], [] => rfl
    | [], b :: q => exact (key (a:=0) (m:=0) (hp 0) (hq 0) (h.trans (cons b q))).1
    | a :: p, [] => exact (key (hp 0) (hq 0) ((cons a p).symm.trans h : _ = 0 + x * 0)).1
    | a :: p, b :: q => exact (key (hp 0) (hq 0) ((cons a p).symm.trans (h.trans (cons b q)))).1
  | succ i ih =>
    match p, q with
    | [], [] => rfl
    | [], b :: q =>
      exact ih (p:=[]) hp (fun i => hq (i+1))
        (key (hp 0) (hq 0) (h.trans (cons b q) : 0 + x * 0 = _)).2
    | a :: p, [] =>
      exact ih (q:=[]) (fun i => hp (i+1)) hq
        (key (hp 0) (hq 0) ((cons a p).symm.trans h : _ = 0 + x * 0)).2
    | a :: p, b :: q =>
      exact ih (fun i => hp (i+1)) (fun i => hq (i+1))
        (key (hp 0) (hq 0) ((cons a p).symm.trans (h.trans (cons b q)))).2

end Digits

/-- The point `g` is generic for the first `n` variables of `a`: the value of each one is larger
than the value of `a` with that variable and the later ones set to `1`. -/
@[expose] public def Generic (g : Nat → Nat) (n : Nat) (a : Term) : Prop :=
  ∀ k < n, a.eval Nat.sig (first g k) < g k

/-- Terms that have the same value at a generic point are equal in every rig. -/
public theorem eq_of_generic {n : Nat} {g : Nat → Nat} {a b : Term} (ha : a.Below n)
    (hb : b.Below n) (ga : a.Generic g n) (gb : b.Generic g n)
    (h : a.eval Nat.sig g = b.eval Nat.sig g) {α : Type _} (s : UnitalRigSig α) [UnitalCommRig s]
    (f : Nat → α) : a.eval s f = b.eval s f := by
  induction n generalizing a b with
  | zero => rw [eval_closed s f g ha, eval_closed s f g hb, h]
  | succ n ih =>
    have le {c : Term} {i k : Nat} (hk : k ≤ n) :
        ((c.toPoly n).getD i zero).eval Nat.sig (first g k) ≤ c.eval Nat.sig (first g k) := by
      have := coeff_le (first g k) (p:=c.toPoly n) i
      rwa [← first_self (g:=g) hk, evalPoly_toPoly] at this
    have below {c : Term} (hc : c.Below (n + 1)) (i : Nat) :
        ((c.toPoly n).getD i zero).Below n := by
      rw [List.getD_eq_getElem?_getD]
      cases hi : (c.toPoly n)[i]? with
      | none => trivial
      | some d => exact below_toPoly hc d (List.mem_of_getElem? hi)
    have lt {c : Term} (hc : c.Below (n + 1)) (gc : c.Generic g (n + 1)) (i : Nat) :
        ((c.toPoly n).getD i zero).eval Nat.sig g < g n := by
      rw [eval_congr Nat.sig (fun i hi => (first_lt hi).symm) (below hc i)]
      exact Nat.lt_of_le_of_lt (le (Nat.le_refl n)) (gc n (Nat.lt_succ_self n))
    rw [← evalPoly_toPoly s f n a, ← evalPoly_toPoly s f n b]
    apply evalPoly_congr
    intro i
    refine ih (below ha i) (below hb i) ?_ ?_ ?_
    · exact fun k hk => Nat.lt_of_le_of_lt (le (Nat.le_of_lt hk)) (ga k (Nat.lt_succ_of_lt hk))
    · exact fun k hk => Nat.lt_of_le_of_lt (le (Nat.le_of_lt hk)) (gb k (Nat.lt_succ_of_lt hk))
    · apply coeff_eq g (lt ha ga) (lt hb gb)
      rw [evalPoly_toPoly, evalPoly_toPoly, h]

/-- Whether `a` and `b` have the same value at the point `g`. -/
@[expose] public noncomputable def agree (a b : Term) (g : Nat → Nat) : Bool :=
  Nat.beq (a.value g) (b.value g)

/-- Whether `a` and `b` have the same value at a point that is generic for both, where the first `n`
coordinates are numbers and the others are symbols. The values there can be very large, so `check`
tries the point `small` first. Most equations that are not laws already fail there. -/
@[expose] public noncomputable def check (n : Nat) (a b : Term) : Bool :=
  (agree a b small).rec false <|
    withPoint n (fun g => Nat.add (a.value g) (b.value g)) fun g =>
      let p := Internal.mixed Nat.sig id n (Nat.sub (Nat.max a.bound b.bound) n) g
      decide (a.eval (Internal.MPoly.sig ..) p = b.eval (Internal.MPoly.sig ..) p)

/-- Homomorphisms preserve the values of terms. -/
public theorem hom_eval {α β : Type _} (s : UnitalRigSig α) (t : UnitalRigSig β) (h : α → β)
    [hh : UnitalRigHom s t h] (f : Nat → α) (a : Term) :
    h (a.eval s f) = a.eval t fun i => h (f i) := by
  induction a with
  | var => rfl
  | zero => exact hh.zero_hom
  | one => exact hh.one_hom
  | add a b iha ihb => exact (hh.add_hom ..).trans (by rw [iha, ihb]; rfl)
  | mul a b iha ihb => exact (hh.mul_hom ..).trans (by rw [iha, ihb]; rfl)

/-- If the check succeeds, then the two sides have the same value at a point of `ℕ` that is generic
for both: the symbols become the numbers that would have been chosen next. -/
theorem of_check {n : Nat} {a b : Term} (h : check n a b = true) :
    ∃ m, a.bound ≤ m ∧ b.bound ≤ m ∧
      a.eval Nat.sig (point (fun g => Nat.add (a.value g) (b.value g)) m) =
        b.eval Nat.sig (point (fun g => Nat.add (a.value g) (b.value g)) m) := by
  rw [check] at h
  cases hq : agree a b small <;> rw [hq] at h
  · contradiction
  · replace h := of_decide_eq_true ((withPoint_eq ..).symm.trans h)
    have hm : max a.bound b.bound ≤ n + Nat.sub (Nat.max a.bound b.bound) n := by
      show _ ≤ n + (max _ _ - n)
      lia
    refine ⟨n + Nat.sub (Nat.max a.bound b.bound) n, Nat.le_trans (Nat.le_max_left ..) hm,
      Nat.le_trans (Nat.le_max_right ..) hm, ?_⟩
    have ⟨e, he, hv⟩ := Internal.exists_hom_mixed Nat.sig (c := id) rfl
      (fun g => Nat.add (a.value g) (b.value g)) n (Nat.sub (Nat.max a.bound b.bound) n)
    have h := congrArg e h
    rwa [hom_eval _ Nat.sig e, hom_eval _ Nat.sig e, funext hv] at h

end Term

/-- If both sides of an equation have the same value at a generic point, then it holds in every
unital commutative rig. Any number `n` of coordinates can be numbers. -/
@[generic_point] public theorem generic_point {α : Type _} (s : UnitalRigSig α) [UnitalCommRig s]
    (f : Nat → α) {n : Nat} {a b : Term} (h : Term.check n a b = true) :
    a.eval s f = b.eval s f := by
  have ⟨m, ha, hb, h⟩ := Term.of_check h
  refine Term.eq_of_generic (Term.below_bound.mono ha) (Term.below_bound.mono hb) ?_ ?_ h s f <;>
  · intro k hk
    rw [first_point (Nat.le_of_lt hk), point_self hk, Term.value_eq, Term.value_eq, Nat.add_eq]
    lia

/-- The check decides which equations are laws of unital commutative rigs, for any number of
coordinates that are numbers. Without numbers, it compares normal forms. -/
public theorem check_iff (n : Nat) (a b : Term) : Term.check n a b = true ↔
    ∀ {α : Type} (s : UnitalRigSig α) [UnitalCommRig s] (f : Nat → α), a.eval s f = b.eval s f :=
  ⟨fun h _ s _ f => generic_point s f h, fun h => by
    have agree : Term.agree a b small = true := by
      rw [Term.agree, Nat.beq_eq, Term.value_eq, Term.value_eq, h Nat.sig]
    rw [Term.check, agree, withPoint_eq]
    exact decide_eq_true (h ..)⟩

end Equational.UnitalCommRig
