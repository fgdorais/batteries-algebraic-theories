/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Morphisms
public import BatteriesEquational.Reflection.Index
public import BatteriesEquational.Theories.UnitalRig

/-! Polynomials over a unital commutative rig, in nested Horner form.

This module is internal: it only serves to construct free unital commutative rigs and rings. The
definitions that normal forms are computed with are public, because `reflect` could not compute with
them in other modules otherwise. Everything else is private, and modules of this library get it with
`import all`. Use the `Expr` types
instead. -/

namespace Equational

namespace UnitalRigHom
variable {R : Type _} {S : Type _} {T : Type _} (s : UnitalRigSig R) (t : UnitalRigSig S) (u : UnitalRigSig T)

theorem add (f : R → S) [h : UnitalRigHom s t f] (a b : R) : f (s.add a b) = t.add (f a) (f b) := h.add_hom a b
theorem mul (f : R → S) [h : UnitalRigHom s t f] (a b : R) : f (s.mul a b) = t.mul (f a) (f b) := h.mul_hom a b
theorem zero (f : R → S) [h : UnitalRigHom s t f] : f s.zero = t.zero := h.zero_hom
theorem one (f : R → S) [h : UnitalRigHom s t f] : f s.one = t.one := h.one_hom

theorem comp (g : S → T) (f : R → S) [hg : UnitalRigHom t u g] [hf : UnitalRigHom s t f] : UnitalRigHom s u (fun a => g (f a)) where
  add_hom a b := by rw [add s t f, add t u g]
  mul_hom a b := by rw [mul s t f, mul t u g]
  zero_hom := by rw [zero s t f, zero t u g]
  one_hom := (congrArg g (one s t f)).trans (one t u g)

end UnitalRigHom

namespace Internal

/-- Coefficients from the constant term up. -/
public inductive Raw (R : Type _)
/-- The zero polynomial. -/
| zero : Raw R
/-- `a + X * p` -/
| cons (a : R) (p : Raw R) : Raw R
deriving @[expose] DecidableEq

namespace Raw
variable {R : Type _} (s : UnitalRigSig R)

/-- The leading coefficient is not zero. -/
@[expose] public def Red : Raw R → Prop
| zero => True
| cons a p => Red p ∧ (p = zero → a ≠ s.zero)

theorem Red.tail {s : UnitalRigSig R} {a : R} {p : Raw R} (h : Red s (cons a p)) : Red s p := h.1

section Defs
variable [DecidableEq R]

/-- `a + X * p`, in normal form if `p` is. -/
@[expose] public def scons (a : R) : Raw R → Raw R
| zero => if a = s.zero then zero else cons a zero
| cons b p => cons a (cons b p)

/-- Addition. -/
@[expose] public def add : Raw R → Raw R → Raw R
| zero, q => q
| p, zero => p
| cons a p, cons b q => scons s (s.add a b) (add p q)

/-- Apply a function to the coefficients. -/
@[expose] public def map (f : R → R) : Raw R → Raw R
| zero => zero
| cons a p => scons s (f a) (map f p)

/-- Multiplication. -/
@[expose] public def mul : Raw R → Raw R → Raw R
| zero, _ => zero
| cons a p, q => add s (map s (s.mul a) q) (scons s s.zero (mul p q))

end Defs

section Lemmas
variable {s} [DecidableEq R]

theorem red_scons (a : R) : ∀ {p : Raw R}, Red s p → Red s (scons s a p)
| zero, _ => by
  by_cases h : a = s.zero
  · rw [scons, ite_eq_left h]; trivial
  · rw [scons, ite_eq_right h]; exact ⟨trivial, fun _ => h⟩
| cons _ _, h => ⟨h, nofun⟩

theorem scons_eq {a : R} : ∀ {p : Raw R}, Red s (cons a p) → scons s a p = cons a p
| zero, h => ite_eq_right (h.2 rfl)
| cons _ _, _ => rfl

theorem red_add : ∀ {p q : Raw R}, Red s p → Red s q → Red s (add s p q)
| zero, _, _, h => by unfold add; exact h
| cons _ _, zero, h, _ => h
| cons _ _, cons _ _, h, k => red_scons _ (red_add h.tail k.tail)

theorem red_map (f : R → R) : ∀ (p : Raw R), Red s (map s f p)
| zero => trivial
| cons _ p => red_scons _ (red_map f p)

theorem red_mul : ∀ (p q : Raw R), Red s (mul s p q)
| zero, _ => trivial
| cons _ p, q => red_add (red_map _ q) (red_scons _ (red_mul p q))

theorem scons_zero_zero : scons s s.zero zero = zero := ite_eq_left rfl

theorem add_zero : ∀ (p : Raw R), add s p zero = p
| zero => rfl
| cons _ _ => rfl

theorem add_scons [UnitalCommRig s] (a b : R) : ∀ (p q : Raw R), add s (scons s a p) (scons s b q) = scons s (s.add a b) (add s p q)
| cons _ _, cons _ _ => rfl
| zero, cons c q => by
  by_cases h : a = s.zero
  · subst h; rw [scons_zero_zero, op_left_id s.add]; rfl
  · simp only [scons, ite_eq_right h, add]
| cons c p, zero => by
  by_cases h : b = s.zero
  · subst h; rw [scons_zero_zero, op_right_id s.add]; rfl
  · simp only [scons, ite_eq_right h, add]
| zero, zero => by
  by_cases h : a = s.zero
  · subst h; rw [scons_zero_zero, op_left_id s.add]; rfl
  · by_cases k : b = s.zero
    · subst k; rw [scons_zero_zero, op_right_id s.add, add_zero, add_zero]
    · simp only [scons, ite_eq_right h, ite_eq_right k, add]

theorem map_scons {f : R → R} (h : f s.zero = s.zero) (a : R) : ∀ (p : Raw R), map s f (scons s a p) = scons s (f a) (map s f p)
| cons _ _ => rfl
| zero => by
  by_cases k : a = s.zero
  · subst k; rw [scons_zero_zero, h]; exact scons_zero_zero.symm
  · simp only [scons, ite_eq_right k, map]

theorem map_zero_mul [UnitalCommRig s] : ∀ (p : Raw R), map s (s.mul s.zero) p = zero
| zero => rfl
| cons a p => by rw [map, map_zero_mul p, op_left_nil s.mul, scons_zero_zero]

theorem mul_scons [UnitalCommRig s] (a : R) (q : Raw R) : ∀ (p : Raw R), mul s (scons s a p) q = add s (map s (s.mul a) q) (scons s s.zero (mul s p q))
| cons _ _ => rfl
| zero => by
  by_cases h : a = s.zero
  · subst h; rw [scons_zero_zero, mul, scons_zero_zero, add_zero, map_zero_mul]
  · simp only [scons, ite_eq_right h, mul]

theorem scons_inj {a b : R} : ∀ {p q : Raw R}, scons s a p = scons s b q → a = b ∧ p = q
| cons _ _, cons _ _, h => cons.inj h
| zero, zero, h => by
  by_cases ha : a = s.zero <;> by_cases hb : b = s.zero <;> simp only [scons, ha, hb, ite_true, ite_false] at h
  · exact ⟨ha.trans hb.symm, rfl⟩
  · cases h
  · cases h
  · exact cons.inj h
| zero, cons _ _, h => by by_cases ha : a = s.zero <;> simp only [scons, ha, ite_true, ite_false] at h <;> cases h
| cons _ _, zero, h => by by_cases hb : b = s.zero <;> simp only [scons, hb, ite_true, ite_false] at h <;> cases h

end Lemmas
end Raw

/-- Polynomials in one variable. -/
public structure Poly {R : Type _} (s : UnitalRigSig R) where
  /-- The coefficients. -/
  raw : Raw R
  /-- They are in normal form. -/
  red : Raw.Red s raw

namespace Poly
variable {R : Type _} {s : UnitalRigSig R}

public protected theorem eq : {p q : Poly s} → p.raw = q.raw → p = q
| ⟨_,_⟩, ⟨_,_⟩, rfl => rfl

section Defs
variable [DecidableEq R]

public instance instDecidableEq : DecidableEq (Poly s)
| ⟨a,_⟩, ⟨b,_⟩ =>
  match (inferInstance : Decidable (a = b)) with
  | isTrue h => isTrue (Poly.eq h)
  | isFalse h => isFalse fun | rfl => h rfl

/-- The zero polynomial. -/
@[expose] public protected def zero : Poly s := ⟨.zero, trivial⟩

/-- `a + X * p` -/
@[expose] public def scons (a : R) (p : Poly s) : Poly s := ⟨p.raw.scons s a, by exact Raw.red_scons a p.red⟩

/-- Addition. -/
@[expose] public protected def add (p q : Poly s) : Poly s := ⟨p.raw.add s q.raw, by exact Raw.red_add p.red q.red⟩

/-- Multiplication. -/
@[expose] public protected def mul (p q : Poly s) : Poly s := ⟨p.raw.mul s q.raw, by exact Raw.red_mul ..⟩

/-- Multiplication by a constant. -/
def smul (a : R) (p : Poly s) : Poly s := ⟨p.raw.map s (s.mul a), Raw.red_map ..⟩

/-- Constant polynomials. -/
@[expose] public def C (a : R) : Poly s := scons a .zero

/-- The variable. -/
@[expose] public def X : Poly s := scons s.zero (C s.one)

/-- The signature of polynomials. -/
@[expose] public def sig (s : UnitalRigSig R) : UnitalRigSig (Poly s) where
  add := Poly.add
  mul := Poly.mul
  zero := Poly.zero
  one := C s.one

theorem scons_zero_zero : scons s.zero (Poly.zero : Poly s) = Poly.zero := Poly.eq Raw.scons_zero_zero

@[elab_as_elim] theorem ind {P : Poly s → Prop} (h0 : P Poly.zero) (h : ∀ a p, P p → P (scons a p)) : ∀ p, P p
| ⟨p, hp⟩ => by
  induction p with
  | zero => exact h0
  | cons a p ih =>
    have := h a ⟨p, hp.tail⟩ (ih _)
    rwa [show scons a ⟨p, hp.tail⟩ = ⟨.cons a p, hp⟩ from Poly.eq (Raw.scons_eq hp)] at this

/-- Every polynomial, zero included, is `a + X * p`. -/
@[elab_as_elim] theorem cases {P : Poly s → Prop} (h : ∀ a p, P (scons a p)) (p) : P p :=
  ind (scons_zero_zero (s := s) ▸ h _ _) (fun a p _ => h a p) p

theorem scons_inj {a b : R} {p q : Poly s} (h : scons a p = scons b q) : a = b ∧ p = q :=
  have := Raw.scons_inj (congrArg raw h)
  ⟨this.1, Poly.eq this.2⟩

theorem zero_add (p : Poly s) : Poly.add Poly.zero p = p := rfl
theorem add_zero (p : Poly s) : Poly.add p Poly.zero = p := Poly.eq (Raw.add_zero _)
theorem zero_mul (p : Poly s) : Poly.mul Poly.zero p = Poly.zero := rfl
theorem smul_zero (a : R) : smul a (Poly.zero : Poly s) = Poly.zero := rfl

end Defs

section Laws
variable [DecidableEq R] [UnitalCommRig s]

theorem add_scons (a b : R) (p q : Poly s) : Poly.add (scons a p) (scons b q) = scons (s.add a b) (Poly.add p q) := Poly.eq (Raw.add_scons ..)
theorem smul_scons (c a : R) (p : Poly s) : smul c (scons a p) = scons (s.mul c a) (smul c p) := Poly.eq (Raw.map_scons (op_right_nil s.mul c) ..)
theorem scons_mul (a : R) (p q : Poly s) : Poly.mul (scons a p) q = Poly.add (smul a q) (scons s.zero (Poly.mul p q)) := Poly.eq (Raw.mul_scons ..)

theorem add_comm (p : Poly s) : ∀ q, Poly.add p q = Poly.add q p := by
  induction p using ind with
  | h0 => intro q; rw [zero_add, add_zero]
  | h a p ih => intro q; cases q using cases with
    | h b q => rw [add_scons, add_scons, ih, op_comm s.add]

theorem add_assoc (p : Poly s) : ∀ q r, Poly.add (Poly.add p q) r = Poly.add p (Poly.add q r) := by
  induction p using ind with
  | h0 => intro q r; rfl
  | h a p ih => intro q r; cases q using cases with
    | h b q => cases r using cases with
      | h c r => simp only [add_scons, ih, op_assoc s.add]

theorem smul_add (c : R) (p : Poly s) : ∀ q, smul c (Poly.add p q) = Poly.add (smul c p) (smul c q) := by
  induction p using ind with
  | h0 => intro q; rfl
  | h a p ih => intro q; cases q using cases with
    | h b q => simp only [add_scons, smul_scons, ih, op_left_distrib s.mul]

theorem add_smul (c d : R) (p : Poly s) : smul (s.add c d) p = Poly.add (smul c p) (smul d p) := by
  induction p using ind with
  | h0 => rfl
  | h a p ih => simp only [add_scons, smul_scons, ih, op_right_distrib s.mul]

theorem smul_smul (c d : R) (p : Poly s) : smul c (smul d p) = smul (s.mul c d) p := by
  induction p using ind with
  | h0 => rfl
  | h a p ih => simp only [smul_scons, ih, op_assoc s.mul]

theorem zero_smul (p : Poly s) : smul s.zero p = Poly.zero := Poly.eq (Raw.map_zero_mul _)

theorem one_smul (p : Poly s) : smul s.one p = p := by
  induction p using ind with
  | h0 => rfl
  | h a p ih => rw [smul_scons, ih, op_left_id s.mul]

local instance : CommSemigroup (α := Poly s) ⟨Poly.add⟩ where
  op_assoc := add_assoc
  op_comm := add_comm

theorem mul_zero (p : Poly s) : Poly.mul p Poly.zero = Poly.zero := by
  induction p using ind with
  | h0 => rfl
  | h a p ih => rw [scons_mul, ih, scons_zero_zero]; rfl

theorem mul_scons (p : Poly s) (a : R) (q : Poly s) : Poly.mul p (scons a q) = Poly.add (smul a p) (scons s.zero (Poly.mul p q)) := by
  induction p using ind with
  | h0 => rw [zero_mul, zero_mul, scons_zero_zero]; rfl
  | h b p ih =>
    simp only [scons_mul, smul_scons, ih, add_scons, op_comm s.mul a b]
    congr 1
    exact op_left_comm (Poly.add (s := s)) _ _ _

theorem mul_comm (p : Poly s) : ∀ q, Poly.mul p q = Poly.mul q p := by
  induction p using ind with
  | h0 => intro q; rw [mul_zero]; rfl
  | h a p ih => intro q; rw [scons_mul, mul_scons, ih]

theorem add_mul (p : Poly s) : ∀ q r, Poly.mul (Poly.add p q) r = Poly.add (Poly.mul p r) (Poly.mul q r) := by
  induction p using ind with
  | h0 => intro q r; rfl
  | h a p ih => intro q r; cases q using cases with
    | h b q =>
      rw [add_scons, scons_mul, scons_mul, scons_mul, ih, add_smul]
      rw [show scons s.zero (Poly.add (Poly.mul p r) (Poly.mul q r)) = Poly.add (scons s.zero (Poly.mul p r)) (scons s.zero (Poly.mul q r)) by rw [add_scons, op_right_id s.add]]
      exact op_cross_comm (Poly.add (s := s)) _ _ _ _

theorem smul_mul (c : R) (p q : Poly s) : Poly.mul (smul c p) q = smul c (Poly.mul p q) := by
  induction p using ind with
  | h0 => rfl
  | h a p ih => rw [smul_scons, scons_mul, scons_mul, smul_add, smul_smul, ih, smul_scons, op_right_nil s.mul]

theorem shift_mul (p q : Poly s) : Poly.mul (scons s.zero p) q = scons s.zero (Poly.mul p q) := by
  rw [scons_mul, zero_smul, zero_add]

theorem mul_assoc (p : Poly s) : ∀ q r, Poly.mul (Poly.mul p q) r = Poly.mul p (Poly.mul q r) := by
  induction p using ind with
  | h0 => intro q r; rfl
  | h a p ih => intro q r; rw [scons_mul, add_mul, smul_mul, shift_mul, ih, scons_mul]

theorem C_mul (a : R) (p : Poly s) : Poly.mul (C a) p = smul a p := by
  rw [C, scons_mul, zero_mul, scons_zero_zero, add_zero]

instance : UnitalCommRig (sig s) where
  add_assoc := add_assoc
  add_comm := add_comm
  add_right_id := add_zero
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_right_distrib := add_mul
  mul_right_id p := (mul_comm ..).trans <| (C_mul ..).trans (one_smul p)
  mul_right_zero := mul_zero

/-- Addition of polynomials cancels when addition of coefficients does. -/
theorem add_right_cancel [OpRightCancel s.add] (r : Poly s) : ∀ {p q : Poly s}, Poly.add p r = Poly.add q r → p = q := by
  induction r using ind with
  | h0 => intro p q h; rwa [add_zero, add_zero] at h
  | h c r ih => intro p q; cases p using cases with
    | h a p => cases q using cases with
      | h b q =>
        intro h
        rw [add_scons, add_scons] at h
        have ⟨h₁, h₂⟩ := scons_inj h
        rw [op_right_cancel s.add c h₁, ih h₂]

instance : UnitalRigHom s (sig s) C where
  add_hom a b := (add_scons a b Poly.zero Poly.zero).symm
  mul_hom a b := by
    show C _ = Poly.mul (C a) (C b)
    rw [C_mul, C, C, smul_scons]; rfl
  zero_hom := scons_zero_zero
  one_hom := rfl

theorem scons_eq (a : R) (p : Poly s) : scons a p = (sig s).add (C a) ((sig s).mul X p) := by
  show _ = Poly.add (C a) (Poly.mul X p)
  rw [X, shift_mul, C_mul, one_smul, C, add_scons, op_right_id s.add, zero_add]

end Laws

section EvalAt
variable {S : Type _} (t : UnitalRigSig S)

/-- Evaluation, given values for the coefficients and for the variable. -/
def evalRaw (f : R → S) (x : S) : Raw R → S
| .zero => t.zero
| .cons a p => t.add (f a) (t.mul x (evalRaw f x p))

/-- Evaluation, given values for the coefficients and for the variable. -/
def evalAt (f : R → S) (x : S) (p : Poly s) : S := evalRaw t f x p.raw

theorem evalAt_zero (f : R → S) (x : S) : evalAt t f x (Poly.zero : Poly s) = t.zero := rfl

end EvalAt

section Universal
variable [DecidableEq R] {S : Type _} (t : UnitalRigSig S) [UnitalCommRig t] (f : R → S) [UnitalRigHom s t f] (x : S)

theorem evalAt_scons (a : R) : ∀ (p : Poly s), evalAt t f x (scons a p) = t.add (f a) (t.mul x (evalAt t f x p))
| ⟨.cons _ _, _⟩ => rfl
| ⟨.zero, _⟩ => by
  show evalRaw t f x (if a = s.zero then _ else _) = _
  split
  · subst a; rw [UnitalRigHom.zero s t f]
    show t.zero = t.add t.zero (t.mul x t.zero)
    rw [op_right_nil t.mul, op_right_id t.add]
  · rfl

theorem evalAt_add [UnitalCommRig s] (p : Poly s) : ∀ q, evalAt t f x (Poly.add p q) = t.add (evalAt t f x p) (evalAt t f x q) := by
  induction p using ind with
  | h0 => intro q; rw [zero_add, evalAt_zero, op_left_id t.add]
  | h a p ih => intro q; cases q using cases with
    | h b q =>
      rw [add_scons, evalAt_scons, evalAt_scons, evalAt_scons, ih, UnitalRigHom.add s t f, op_left_distrib t.mul]
      exact op_cross_comm t.add ..

theorem evalAt_smul [UnitalCommRig s] (c : R) (p : Poly s) : evalAt t f x (smul c p) = t.mul (f c) (evalAt t f x p) := by
  induction p using ind with
  | h0 => rw [smul_zero, evalAt_zero, op_right_nil t.mul]
  | h a p ih => rw [smul_scons, evalAt_scons, evalAt_scons, ih, UnitalRigHom.mul s t f, op_left_distrib t.mul, op_left_comm t.mul]

theorem evalAt_mul [UnitalCommRig s] (p q : Poly s) : evalAt t f x (Poly.mul p q) = t.mul (evalAt t f x p) (evalAt t f x q) := by
  induction p using ind with
  | h0 => rw [zero_mul, evalAt_zero, op_left_nil t.mul]
  | h a p ih =>
    rw [scons_mul, evalAt_add, evalAt_smul, evalAt_scons, evalAt_scons, ih, op_right_distrib t.mul, op_assoc t.mul,
      UnitalRigHom.zero s t f, op_left_id t.add]

theorem evalAt_C (a : R) : evalAt t f x (C a : Poly s) = f a := by
  rw [C, evalAt_scons, evalAt_zero, op_right_nil t.mul, op_right_id t.add]

theorem evalAt_X : evalAt t f x (X : Poly s) = x := by
  rw [X, evalAt_scons, evalAt_C, UnitalRigHom.zero s t f, UnitalRigHom.one s t f, op_right_id t.mul, op_left_id t.add]

instance [UnitalCommRig s] : UnitalRigHom (sig s) t (evalAt t f x) where
  add_hom := evalAt_add t f x
  mul_hom := evalAt_mul t f x
  zero_hom := evalAt_zero t f x
  one_hom := (evalAt_C t f x s.one).trans (UnitalRigHom.one s t f)

/-- The universal property of polynomials in one variable. -/
theorem hom_eq_evalAt [UnitalCommRig s] (h : Poly s → S) [UnitalRigHom (sig s) t h] (hf : ∀ a, h (C a) = f a) (p : Poly s) : h p = evalAt t f (h X) p := by
  induction p using ind with
  | h0 => exact UnitalRigHom.zero (sig s) t h
  | h a p ih => rw [evalAt_scons, ← ih, ← hf, scons_eq, UnitalRigHom.add (sig s) t h, UnitalRigHom.mul (sig s) t h]

end Universal
end Poly

/-- A type with decidable equality and the signature of a unital rig. -/
public structure Model where
  /-- The type. -/
  carrier : Type _
  /-- Equality is decidable. -/
  dec : DecidableEq carrier
  /-- The signature. -/
  sig : UnitalRigSig carrier

/-- `R[xs]` with its signature: polynomials are iterated over the list. -/
@[expose] public def MPoly.model {R : Type _} [DecidableEq R] (r : UnitalRigSig R) {α : Type _} : List α → Model
| [] => ⟨R, inferInstance, r⟩
| _::xs => let ⟨_, _, s⟩ := model r xs; ⟨Poly s, inferInstance, Poly.sig s⟩

/-- `R[xs]`, with one variable for each position of `xs`. -/
@[expose] public def MPoly {R : Type _} [DecidableEq R] (r : UnitalRigSig R) {α : Type _} (xs : List α) := (MPoly.model r xs).carrier

namespace MPoly
variable {R : Type _} [DecidableEq R] (r : UnitalRigSig R) {α : Type _}

public instance instDecidableEq (xs : List α) : DecidableEq (MPoly r xs) := (model r xs).dec

/-- The signature of `R[xs]`. -/
@[expose] public def sig (xs : List α) : UnitalRigSig (MPoly r xs) := (model r xs).sig

instance instUnitalCommRig [UnitalCommRig r] : (xs : List α) → UnitalCommRig (sig r xs)
| [] => inferInstanceAs (UnitalCommRig r)
| _::xs => have := instUnitalCommRig xs; inferInstanceAs (UnitalCommRig (Poly.sig (sig r xs)))

/-- The same polynomial with one more variable. -/
@[expose] public def lift (x : α) {xs : List α} (a : MPoly r xs) : MPoly r (x :: xs) := Poly.C (s := sig r xs) a

/-- Constants. -/
@[expose] public def const : {xs : List α} → R → MPoly r xs
| [], a => a
| x::_, a => lift r x (const a)

/-- The variable at a position. -/
@[expose] public def var : {xs : List α} → Index xs → MPoly r xs
| _::xs, .head => (Poly.X : Poly (sig r xs))
| x::_, .tail i => lift r x (var i)

section Laws
variable [UnitalCommRig r]

instance (x : α) (xs : List α) : UnitalRigHom (sig r xs) (sig r (x::xs)) (lift r x) :=
  inferInstanceAs (UnitalRigHom (sig r xs) (Poly.sig (sig r xs)) Poly.C)

instance instConst : (xs : List α) → UnitalRigHom r (sig r xs) (const r)
| [] => { add_hom _ _ := rfl, mul_hom _ _ := rfl, zero_hom := rfl, one_hom := rfl }
| x::xs => have := instConst xs; UnitalRigHom.comp r (sig r xs) (sig r (x::xs)) (lift r x) (const r)

/-- Addition cancels in `R[xs]` when it does in `R`. -/
instance instCancel [OpRightCancel r.add] : (xs : List α) → OpRightCancel (sig r xs).add
| [] => inferInstanceAs (OpRightCancel r.add)
| _::xs => have := instCancel xs; ⟨fun a _ _ => Poly.add_right_cancel (s := sig r xs) a⟩

end Laws

section EvalAt
variable {r} {S : Type _} (t : UnitalRigSig S) (c : R → S)

/-- Evaluation, given values for the constants and for the variables. -/
def evalAt : {xs : List α} → (Index xs → S) → MPoly r xs → S
| [], _ => c
| _::xs, f => Poly.evalAt (s := sig r xs) t (evalAt fun i => f i.tail) (f .head)

end EvalAt

section Universal
variable {r} [UnitalCommRig r] {S : Type _} (t : UnitalRigSig S) (c : R → S) [UnitalCommRig t] [hc : UnitalRigHom r t c]

instance instHom : {xs : List α} → (f : Index xs → S) → UnitalRigHom (sig r xs) t (evalAt t c f)
| [], _ => hc
| _::xs, f =>
  have := instHom (xs := xs) fun i => f i.tail
  inferInstanceAs (UnitalRigHom (Poly.sig (sig r xs)) t (Poly.evalAt t (evalAt t c fun i => f i.tail) (f .head)))

theorem evalAt_lift {x : α} {xs : List α} (f : Index (x::xs) → S) (a : MPoly r xs) : evalAt t c f (lift r x a) = evalAt t c (fun i => f i.tail) a :=
  Poly.evalAt_C (s := sig r xs) t (evalAt t c fun i => f i.tail) (f .head) a

theorem evalAt_const : ∀ {xs : List α} (f : Index xs → S) (a : R), evalAt t c f (const r a) = c a
| [], _, _ => rfl
| _::_, f, a => (evalAt_lift t c f _).trans (evalAt_const _ a)

theorem evalAt_var : ∀ {xs : List α} (f : Index xs → S) (i : Index xs), evalAt t c f (var r i) = f i
| _::xs, f, .head => Poly.evalAt_X (s := sig r xs) t (evalAt t c fun i => f i.tail) (f .head)
| _::_, f, .tail i => (evalAt_lift t c f (var r i)).trans (evalAt_var _ i)

/-- The universal property of `R[xs]`: a homomorphism is determined by its values at the constants
and the variables. -/
theorem hom_eq_evalAt : ∀ {xs : List α} (h : MPoly r xs → S) [UnitalRigHom (sig r xs) t h] (_ : ∀ a, h (const r a) = c a) (a : MPoly r xs), h a = evalAt t c (fun i => h (var r i)) a
| [], _, _, w, a => w a
| x::xs, h, hh, w, a =>
  have : UnitalRigHom (Poly.sig (sig r xs)) t h := hh
  have := UnitalRigHom.comp (sig r xs) (sig r (x::xs)) t h (lift r x)
  Poly.hom_eq_evalAt (s := sig r xs) t _ h (fun a => hom_eq_evalAt (fun a => h (lift r x a)) w a) a

end Universal
end MPoly

end Equational.Internal
