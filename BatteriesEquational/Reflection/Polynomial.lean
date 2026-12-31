/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Index
public import BatteriesEquational.Morphisms
public import BatteriesEquational.Theories.UnitalRig

/-! Polynomials over a unital commutative rig, in nested Horner form.

This module is internal: it only serves to construct free unital commutative rigs and rings. The
definitions that normal forms are computed with are public, because `reflect` could not compute with
them in other modules otherwise. Everything else is private, and modules of this library get it with
`import all`. Use the `Expr` types instead. -/

namespace Equational

namespace UnitalRigHom
variable {α : Type _} {β : Type _} {γ : Type _} (s : UnitalRigSig α) (t : UnitalRigSig β)
  (u : UnitalRigSig γ)

theorem add (f : α → β) [h : UnitalRigHom s t f] (a b : α) : f (s.add a b) = t.add (f a) (f b) :=
  h.add_hom a b
theorem mul (f : α → β) [h : UnitalRigHom s t f] (a b : α) : f (s.mul a b) = t.mul (f a) (f b) :=
  h.mul_hom a b
theorem zero (f : α → β) [h : UnitalRigHom s t f] : f s.zero = t.zero := h.zero_hom
theorem one (f : α → β) [h : UnitalRigHom s t f] : f s.one = t.one := h.one_hom

theorem comp (g : β → γ) (f : α → β) [hg : UnitalRigHom t u g] [hf : UnitalRigHom s t f] :
    UnitalRigHom s u (fun a => g (f a)) where
  add_hom a b := by rw [add s t f, add t u g]
  mul_hom a b := by rw [mul s t f, mul t u g]
  zero_hom := by rw [zero s t f, zero t u g]
  one_hom := (congrArg g (one s t f)).trans (one t u g)

end UnitalRigHom

namespace Internal

/-- A type with the signature of a unital rig, where the elements that count are the normal ones.
The kernel computes with `ops`, which carries no proofs. The laws are only expected of normal
elements, that is, of `sig`. -/
public structure Model where
  /-- The type, which also has elements that are not normal. -/
  carrier : Type _
  /-- Equality is decidable. -/
  dec : DecidableEq carrier
  /-- The operations. -/
  ops : UnitalRigSig carrier
  /-- The elements that count. -/
  normal : carrier → Prop
  normal_zero : normal ops.zero
  normal_one : normal ops.one
  normal_add {a b : carrier} : normal a → normal b → normal (ops.add a b)
  normal_mul {a b : carrier} : normal a → normal b → normal (ops.mul a b)

namespace Model
variable {m : Model}

public instance instDecidableEqCarrier (m : Model) : DecidableEq m.carrier := m.dec

/-- The normal elements of a model. -/
public structure Elem (m : Model) where
  /-- The element. -/
  raw : m.carrier
  /-- It is normal. -/
  normal : m.normal raw

public protected theorem Elem.eq : {a b : m.Elem} → a.raw = b.raw → a = b
| ⟨_,_⟩, ⟨_,_⟩, rfl => rfl

public instance instDecidableEq : DecidableEq m.Elem
| ⟨a,_⟩, ⟨b,_⟩ =>
  match (inferInstance : Decidable (a = b)) with
  | isTrue h => isTrue (Elem.eq h)
  | isFalse h => isFalse fun | rfl => h rfl

/-- The signature of the normal elements. -/
@[expose] public def sig (m : Model) : UnitalRigSig m.Elem where
  add a b := ⟨m.ops.add a.raw b.raw, by exact m.normal_add a.normal b.normal⟩
  mul a b := ⟨m.ops.mul a.raw b.raw, by exact m.normal_mul a.normal b.normal⟩
  zero := ⟨m.ops.zero, by exact m.normal_zero⟩
  one := ⟨m.ops.one, by exact m.normal_one⟩

theorem raw_ne {a : m.Elem} (h : a ≠ m.sig.zero) : a.raw ≠ m.ops.zero := fun e => h (Elem.eq e)

/-- The model in which every element is normal. -/
@[expose] public def ofSig {α : Type _} [DecidableEq α] (s : UnitalRigSig α) : Model where
  carrier := α
  dec := inferInstance
  ops := s
  normal _ := True
  normal_zero := trivial
  normal_one := trivial
  normal_add _ _ := trivial
  normal_mul _ _ := trivial

end Model

/-- Coefficients from the constant term up. -/
public inductive Raw (α : Type _)
/-- The zero polynomial. -/
| zero : Raw α
/-- `a + X * p` -/
| cons (a : α) (p : Raw α) : Raw α
deriving @[expose] DecidableEq

namespace Raw
variable {α : Type _} (s : UnitalRigSig α)

section Defs
variable [DecidableEq α]

/-- `a + X * p`, in normal form if `p` is. -/
@[expose] public def scons (a : α) : Raw α → Raw α
| zero => if a = s.zero then zero else cons a zero
| cons b p => cons a (cons b p)

/-- Addition. -/
@[expose] public def add : Raw α → Raw α → Raw α
| zero, q => q
| p, zero => p
| cons a p, cons b q => scons s (s.add a b) (add p q)

/-- Apply a function to the coefficients. -/
@[expose] public def map (f : α → α) : Raw α → Raw α
| zero => zero
| cons a p => scons s (f a) (map f p)

/-- Multiplication. -/
@[expose] public def mul : Raw α → Raw α → Raw α
| zero, _ => zero
| cons a p, q => add s (map s (s.mul a) q) (scons s s.zero (mul p q))

end Defs

/-- The coefficients are normal, and the leading one is not zero. -/
@[expose] public def Normal (m : Model) : Raw m.carrier → Prop
| zero => True
| cons a p => m.normal a ∧ Normal m p ∧ (p = zero → a ≠ m.ops.zero)

section Lemmas
variable {m : Model}

theorem normal_scons {a : m.carrier} (ha : m.normal a) :
    ∀ {p : Raw m.carrier}, Normal m p → Normal m (scons m.ops a p)
| zero, _ => by
  by_cases h : a = m.ops.zero
  · rw [scons, ite_eq_left h]; trivial
  · rw [scons, ite_eq_right h]; exact ⟨ha, trivial, fun _ => h⟩
| cons _ _, h => ⟨ha, h, nofun⟩

theorem scons_eq {a : m.carrier} :
    ∀ {p : Raw m.carrier}, Normal m (cons a p) → scons m.ops a p = cons a p
| zero, h => ite_eq_right (h.2.2 rfl)
| cons _ _, _ => rfl

theorem normal_add : ∀ {p q : Raw m.carrier}, Normal m p → Normal m q → Normal m (add m.ops p q)
| zero, _, _, h => by unfold add; exact h
| cons _ _, zero, h, _ => h
| cons _ _, cons _ _, h, k => normal_scons (m.normal_add h.1 k.1) (normal_add h.2.1 k.2.1)

theorem normal_map {c : m.carrier} (hc : m.normal c) :
    ∀ {p : Raw m.carrier}, Normal m p → Normal m (map m.ops (m.ops.mul c) p)
| zero, _ => trivial
| cons _ _, h => normal_scons (m.normal_mul hc h.1) (normal_map hc h.2.1)

theorem normal_mul : ∀ {p q : Raw m.carrier}, Normal m p → Normal m q → Normal m (mul m.ops p q)
| zero, _, _, _ => trivial
| cons _ _, _, h, k =>
  normal_add (normal_map h.1 k) (normal_scons m.normal_zero (normal_mul h.2.1 k))

theorem scons_zero_zero : scons m.ops m.ops.zero zero = zero := ite_eq_left rfl

theorem add_zero : ∀ (p : Raw m.carrier), add m.ops p zero = p
| zero => rfl
| cons _ _ => rfl

theorem add_scons [UnitalCommRig m.sig] (a b : m.Elem) : ∀ (p q : Raw m.carrier),
    add m.ops (scons m.ops a.raw p) (scons m.ops b.raw q) =
      scons m.ops (m.sig.add a b).raw (add m.ops p q)
| cons _ _, cons _ _ => rfl
| zero, cons c q => by
  by_cases h : a = m.sig.zero
  · subst h; rw [op_left_id m.sig.add]; exact congrArg (add m.ops · _) scons_zero_zero
  · simp only [scons, ite_eq_right (Model.raw_ne h), add]; rfl
| cons c p, zero => by
  by_cases h : b = m.sig.zero
  · subst h; rw [op_right_id m.sig.add]; exact congrArg (add m.ops _) scons_zero_zero
  · simp only [scons, ite_eq_right (Model.raw_ne h), add]; rfl
| zero, zero => by
  by_cases h : a = m.sig.zero
  · subst h; rw [op_left_id m.sig.add]; exact congrArg (add m.ops · _) scons_zero_zero
  · by_cases k : b = m.sig.zero
    · subst k; rw [op_right_id m.sig.add]
      exact (congrArg (add m.ops _) scons_zero_zero).trans (add_zero _)
    · simp only [scons, ite_eq_right (Model.raw_ne h),
        ite_eq_right (Model.raw_ne k), add]; rfl

theorem map_scons [UnitalCommRig m.sig] (c a : m.Elem) : ∀ (p : Raw m.carrier),
    map m.ops (m.ops.mul c.raw) (scons m.ops a.raw p) =
      scons m.ops (m.sig.mul c a).raw (map m.ops (m.ops.mul c.raw) p)
| cons _ _ => rfl
| zero => by
  by_cases k : a = m.sig.zero
  · subst k; rw [op_right_nil m.sig.mul]
    exact (congrArg (map m.ops _) scons_zero_zero).trans scons_zero_zero.symm
  · simp only [scons, ite_eq_right (Model.raw_ne k), map]; rfl

theorem map_zero_mul [UnitalCommRig m.sig] : ∀ {p : Raw m.carrier}, Normal m p →
    map m.ops (m.ops.mul m.ops.zero) p = zero
| zero, _ => rfl
| cons a p, h => by
  rw [map, map_zero_mul h.2.1]
  have : m.sig.mul m.sig.zero ⟨a, h.1⟩ = m.sig.zero := op_left_nil m.sig.mul _
  exact (congrArg (scons m.ops · zero) (congrArg Model.Elem.raw this)).trans scons_zero_zero

theorem mul_scons [UnitalCommRig m.sig] (a : m.Elem) {q : Raw m.carrier} (hq : Normal m q) :
    ∀ (p : Raw m.carrier), mul m.ops (scons m.ops a.raw p) q =
      add m.ops (map m.ops (m.ops.mul a.raw) q) (scons m.ops m.ops.zero (mul m.ops p q))
| cons _ _ => rfl
| zero => by
  by_cases h : a.raw = m.ops.zero
  · rw [h, scons_zero_zero, mul, scons_zero_zero, add_zero, map_zero_mul hq]
  · simp only [scons, ite_eq_right h, mul]

theorem scons_inj {a b : m.carrier} :
    ∀ {p q : Raw m.carrier}, scons m.ops a p = scons m.ops b q → a = b ∧ p = q
| cons _ _, cons _ _, h => cons.inj h
| zero, zero, h => by
  by_cases ha : a = m.ops.zero <;> by_cases hb : b = m.ops.zero <;>
    simp only [scons, ha, hb, ite_true, ite_false] at h
  · exact ⟨ha.trans hb.symm, rfl⟩
  · cases h
  · cases h
  · exact cons.inj h
| zero, cons _ _, h => by
  by_cases ha : a = m.ops.zero <;> simp only [scons, ha, ite_true, ite_false] at h <;> cases h
| cons _ _, zero, h => by
  by_cases hb : b = m.ops.zero <;> simp only [scons, hb, ite_true, ite_false] at h <;> cases h

end Lemmas
end Raw

/-- Polynomials in one variable over a model. -/
@[expose] public def Model.poly (m : Model) : Model where
  carrier := Raw m.carrier
  dec := inferInstance
  ops := {
    add := Raw.add m.ops
    mul := Raw.mul m.ops
    zero := .zero
    one := Raw.scons m.ops m.ops.one .zero }
  normal := Raw.Normal m
  normal_zero := trivial
  normal_one := by exact Raw.normal_scons (p := .zero) m.normal_one trivial
  normal_add := by exact Raw.normal_add
  normal_mul := by exact Raw.normal_mul

/-- Polynomials in one variable, in normal form. -/
public abbrev Poly (m : Model) := m.poly.Elem

namespace Poly
variable {m : Model}

section Defs

/-- The zero polynomial. -/
@[expose] public protected def zero : Poly m := m.poly.sig.zero

/-- `a + X * p` -/
@[expose] public def scons (a : m.Elem) (p : Poly m) : Poly m :=
  ⟨p.raw.scons m.ops a.raw, by exact Raw.normal_scons a.normal p.normal⟩

/-- Addition. -/
@[expose] public protected def add (p q : Poly m) : Poly m := m.poly.sig.add p q

/-- Multiplication. -/
@[expose] public protected def mul (p q : Poly m) : Poly m := m.poly.sig.mul p q

/-- Multiplication by a constant. -/
def smul (a : m.Elem) (p : Poly m) : Poly m :=
  ⟨p.raw.map m.ops (m.ops.mul a.raw), Raw.normal_map a.normal p.normal⟩

/-- Constant polynomials. -/
@[expose] public def C (a : m.Elem) : Poly m := scons a .zero

/-- The variable. -/
@[expose] public def X : Poly m := scons m.sig.zero (C m.sig.one)

theorem scons_zero_zero : scons m.sig.zero (Poly.zero : Poly m) = Poly.zero :=
  Model.Elem.eq Raw.scons_zero_zero

@[elab_as_elim] theorem ind {P : Poly m → Prop} (h0 : P Poly.zero)
    (h : ∀ a p, P p → P (scons a p)) : ∀ p, P p
| ⟨p, hp⟩ => by
  induction p with
  | zero => exact h0
  | cons a p ih =>
    have := h ⟨a, hp.1⟩ ⟨p, hp.2.1⟩ (ih _)
    rwa [show scons ⟨a, hp.1⟩ ⟨p, hp.2.1⟩ = ⟨.cons a p, hp⟩ from Model.Elem.eq (Raw.scons_eq hp)]
      at this

/-- Every polynomial, zero included, is `a + X * p`. -/
@[elab_as_elim] theorem cases {P : Poly m → Prop} (h : ∀ a p, P (scons a p)) (p) : P p :=
  ind (scons_zero_zero (m := m) ▸ h _ _) (fun a p _ => h a p) p

theorem scons_inj {a b : m.Elem} {p q : Poly m} (h : scons a p = scons b q) : a = b ∧ p = q :=
  have := Raw.scons_inj (congrArg Model.Elem.raw h)
  ⟨Model.Elem.eq this.1, Model.Elem.eq this.2⟩

theorem zero_add (p : Poly m) : Poly.add Poly.zero p = p := rfl
theorem add_zero (p : Poly m) : Poly.add p Poly.zero = p := Model.Elem.eq (Raw.add_zero _)
theorem zero_mul (p : Poly m) : Poly.mul Poly.zero p = Poly.zero := rfl
theorem smul_zero (a : m.Elem) : smul a (Poly.zero : Poly m) = Poly.zero := rfl

end Defs

section Laws
variable [UnitalCommRig m.sig]

theorem add_scons (a b : m.Elem) (p q : Poly m) :
    Poly.add (scons a p) (scons b q) = scons (m.sig.add a b) (Poly.add p q) :=
  Model.Elem.eq (Raw.add_scons ..)
theorem smul_scons (c a : m.Elem) (p : Poly m) :
    smul c (scons a p) = scons (m.sig.mul c a) (smul c p) :=
  Model.Elem.eq (Raw.map_scons ..)
theorem scons_mul (a : m.Elem) (p q : Poly m) :
    Poly.mul (scons a p) q = Poly.add (smul a q) (scons m.sig.zero (Poly.mul p q)) :=
  Model.Elem.eq (Raw.mul_scons a q.normal _)

theorem add_comm (p : Poly m) : ∀ q, Poly.add p q = Poly.add q p := by
  induction p using ind with
  | h0 => intro q; rw [zero_add, add_zero]
  | h a p ih => intro q; cases q using cases with
    | h b q => rw [add_scons, add_scons, ih, op_comm m.sig.add]

theorem add_assoc (p : Poly m) : ∀ q r, Poly.add (Poly.add p q) r = Poly.add p (Poly.add q r) := by
  induction p using ind with
  | h0 => intro q r; rfl
  | h a p ih => intro q r; cases q using cases with
    | h b q => cases r using cases with
      | h c r => simp only [add_scons, ih, op_assoc m.sig.add]

theorem smul_add (c : m.Elem) (p : Poly m) :
    ∀ q, smul c (Poly.add p q) = Poly.add (smul c p) (smul c q) := by
  induction p using ind with
  | h0 => intro q; rfl
  | h a p ih => intro q; cases q using cases with
    | h b q => simp only [add_scons, smul_scons, ih, op_left_distrib m.sig.mul]

theorem add_smul (c d : m.Elem) (p : Poly m) :
    smul (m.sig.add c d) p = Poly.add (smul c p) (smul d p) := by
  induction p using ind with
  | h0 => rfl
  | h a p ih => simp only [add_scons, smul_scons, ih, op_right_distrib m.sig.mul]

theorem smul_smul (c d : m.Elem) (p : Poly m) : smul c (smul d p) = smul (m.sig.mul c d) p := by
  induction p using ind with
  | h0 => rfl
  | h a p ih => simp only [smul_scons, ih, op_assoc m.sig.mul]

theorem zero_smul (p : Poly m) : smul m.sig.zero p = Poly.zero :=
  Model.Elem.eq (Raw.map_zero_mul p.normal)

theorem one_smul (p : Poly m) : smul m.sig.one p = p := by
  induction p using ind with
  | h0 => rfl
  | h a p ih => rw [smul_scons, ih, op_left_id m.sig.mul]

local instance : CommSemigroup (α := Poly m) ⟨Poly.add⟩ where
  op_assoc := add_assoc
  op_comm := add_comm

theorem mul_zero (p : Poly m) : Poly.mul p Poly.zero = Poly.zero := by
  induction p using ind with
  | h0 => rfl
  | h a p ih => rw [scons_mul, ih, scons_zero_zero]; rfl

theorem mul_scons (p : Poly m) (a : m.Elem) (q : Poly m) :
    Poly.mul p (scons a q) = Poly.add (smul a p) (scons m.sig.zero (Poly.mul p q)) := by
  induction p using ind with
  | h0 => rw [zero_mul, zero_mul, scons_zero_zero]; rfl
  | h b p ih =>
    simp only [scons_mul, smul_scons, ih, add_scons, op_comm m.sig.mul a b]
    congr 1
    exact op_left_comm (Poly.add (m := m)) _ _ _

theorem mul_comm (p : Poly m) : ∀ q, Poly.mul p q = Poly.mul q p := by
  induction p using ind with
  | h0 => intro q; rw [mul_zero]; rfl
  | h a p ih => intro q; rw [scons_mul, mul_scons, ih]

theorem add_mul (p : Poly m) :
    ∀ q r, Poly.mul (Poly.add p q) r = Poly.add (Poly.mul p r) (Poly.mul q r) := by
  induction p using ind with
  | h0 => intro q r; rfl
  | h a p ih => intro q r; cases q using cases with
    | h b q =>
      rw [add_scons, scons_mul, scons_mul, scons_mul, ih, add_smul]
      rw [show scons m.sig.zero (Poly.add (Poly.mul p r) (Poly.mul q r)) =
        Poly.add (scons m.sig.zero (Poly.mul p r)) (scons m.sig.zero (Poly.mul q r)) by
        rw [add_scons, op_right_id m.sig.add]]
      exact op_cross_comm (Poly.add (m := m)) _ _ _ _

theorem smul_mul (c : m.Elem) (p q : Poly m) : Poly.mul (smul c p) q = smul c (Poly.mul p q) := by
  induction p using ind with
  | h0 => rfl
  | h a p ih =>
    rw [smul_scons, scons_mul, scons_mul, smul_add, smul_smul, ih, smul_scons,
      op_right_nil m.sig.mul]

theorem shift_mul (p q : Poly m) :
    Poly.mul (scons m.sig.zero p) q = scons m.sig.zero (Poly.mul p q) := by
  rw [scons_mul, zero_smul, zero_add]

theorem mul_assoc (p : Poly m) : ∀ q r, Poly.mul (Poly.mul p q) r = Poly.mul p (Poly.mul q r) := by
  induction p using ind with
  | h0 => intro q r; rfl
  | h a p ih => intro q r; rw [scons_mul, add_mul, smul_mul, shift_mul, ih, scons_mul]

theorem C_mul (a : m.Elem) (p : Poly m) : Poly.mul (C a) p = smul a p := by
  rw [C, scons_mul, zero_mul, scons_zero_zero, add_zero]

instance : UnitalCommRig m.poly.sig where
  add_assoc := add_assoc
  add_comm := add_comm
  add_right_id := add_zero
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_right_distrib := add_mul
  mul_right_id p := (mul_comm ..).trans <| (C_mul ..).trans (one_smul p)
  mul_right_zero := mul_zero

/-- Addition of polynomials cancels when addition of coefficients does. -/
theorem add_right_cancel [OpRightCancel m.sig.add] (r : Poly m) :
    ∀ {p q : Poly m}, Poly.add p r = Poly.add q r → p = q := by
  induction r using ind with
  | h0 => intro p q h; rwa [add_zero, add_zero] at h
  | h c r ih => intro p q; cases p using cases with
    | h a p => cases q using cases with
      | h b q =>
        intro h
        rw [add_scons, add_scons] at h
        have ⟨h₁, h₂⟩ := scons_inj h
        rw [op_right_cancel m.sig.add c h₁, ih h₂]

instance : UnitalRigHom m.sig m.poly.sig C where
  add_hom a b := (add_scons a b Poly.zero Poly.zero).symm
  mul_hom a b := by
    show C _ = Poly.mul (C a) (C b)
    rw [C_mul, C, C, smul_scons]; rfl
  zero_hom := scons_zero_zero
  one_hom := rfl

theorem scons_eq (a : m.Elem) (p : Poly m) :
    scons a p = m.poly.sig.add (C a) (m.poly.sig.mul X p) := by
  show _ = Poly.add (C a) (Poly.mul X p)
  rw [X, shift_mul, C_mul, one_smul, C, add_scons, op_right_id m.sig.add, zero_add]

end Laws

section EvalAt
variable {β : Type _} (t : UnitalRigSig β)

/-- Evaluation, given values for the coefficients and for the variable. -/
def evalRaw (f : α → β) (x : β) : Raw α → β
| .zero => t.zero
| .cons a p => t.add (f a) (t.mul x (evalRaw f x p))

/-- Evaluation, given values for the coefficients and for the variable. -/
def evalAt (f : m.carrier → β) (x : β) (p : Poly m) : β := evalRaw t f x p.raw

theorem evalAt_zero (f : m.carrier → β) (x : β) : evalAt t f x (Poly.zero : Poly m) = t.zero := rfl

end EvalAt

section Universal
variable {β : Type _} (t : UnitalRigSig β) [UnitalCommRig t] (f : m.carrier → β)
  [hf : UnitalRigHom m.sig t (fun a => f a.raw)] (x : β)

theorem evalAt_scons (a : m.Elem) :
    ∀ (p : Poly m), evalAt t f x (scons a p) = t.add (f a.raw) (t.mul x (evalAt t f x p))
| ⟨.cons _ _, _⟩ => rfl
| ⟨.zero, _⟩ => by
  show evalRaw t f x (if a.raw = m.ops.zero then _ else _) = _
  split
  · next h =>
    rw [h, show f m.ops.zero = t.zero from UnitalRigHom.zero m.sig t (fun a => f a.raw)]
    show t.zero = t.add t.zero (t.mul x t.zero)
    rw [op_right_nil t.mul, op_right_id t.add]
  · rfl

theorem evalAt_add [UnitalCommRig m.sig] (p : Poly m) :
    ∀ q, evalAt t f x (Poly.add p q) = t.add (evalAt t f x p) (evalAt t f x q) := by
  induction p using ind with
  | h0 => intro q; rw [zero_add, evalAt_zero, op_left_id t.add]
  | h a p ih => intro q; cases q using cases with
    | h b q =>
      rw [add_scons, evalAt_scons, evalAt_scons, evalAt_scons, ih,
        UnitalRigHom.add m.sig t (fun a => f a.raw), op_left_distrib t.mul]
      exact op_cross_comm t.add ..

theorem evalAt_smul [UnitalCommRig m.sig] (c : m.Elem) (p : Poly m) :
    evalAt t f x (smul c p) = t.mul (f c.raw) (evalAt t f x p) := by
  induction p using ind with
  | h0 => rw [smul_zero, evalAt_zero, op_right_nil t.mul]
  | h a p ih =>
    rw [smul_scons, evalAt_scons, evalAt_scons, ih, UnitalRigHom.mul m.sig t (fun a => f a.raw),
      op_left_distrib t.mul, op_left_comm t.mul]

theorem evalAt_mul [UnitalCommRig m.sig] (p q : Poly m) :
    evalAt t f x (Poly.mul p q) = t.mul (evalAt t f x p) (evalAt t f x q) := by
  induction p using ind with
  | h0 => rw [zero_mul, evalAt_zero, op_left_nil t.mul]
  | h a p ih =>
    rw [scons_mul, evalAt_add, evalAt_smul, evalAt_scons, evalAt_scons, ih, op_right_distrib t.mul,
      op_assoc t.mul, UnitalRigHom.zero m.sig t (fun a => f a.raw), op_left_id t.add]

theorem evalAt_C (a : m.Elem) : evalAt t f x (C a) = f a.raw := by
  rw [C, evalAt_scons, evalAt_zero, op_right_nil t.mul, op_right_id t.add]

theorem evalAt_X : evalAt t f x (X : Poly m) = x := by
  rw [X, evalAt_scons, evalAt_C, UnitalRigHom.zero m.sig t (fun a => f a.raw),
    UnitalRigHom.one m.sig t (fun a => f a.raw), op_right_id t.mul, op_left_id t.add]

instance [UnitalCommRig m.sig] : UnitalRigHom m.poly.sig t (evalAt t f x) where
  add_hom := evalAt_add t f x
  mul_hom := evalAt_mul t f x
  zero_hom := evalAt_zero t f x
  one_hom := (evalAt_C t f x m.sig.one).trans (UnitalRigHom.one m.sig t (fun a => f a.raw))

/-- The universal property of polynomials in one variable. -/
theorem hom_eq_evalAt [UnitalCommRig m.sig] (h : Poly m → β) [UnitalRigHom m.poly.sig t h]
    (hf : ∀ a, h (C a) = f a.raw) (p : Poly m) : h p = evalAt t f (h X) p := by
  induction p using ind with
  | h0 => exact UnitalRigHom.zero m.poly.sig t h
  | h a p ih =>
    rw [evalAt_scons, ← ih, ← hf, scons_eq, UnitalRigHom.add m.poly.sig t h,
      UnitalRigHom.mul m.poly.sig t h]

end Universal
end Poly

/-- `α[xs]` as a model: polynomials are iterated over the list. -/
@[expose] public def MPoly.model {α : Type _} [DecidableEq α] (s : UnitalRigSig α) {ι : Type _} :
    List ι → Model
| [] => .ofSig s
| _::xs => (model s xs).poly

/-- `α[xs]`, with one variable for each position of `xs`. -/
@[expose] public def MPoly {α : Type _} [DecidableEq α] (s : UnitalRigSig α) {ι : Type _}
    (xs : List ι) := (MPoly.model s xs).Elem

namespace MPoly
variable {α : Type _} [DecidableEq α] (s : UnitalRigSig α) {ι : Type _}

public instance instDecidableEq (xs : List ι) : DecidableEq (MPoly s xs) :=
  inferInstanceAs (DecidableEq (model s xs).Elem)

/-- The signature of `α[xs]`. -/
@[expose] public def sig (xs : List ι) : UnitalRigSig (MPoly s xs) := (model s xs).sig

/-- `α[xs]` satisfies the laws, by induction on `xs`. -/
instance instUnitalCommRig [UnitalCommRig s] : (xs : List ι) → UnitalCommRig (sig s xs)
| [] => {
    add_assoc _ _ _ := Model.Elem.eq (op_assoc s.add ..)
    add_comm _ _ := Model.Elem.eq (op_comm s.add ..)
    add_right_id _ := Model.Elem.eq (op_right_id s.add _)
    mul_assoc _ _ _ := Model.Elem.eq (op_assoc s.mul ..)
    mul_comm _ _ := Model.Elem.eq (op_comm s.mul ..)
    mul_right_distrib _ _ _ := Model.Elem.eq (op_right_distrib s.mul ..)
    mul_right_id _ := Model.Elem.eq (op_right_id s.mul _)
    mul_right_zero _ := Model.Elem.eq (op_right_nil s.mul _) }
| _::xs =>
  have : UnitalCommRig (model s xs).sig := instUnitalCommRig xs
  inferInstanceAs (UnitalCommRig (model s xs).poly.sig)

/-- The same polynomial with one more variable. -/
@[expose] public def lift (x : ι) {xs : List ι} (a : MPoly s xs) : MPoly s (x :: xs) :=
  Poly.C (m := model s xs) a

/-- Constants. -/
@[expose] public def const : {xs : List ι} → α → MPoly s xs
| [], a => ⟨a, trivial⟩
| x::_, a => lift s x (const a)

/-- The variable at a position. The first one is `Poly.X`, written with the one of `α[x::xs]`. The
kernel only reuses a result for the same term, and this way the ones in all variables are. With
`Poly.X` itself, sums of long products take twice as long. -/
@[expose] public def var : {xs : List ι} → Index xs → MPoly s xs
| x::xs, .head => Poly.scons (m := model s xs) (model s xs).sig.zero (sig s (x::xs)).one
| x::_, .tail i => lift s x (var i)

section Laws
variable [UnitalCommRig s]

instance (x : ι) (xs : List ι) : UnitalRigHom (sig s xs) (sig s (x::xs)) (lift s x) :=
  have : UnitalCommRig (model s xs).sig := instUnitalCommRig s xs
  inferInstanceAs (UnitalRigHom (model s xs).sig (model s xs).poly.sig Poly.C)

instance instConst : (xs : List ι) → UnitalRigHom s (sig s xs) (const s)
| [] => { add_hom _ _ := rfl, mul_hom _ _ := rfl, zero_hom := rfl, one_hom := rfl }
| x::xs => have := instConst xs; UnitalRigHom.comp s (sig s xs) (sig s (x::xs)) (lift s x) (const s)

/-- Addition cancels in `α[xs]` when it does in `α`. -/
instance instCancel [OpRightCancel s.add] : (xs : List ι) → OpRightCancel (sig s xs).add
| [] => ⟨fun a _ _ h =>
    Model.Elem.eq (op_right_cancel s.add a.raw (congrArg Model.Elem.raw h))⟩
| _::xs =>
  have : UnitalCommRig (model s xs).sig := instUnitalCommRig s xs
  have : OpRightCancel (model s xs).sig.add := instCancel xs
  ⟨fun a _ _ => Poly.add_right_cancel (m := model s xs) a⟩

end Laws

section EvalAt
variable {s} {β : Type _} (t : UnitalRigSig β) (c : α → β)

/-- Evaluation of an element that need not be normal. -/
def evalRaw : {xs : List ι} → (Index xs → β) → (model s xs).carrier → β
| [], _ => c
| _::_, f => Poly.evalRaw t (evalRaw fun i => f i.tail) (f .head)

/-- Evaluation, given values for the constants and for the variables. -/
def evalAt {xs : List ι} (f : Index xs → β) (a : MPoly s xs) : β := evalRaw t c f a.raw

end EvalAt

section Universal
variable {s} [UnitalCommRig s] {β : Type _} (t : UnitalRigSig β) (c : α → β) [UnitalCommRig t]
  [hc : UnitalRigHom s t c]

instance instHom : {xs : List ι} → (f : Index xs → β) → UnitalRigHom (sig s xs) t (evalAt t c f)
| [], _ => {
    add_hom _ _ := UnitalRigHom.add s t c ..
    mul_hom _ _ := UnitalRigHom.mul s t c ..
    zero_hom := UnitalRigHom.zero s t c
    one_hom := UnitalRigHom.one s t c }
| _::xs, f =>
  have : UnitalCommRig (model s xs).sig := instUnitalCommRig s xs
  have : UnitalRigHom (model s xs).sig t fun a => evalRaw t c (fun i => f i.tail) a.raw :=
    instHom fun i => f i.tail
  inferInstanceAs (UnitalRigHom (model s xs).poly.sig t
    (Poly.evalAt t (evalRaw t c fun i => f i.tail) (f .head)))

theorem evalAt_lift {x : ι} {xs : List ι} (f : Index (x::xs) → β) (a : MPoly s xs) :
    evalAt t c f (lift s x a) = evalAt t c (fun i => f i.tail) a :=
  have : UnitalRigHom (model s xs).sig t fun a => evalRaw t c (fun i => f i.tail) a.raw :=
    instHom t c fun i => f i.tail
  Poly.evalAt_C (m := model s xs) t (evalRaw t c fun i => f i.tail) (f .head) a

theorem evalAt_const : ∀ {xs : List ι} (f : Index xs → β) (a : α), evalAt t c f (const s a) = c a
| [], _, _ => rfl
| _::_, f, a => (evalAt_lift t c f _).trans (evalAt_const _ a)

theorem evalAt_var : ∀ {xs : List ι} (f : Index xs → β) (i : Index xs), evalAt t c f (var s i) = f i
| _::xs, f, .head =>
  have : UnitalRigHom (model s xs).sig t fun a => evalRaw t c (fun i => f i.tail) a.raw :=
    instHom t c fun i => f i.tail
  Poly.evalAt_X (m := model s xs) t (evalRaw t c fun i => f i.tail) (f .head)
| _::_, f, .tail i => (evalAt_lift t c f (var s i)).trans (evalAt_var _ i)

/-- The universal property of `α[xs]`: a homomorphism is determined by its values at the constants
and the variables. -/
theorem hom_eq_evalAt :
    ∀ {xs : List ι} (h : MPoly s xs → β) [UnitalRigHom (sig s xs) t h]
      (_ : ∀ a, h (const s a) = c a) (a : MPoly s xs), h a = evalAt t c (fun i => h (var s i)) a
| [], _, _, w, a => w a.raw
| x::xs, h, hh, w, a =>
  have : UnitalCommRig (model s xs).sig := instUnitalCommRig s xs
  have : UnitalRigHom (model s xs).poly.sig t h := hh
  have := UnitalRigHom.comp (sig s xs) (sig s (x::xs)) t h (lift s x)
  have : UnitalRigHom (model s xs).sig t
      fun a => evalRaw t c (fun i => h (lift s x (var s i))) a.raw :=
    instHom t c fun i => h (lift s x (var s i))
  Poly.hom_eq_evalAt (m := model s xs) t _ h
    (fun a => hom_eq_evalAt (fun a => h (lift s x a)) w a) a

end Universal
end MPoly

end Equational.Internal
