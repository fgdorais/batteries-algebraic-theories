/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Index
public import BatteriesEquational.Morphisms
public import BatteriesEquational.Theories.UnitalRig
import BatteriesEquational.Reflection.CommMonoid

/-! Noncommutative polynomials over a unital rig, as Horner trees.

Every polynomial is `c + Σ pₓ * x` in exactly one way, where `c` is its constant term and `x` runs
over the variables, so a normal form is a tree that branches over the variables. The polynomial `pₓ`
is the *derivative* at `x`: it collects the words that end in `x`, with that `x` removed. This is
Brzozowski's derivative of formal languages, and it has a product rule:

  `deriv x (p * q) = p * deriv x q + deriv x p * constTerm q`

Polynomials with the same constant term and the same derivatives are equal (`NCPoly.ext`), and the
laws follow by induction on derivatives (`NCPoly.ind`). The coefficients commute with the variables,
but not necessarily with each other.

This module is internal: it only serves to construct free unital rigs and rings. As for `MPoly`,
only what normal forms are computed with is public. Use the `Expr` types instead. -/

namespace Equational.Internal

namespace NCPoly

/-- The position as a number, to order the generators. -/
@[expose] public def pos {ι : Type _} : {xs : List ι} → Index xs → Nat
| _::_, .head => 0
| _::_, .tail i => pos i + 1

theorem pos_inj {ι : Type _} : {xs : List ι} → {i j : Index xs} → pos i = pos j → i = j
| _::_, .head, .head, _ => rfl
| _::_, .tail _, .tail _, h => congrArg _ (pos_inj (Nat.succ.inj h))

/-- Trees: `cons x p q` is `p * x + q`. -/
public inductive Raw (α : Type _) {ι : Type _} (xs : List ι) where
/-- A constant. -/
| const (c : α)
/-- `p * x + q` -/
| cons (x : Index xs) (p q : Raw α xs)

namespace Raw

/- Not derived: that would ask for `DecidableEq ι`, which is not needed. -/
public instance instDecidableEq {α ι : Type _} [DecidableEq α] {xs : List ι} :
    DecidableEq (Raw α xs)
| const a, const b =>
  match (inferInstance : Decidable (a = b)) with
  | isTrue h => isTrue (by rw [h])
  | isFalse h => isFalse fun | rfl => h rfl
| const _, cons .. => isFalse nofun
| cons .., const _ => isFalse nofun
| cons x p p', cons y q q' =>
  match (inferInstance : Decidable (x = y)), instDecidableEq p q, instDecidableEq p' q' with
  | isTrue h, isTrue h', isTrue h'' => isTrue (by rw [h, h', h''])
  | isFalse h, _, _ => isFalse fun | rfl => h rfl
  | _, isFalse h, _ => isFalse fun | rfl => h rfl
  | _, _, isFalse h => isFalse fun | rfl => h rfl

section Normal
variable {α ι : Type _} {xs : List ι} (s : UnitalRigSig α)

/-- Normal: the generators increase, starting at `n`, and no branch is zero. -/
@[expose] public def NF : Raw α xs → Nat → Prop
| const _, _ => True
| cons x p q, n => n ≤ pos x ∧ p ≠ const s.zero ∧ NF p 0 ∧ NF q (pos x + 1)

/-- The constant term. -/
def constTerm : Raw α xs → α
| const c => c
| cons _ _ q => constTerm q

/-- The derivative: the words that end in `x`, without that `x`. -/
def deriv (x : Index xs) : Raw α xs → Raw α xs
| const _ => const s.zero
| cons y p q => if x = y then p else deriv x q

end Normal

section Uniqueness
variable {α ι : Type _} {xs : List ι} {s : UnitalRigSig α}

theorem nf_const (c : α) (n : Nat) : NF s (const c : Raw α xs) n := trivial

theorem NF.mono : {p : Raw α xs} → {m n : Nat} → m ≤ n → NF s p n → NF s p m
| const _, _, _, _, _ => trivial
| cons .., _, _, h, ⟨a, b⟩ => ⟨Nat.le_trans h a, b⟩

theorem deriv_lt {x : Index xs} :
    {p : Raw α xs} → {n : Nat} → NF s p n → pos x < n → deriv s x p = const s.zero
| const _, _, _, _ => rfl
| cons y p q, n, ⟨h, _, _, hq⟩, l => by
  have : x ≠ y := by rintro rfl; lia
  rw [deriv, ite_eq_right this]
  exact deriv_lt hq (by lia)

theorem deriv_nf (x : Index xs) : {p : Raw α xs} → {n : Nat} → NF s p n → NF s (deriv s x p) 0
| const _, _, _ => trivial
| cons y p q, n, ⟨_, _, hp, hq⟩ => by
  rw [deriv]; split
  · exact hp
  · exact deriv_nf x hq

/-- Uniqueness of normal forms. -/
protected theorem ext {p q : Raw α xs} {m n : Nat} (hp : NF s p m) (hq : NF s q n)
    (e : constTerm p = constTerm q) (d : ∀ x, deriv s x p = deriv s x q) : p = q := by
  induction p generalizing q m n with
  | const a =>
    cases q with
    | const b => exact congrArg _ e
    | cons y q q' => have := d y; simp only [deriv, ite_true] at this; exact absurd this.symm hq.2.1
  | cons x p p' _ ih =>
    cases q with
    | const b => have := d x; simp only [deriv, ite_true] at this; exact absurd this hp.2.1
    | cons y q q' =>
      obtain ⟨_, hp0, _, hp'⟩ := hp
      obtain ⟨_, hq0, _, hq'⟩ := hq
      have hxy : x = y := by
        apply pos_inj
        apply Nat.le_antisymm
        · refine Nat.le_of_not_lt fun h => ?_
          have hne : y ≠ x := by rintro rfl; lia
          have := d y
          simp only [deriv, ite_true, ite_eq_right hne] at this
          rw [deriv_lt hp' (by lia)] at this
          exact hq0 this.symm
        · refine Nat.le_of_not_lt fun h => ?_
          have hne : x ≠ y := by rintro rfl; lia
          have := d x
          simp only [deriv, ite_true, ite_eq_right hne] at this
          rw [deriv_lt hq' (by lia)] at this
          exact hp0 this
      subst hxy
      have h1 := d x
      simp only [deriv, ite_true] at h1
      subst h1
      rw [ih hp' hq' e fun z => ?_]
      by_cases hz : z = x
      · subst hz; rw [deriv_lt hp' (by lia), deriv_lt hq' (by lia)]
      · have := d z; simpa only [deriv, ite_eq_right hz] using this

end Uniqueness

section Ops
variable {α ι : Type _} {xs : List ι} (s : UnitalRigSig α) [DecidableEq α]

/-- `p * x + q`, without a zero branch. -/
@[expose] public def mk (x : Index xs) (p q : Raw α xs) : Raw α xs :=
  if p = const s.zero then q else cons x p q

/-- Add a constant on the left. -/
@[expose] public def addConst (a : α) : Raw α xs → Raw α xs
| const b => const (s.add a b)
| cons x p q => cons x p (addConst a q)

/-- Add `p * x + p'`, given the functions that add `p` and `p'`. -/
@[expose] public def addCons (x : Index xs) (p : Raw α xs) (f f' : Raw α xs → Raw α xs) :
    Raw α xs → Raw α xs
| const b => cons x p (f' (const b))
| cons y q q' =>
  if pos x < pos y then cons x p (f' (cons y q q'))
  else if x = y then mk s x (f q) (f' q')
  else cons y q (addCons x p f f' q')

/-- Addition. -/
@[expose] public def add : Raw α xs → Raw α xs → Raw α xs
| const a => addConst s a
| cons x p p' => addCons s x p (add p) (add p')

/-- Multiplication by a constant on the right. -/
@[expose] public def mulConst (c : α) : Raw α xs → Raw α xs
| const a => const (s.mul a c)
| cons x p q => mk s x (mulConst c p) (mulConst c q)

/-- Multiplication. -/
@[expose] public def mul (p : Raw α xs) : Raw α xs → Raw α xs
| const c => mulConst s c p
| cons x q q' => add s (mk s x (mul p q) (const s.zero)) (mul p q')

end Ops

section Rules
variable {α ι : Type _} {xs : List ι} {s : UnitalRigSig α} [DecidableEq α]

theorem mk_nf {x : Index xs} {p q : Raw α xs} {n} (h : n ≤ pos x) (hp : NF s p 0)
    (hq : NF s q (pos x + 1)) : NF s (mk s x p q) n := by
  rw [mk]; split
  · exact hq.mono (by lia)
  · next h0 => exact ⟨h, h0, hp, hq⟩

theorem deriv_mk {x : Index xs} {p q : Raw α xs} (hq : NF s q (pos x + 1)) (z) :
    deriv s z (mk s x p q) = if z = x then p else deriv s z q := by
  rw [mk]; split
  · next h0 => split
               · next h => subst h; rw [h0, deriv_lt hq (by lia)]
               · rfl
  · rfl

theorem constTerm_mk (x : Index xs) (p q : Raw α xs) : constTerm (mk s x p q) = constTerm q := by
  rw [mk]; split <;> rfl

end Rules

section AddConst
variable {α ι : Type _} {xs : List ι} {s : UnitalRigSig α}

theorem addConst_nf (a) : {p : Raw α xs} → {n : Nat} → NF s p n → NF s (addConst s a p) n
| const _, _, _ => trivial
| cons .., _, ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, addConst_nf a h4⟩

theorem deriv_addConst (a z) : (p : Raw α xs) → deriv s z (addConst s a p) = deriv s z p
| const _ => rfl
| cons x p q => by rw [addConst, deriv, deriv, deriv_addConst a z q]

theorem constTerm_addConst (a) : (p : Raw α xs) → constTerm (addConst s a p) = s.add a (constTerm p)
| const _ => rfl
| cons _ _ q => constTerm_addConst a q

end AddConst

section Closure
variable {α ι : Type _} {xs : List ι} {s : UnitalRigSig α} [DecidableEq α]

theorem add_nf {p : Raw α xs} : ∀ {q : Raw α xs} {n}, NF s p n → NF s q n → NF s (add s p q) n := by
  induction p with
  | const a => intro q n _ hq; exact addConst_nf a hq
  | cons x p p' ih ih' =>
    intro q
    induction q with
    | const b => intro n hp _; exact ⟨hp.1, hp.2.1, hp.2.2.1, ih' hp.2.2.2 trivial⟩
    | cons y q q' _ jh' =>
      intro n hp hq
      show NF s (addCons ..) n
      rw [addCons]
      split
      · next h => exact ⟨hp.1, hp.2.1, hp.2.2.1, ih' hp.2.2.2 ⟨h, hq.2⟩⟩
      · split
        · next h => subst h; exact mk_nf hp.1 (ih hp.2.2.1 hq.2.2.1) (ih' hp.2.2.2 hq.2.2.2)
        · next h h' =>
          have : pos y ≠ pos x := fun e => h' (pos_inj e).symm
          exact ⟨hq.1, hq.2.1, hq.2.2.1, jh' ⟨by lia, hp.2⟩ hq.2.2.2⟩

theorem constTerm_add (p : Raw α xs) :
    ∀ q, constTerm (add s p q) = s.add (constTerm p) (constTerm q) := by
  induction p with
  | const a => exact constTerm_addConst a
  | cons x p p' _ ih' =>
    intro q
    induction q with
    | const b => exact ih' _
    | cons y q q' _ jh' =>
      show constTerm (addCons ..) = _
      rw [addCons]
      split
      · exact ih' _
      · split
        · rw [constTerm_mk]; exact ih' _
        · exact jh'

theorem mulConst_nf (c) : {p : Raw α xs} → {n : Nat} → NF s p n → NF s (mulConst s c p) n
| const _, _, _ => trivial
| cons .., _, ⟨h1, _, h3, h4⟩ => mk_nf h1 (mulConst_nf c h3) (mulConst_nf c h4)

theorem constTerm_mulConst (c) : (p : Raw α xs) → constTerm (mulConst s c p) = s.mul (constTerm p) c
| const _ => rfl
| cons _ _ q => (constTerm_mk ..).trans (constTerm_mulConst c q)

theorem mul_nf {p : Raw α xs} (hp : NF s p 0) :
    {q : Raw α xs} → {n : Nat} → NF s q n → NF s (mul s p q) 0
| const c, _, _ => mulConst_nf c hp
| cons .., _, ⟨_, _, h3, h4⟩ => add_nf (mk_nf (Nat.zero_le _) (mul_nf hp h3) trivial) (mul_nf hp h4)

end Closure

section Laws
variable {α ι : Type _} {xs : List ι} {s : UnitalRigSig α} [DecidableEq α] [UnitalRig s]

theorem zero_add : (p : Raw α xs) → add s (const s.zero) p = p
| const _ => congrArg const (op_left_id s.add _)
| cons x p q => congrArg (cons x p) (zero_add q)

theorem add_zero : (p : Raw α xs) → add s p (const s.zero) = p
| const _ => congrArg const (op_right_id s.add _)
| cons x p q => congrArg (cons x p) (add_zero q)

theorem deriv_add {p : Raw α xs} (z) :
    ∀ {q : Raw α xs} {m n}, NF s p m → NF s q n →
      deriv s z (add s p q) = add s (deriv s z p) (deriv s z q) := by
  induction p with
  | const a => intro q m n _ _; exact (deriv_addConst a z q).trans (zero_add _).symm
  | cons x p p' _ ih' =>
    intro q
    induction q with
    | const b =>
      intro m n hp _
      show deriv s z (cons x p (add s p' (const b))) =
        add s (deriv s z (cons x p p')) (const s.zero)
      rw [add_zero]; simp only [deriv]
      split
      · rfl
      · exact (ih' hp.2.2.2 (nf_const b 0)).trans (add_zero _)
    | cons y q q' _ jh' =>
      intro m n hp hq
      show deriv s z (addCons ..) = _
      rw [addCons]
      split
      · next h =>
        rw [deriv, deriv.eq_def s z (cons x p p')]
        dsimp only
        split
        · next e =>
          subst e
          rw [deriv_lt (p:=cons y q q') (n:=pos y) ⟨Nat.le_refl _, hq.2⟩ h, add_zero]
        · exact ih' hp.2.2.2 hq
      · split
        · next h =>
          subst h
          rw [deriv_mk (add_nf hp.2.2.2 hq.2.2.2), deriv, deriv]
          split
          · rfl
          · exact ih' hp.2.2.2 hq.2.2.2
        · next h h' =>
          have : pos y ≠ pos x := fun e => h' (pos_inj e).symm
          rw [deriv, deriv.eq_def s z (cons y q q')]
          dsimp only
          split
          · next e =>
            subst e
            rw [deriv_lt (p:=cons x p p') (n:=pos x) ⟨Nat.le_refl _, hp.2⟩ (by lia), zero_add]
          · exact jh' hp hq.2.2.2

theorem deriv_mulConst (c z) :
    {p : Raw α xs} → {n : Nat} → NF s p n → deriv s z (mulConst s c p) = mulConst s c (deriv s z p)
| const _, _, _ => congrArg const (op_left_nil s.mul c).symm
| cons x p q, _, ⟨_, _, _, h4⟩ => by
  rw [mulConst, deriv_mk (mulConst_nf c h4), deriv]
  split
  · rfl
  · exact deriv_mulConst c z h4

theorem mulConst_zero : (p : Raw α xs) → mulConst s s.zero p = const s.zero
| const _ => congrArg const (op_right_nil s.mul _)
| cons x p q => by rw [mulConst, mulConst_zero p, mulConst_zero q, mk, ite_eq_left rfl]

theorem constTerm_mul (p : Raw α xs) :
    (q : Raw α xs) → constTerm (mul s p q) = s.mul (constTerm p) (constTerm q)
| const c => constTerm_mulConst c p
| cons x q q' => by
  rw [mul, constTerm_add, constTerm_mk, constTerm_mul p q', constTerm, constTerm]
  exact op_left_id s.add _

theorem deriv_mul {p : Raw α xs} (hp : NF s p 0) (z) : {q : Raw α xs} → {n : Nat} → NF s q n →
    deriv s z (mul s p q) = add s (mul s p (deriv s z q)) (mulConst s (constTerm q) (deriv s z p))
| const c, _, _ => by
  rw [mul, deriv_mulConst c z hp, deriv, mul, mulConst_zero, zero_add]; rfl
| cons y q q', _, ⟨_, _, h3, h4⟩ => by
  rw [mul, deriv_add z (mk_nf (n:=0) (Nat.zero_le _) (mul_nf hp h3) (nf_const _ _)) (mul_nf hp h4),
    deriv_mk (nf_const _ _), deriv_mul hp z h4, deriv.eq_def s z (cons y q q')]
  dsimp only
  split
  · next e => subst e; rw [deriv_lt h4 (Nat.lt_succ_self _), mul, mulConst_zero, zero_add]; rfl
  · rw [deriv, zero_add]; rfl

end Laws

section EvalDef
variable {α ι : Type _} {xs : List ι} {β : Type _} (t : UnitalRigSig β) (c : α → β)
  (f : Index xs → β)

/-- Evaluation, where `c` sends the coefficients to `β`. -/
def eval : Raw α xs → β
| .const a => c a
| .cons x p q => t.add (t.mul (eval p) (f x)) (eval q)

end EvalDef

section EvalAddConst
variable {α ι : Type _} {xs : List ι} {s : UnitalRigSig α} {β : Type _} (t : UnitalRigSig β)
  [UnitalRig t] (c : α → β) [hc : UnitalRigHom s t c] (f : Index xs → β)

theorem eval_addConst (a) :
    (p : Raw α xs) → (addConst s a p).eval t c f = t.add (c a) (p.eval t c f)
| .const b => hc.add_hom a b
| .cons x p q => by
  show t.add _ (eval t c f (addConst s a q)) = t.add _ (t.add _ _)
  rw [eval_addConst a q]; reflect t.toAddMonoidSig

end EvalAddConst

section Eval
variable {α ι : Type _} {xs : List ι} {s : UnitalRigSig α} [DecidableEq α] {β : Type _}
  (t : UnitalRigSig β) [UnitalRig t] (c : α → β) [hc : UnitalRigHom s t c] (f : Index xs → β)

theorem eval_mk (x : Index xs) (p q : Raw α xs) :
    (mk s x p q).eval t c f = t.add (t.mul (p.eval t c f) (f x)) (q.eval t c f) := by
  rw [mk]; split
  · next h =>
    have : (const s.zero : Raw α xs).eval t c f = t.zero := hc.zero_hom
    rw [h, this, op_left_nil t.mul, op_left_id t.add]
  · rfl

theorem eval_add (p : Raw α xs) :
    ∀ q, (add s p q).eval t c f = t.add (p.eval t c f) (q.eval t c f) := by
  induction p with
  | const a => exact eval_addConst t c f a
  | cons x p p' ih ih' =>
    intro q
    induction q with
    | const b =>
      show t.add _ (eval t c f (add s p' _)) = t.add (t.add _ _) _
      rw [ih', op_assoc t.add]
    | cons y q q' _ jh' =>
      show eval t c f (addCons ..) = _
      rw [addCons]
      split
      · show t.add _ (eval t c f (add s p' _)) = t.add (t.add _ _) _
        rw [ih', op_assoc t.add]
      · split
        · next h =>
          subst h
          rw [eval_mk, ih, ih', op_right_distrib t.mul]
          show _ = t.add (t.add _ _) (t.add _ _)
          reflect t.toAddMonoidSig
        · show t.add _ (eval t c f (addCons ..)) = t.add _ (t.add _ _)
          have : eval t c f (addCons s x p (add s p) (add s p') q') = _ := jh'
          rw [this]; reflect t.toAddMonoidSig

end Eval

section EvalMul
variable {α ι : Type _} {xs : List ι} {s : UnitalRigSig α} [DecidableEq α] {β : Type _}
  (t : UnitalRigSig β) [UnitalRig t] (c : α → β) [hc : UnitalRigHom s t c] (f : Index xs → β)
  (central : ∀ a x, t.mul (c a) x = t.mul x (c a))
include central

/- The only place where the coefficients have to commute with everything. -/
theorem eval_mulConst (a) :
    (p : Raw α xs) → (mulConst s a p).eval t c f = t.mul (p.eval t c f) (c a)
| .const b => hc.mul_hom b a
| .cons x p q => by
  rw [mulConst, eval_mk, eval_mulConst a p, eval_mulConst a q, eval, op_right_distrib t.mul,
    op_assoc t.mul, central, op_assoc t.mul]

theorem eval_mul (p : Raw α xs) :
    (q : Raw α xs) → (mul s p q).eval t c f = t.mul (p.eval t c f) (q.eval t c f)
| .const b => eval_mulConst t c f central b p
| .cons x q q' => by
  have : (const s.zero : Raw α xs).eval t c f = t.zero := hc.zero_hom
  rw [mul, eval_add, eval_mk, eval_mul p q, eval_mul p q', this, eval, op_left_distrib t.mul,
    op_right_id t.add, op_assoc t.mul]

end EvalMul

section Lift
variable {α ι : Type _} {xs : List ι} {s : UnitalRigSig α}

/-- The same tree over a longer list. -/
@[expose] public def lift (y : ι) : Raw α xs → Raw α (y :: xs)
| const a => const a
| cons x p q => cons x.tail (lift y p) (lift y q)

theorem lift_nf (y : ι) : {p : Raw α xs} → {n : Nat} → NF s p n → NF s (lift y p) (n + 1)
| const _, _, _ => trivial
| cons x p q, _, ⟨h1, h2, h3, h4⟩ =>
  ⟨Nat.succ_le_succ h1,
    fun h => h2 (by cases p with | const => exact congrArg const (const.inj h) | cons => cases h),
    (lift_nf y h3).mono (Nat.zero_le _), lift_nf y h4⟩

theorem eval_lift {β : Type _} (t : UnitalRigSig β) (c : α → β) (y : ι) (f : Index (y :: xs) → β) :
    (p : Raw α xs) → (lift y p).eval t c f = p.eval t c (fun i => f i.tail)
| const _ => rfl
| cons x p q => by simp only [lift, eval, eval_lift t c y f p, eval_lift t c y f q]

theorem constTerm_lift (y : ι) : (p : Raw α xs) → (lift y p).constTerm = p.constTerm
| const _ => rfl
| cons _ _ q => constTerm_lift y q

theorem deriv_lift_tail (y : ι) (z) :
    (p : Raw α xs) → (lift y p).deriv s z.tail = (p.deriv s z).lift y
| const _ => rfl
| cons x p q => by
  simp only [lift, deriv, deriv_lift_tail y z q, Index.tail.injEq]
  split <;> rfl

theorem deriv_lift_head (y : ι) : (p : Raw α xs) → (lift y p).deriv s .head = const s.zero
| const _ => rfl
| cons x p q => by simpa only [lift, deriv, reduceCtorEq, ite_false] using deriv_lift_head y q

end Lift
end Raw
end NCPoly

/-- Noncommutative polynomials over `s`: trees in normal form. -/
public structure NCPoly {α ι : Type _} (s : UnitalRigSig α) (xs : List ι) where
  /-- The tree. -/
  val : NCPoly.Raw α xs
  /-- It is in normal form. -/
  nf : val.NF s 0

namespace NCPoly

section Basic
variable {α ι : Type _} {s : UnitalRigSig α} {xs : List ι}

public protected theorem eq : {p q : NCPoly s xs} → p.val = q.val → p = q
| ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

public instance instDecidableEq [DecidableEq α] : DecidableEq (NCPoly s xs)
| ⟨a,_⟩, ⟨b,_⟩ =>
  match (inferInstance : Decidable (a = b)) with
  | isTrue h => isTrue (NCPoly.eq h)
  | isFalse h => isFalse fun | rfl => h rfl

/-- The constant term. -/
def constTerm (p : NCPoly s xs) : α := p.val.constTerm

/-- The derivative: the words that end in `x`, without that `x`. -/
def deriv (x : Index xs) (p : NCPoly s xs) : NCPoly s xs :=
  ⟨p.val.deriv s x, by exact Raw.deriv_nf x p.nf⟩

/-- Constants. -/
@[expose] public def const (c : α) : NCPoly s xs := ⟨.const c, by exact trivial⟩

@[simp] theorem constTerm_const (c) : constTerm (const c : NCPoly s xs) = c := rfl
@[simp] theorem deriv_const (z c) : deriv z (const c : NCPoly s xs) = const s.zero := rfl

protected theorem ext {p q : NCPoly s xs} (e : constTerm p = constTerm q)
    (d : ∀ x, deriv x p = deriv x q) : p = q :=
  NCPoly.eq <| Raw.ext p.nf q.nf e fun x => congrArg val (d x)

/-- Induction on derivatives. -/
theorem ind {P : NCPoly s xs → Prop} (h0 : P (const s.zero))
    (h : ∀ p, (∀ x, P (deriv x p)) → P p) (p : NCPoly s xs) : P p := by
  suffices H : ∀ (p : Raw α xs) (n) (hp : p.NF s n) (x), P ⟨p.deriv s x, Raw.deriv_nf x hp⟩ from
    h p (H p.val 0 p.nf)
  intro p
  induction p with
  | const c => intro _ _ _; exact h0
  | cons y p q ih ih' =>
    intro n hp x
    by_cases e : x = y
    · have : Raw.deriv s x (.cons y p q) = p := ite_eq_left e
      simp only [this]
      exact h ⟨p, hp.2.2.1⟩ (ih 0 hp.2.2.1)
    · have : Raw.deriv s x (.cons y p q) = q.deriv s x := ite_eq_right e
      simp only [this]
      exact ih' _ hp.2.2.2 x

/-- The same polynomial with one more variable. -/
@[expose] public def lift (y : ι) (p : NCPoly s xs) : NCPoly s (y :: xs) :=
  ⟨p.val.lift y, by exact (Raw.lift_nf y p.nf).mono (Nat.zero_le _)⟩

theorem constTerm_lift (y : ι) (p : NCPoly s xs) : constTerm (lift y p) = constTerm p :=
  Raw.constTerm_lift ..
theorem deriv_lift_tail (y : ι) (z) (p : NCPoly s xs) :
    deriv (.tail z) (lift y p) = lift y (deriv z p) := NCPoly.eq (Raw.deriv_lift_tail ..)
theorem deriv_lift_head (y : ι) (p : NCPoly s xs) : deriv .head (lift y p) = const s.zero :=
  NCPoly.eq (Raw.deriv_lift_head ..)
theorem lift_const (y : ι) (c) : lift y (const c : NCPoly s xs) = const c := rfl

end Basic

section Ops
variable {α ι : Type _} {s : UnitalRigSig α} {xs : List ι} [DecidableEq α]

/-- Addition. -/
@[expose] public def add (p q : NCPoly s xs) : NCPoly s xs :=
  ⟨p.val.add s q.val, by exact Raw.add_nf p.nf q.nf⟩

/-- Multiplication by a constant on the right. -/
@[expose] public def mulConst (c : α) (p : NCPoly s xs) : NCPoly s xs :=
  ⟨p.val.mulConst s c, by exact Raw.mulConst_nf c p.nf⟩

/-- Multiplication. -/
@[expose] public def mul (p q : NCPoly s xs) : NCPoly s xs :=
  ⟨p.val.mul s q.val, by exact Raw.mul_nf p.nf q.nf⟩

/-- The variable at a position. -/
@[expose] public def var (x : Index xs) : NCPoly s xs :=
  ⟨.mk s x (.const s.one) (.const s.zero), by exact Raw.mk_nf (Nat.zero_le _) trivial trivial⟩

/-- The signature of noncommutative polynomials. -/
@[expose] public def sig (s : UnitalRigSig α) (xs : List ι) : UnitalRigSig (NCPoly s xs) where
  add := NCPoly.add
  mul := NCPoly.mul
  zero := NCPoly.const s.zero
  one := NCPoly.const s.one

@[simp] theorem constTerm_add (p q : NCPoly s xs) :
    constTerm (add p q) = s.add (constTerm p) (constTerm q) := Raw.constTerm_add ..
@[simp] theorem constTerm_mulConst (c) (p : NCPoly s xs) :
    constTerm (mulConst c p) = s.mul (constTerm p) c := Raw.constTerm_mulConst ..
@[simp] theorem constTerm_var (x) : constTerm (var x : NCPoly s xs) = s.zero := Raw.constTerm_mk ..
theorem mul_const (p : NCPoly s xs) (c) : mul p (const c) = mulConst c p := rfl

theorem deriv_var (z x) :
    deriv z (var x : NCPoly s xs) = if z = x then const s.one else const s.zero := by
  apply NCPoly.eq; refine (Raw.deriv_mk (Raw.nf_const _ _) z).trans ?_; split <;> rfl

end Ops

section Laws
variable {α ι : Type _} {s : UnitalRigSig α} {xs : List ι} [DecidableEq α] [UnitalRig s]

@[simp] theorem constTerm_mul (p q : NCPoly s xs) :
    constTerm (mul p q) = s.mul (constTerm p) (constTerm q) := Raw.constTerm_mul ..
@[simp] theorem deriv_add (z) (p q : NCPoly s xs) :
    deriv z (add p q) = add (deriv z p) (deriv z q) := NCPoly.eq (Raw.deriv_add z p.nf q.nf)
@[simp] theorem deriv_mulConst (z c) (p : NCPoly s xs) :
    deriv z (mulConst c p) = mulConst c (deriv z p) := NCPoly.eq (Raw.deriv_mulConst c z p.nf)
/-- The product rule. -/
@[simp] theorem deriv_mul (z) (p q : NCPoly s xs) :
    deriv z (mul p q) = add (mul p (deriv z q)) (mulConst (constTerm q) (deriv z p)) :=
  NCPoly.eq (Raw.deriv_mul p.nf z q.nf)
@[simp] theorem zero_add (p : NCPoly s xs) : add (const s.zero) p = p := NCPoly.eq (Raw.zero_add _)
@[simp] theorem add_zero (p : NCPoly s xs) : add p (const s.zero) = p := NCPoly.eq (Raw.add_zero _)
@[simp] theorem mulConst_zero (p : NCPoly s xs) : mulConst s.zero p = const s.zero :=
  NCPoly.eq (Raw.mulConst_zero _)
@[simp] theorem zero_mulConst (c) : mulConst c (const s.zero : NCPoly s xs) = const s.zero :=
  NCPoly.eq (congrArg Raw.const (op_left_nil s.mul c))
@[simp] theorem mul_zero (p : NCPoly s xs) : mul p (const s.zero) = const s.zero := mulConst_zero p

theorem add_comm (p q : NCPoly s xs) : add p q = add q p := by
  induction p using ind generalizing q with
  | h0 => simp
  | h p ih =>
    refine NCPoly.ext ?_ fun x => by simp only [deriv_add, ih]
    · simp only [constTerm_add]; exact op_comm s.add ..

theorem add_assoc (p q r : NCPoly s xs) : add (add p q) r = add p (add q r) := by
  induction p using ind generalizing q r with
  | h0 => simp
  | h p ih =>
    refine NCPoly.ext ?_ fun x => by simp only [deriv_add, ih]
    · simp only [constTerm_add]; exact op_assoc s.add ..

theorem mulConst_add (c) (p q : NCPoly s xs) :
    mulConst c (add p q) = add (mulConst c p) (mulConst c q) := by
  induction p using ind generalizing q with
  | h0 => simp
  | h p ih =>
    refine NCPoly.ext ?_ fun x => by simp only [deriv_add, deriv_mulConst, ih]
    · simp only [constTerm_add, constTerm_mulConst]; exact op_right_distrib s.mul ..

theorem add_mulConst (a b) (p : NCPoly s xs) :
    mulConst (s.add a b) p = add (mulConst a p) (mulConst b p) := by
  induction p using ind with
  | h0 => simp
  | h p ih =>
    refine NCPoly.ext ?_ fun x => by simp only [deriv_add, deriv_mulConst, ih]
    · simp only [constTerm_add, constTerm_mulConst]; exact op_left_distrib s.mul ..

theorem mulConst_mulConst (a b) (p : NCPoly s xs) :
    mulConst b (mulConst a p) = mulConst (s.mul a b) p := by
  induction p using ind with
  | h0 => simp
  | h p ih =>
    refine NCPoly.ext ?_ fun x => by simp only [deriv_mulConst, ih]
    · simp only [constTerm_mulConst]; exact op_assoc s.mul ..

theorem mulConst_one (p : NCPoly s xs) : mulConst s.one p = p := by
  induction p using ind with
  | h0 => simp
  | h p ih =>
    refine NCPoly.ext ?_ fun x => by simp only [deriv_mulConst, ih]
    · simp only [constTerm_mulConst]; exact op_right_id s.mul ..

instance : CommMonoid (⟨⟨add⟩, const s.zero⟩ : MonoidSig (NCPoly s xs)) where
  op_assoc := add_assoc
  op_comm := add_comm
  op_right_id := add_zero

theorem cross (p q r t : NCPoly s xs) : add (add p q) (add r t) = add (add p r) (add q t) := by
  rw [add_assoc, add_assoc, ← add_assoc q, add_comm q, add_assoc]

theorem mul_add (p q r : NCPoly s xs) : mul p (add q r) = add (mul p q) (mul p r) := by
  induction q using ind generalizing r with
  | h0 => simp
  | h q ih =>
    refine NCPoly.ext ?_ fun x => ?_
    · simp only [constTerm_add, constTerm_mul]; exact op_left_distrib s.mul ..
    simp only [deriv_add, deriv_mul, ih, constTerm_add, add_mulConst]; exact cross ..

theorem add_mul (p q r : NCPoly s xs) : mul (add p q) r = add (mul p r) (mul q r) := by
  induction r using ind with
  | h0 => simp
  | h r ih =>
    refine NCPoly.ext ?_ fun x => ?_
    · simp only [constTerm_add, constTerm_mul]; exact op_right_distrib s.mul ..
    simp only [deriv_add, deriv_mul, ih, mulConst_add]; exact cross ..

theorem mul_mulConst (c) (p q : NCPoly s xs) : mul p (mulConst c q) = mulConst c (mul p q) := by
  induction q using ind with
  | h0 => simp
  | h q ih =>
    refine NCPoly.ext ?_ fun x => ?_
    · simp only [constTerm_mulConst, constTerm_mul]; exact (op_assoc s.mul ..).symm
    simp only [deriv_mulConst, deriv_mul, ih, mulConst_add, constTerm_mulConst, mulConst_mulConst]

theorem mul_assoc (p q r : NCPoly s xs) : mul (mul p q) r = mul p (mul q r) := by
  induction r using ind with
  | h0 => simp
  | h r ih =>
    refine NCPoly.ext (by simp only [constTerm_mul]; exact op_assoc s.mul ..) fun x => ?_
    simp only [deriv_mul, ih, mulConst_add, mul_add, mul_mulConst, constTerm_mul, mulConst_mulConst,
      add_assoc]

theorem one_mul (p : NCPoly s xs) : mul (const s.one) p = p := by
  induction p using ind with
  | h0 => simp
  | h p ih =>
    refine NCPoly.ext ?_ fun x => by simp [ih]
    · simp only [constTerm_mul, constTerm_const]; exact op_left_id s.mul ..

theorem zero_mul (p : NCPoly s xs) : mul (const s.zero) p = const s.zero := by
  induction p using ind with
  | h0 => simp
  | h p ih =>
    refine NCPoly.ext ?_ fun x => by simp [ih]
    · simp only [constTerm_mul, constTerm_const]; exact op_left_nil s.mul ..

instance instUnitalRig : UnitalRig (sig s xs) where
  add_assoc := add_assoc
  add_comm := add_comm
  add_right_id := add_zero
  mul_assoc := mul_assoc
  mul_left_distrib := mul_add
  mul_right_distrib := add_mul
  mul_left_id := one_mul
  mul_right_id := mulConst_one
  mul_left_zero := zero_mul
  mul_right_zero := mul_zero

/-- A tree is made of its parts. -/
theorem cons_eq {x : Index xs} {p q : Raw α xs} {n} (h : (Raw.cons x p q).NF s n) :
    (⟨.cons x p q, h.mono (Nat.zero_le _)⟩ : NCPoly s xs) = add (mul ⟨p, h.2.2.1⟩ (var x)) ⟨q,
      h.2.2.2.mono (Nat.zero_le _)⟩ := by
  apply NCPoly.ext
  · simp only [constTerm_add, constTerm_mul, constTerm_var]
    exact ((congrArg (s.add · _) (op_right_nil s.mul _)).trans (op_left_id s.add _)).symm
  · intro z
    simp only [deriv_add, deriv_mul, constTerm_var, mulConst_zero, add_zero, deriv_var]
    apply NCPoly.eq
    by_cases e : z = x
    · subst e
      simp only [ite_true, mul_const, mulConst_one]
      show Raw.deriv s z (.cons z p q) = Raw.add s p (Raw.deriv s z q)
      rw [Raw.deriv_lt h.2.2.2 (Nat.lt_succ_self _), Raw.add_zero]; exact ite_eq_left rfl
    · simp only [ite_eq_right e, mul_zero, zero_add]
      exact ite_eq_right e

/-- Addition cancels when it does for the coefficients. -/
theorem add_right_cancel [OpRightCancel s.add] (r : NCPoly s xs) {p q : NCPoly s xs}
    (h : add p r = add q r) : p = q := by
  induction r using ind generalizing p q with
  | h0 => rwa [add_zero, add_zero] at h
  | h r ih =>
    refine NCPoly.ext (op_right_cancel s.add (constTerm r) ?_) fun x => ih x ?_
    · rw [← constTerm_add, ← constTerm_add, h]
    · rw [← deriv_add, ← deriv_add, h]

instance instCancel [OpRightCancel s.add] : OpRightCancel (sig s xs).add :=
  ⟨fun r _ _ => add_right_cancel r⟩

theorem lift_add (y : ι) (p q : NCPoly s xs) : lift y (add p q) = add (lift y p) (lift y q) := by
  induction p using ind generalizing q with
  | h0 => rw [lift_const, zero_add, zero_add]
  | h p ih =>
    refine NCPoly.ext (by simp only [constTerm_lift, constTerm_add]) fun x => ?_
    cases x with
    | head => simp only [deriv_add, deriv_lift_head, add_zero]
    | tail x => simp only [deriv_add, deriv_lift_tail, ih]

theorem lift_mulConst (y : ι) (c) (p : NCPoly s xs) :
    lift y (mulConst c p) = mulConst c (lift y p) := by
  induction p using ind with
  | h0 => rw [zero_mulConst, lift_const, zero_mulConst]
  | h p ih =>
    refine NCPoly.ext (by simp only [constTerm_lift, constTerm_mulConst]) fun x => ?_
    cases x with
    | head => simp only [deriv_mulConst, deriv_lift_head, zero_mulConst]
    | tail x => simp only [deriv_mulConst, deriv_lift_tail, ih]

theorem lift_mul (y : ι) (p q : NCPoly s xs) : lift y (mul p q) = mul (lift y p) (lift y q) := by
  induction q using ind with
  | h0 => rw [mul_zero, lift_const, mul_zero]
  | h q ih =>
    refine NCPoly.ext (by simp only [constTerm_lift, constTerm_mul]) fun x => ?_
    cases x with
    | head => simp only [deriv_mul, deriv_lift_head, mul_zero, zero_mulConst, add_zero]
    | tail x => simp only [deriv_mul, deriv_lift_tail, ih, lift_add, lift_mulConst, constTerm_lift]

instance (y : ι) : UnitalRigHom (sig s xs) (sig s (y :: xs)) (lift y) where
  add_hom := lift_add y
  mul_hom := lift_mul y
  zero_hom := rfl
  one_hom := rfl

instance : UnitalRigHom s (sig s xs) NCPoly.const where
  add_hom _ _ := rfl
  mul_hom _ _ := rfl
  zero_hom := rfl
  one_hom := rfl

end Laws

section EvalAt
variable {α ι : Type _} {s : UnitalRigSig α} {xs : List ι} {β : Type _} (t : UnitalRigSig β)
  (c : α → β) (f : Index xs → β)

/-- Evaluation, where `c` sends the coefficients to `β`. -/
def evalAt (p : NCPoly s xs) : β := p.val.eval t c f

theorem evalAt_lift (y : ι) (f : Index (y :: xs) → β) (p : NCPoly s xs) :
    evalAt t c f (lift y p) = evalAt t c (fun i => f i.tail) p :=
  Raw.eval_lift ..

end EvalAt

section Hom
variable {α ι : Type _} {s : UnitalRigSig α} {xs : List ι} [DecidableEq α] {β : Type _}
  (t : UnitalRigSig β) [UnitalRig t] (c : α → β) [hc : UnitalRigHom s t c] (f : Index xs → β)

/-- Evaluation is a homomorphism when the coefficients commute with everything. -/
theorem evalAt_hom (central : ∀ a x, t.mul (c a) x = t.mul x (c a)) :
    UnitalRigHom (sig s xs) t (evalAt t c f) where
  add_hom p q := Raw.eval_add t c f p.val q.val
  mul_hom p q := Raw.eval_mul t c f central p.val q.val
  zero_hom := hc.zero_hom
  one_hom := hc.one_hom

theorem evalAt_var (x : Index xs) : evalAt t c f (var x : NCPoly s xs) = f x := by
  have h0 : (Raw.const s.zero : Raw α xs).eval t c f = t.zero := hc.zero_hom
  have h1 : (Raw.const s.one : Raw α xs).eval t c f = t.one := hc.one_hom
  exact (Raw.eval_mk ..).trans (by rw [h0, h1, op_left_id t.mul, op_right_id t.add])

end Hom

section Universal
variable {α ι : Type _} {s : UnitalRigSig α} {xs : List ι} [DecidableEq α] [UnitalRig s]
  {β : Type _} (t : UnitalRigSig β) (c : α → β)

/-- The universal property: a homomorphism is evaluation at its values on the generators. -/
theorem hom_eq_evalAt (h : NCPoly s xs → β) [hh : UnitalRigHom (sig s xs) t h]
    (w : ∀ a, h (const a) = c a) (p : NCPoly s xs) :
    h p = evalAt t c (fun i => h (var i)) p := by
  suffices H : ∀ (p : Raw α xs) n (hp : p.NF s n), h ⟨p, hp.mono (Nat.zero_le _)⟩ =
    p.eval t c (fun i => h (var i)) from H p.val 0 p.nf
  intro p
  induction p with
  | const a => intro _ _; exact w a
  | cons x p q ih ih' =>
    intro n hp
    rw [cons_eq hp, Raw.eval, ← ih 0 hp.2.2.1, ← ih' _ hp.2.2.2]
    exact (hh.add_hom ..).trans (congrArg (t.add · _) (hh.mul_hom ..))

end Universal
end NCPoly

end Equational.Internal
