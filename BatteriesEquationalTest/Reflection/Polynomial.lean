/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import all BatteriesEquational.Reflection.Polynomial

open Equational Internal

/-! `R[xs]` is the free unital commutative rig on the positions of `xs` with a homomorphism from `R`. -/

section Universal
variable {R S α : Type _} [DecidableEq R] (r : UnitalRigSig R) [UnitalCommRig r] (s : UnitalRigSig S) (xs : List α)

/-- It is a unital commutative rig. -/
example : UnitalCommRig (MPoly.sig r xs) := inferInstance

/-- Values for the constants and for the variables extend to a homomorphism. -/
example [UnitalCommRig s] (c : R → S) [UnitalRigHom r s c] (f : Index xs → S) : UnitalRigHom (MPoly.sig r xs) s (MPoly.evalAt s c f) := inferInstance

/-- Homomorphisms that agree on the constants and on the variables are equal. -/
example [UnitalCommRig s] (g h : MPoly r xs → S) [UnitalRigHom (MPoly.sig r xs) s g] [UnitalRigHom (MPoly.sig r xs) s h]
    (hc : ∀ a, g (.const r a) = h (.const r a)) (hv : ∀ i, g (.var r i) = h (.var r i)) : g = h := by
  have := UnitalRigHom.comp r (MPoly.sig r xs) s h (MPoly.const r)
  funext a
  rw [MPoly.hom_eq_evalAt s (fun a => h (.const r a)) g hc a, MPoly.hom_eq_evalAt s (fun a => h (.const r a)) h (fun _ => rfl) a]
  simp only [hv]

/-- Addition cancels when it does for the coefficients. -/
example [OpRightCancel r.add] : OpRightCancel (MPoly.sig r xs).add := inferInstance

end Universal

/-- `(x + 1) * (x + 1) = x * x + 2 * x + 1` over the natural numbers. -/
example : let s := MPoly.sig Nat.sig [()]; let x := MPoly.var (xs:=[()]) Nat.sig .head
    s.mul (s.add x s.one) (s.add x s.one) = s.add (s.mul x x) (s.add (s.mul (.const _ 2) x) s.one) := by decide +kernel
