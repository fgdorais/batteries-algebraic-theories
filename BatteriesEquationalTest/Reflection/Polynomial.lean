/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import all BatteriesEquational.Reflection.Polynomial

open Equational Internal

/-! `α[xs]` is the free unital commutative rig on the positions of `xs` with a homomorphism from
`α`. -/

section Universal
variable {α β ι : Type _} [DecidableEq α] (s : UnitalRigSig α) [UnitalCommRig s]
  (t : UnitalRigSig β) (xs : List ι)

/-- It is a unital commutative rig. -/
example : UnitalCommRig (MPoly.sig s xs) := inferInstance

/-- Values for the constants and for the variables extend to a homomorphism. -/
example [UnitalCommRig t] (c : α → β) [UnitalRigHom s t c] (f : Index xs → β) :
    UnitalRigHom (MPoly.sig s xs) t (MPoly.evalAt t c f) := inferInstance

/-- Homomorphisms that agree on the constants and on the variables are equal. -/
example [UnitalCommRig t] (g h : MPoly s xs → β) [UnitalRigHom (MPoly.sig s xs) t g]
    [UnitalRigHom (MPoly.sig s xs) t h]
    (hc : ∀ a, g (.const s a) = h (.const s a)) (hv : ∀ i, g (.var s i) = h (.var s i)) : g =
      h := by
  have := UnitalRigHom.comp s (MPoly.sig s xs) t h (MPoly.const s)
  funext a
  rw [MPoly.hom_eq_evalAt t (fun a => h (.const s a)) g hc a,
    MPoly.hom_eq_evalAt t (fun a => h (.const s a)) h (fun _ => rfl) a]
  simp only [hv]

/-- Addition cancels when it does for the coefficients. -/
example [OpRightCancel s.add] : OpRightCancel (MPoly.sig s xs).add := inferInstance

end Universal

/-- `(x + 1) * (x + 1) = x * x + 2 * x + 1` over the natural numbers. -/
example : let s := MPoly.sig Nat.sig [()]; let x := MPoly.var (xs:=[()]) Nat.sig .head
    s.mul (s.add x s.one) (s.add x s.one) =
      s.add (s.mul x x) (s.add (s.mul (.const _ 2) x) s.one) := by
  decide +kernel
