/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import all BatteriesEquational.Reflection.NCPolynomial

open Equational Internal

/-! Noncommutative polynomials over `s` are the free unital rig on the positions of `xs` with a
homomorphism from `α` whose values commute with everything. -/

section Universal
variable {α β ι : Type _} [DecidableEq α] (s : UnitalRigSig α) [UnitalRig s] (t : UnitalRigSig β)
  (xs : List ι)

/-- They are a unital rig. -/
example : UnitalRig (NCPoly.sig s xs) := inferInstance

/-- Values for the constants and for the variables extend to a homomorphism. -/
example [UnitalRig t] (c : α → β) [UnitalRigHom s t c]
    (central : ∀ a x, t.mul (c a) x = t.mul x (c a)) (f : Index xs → β) :
    UnitalRigHom (NCPoly.sig s xs) t (NCPoly.evalAt t c f) := NCPoly.evalAt_hom t c f central

/-- Homomorphisms that agree on the constants and on the variables are equal. -/
example (g h : NCPoly s xs → β) [UnitalRigHom (NCPoly.sig s xs) t g]
    [UnitalRigHom (NCPoly.sig s xs) t h]
    (hc : ∀ a, g (.const a) = h (.const a)) (hv : ∀ i, g (.var i) = h (.var i)) : g = h := by
  funext a
  rw [NCPoly.hom_eq_evalAt t (fun a => h (.const a)) g hc a,
    NCPoly.hom_eq_evalAt t (fun a => h (.const a)) h (fun _ => rfl) a]
  simp only [hv]

/-- Addition cancels when it does for the coefficients. -/
example [OpRightCancel s.add] : OpRightCancel (NCPoly.sig s xs).add := inferInstance

end Universal

/-! Examples with natural number coefficients and two variables. -/

section Examples

set_option quotPrecheck false

local infixr:65 " ⊹ " => (NCPoly.sig Nat.sig [0,1]).add
local infixr:70 " ⋆ " => (NCPoly.sig Nat.sig [0,1]).mul
local notation "𝟙" => (NCPoly.sig Nat.sig [0,1]).one
local notation "𝕩" => NCPoly.var (s:=Nat.sig) (xs:=[0,1]) Index.head
local notation "𝕪" => NCPoly.var (s:=Nat.sig) (xs:=[0,1]) (Index.tail Index.head)

example : (𝕩 ⊹ 𝕪) ⋆ (𝕩 ⊹ 𝕪) = 𝕩 ⋆ 𝕩 ⊹ 𝕩 ⋆ 𝕪 ⊹ 𝕪 ⋆ 𝕩 ⊹ 𝕪 ⋆ 𝕪 := by decide +kernel

/-- The variables do not commute. -/
example : ¬ 𝕩 ⋆ 𝕪 = 𝕪 ⋆ 𝕩 := by decide +kernel

/-- Constants commute with the variables. -/
example : NCPoly.const 2 ⋆ 𝕩 = 𝕩 ⋆ NCPoly.const 2 := by decide +kernel

/-- The derivative keeps the words that end in the variable, and removes it there. -/
example : NCPoly.deriv .head (𝕪 ⋆ 𝕩 ⊹ 𝕩 ⊹ 𝕩 ⋆ 𝕪) = 𝕪 ⊹ 𝟙 := by decide +kernel

end Examples
