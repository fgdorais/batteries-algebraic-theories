/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesAlgebraicTheories.Instances
import BatteriesAlgebraicTheories.Reflection.CommMonoid

open Equational

section CommMonoid
variable {α : Type _} (s : MonoidSig α) [CommMonoid s] (a b c d : α)

local infix:70 " ⋆ " => s.op
local notation "e" => s.id

example : ((a ⋆ b) ⋆ (c ⋆ (e ⋆ d))) ⋆ a = (a ⋆ (a ⋆ e)) ⋆ ((b ⋆ c) ⋆ d) :=
  CommMonoid.reflect s [a,b,c,d] rfl

end CommMonoid

open Notation in
example (x y z : Nat) : x + (z + y) + 1 = 1 + (x + (0 + y)) + z :=
  CommMonoid.reflect Nat.sig.toAddMonoidSig [1,x,y,z] rfl
