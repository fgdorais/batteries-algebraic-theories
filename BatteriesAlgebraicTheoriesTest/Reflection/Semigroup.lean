/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesAlgebraicTheories.Instances
import BatteriesAlgebraicTheories.Reflection.Semigroup

open Equational

section Semigroup
variable {α : Type _} (s : SemigroupSig α) [Semigroup s] (a b c d : α)

local infix:70 " ⋆ " => s.op

example : (a ⋆ b) ⋆ (c ⋆ d) = a ⋆ ((b ⋆ c) ⋆ d) :=
  Semigroup.reflect s [a,b,c,d] rfl

end Semigroup

open Notation in
example (x y z : Nat) : 1 + (x + y) + (z + y) = (1 + x + (y + z)) + y :=
  Semigroup.reflect Nat.sig.toAddSemigroupSig [1,x,y,z] rfl
