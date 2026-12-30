/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesAlgebraicTheories.Instances
import BatteriesAlgebraicTheories.Theories

/-! Each implication between theories should be found by instance search. -/

open Equational

section Semigroup
variable {α : Type _} (s : SemigroupSig α)
example [CancelSemigroup s] : Semigroup s := inferInstance
example [CommSemigroup s] : Semigroup s := inferInstance
example [CancelCommSemigroup s] : CommSemigroup s := inferInstance
example [CancelCommSemigroup s] : CancelSemigroup s := inferInstance
end Semigroup

section Monoid
variable {α : Type _} (s : MonoidSig α)
example [Monoid s] : Semigroup s.toSemigroupSig := inferInstance
example [CommMonoid s] : Monoid s := inferInstance
example [CommMonoid s] : CommSemigroup s.toSemigroupSig := inferInstance
example [CancelMonoid s] : Monoid s := inferInstance
example [CancelMonoid s] : CancelSemigroup s.toSemigroupSig := inferInstance
example [CancelCommMonoid s] : CommMonoid s := inferInstance
example [CancelCommMonoid s] : CancelMonoid s := inferInstance
example [CancelCommMonoid s] : CancelCommSemigroup s.toSemigroupSig := inferInstance
end Monoid

section Group
variable {α : Type _} (s : GroupSig α)
example [Group s] : CancelMonoid s.toMonoidSig := inferInstance
example [CommGroup s] : Group s := inferInstance
example [CommGroup s] : CancelCommMonoid s.toMonoidSig := inferInstance
end Group

section Semiring
variable {α : Type _} (s : SemiringSig α)
example [Semiring s] : CommSemigroup s.toAddSemigroupSig := inferInstance
example [Semiring s] : Semigroup s.toMulSemigroupSig := inferInstance
example [CommSemiring s] : Semiring s := inferInstance
example [CommSemiring s] : CommSemigroup s.toMulSemigroupSig := inferInstance
end Semiring

section UnitalSemiring
variable {α : Type _} (s : UnitalSemiringSig α)
example [UnitalSemiring s] : Semiring s.toSemiringSig := inferInstance
example [UnitalSemiring s] : Monoid s.toMulMonoidSig := inferInstance
example [UnitalCommSemiring s] : UnitalSemiring s := inferInstance
example [UnitalCommSemiring s] : CommSemiring s.toSemiringSig := inferInstance
example [UnitalCommSemiring s] : CommMonoid s.toMulMonoidSig := inferInstance
end UnitalSemiring

section Rig
variable {α : Type _} (s : RigSig α)
example [Rig s] : Semiring s.toSemiringSig := inferInstance
example [Rig s] : CommMonoid s.toAddMonoidSig := inferInstance
example [CommRig s] : Rig s := inferInstance
example [CommRig s] : CommSemiring s.toSemiringSig := inferInstance
example [CancelRig s] : Rig s := inferInstance
example [CancelRig s] : CancelCommMonoid s.toAddMonoidSig := inferInstance
example [CancelCommRig s] : CommRig s := inferInstance
example [CancelCommRig s] : CancelRig s := inferInstance
end Rig

section UnitalRig
variable {α : Type _} (s : UnitalRigSig α)
example [UnitalRig s] : Rig s.toRigSig := inferInstance
example [UnitalRig s] : UnitalSemiring s.toUnitalSemiringSig := inferInstance
example [UnitalCommRig s] : UnitalRig s := inferInstance
example [UnitalCommRig s] : CommRig s.toRigSig := inferInstance
example [UnitalCommRig s] : UnitalCommSemiring s.toUnitalSemiringSig := inferInstance
example [CancelUnitalRig s] : UnitalRig s := inferInstance
example [CancelUnitalRig s] : CancelRig s.toRigSig := inferInstance
example [CancelUnitalCommRig s] : UnitalCommRig s := inferInstance
example [CancelUnitalCommRig s] : CancelUnitalRig s := inferInstance
example [CancelUnitalCommRig s] : CancelCommRig s.toRigSig := inferInstance
end UnitalRig

section Ring
variable {α : Type _} (s : RingSig α)
example [Ring s] : CancelRig s.toRigSig := inferInstance
example [Ring s] : CommGroup s.toAddGroupSig := inferInstance
example [CommRing s] : Ring s := inferInstance
example [CommRing s] : CancelCommRig s.toRigSig := inferInstance
end Ring

section UnitalRing
variable {α : Type _} (s : UnitalRingSig α)
example [UnitalRing s] : Ring s.toRingSig := inferInstance
example [UnitalRing s] : CancelUnitalRig s.toUnitalRigSig := inferInstance
example [UnitalCommRing s] : UnitalRing s := inferInstance
example [UnitalCommRing s] : CommRing s.toRingSig := inferInstance
example [UnitalCommRing s] : CancelUnitalCommRig s.toUnitalRigSig := inferInstance
end UnitalRing

section Category
variable {α : Type _} {β : α → α → Type _}
example (s : SemicategorySig β) [CancelSemicategory s] : Semicategory s := inferInstance
example (s : CategorySig β) [Category s] : Semicategory s.toSemicategorySig := inferInstance
example (s : CategorySig β) [CancelCategory s] : Category s := inferInstance
example (s : CategorySig β) [CancelCategory s] : CancelSemicategory s.toSemicategorySig := inferInstance
example (s : GroupoidSig β) [Groupoid s] : CancelCategory s.toCategorySig := inferInstance
end Category

example : UnitalRig Nat.sig := inferInstance
example : UnitalRig Int.sig.toUnitalRigSig := inferInstance
example : UnitalRing Rat.sig := inferInstance
