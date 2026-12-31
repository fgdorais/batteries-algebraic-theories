/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Signatures

/-! Homomorphisms. Each class says that a function preserves the operations of a signature. The laws
of the theories play no role here. -/

namespace Equational

/-- Homomorphisms of semigroups: `h` preserves the operation. -/
public class SemigroupHom (s : SemigroupSig α) (t : SemigroupSig β) (h : α → β) : Prop where
  op_hom (x y) : h (s.op x y) = t.op (h x) (h y)
export SemigroupHom (op_hom)

/-- Homomorphisms of monoids: `h` preserves the operation and the identity element. -/
public class MonoidHom (s : MonoidSig α) (t : MonoidSig β) (h : α → β) : Prop
    extends SemigroupHom (no_index s.toSemigroupSig) (no_index t.toSemigroupSig) h where
  id_hom : h s.id = t.id
export MonoidHom (id_hom)

/-- Homomorphisms of groups: `h` preserves the operation, the identity element and inverses. -/
public class GroupHom (s : GroupSig α) (t : GroupSig β) (h : α → β) : Prop
    extends MonoidHom (no_index s.toMonoidSig) (no_index t.toMonoidSig) h where
  inv_hom (x) : h (s.inv x) = t.inv (h x)
export GroupHom (inv_hom)

/-- Homomorphisms of semirings: `h` preserves addition and multiplication. -/
public class SemiringHom (s : SemiringSig α) (t : SemiringSig β) (h : α → β) : Prop where
  add_hom (x y) : h (s.add x y) = t.add (h x) (h y)
  mul_hom (x y) : h (s.mul x y) = t.mul (h x) (h y)
export SemiringHom (add_hom)
export SemiringHom (mul_hom)

public instance SemiringHom.toAddSemigroupHom (s : SemiringSig α) (t : SemiringSig β) (h : α → β)
    [self : SemiringHom s t h] :
    SemigroupHom (no_index s.toAddSemigroupSig) (no_index t.toAddSemigroupSig) h where
  op_hom := add_hom

public instance SemiringHom.toMulSemigroupHom (s : SemiringSig α) (t : SemiringSig β) (h : α → β)
    [self : SemiringHom s t h] :
    SemigroupHom (no_index s.toMulSemigroupSig) (no_index t.toMulSemigroupSig) h where
  op_hom := mul_hom

/-- Homomorphisms of rigs: `h` preserves addition, multiplication and zero. -/
public class RigHom (s : RigSig α) (t : RigSig β) (h : α → β) : Prop
    extends SemiringHom (no_index s.toSemiringSig) (no_index t.toSemiringSig) h where
  zero_hom : h s.zero = t.zero
export RigHom (zero_hom)

public instance RigHom.toAddMonoidHom (s : RigSig α) (t : RigSig β) (h : α → β)
    [self : RigHom s t h] :
    MonoidHom (no_index s.toAddMonoidSig) (no_index t.toAddMonoidSig) h where
  id_hom := zero_hom

/-- Homomorphisms of rings: `h` preserves addition, multiplication, zero and negation. -/
public class RingHom (s : RingSig α) (t : RingSig β) (h : α → β) : Prop
    extends RigHom (no_index s.toRigSig) (no_index t.toRigSig) h where
  neg_hom (x) : h (s.neg x) = t.neg (h x)
export RingHom (neg_hom)

public instance RingHom.toAddGroupHom (s : RingSig α) (t : RingSig β) (h : α → β)
    [self : RingHom s t h] : GroupHom (no_index s.toAddGroupSig) (no_index t.toAddGroupSig) h where
  inv_hom := neg_hom

/-- Homomorphisms of unital semirings: `h` preserves addition, multiplication and one. -/
public class UnitalSemiringHom (s : UnitalSemiringSig α) (t : UnitalSemiringSig β)
    (h : α → β) : Prop
    extends SemiringHom (no_index s.toSemiringSig) (no_index t.toSemiringSig) h where
  one_hom : h s.one = t.one
export UnitalSemiringHom (one_hom)

public instance UnitalSemiringHom.toMulMonoidHom (s : UnitalSemiringSig α) (t : UnitalSemiringSig β)
    (h : α → β) [self : UnitalSemiringHom s t h] :
    MonoidHom (no_index s.toMulMonoidSig) (no_index t.toMulMonoidSig) h where
  id_hom := one_hom

/-- Homomorphisms of unital rigs: `h` preserves addition, multiplication, zero and one. -/
public class UnitalRigHom (s : UnitalRigSig α) (t : UnitalRigSig β) (h : α → β) : Prop
    extends RigHom (no_index s.toRigSig) (no_index t.toRigSig) h,
      UnitalSemiringHom (no_index s.toUnitalSemiringSig) (no_index t.toUnitalSemiringSig) h

/-- Homomorphisms of unital rings: `h` preserves addition, multiplication, zero, negation and
one. -/
public class UnitalRingHom (s : UnitalRingSig α) (t : UnitalRingSig β) (h : α → β) : Prop
    extends RingHom (no_index s.toRingSig) (no_index t.toRingSig) h,
      UnitalRigHom (no_index s.toUnitalRigSig) (no_index t.toUnitalRigSig) h

section Category
variable {α α' : Type _} {β : α → α → Sort _} {β' : α' → α' → Sort _}

/-- A homomorphism of semicategories, with object map `f` and arrow map `h`. -/
public class SemicategoryHom (s : SemicategorySig β) (t : SemicategorySig β') (f : α → α')
    (h : {{a b : α}} → β a b → β' (f a) (f b)) : Prop where
  dop_hom {{a b c}} (x : β b c) (y : β a b) : h (s.op x y) = t.op (h x) (h y)
export SemicategoryHom (dop_hom)

/-- A homomorphism of categories, that is, a functor, with object map `f` and arrow map `h`. -/
public class CategoryHom (s : CategorySig β) (t : CategorySig β') (f : α → α')
    (h : {{a b : α}} → β a b → β' (f a) (f b)) : Prop
    extends SemicategoryHom (no_index s.toSemicategorySig) (no_index t.toSemicategorySig) f h where
  did_hom (a) : h (s.id (a:=a)) = t.id
export CategoryHom (did_hom)

/-- A homomorphism of semicategories restricts to the arrows from an object to itself. -/
public instance SemicategoryHom.toSemigroupHom (s : SemicategorySig β) (t : SemicategorySig β')
    (f : α → α') (h : {{a b : α}} → β a b → β' (f a) (f b)) [self : SemicategoryHom s t f h]
    (a : α) :
    SemigroupHom (no_index (s.toSemigroupSig a)) (no_index (t.toSemigroupSig (f a)))
      (h (a:=a) (b:=a)) where
  op_hom := self.dop_hom (a:=a) (b:=a) (c:=a)

/-- A functor restricts to the arrows from an object to itself. -/
public instance CategoryHom.toMonoidHom (s : CategorySig β) (t : CategorySig β') (f : α → α')
    (h : {{a b : α}} → β a b → β' (f a) (f b)) [self : CategoryHom s t f h] (a : α) :
    MonoidHom (no_index (s.toMonoidSig a)) (no_index (t.toMonoidSig (f a))) (h (a:=a) (b:=a)) where
  op_hom := self.dop_hom (a:=a) (b:=a) (c:=a)
  id_hom := self.did_hom a

end Category

end Equational
