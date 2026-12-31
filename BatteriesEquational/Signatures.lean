/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-! Signatures: the operations of a structure, without their laws. A signature is an ordinary
argument, not an instance, so one type can have several structures of the same kind. -/

namespace Equational

/-- The signature of semigroups: a binary operation. -/
public structure SemigroupSig (α) where
  /-- The binary operation. -/
  op : α → α → α

/-- The signature of monoids: a binary operation and an identity element. -/
public structure MonoidSig (α) extends SemigroupSig α where
  /-- The identity element. -/
  id : α

/-- The signature of groups: a binary operation, an identity element and an inverse function. -/
public structure GroupSig (α) extends MonoidSig α where
  /-- The inverse function. -/
  inv : α → α

/-- The signature of semirings: addition and multiplication. -/
public structure SemiringSig (α) where
  /-- Addition. -/
  add : α → α → α
  /-- Multiplication. -/
  mul : α → α → α

/-- The additive semigroup signature of a semiring signature. -/
@[expose] public def SemiringSig.toAddSemigroupSig {α} (s : SemiringSig α) : SemigroupSig α where
  op := s.add

unif_hint {α} (s : SemiringSig α) (t : SemigroupSig α) where
  t =?= s.toAddSemigroupSig ⊢ t.op =?= s.add

/-- The multiplicative semigroup signature of a semiring signature. -/
@[expose] public def SemiringSig.toMulSemigroupSig {α} (s : SemiringSig α) : SemigroupSig α where
  op := s.mul

unif_hint {α} (s : SemiringSig α) (t : SemigroupSig α) where
  t =?= s.toMulSemigroupSig ⊢ t.op =?= s.mul

/-- The signature of rigs: addition, multiplication and zero. -/
public structure RigSig (α) extends SemiringSig α where
  /-- The zero element. -/
  zero : α

/-- The additive monoid signature of a rig signature, with zero as identity. -/
@[expose] public def RigSig.toAddMonoidSig {α} (s : RigSig α) : MonoidSig α where
  toSemigroupSig := s.toAddSemigroupSig
  id := s.zero

unif_hint {α} (s : RigSig α) (t : MonoidSig α) where
  t =?= s.toAddMonoidSig ⊢ t.toSemigroupSig =?= s.toAddSemigroupSig

unif_hint {α} (s : RigSig α) (t : MonoidSig α) where
  t =?= s.toAddMonoidSig ⊢ t.id =?= s.zero

/-- The signature of rings: addition, multiplication, zero and negation. -/
public structure RingSig (α) extends RigSig α where
  /-- Negation. -/
  neg : α → α

/-- Subtraction, defined as adding the negation: `x - y = x + -y`. -/
public abbrev RingSig.sub (self : RingSig α) (x y) := self.add x (self.neg y)

/-- The additive group signature of a ring signature, with zero as identity and negation as
inverse. -/
@[expose] public def RingSig.toAddGroupSig {α} (s : RingSig α) : GroupSig α where
  toMonoidSig := s.toAddMonoidSig
  inv := s.neg

unif_hint {α} (s : RingSig α) (t : GroupSig α) where
  t =?= s.toAddGroupSig ⊢ t.toMonoidSig =?= s.toAddMonoidSig

unif_hint {α} (s : RingSig α) (t : GroupSig α) where
  t =?= s.toAddGroupSig ⊢ t.inv =?= s.neg

/-- The signature of unital semirings: addition, multiplication and one. -/
public structure UnitalSemiringSig (α) extends SemiringSig α where
  /-- The one element. -/
  one : α

/-- The multiplicative monoid signature of a unital semiring signature, with one as identity. -/
@[expose] public def UnitalSemiringSig.toMulMonoidSig {α} (s : UnitalSemiringSig α) :
    MonoidSig α where
  toSemigroupSig := s.toMulSemigroupSig
  id := s.one

unif_hint {α} (s : UnitalSemiringSig α) (t : MonoidSig α) where
  t =?= s.toMulMonoidSig ⊢ t.toSemigroupSig =?= s.toMulSemigroupSig

unif_hint {α} (s : UnitalSemiringSig α) (t : MonoidSig α) where
  t =?= s.toMulMonoidSig ⊢ t.id =?= s.one

/-- The signature of unital rigs: addition, multiplication, zero and one. -/
public structure UnitalRigSig (α) extends RigSig α where
  /-- The one element. -/
  one : α

/-- The unital semiring signature obtained from a unital rig signature by forgetting zero. -/
@[expose] public def UnitalRigSig.toUnitalSemiringSig {α} (s : UnitalRigSig α) :
    UnitalSemiringSig α where
  toSemiringSig := s.toSemiringSig
  one := s.one

unif_hint {α} (s : UnitalRigSig α) (t : UnitalSemiringSig α) where
  t =?= s.toUnitalSemiringSig ⊢ t.toSemiringSig =?= s.toSemiringSig

unif_hint {α} (s : UnitalRigSig α) (t : UnitalSemiringSig α) where
  t =?= s.toUnitalSemiringSig ⊢ t.one =?= s.one

/-- The multiplicative monoid signature of a unital rig signature, with one as identity. -/
public abbrev UnitalRigSig.toMulMonoidSig {α} (s : UnitalRigSig α) :=
  s.toUnitalSemiringSig.toMulMonoidSig

unif_hint {α} (s : UnitalRigSig α) (t : MonoidSig α) where
  t =?= s.toMulMonoidSig ⊢ t.toSemigroupSig =?= s.toMulSemigroupSig

unif_hint {α} (s : UnitalRigSig α) (t : MonoidSig α) where
  t =?= s.toMulMonoidSig ⊢ t.id =?= s.one

/-- The signature of unital rings: addition, multiplication, zero, negation and one. -/
public structure UnitalRingSig (α) extends RingSig α where
  /-- The one element. -/
  one : α

/-- The unital rig signature obtained from a unital ring signature by forgetting negation. -/
@[expose] public def UnitalRingSig.toUnitalRigSig {α} (s : UnitalRingSig α) : UnitalRigSig α where
  toRigSig := s.toRigSig
  one := s.one

unif_hint {α} (s : UnitalRingSig α) (t : UnitalRigSig α) where
  t =?= s.toUnitalRigSig ⊢ t.toRigSig =?= s.toRigSig

unif_hint {α} (s : UnitalRingSig α) (t : UnitalRigSig α) where
  t =?= s.toUnitalRigSig ⊢ t.one =?= s.one

/-- The unital semiring signature obtained from a unital ring signature by forgetting zero and
negation. -/
public abbrev UnitalRingSig.toUnitalSemiringSig {α} (s : UnitalRingSig α) :=
  s.toUnitalRigSig.toUnitalSemiringSig

unif_hint {α} (s : UnitalRingSig α) (t : UnitalSemiringSig α) where
  t =?= s.toUnitalSemiringSig ⊢ t.toSemiringSig =?= s.toSemiringSig

unif_hint {α} (s : UnitalRingSig α) (t : UnitalSemiringSig α) where
  t =?= s.toUnitalSemiringSig ⊢ t.one =?= s.one

/-- The multiplicative monoid signature of a unital ring signature, with one as identity. -/
public abbrev UnitalRingSig.toMulMonoidSig {α} (s : UnitalRingSig α) :=
  s.toUnitalSemiringSig.toMulMonoidSig

unif_hint {α} (s : UnitalRingSig α) (t : MonoidSig α) where
  t =?= s.toMulMonoidSig ⊢ t.toSemigroupSig =?= s.toMulSemigroupSig

unif_hint {α} (s : UnitalRingSig α) (t : MonoidSig α) where
  t =?= s.toMulMonoidSig ⊢ t.id =?= s.one

/-- The signature of semicategories: composition of arrows, where `β a b` is the type of arrows from
`a` to `b`. -/
public structure SemicategorySig {α} (β : α → α → Sort _) where
  /-- Composition of arrows. The second argument is applied first. -/
  op {{a b c}} : β b c → β a b → β a c

/-- The semigroup signature on the arrows from `a` to itself. -/
@[expose] public def SemicategorySig.toSemigroupSig {α} {β : α → α → Sort _} (s : SemicategorySig β)
    (a : α) : SemigroupSig (β a a) where
  op := s.op (a:=a) (b:=a) (c:=a)

unif_hint {α} {β : α → α → Sort _} {a : α} (s : SemicategorySig β) (t : SemigroupSig (β a a)) where
  t =?= s.toSemigroupSig a ⊢ t.op =?= s.op (a:=a) (b:=a) (c:=a)

/-- The signature of categories: composition of arrows and identity arrows. -/
public structure CategorySig {α} (β : α → α → Sort _) extends SemicategorySig β where
  /-- The identity arrow of an object. -/
  id {a} : β a a

/-- The monoid signature on the arrows from `a` to itself. -/
@[expose] public def CategorySig.toMonoidSig {α} {β : α → α → Sort _} (s : CategorySig β) (a : α) :
    MonoidSig (β a a) where
  toSemigroupSig := s.toSemigroupSig a
  id := s.id (a:=a)

unif_hint {α} {β : α → α → Sort _} {a : α} (s : CategorySig β) (t : MonoidSig (β a a)) where
  t =?= s.toMonoidSig a ⊢ t.toSemigroupSig =?= s.toSemigroupSig a

unif_hint {α} {β : α → α → Sort _} {a : α} (s : CategorySig β) (t : MonoidSig (β a a)) where
  t =?= s.toMonoidSig a ⊢ t.id =?= s.id (a:=a)

/-- The signature of groupoids: composition of arrows, identity arrows and inverse arrows. -/
public structure GroupoidSig {α} (β : α → α → Sort _) extends CategorySig β where
  /-- The inverse of an arrow. -/
  inv {{a b}} : β a b → β b a

/-- The group signature on the arrows from `a` to itself. -/
@[expose] public def GroupoidSig.toGroupSig {α} {β : α → α → Sort _} (s : GroupoidSig β) (a : α) :
    GroupSig (β a a) where
  toMonoidSig := s.toMonoidSig a
  inv := s.inv (a:=a) (b:=a)

unif_hint {α} {β : α → α → Sort _} {a : α} (s : GroupoidSig β) (t : GroupSig (β a a)) where
  t =?= s.toGroupSig a ⊢ t.toMonoidSig =?= s.toMonoidSig a

unif_hint {α} {β : α → α → Sort _} {a : α} (s : GroupoidSig β) (t : GroupSig (β a a)) where
  t =?= s.toGroupSig a ⊢ t.inv =?= s.inv (a:=a) (b:=a)

/-- A semigroup signature as a semicategory signature with a single object. -/
@[expose] public def SemigroupSig.toSemicategorySig {α} (s : SemigroupSig α) :
    SemicategorySig fun _ _ : Unit => α where
  op _ _ _ := s.op

unif_hint {α} (s : SemigroupSig α) (t : SemicategorySig fun _  _ : Unit => α) where
  t =?= s.toSemicategorySig ⊢ t.op (a:=()) (b:=()) (c:=()) =?= s.op

/-- A monoid signature as a category signature with a single object. -/
@[expose] public def MonoidSig.toCategorySig {α} (s : MonoidSig α) :
    CategorySig fun _ _ : Unit => α where
  toSemicategorySig := s.toSemicategorySig
  id := s.id

unif_hint {α} (s : MonoidSig α) (t : CategorySig fun _  _ : Unit => α) where
  t =?= s.toCategorySig ⊢ t.toSemicategorySig =?= s.toSemicategorySig

unif_hint {α} (s : MonoidSig α) (t : CategorySig fun _  _ : Unit => α) where
  t =?= s.toCategorySig ⊢ t.id (a:=()) =?= s.id

/-- A group signature as a groupoid signature with a single object. -/
@[expose] public def GroupSig.toGroupoidSig {α} (s : GroupSig α) :
    GroupoidSig fun _ _ : Unit => α where
  toCategorySig := s.toCategorySig
  inv _ _ := s.inv

unif_hint {α} (s : GroupSig α) (t : GroupoidSig fun _  _ : Unit => α) where
  t =?= s.toGroupoidSig ⊢ t.toCategorySig =?= s.toCategorySig

unif_hint {α} (s : GroupSig α) (t : GroupoidSig fun _  _ : Unit => α) where
  t =?= s.toGroupoidSig ⊢ t.inv (a:=()) (b:=()) =?= s.inv

end Equational
