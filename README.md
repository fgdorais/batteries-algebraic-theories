# Batteries Equational

Algebraic theories for Lean 4, with tactics that *decide* equations in semigroups, monoids, groups,
semirings, rigs and rings.

```lean
import BatteriesEquational

open Equational

example {α : Type _} (s : GroupSig α) [Group s] (a b : α) :
    s.inv (s.op a (s.inv b)) = s.op b (s.inv a) := by
  eq_group s

example (x y : Int) : (x + y) * (x - y) = x * x - y * y := by
  eq_ring Int.sig
```

- **Complete.** The tactics decide whether an equation follows from the laws of the theory. If they
  report that it is not a law, then it isn't. The reason is a theorem in the library: the normal
  forms are a model of the theory, so two different normal forms are a counterexample.
- **Eighteen theories.** Rings, rigs (no negation) and semirings (no zero), each with or without a
  one, commutative or not, and semigroups, monoids and groups, commutative or not.
- **Notation agnostic.** The laws are about operations, not about symbols. The same theorems and
  tactics work for `x + y`, `x * y`, `x ++ y`, `max x y`, your own notation, or none at all.
- **Any structure on any type.** Structures are ordinary arguments, not instances, so one type can
  have many of them.
- **Groups are groupoids.** The laws of groups are first proved for groupoids, and a group is a
  groupoid with one object.
- **Helpful errors.** If an equation is not a law, then the message shows which part is to blame.
- **Extensible.** The `reflect` tactic knows no theories by itself. Yours can be added with the
  attribute `@[reflect]`.
- **Checked by the kernel.** Proofs compare normal forms in the kernel, without `native_decide` or
  new axioms. The only dependency is [Batteries](https://github.com/leanprover-community/batteries).

## Installation

Add the library to your `lakefile.toml`:

```toml
[[require]]
name = "batteries-equational"
git = "https://github.com/fgdorais/batteries-equational"
rev = "main"
```

The `main` branch tracks the Lean toolchain of Batteries `main`. The `nightly-testing` branch
tracks the copy of Batteries in
[leanprover/downstream-lean4](https://github.com/leanprover/downstream-lean4) at its `green`
branch, and that branch's Lean nightly.

## Tactics

The tactics are available after `open Equational`. Each takes the signature whose laws it uses.

| Tactic | Theories | Options |
|---|---|---|
| `eq_semigroup s` | semigroups | `comm` |
| `eq_monoid s` | monoids | `comm` |
| `eq_group s` | groups | `comm` |
| `eq_semiring s` | semirings: addition and multiplication | `comm`, `unit`, `lazy` |
| `eq_rig s` | rigs: semirings with a zero | `comm`, `unit`, `lazy` |
| `eq_ring s` | rings: rigs with negation | `comm`, `unit`, `lazy` |
| `reflect s` | the strongest ones that `s` is known to satisfy, or `T` with `reflect s using T` | `lazy` |

By default, the `eq_` tactics use commutativity if it is known, and a one if the signature has it.
The options `+comm` and `+unit` require them, and `-comm` and `-unit` do without. The last three
`eq_` tactics also accept a richer signature, such as `Int.sig` for `eq_rig`.

```lean
example (x y : Int) : (x + 1) * y = y * x + y := by
  eq_ring Int.sig

-- only the laws of unital rigs, without commutativity
example (x y : Int) : (x + 1) * y = x * y + y := by
  eq_rig +unit -comm Int.sig

-- the additive group of the integers
example (x y z : Int) : x + (-y + z) + z = z + (x - y) + z := by
  reflect Int.sig.toAddGroupSig
```

Subterms that are not built with the operations of the signature are *atoms*. The tactics treat them
as variables.

### Any notation

A signature names the operations, and the tactics recognize them however they are written. Here is
one law of commutative monoids, proved by one tactic for a sum, a product and a maximum, and for an
operation with its own symbol:

```lean
example (x y z : Nat) : (x + y) + (z + 0) = z + (y + x) := by
  eq_monoid Nat.sig.toAddMonoidSig

example (x y z : Nat) : (x * y) * (z * 1) = z * (y * x) := by
  eq_monoid Nat.sig.toMulMonoidSig

def maxSig : MonoidSig Nat where
  op := max
  id := 0

instance : CommMonoid maxSig where
  op_assoc := Nat.max_assoc
  op_comm := Nat.max_comm
  op_right_id := Nat.max_zero

example (x y z : Nat) : max (max x y) (max z 0) = max z (max y x) := by
  eq_monoid maxSig

section Notation
variable {α : Type _} (s : MonoidSig α) [CommMonoid s]
local infixl:70 " ⋆ " => s.op

example (x y z : α) : (x ⋆ y) ⋆ (z ⋆ s.id) = z ⋆ (y ⋆ x) := by
  eq_monoid s

end Notation
```

This is a difference from Mathlib, where the algebraic classes are tied to notation. There, a group
is either a `Group`, written with `*`, or an `AddGroup`, written with `+`. Each has its own copy of
the theorems, usually generated with `to_additive`, and an operation with another symbol must first
be restated with one of these. Here, there is one `Group`, and each theorem is stated once.

### When an equation is not a law

The error message shows the smallest part that it could find to blame. In rings, it can also show
what is left when everything is multiplied out. Here is what `eq_ring Int.sig` says about a wrong
binomial formula:

```text
`reflect` can't prove
  (x + y) * (x + y) + 1 = 1 + x * x + y * y
it is not a law of UnitalCommRing for the atoms
  [x, y]
it would follow from
  (x + y) * (x + y) = x * x + y * y
which is equivalent to
  x * y + x * y = 0
```

### Products of sums

With many products of sums, multiplying everything out is slow, and often it is not needed. In
semirings, rigs and rings, `reflect` can be *lazy*: it keeps a sum in a product as an atom until it
must be broken up. By default, it does so if multiplication is commutative. The options `+lazy` and
`-lazy` turn this on and off, and `set_option trace.reflect true` shows which sums were kept.

### Generic points

The tactic `generic_point s` decides equations without normal forms. It computes both sides at one
point of a concrete model, chosen so that only laws hold there.

```lean
example (x y : Int) : (x + y) * (x - y) = x * x - y * y := by
  generic_point Int.sig
```

It works for groups, and for commutative rigs and rings with a one. For groups, the point is a
vector in `ℤ × ℤ`, and the atoms act on it as matrices. For rigs and rings, its coordinates are
numbers that are large enough to read off all coefficients. If there are so many atoms that the
numbers would get too long, then some atoms stay symbols.

For commutative rigs and rings with a one, `reflect` and the `eq_` tactics also compare the two
sides at a generic point, after they have chosen which sums to keep as atoms. So they are fast
whether products must be multiplied out or not. Use `generic_point` if you want the point alone.

### Compared with `grind`

Lean's `grind` does much more than equations, and it uses hypotheses. The tactics here do one thing,
and when they report that an equation is not a law, that is a definite answer. In our tests, `grind`
is faster for semigroups, commutative groups, small equations in rings, and those where everything
must be multiplied out in a commutative ring. The tactics here are faster for groups, where `grind`
only had the laws as lemmas, for products in noncommutative rings, and for large products of sums
that need not be multiplied out. There, they often take a fraction of a second where `grind` takes
several seconds or fails.

### Limits

- Hypotheses are not used, only the laws. Rewrite with them first.
- Numerals other than `0` and `1`, and powers such as `x ^ 2`, are atoms.
- There are no tactics for categories and groupoids yet.

## Your own structures

A *signature* is plain data: the operations. A *theory* is a class of propositions about a
signature. To use the tactics on a structure, define its signature and prove the axioms. Here are
the natural numbers with maximum as addition and addition as multiplication. This is a semiring with
a one, which is `0`, but without a zero that would be an identity for the maximum and absorb the
rest.

```lean
def maxPlus : UnitalSemiringSig Nat where
  add := max
  mul := (· + ·)
  one := 0

instance : UnitalCommSemiring maxPlus where
  add_assoc := Nat.max_assoc
  add_comm := Nat.max_comm
  mul_assoc := Nat.add_assoc
  mul_comm := Nat.add_comm
  mul_right_distrib x y z := (Nat.add_max_add_right x y z).symm
  mul_right_id := Nat.add_zero

example (x y z : Nat) : max x y + max z 0 = max (max (x + z) x) (max (z + y) y) := by
  eq_semiring maxPlus
```

Each theory asks for few axioms and derives the other laws. Here, the identity and distributivity on
the left follow from commutativity. If the laws are already known as instances, such as `OpAssoc`
and `OpComm`, then the `infer` function of the theory builds the instance from them.

To add a new *theory* to `reflect`, define normal forms and mark a theorem with `@[reflect]`. There
are complete examples in
[NewTheories.lean](BatteriesEquationalTest/Reflection/NewTheories.lean).

## Groups from groupoids

A group is a groupoid with one object, a monoid is a category with one object, and a semigroup is a
semicategory with one object. The library takes this literally. From associativity, right identities
and right inverses, it proves for groupoids that identities and inverses also work on the left, that
arrows can be cancelled on both sides, and how inverses act on compositions, inverses and
identities. All of these laws of groups are then special cases, and none is proved twice.

```lean
example {α : Type _} (s : GroupSig α) [Group s] : Groupoid s.toGroupoidSig := inferInstance

-- in a groupoid, for arrows `x` from `a` to `b` and `y` from `c` to `a`
example {α : Type _} {β : α → α → Type _} (s : GroupoidSig β) [Groupoid s] {a b c : α}
    (x : β a b) (y : β c a) : s.inv (s.op x y) = s.op (s.inv y) (s.inv x) :=
  dinv_op s.inv x y

-- in a group
example {α : Type _} (s : GroupSig α) [Group s] (x y : α) :
    s.inv (s.op x y) = s.op (s.inv y) (s.inv x) :=
  inv_op s.inv x y
```

## Free models

The normal forms are interesting in their own right. For each of the eighteen theories, `Expr xs` is
the free model on the positions of the list `xs`, such as reduced words for groups and polynomials
for unital commutative rings. The library proves for each of them:

- equality is decidable, and `Expr xs` is a model of the theory;
- the universal property: any values for the generators extend to exactly one homomorphism;
- a map between the positions of two lists gives a homomorphism, so `Expr` is a functor on lists;
- free models with the same number of generators are isomorphic.

The tactics are built on theorems that can also be used directly, with a list of atoms:

```lean
example {α : Type _} (s : GroupSig α) [Group s] (a b : α) :
    s.inv (s.op a (s.inv b)) = s.op b (s.inv a) :=
  Group.reflect s [a, b] rfl
```

## Contents

Declarations are in the `Equational` namespace, apart from a few signatures such as `Int.sig`.

| Module | Contents |
|---|---|
| [`Signatures`](BatteriesEquational/Signatures.lean) | The signatures, from semigroups to unital rings, and from semicategories to groupoids. Unification hints relate a signature to its parts, such as a `RingSig` to its additive `GroupSig`. |
| [`Identities`](BatteriesEquational/Identities.lean) | A class for each law, such as `OpAssoc` and `OpLeftDistrib`, so that a law can be used by name in any theory that has it. |
| [`Theories`](BatteriesEquational/Theories.lean) | Semigroups, monoids, groups, semirings, rigs and rings, with their unital, commutative and cancellative variants, and semicategories, categories and groupoids. |
| [`Morphisms`](BatteriesEquational/Morphisms.lean) | Homomorphisms, including functors between categories. |
| [`Instances`](BatteriesEquational/Instances.lean) | The usual structures on `Nat`, `Int` and `Rat`, as `Nat.sig`, `Int.sig` and `Rat.sig`. |
| [`Index`](BatteriesEquational/Index.lean) | The positions of a list, which are the generators of the free models. |
| [`Categories`](BatteriesEquational/Categories.lean) | The categories of types and of lists. A map between lists is a function between their positions. |
| [`ListFunctor`](BatteriesEquational/ListFunctor.lean) | What the free models share as functors on lists. |
| [`Reflection`](BatteriesEquational/Reflection.lean) | The free models and the tactics. |
| [`GenericPoint`](BatteriesEquational/GenericPoint.lean) | The generic points and the tactic `generic_point`. |

## Contributing

Contributions are welcome. See [CONTRIBUTING.md](CONTRIBUTING.md) for how to build and test the
library, and for its conventions.

## Acknowledgements

This library was developed in [lean4-exp](https://github.com/fgdorais/lean4-exp), which has its
earlier history. It is a Batteries cell, made from the
[Batteries cell template](https://github.com/leanprover-community/batteries-cell-template); see
there for how the branches and workflows keep the cell in step with Batteries.

---

Copyright (c) 2025 François G. Dorais. Released under the Apache 2.0 license, see
[LICENSE](LICENSE).
