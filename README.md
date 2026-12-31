# Batteries Equational

Algebraic theories for Lean 4, as a Batteries cell: signatures, laws, homomorphisms, and decision
procedures by reflection into free models.

Structures are unbundled. A *signature* is plain data, such as a `GroupSig α` with an operation, an
identity and an inverse. A *theory* is a class of propositions about a signature, such as
`Group s`. A type can therefore carry any number of structures, and the additive and multiplicative
parts of a ring are covered by the same theorems.

- `BatteriesEquational.Signatures` defines the signatures, from semigroups to unital rings,
  and from semicategories to groupoids. Unification hints relate a signature to its parts, such as
  a `RingSig` to its additive `GroupSig`.
- `BatteriesEquational.Identities` defines a class for each law, such as `OpAssoc` and
  `OpLeftDistrib`, so that a law can be used by name in any theory that has it.
- `BatteriesEquational.Theories` defines the theories: semigroups, monoids, groups,
  semirings, rigs and rings, with their unital, commutative and cancellative variants, and
  semicategories, categories and groupoids. Each class asks for few axioms and derives the other
  laws. The `infer` function of a theory builds an instance from the laws that are already known.
- `BatteriesEquational.Morphisms` defines the homomorphisms between models, including functors
  between categories.
- `BatteriesEquational.Index` defines the positions of a list, which are the generators of the free
  models.
- `BatteriesEquational.Categories` defines the categories of types and of lists. A map between
  lists is a function between their positions.
- `BatteriesEquational.Instances` provides the usual structures on `Nat`, `Int` and `Rat`,
  as `Nat.sig`, `Int.sig` and `Rat.sig`.
- `BatteriesEquational.Reflection` decides equations in semigroups, monoids and groups, and in
  semirings, rigs and rings, unital or not, all of them commutative or not.
  Both sides are interpreted as normal forms over a list of atoms, which are themselves a model of
  the theory, and the normal forms are compared by `rfl`.
  After `open Equational`, the `reflect` tactic finds the atoms and does the same for any of
  these theories, and for new ones marked with `@[reflect]`. In semirings, rigs and rings, it can
  keep sums in products as atoms until they must be broken up. It decides by itself when to do so,
  and `reflect +lazy` and `reflect -lazy` force it or disable it.
  The tactics `eq_semigroup`, `eq_monoid`, `eq_group`, `eq_semiring`, `eq_rig` and `eq_ring` each use
  one kind of theory. By default, they use commutativity if it is known, and a one if the signature
  has it. The options `+comm` and `+unit` require them, and `-comm` and `-unit` do not use them. For
  example, `eq_rig +unit -comm s` uses only the laws of unital rigs.

Declarations are in the `Equational` namespace.

```lean
import BatteriesEquational

open Equational

example {α : Type _} (s : GroupSig α) [Group s] (a b : α) :
    s.inv (s.op a (s.inv b)) = s.op b (s.inv a) :=
  Group.reflect s [a, b] rfl

open Notation in
example (x y z : Int) : x + (-y + z) + z = z + (x - y) + z :=
  CommGroup.reflect Int.sig.toAddGroupSig [x, y, z] rfl

example (x y z : Int) : x + (-y + z) + z = z + (x - y) + z := by
  reflect Int.sig.toAddGroupSig

example (x y : Int) : (x + 1) * y = y * x + y := by
  eq_ring Int.sig
```

## Usage

Add the cell to your `lakefile.toml`:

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

## Acknowledgements

This library was developed in [lean4-exp](https://github.com/fgdorais/lean4-exp), which has its
earlier history. The repository was made from the
[Batteries cell template](https://github.com/leanprover-community/batteries-cell-template); see
there for how the branches and workflows keep the cell in step with Batteries.

---

Copyright (c) 2025 François G. Dorais. Released under the Apache 2.0 license, see
[LICENSE](LICENSE).
