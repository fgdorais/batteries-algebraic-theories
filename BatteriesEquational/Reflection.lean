/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.GenericPoint
import BatteriesEquational.Reflection.AdjoinOne
import BatteriesEquational.Reflection.AdjoinZero
public import BatteriesEquational.Reflection.CommGroup
public import BatteriesEquational.Reflection.CommMonoid
public import BatteriesEquational.Reflection.CommRig
public import BatteriesEquational.Reflection.CommRing
public import BatteriesEquational.Reflection.CommSemigroup
public import BatteriesEquational.Reflection.CommSemiring
public import BatteriesEquational.Reflection.EqTactics
public import BatteriesEquational.Reflection.Group
public import BatteriesEquational.Reflection.Monoid
import BatteriesEquational.Reflection.NCPolynomial
import BatteriesEquational.Reflection.Polynomial
public import BatteriesEquational.Reflection.Rig
public import BatteriesEquational.Reflection.Ring
public import BatteriesEquational.Reflection.Semigroup
public import BatteriesEquational.Reflection.Semiring
public import BatteriesEquational.Reflection.Tactic
public import BatteriesEquational.Reflection.UnitalCommRig
public import BatteriesEquational.Reflection.UnitalCommRing
public import BatteriesEquational.Reflection.UnitalCommSemiring
public import BatteriesEquational.Reflection.UnitalRig
public import BatteriesEquational.Reflection.UnitalRing
public import BatteriesEquational.Reflection.UnitalSemiring

/-! The free models of the theories and the tactics that use them to prove equations.

There is a free model for each of the eighteen theories of semigroups, monoids, groups, semirings,
rigs and rings, with or without a one, commutative or not. They all have the same interface. For
groups, it is:
* `Group.Expr xs` is the free group on the positions of the list `xs`, and its elements are normal
  forms with decidable equality. `Group.Expr.sig xs` is its signature.
* `Group.Expr.evalAt s f` is the homomorphism to the group `s` with the values `f` on the
  generators. By `Group.Expr.hom_eq_evalAt`, it is the only one, which is the universal property.
  `Group.Expr.eval s` is the case where the values are the elements of `xs`.
* `Group.Expr.map` makes the free group a functor on lists, and `Group.Expr.equiv` is the
  isomorphism between free groups with the same number of generators.
* `Group.reflect` proves an equation in `s` by comparing normal forms. It is sound because `eval` is
  a homomorphism, and complete because `Group.Expr.sig xs` is itself a group: an equation between
  different normal forms fails there.

The tactics find the atoms `xs` and apply these theorems. `eq_semigroup`, `eq_monoid`, `eq_group`,
`eq_semiring`, `eq_rig` and `eq_ring` each use one kind of theory. `reflect` works for every theory
marked with `@[reflect]`, including new ones. -/
