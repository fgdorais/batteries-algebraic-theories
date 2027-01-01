/-
Copyright © 2027 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.GenericPoint.Group
import BatteriesEquational.GenericPoint.Point
public import BatteriesEquational.GenericPoint.Tactic
public import BatteriesEquational.GenericPoint.UnitalCommRig
public import BatteriesEquational.GenericPoint.UnitalCommRing

/-! Prove equations by computing both sides at one point of a concrete model, chosen so that only
laws hold there. Such a point is called generic.

* For groups, the model is `ℤ × ℤ` with a group of matrices acting on it, and one vector works for
  all equations.
* For unital commutative rigs and rings, the model is `ℕ` or `ℤ`, and the point depends on the
  equation: the values of the variables must be large enough.

For each theory, `check a b` computes both sides and compares them, `generic_point` proves the
equation from this, and `check_iff` says that the check decides the laws of the theory. The tactic
`generic_point s` uses these theorems. It is independent of `reflect`, which compares normal
forms. -/
