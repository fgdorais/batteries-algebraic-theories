/-
Copyright © 2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BatteriesEquational.Categories
public import BatteriesEquational.GenericPoint
public import BatteriesEquational.Identities
public import BatteriesEquational.Index
public import BatteriesEquational.Instances
public import BatteriesEquational.ListFunctor
public import BatteriesEquational.Morphisms
public meta import BatteriesEquational.Operations
public import BatteriesEquational.Reflection
public import BatteriesEquational.Signatures
public import BatteriesEquational.Theories

/-! Algebraic theories: signatures, laws, homomorphisms, free models, and tactics that decide
equations with them.

A *signature* is the data of the operations, such as `s : GroupSig α`. A *theory* is a class of
propositions about a signature, such as `Group s`. After `open Equational`, `eq_group s` proves the
equations that hold in all groups, and there are similar tactics for semigroups, monoids, semirings,
rigs and rings. The tactic `reflect s` works for all of these, and for new theories. -/
