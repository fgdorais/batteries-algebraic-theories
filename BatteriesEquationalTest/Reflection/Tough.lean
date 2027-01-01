/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Instances
import BatteriesEquational.Reflection

/-! Tough cases for `reflect` in each theory. There are two kinds.

- Laws whose proofs are long, most of them with a name.
- Traps: equations that are not laws, but that hold in a familiar model or are almost right.
  `reflect` must report that they are not laws.

In this file, `x ^ 3` and `3 • x` are short for `x * x * x` and `x + x + x`. -/

open Equational

local macro_rules
  | `($x ^ 1) => `($x)
  | `($x ^ $n:num) => `($x ^ $(Lean.quote n.getNat.pred) * $x)
  | `(1 • $x) => `($x)
  | `($n:num • $x) => `($(Lean.quote n.getNat.pred) • $x + $x)

section Semigroup
variable {α : Type _} (s : SemigroupSig α) [Semigroup s] (a b : α)

-- Fibonacci words: each is the product of the last two.
local notation "F₂" => a * b
local notation "F₃" => F₂ * a
local notation "F₄" => F₃ * F₂
local notation "F₅" => F₄ * F₃
local notation "F₆" => F₅ * F₄
local notation "F₇" => F₆ * F₅
local notation "F₈" => F₇ * F₆
local notation "F₉" => F₈ * F₇

local macro_rules
  | `($x * $y) => `(s.op $x $y)

/-- Powers of a word commute. -/
example : F₇ ^ 2 * F₇ ^ 3 = F₇ * (F₇ * (F₇ * (F₇ * F₇))) := by reflect s

/-! The two products of consecutive Fibonacci words differ only in the last two letters. -/

/--
it is not a law of Semigroup for the atoms
  [a, b]
-/
#guard_msgs (substring := true) in
example : F₉ * F₈ = F₈ * F₉ := by reflect s

end Semigroup

section CommSemigroup
variable {α : Type _} (s : SemigroupSig α) [CommSemigroup s] (a b : α)

-- Fibonacci words: each is the product of the last two.
local notation "F₂" => a * b
local notation "F₃" => F₂ * a
local notation "F₄" => F₃ * F₂
local notation "F₅" => F₄ * F₃
local notation "F₆" => F₅ * F₄
local notation "F₇" => F₆ * F₅
local notation "F₈" => F₇ * F₆
local notation "F₉" => F₈ * F₇

local macro_rules
  | `($x * $y) => `(s.op $x $y)

/-- Fibonacci words commute. -/
example : F₉ * F₈ = F₈ * F₉ := by reflect s

/-! Both sides have the same length. -/

/--
it is not a law of CommSemigroup for the atoms
  [a, b]
-/
#guard_msgs (substring := true) in
example : a ^ 34 * b ^ 55 = a ^ 55 * b ^ 34 := by reflect s

end CommSemigroup

section Monoid
variable {α : Type _} (s : MonoidSig α) [Monoid s] (a b : α)

-- Thue-Morse words: `T` and `U` are the same with `a` and `b` exchanged.
local notation "T₁" => a * 1 * b
local notation "U₁" => b * (1 * a)
local notation "T₂" => T₁ * U₁
local notation "U₂" => U₁ * T₁
local notation "T₃" => T₂ * U₂
local notation "U₃" => U₂ * T₂
local notation "T₄" => T₃ * U₃
local notation "U₄" => U₃ * T₃

local macro_rules
  | `($x * $y) => `(s.op $x $y)
  | `(1) => `(s.id)

/-- The word `T₄ * U₄` contains the square of `U₃`. -/
example : T₄ * U₄ = T₃ * (U₃ * U₃) * (1 * T₃) := by reflect s

/-! Adjan's identity is a law of the bicyclic monoid. -/

/--
it is not a law of Monoid for the atoms
  [a, b]
-/
#guard_msgs (substring := true) in
example :
    a * b * b * a * (a * b) * (a * b * b * a) =
      a * b * b * a * (b * a) * (a * b * b * a) := by
  reflect s

end Monoid

section CommMonoid
variable {α : Type _} (s : MonoidSig α) [CommMonoid s] (a b : α)

-- Thue-Morse words: `T` and `U` are the same with `a` and `b` exchanged.
local notation "T₁" => a * 1 * b
local notation "U₁" => b * (1 * a)
local notation "T₂" => T₁ * U₁
local notation "U₂" => U₁ * T₁
local notation "T₃" => T₂ * U₂
local notation "U₃" => U₂ * T₂
local notation "T₄" => T₃ * U₃
local notation "U₄" => U₃ * T₃
local notation "T₅" => T₄ * U₄
local notation "U₅" => U₄ * T₄

local macro_rules
  | `($x * $y) => `(s.op $x $y)
  | `(1) => `(s.id)

/-- Both words have the same letters. -/
example : T₅ * T₅ = U₅ * U₅ := by reflect s

/-! One letter is different. -/

/--
it is not a law of CommMonoid for the atoms
  [a, b]
-/
#guard_msgs (substring := true) in
example : T₅ * T₅ * a = U₅ * b * U₅ := by reflect s

end CommMonoid

section Group
variable {α : Type _} (s : GroupSig α) [Group s] (a b c d x y z : α)

local notation "⟦" x ", " y "⟧" => x⁻¹ * y⁻¹ * x * y

local macro_rules
  | `($x * $y) => `(s.op $x $y)
  | `($x⁻¹) => `(s.inv $x)
  | `(1) => `(s.id)

/-- The Hall-Witt identity. -/
example :
    y⁻¹ * ⟦⟦x, y⁻¹⟧, z⟧ * y * (z⁻¹ * ⟦⟦y, z⁻¹⟧, x⟧ * z) * (x⁻¹ * ⟦⟦z, x⁻¹⟧, y⟧ * x) =
      1 := by
  reflect s

/-- The inverse of a commutator exchanges its parts. -/
example :
    ⟦⟦⟦a, b⟧, ⟦c, d⟧⟧, ⟦⟦b, c⟧, ⟦d, a⟧⟧⟧⁻¹ =
      ⟦⟦⟦b, c⟧, ⟦d, a⟧⟧, ⟦⟦a, b⟧, ⟦c, d⟧⟧⟧ := by
  reflect s

/-! This is a law of solvable groups of derived length 3, such as the permutations of 4 points. -/

/--
it is not a law of Group for the atoms
  [a, b, c, d]
-/
#guard_msgs (substring := true) in
example : ⟦⟦⟦a, b⟧, ⟦c, d⟧⟧, ⟦⟦b, c⟧, ⟦d, a⟧⟧⟧ = 1 := by reflect s

end Group

section CommGroup
variable {α : Type _} (s : GroupSig α) [CommGroup s] (a b c d : α)

local notation "⟦" x ", " y "⟧" => x⁻¹ * y⁻¹ * x * y

local macro_rules
  | `($x * $y) => `(s.op $x $y)
  | `($x⁻¹) => `(s.inv $x)
  | `(1) => `(s.id)

/-- Commutators are trivial. -/
example : ⟦⟦⟦a, b⟧, ⟦c, d⟧⟧, ⟦⟦b, c⟧, ⟦d, a⟧⟧⟧ = 1 := by reflect s

/-! This is a law of the integers modulo 60. -/

/--
it is not a law of CommGroup for the atoms
  [a]
-/
#guard_msgs (substring := true) in
example : a ^ 61 = a := by reflect s

end CommGroup

section Semiring
variable {α : Type _} (s : SemiringSig α) [Semiring s] (a b : α)
  (u₁ u₂ u₃ v₁ v₂ v₃ : α)
  (m₁₁ m₁₂ m₁₃ m₂₁ m₂₂ m₂₃ m₃₁ m₃₂ m₃₃ : α)
  (n₁₁ n₁₂ n₁₃ n₂₁ n₂₂ n₂₃ n₃₁ n₃₂ n₃₃ : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)

/-- Products of matrices are associative: a row, two matrices and a column. -/
example :
    ((u₁ * m₁₁ + u₂ * m₂₁ + u₃ * m₃₁) * n₁₁ + (u₁ * m₁₂ + u₂ * m₂₂ + u₃ * m₃₂) * n₂₁ + (u₁ * m₁₃ +
    u₂ * m₂₃ + u₃ * m₃₃) * n₃₁) * v₁ +
    ((u₁ * m₁₁ + u₂ * m₂₁ + u₃ * m₃₁) * n₁₂ + (u₁ * m₁₂ + u₂ * m₂₂ + u₃ * m₃₂) * n₂₂ + (u₁ * m₁₃ +
    u₂ * m₂₃ + u₃ * m₃₃) * n₃₂) * v₂ +
    ((u₁ * m₁₁ + u₂ * m₂₁ + u₃ * m₃₁) * n₁₃ + (u₁ * m₁₂ + u₂ * m₂₂ + u₃ * m₃₂) * n₂₃ + (u₁ * m₁₃ +
    u₂ * m₂₃ + u₃ * m₃₃) * n₃₃) * v₃ =
    u₁ * (m₁₁ * (n₁₁ * v₁ + n₁₂ * v₂ + n₁₃ * v₃) + m₁₂ * (n₂₁ * v₁ + n₂₂ * v₂ + n₂₃ * v₃) +
    m₁₃ * (n₃₁ * v₁ + n₃₂ * v₂ + n₃₃ * v₃)) +
    u₂ * (m₂₁ * (n₁₁ * v₁ + n₁₂ * v₂ + n₁₃ * v₃) + m₂₂ * (n₂₁ * v₁ + n₂₂ * v₂ + n₂₃ * v₃) +
    m₂₃ * (n₃₁ * v₁ + n₃₂ * v₂ + n₃₃ * v₃)) +
    u₃ * (m₃₁ * (n₁₁ * v₁ + n₁₂ * v₂ + n₁₃ * v₃) + m₃₂ * (n₂₁ * v₁ + n₂₂ * v₂ + n₂₃ * v₃) +
    m₃₃ * (n₃₁ * v₁ + n₃₂ * v₂ + n₃₃ * v₃)) := by
  reflect s

/-! The binomial theorem needs commutativity. -/

/--
it is not a law of Semiring for the atoms
  [a, b]
-/
#guard_msgs (substring := true) in
example :
    (a + b) ^ 4 =
      a ^ 4 + 4 • (a ^ 3 * b) + 6 • (a ^ 2 * b ^ 2) + 4 • (a * b ^ 3) + b ^ 4 := by
  reflect s

end Semiring

section UnitalSemiring
variable {α : Type _} (s : UnitalSemiringSig α) [UnitalSemiring s] (a b c d : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)
  | `(1) => `(s.one)

/-- A factor moves through a sum of powers. -/
example :
    a * (1 + b * a + (b * a) ^ 2 + (b * a) ^ 3 + (b * a) ^ 4 + (b * a) ^ 5) =
      (1 + a * b + (a * b) ^ 2 + (a * b) ^ 3 + (a * b) ^ 4 + (a * b) ^ 5) * a := by
  reflect s

/-! Two factors are exchanged. -/

/--
it is not a law of UnitalSemiring for the atoms
  [a, b, c, d]
-/
#guard_msgs (substring := true) in
example :
    (1 + a) * (1 + b) * (1 + c) * (1 + d) =
      (1 + a) * (1 + c) * (1 + b) * (1 + d) := by
  reflect s

end UnitalSemiring

section Rig
variable {α : Type _} (s : RigSig α) [Rig s] (a b : α)
  (u₁ u₂ u₃ v₁ v₂ v₃ : α)
  (m₁₁ m₁₂ m₁₃ m₂₂ m₂₃ m₃₃ : α)
  (n₁₁ n₁₂ n₁₃ n₂₂ n₂₃ n₃₃ : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)
  | `(0) => `(s.zero)

/-- Products of triangular matrices are associative. -/
example :
    ((u₁ * m₁₁ + u₂ * 0 + u₃ * 0) * n₁₁ + (u₁ * m₁₂ + u₂ * m₂₂ + u₃ * 0) * 0 + (u₁ * m₁₃ +
    u₂ * m₂₃ + u₃ * m₃₃) * 0) * v₁ +
    ((u₁ * m₁₁ + u₂ * 0 + u₃ * 0) * n₁₂ + (u₁ * m₁₂ + u₂ * m₂₂ + u₃ * 0) * n₂₂ + (u₁ * m₁₃ +
    u₂ * m₂₃ + u₃ * m₃₃) * 0) * v₂ +
    ((u₁ * m₁₁ + u₂ * 0 + u₃ * 0) * n₁₃ + (u₁ * m₁₂ + u₂ * m₂₂ + u₃ * 0) * n₂₃ + (u₁ * m₁₃ +
    u₂ * m₂₃ + u₃ * m₃₃) * n₃₃) * v₃ =
    u₁ * (m₁₁ * (n₁₁ * v₁ + n₁₂ * v₂ + n₁₃ * v₃) + m₁₂ * (0 * v₁ + n₂₂ * v₂ + n₂₃ * v₃) +
    m₁₃ * (0 * v₁ + 0 * v₂ + n₃₃ * v₃)) +
    u₂ * (0 * (n₁₁ * v₁ + n₁₂ * v₂ + n₁₃ * v₃) + m₂₂ * (0 * v₁ + n₂₂ * v₂ + n₂₃ * v₃) +
    m₂₃ * (0 * v₁ + 0 * v₂ + n₃₃ * v₃)) +
    u₃ * (0 * (n₁₁ * v₁ + n₁₂ * v₂ + n₁₃ * v₃) + 0 * (0 * v₁ + n₂₂ * v₂ + n₂₃ * v₃) +
    m₃₃ * (0 * v₁ + 0 * v₂ + n₃₃ * v₃)) := by
  reflect s

/-! This is a law if addition is idempotent, as for languages. -/

/--
it is not a law of Rig for the atoms
  [a, b]
-/
#guard_msgs (substring := true) in
example : (a + b) ^ 3 + (a + b) ^ 3 = (a + b) ^ 3 + 0 := by reflect s

end Rig

section UnitalRig
variable {α : Type _} (s : UnitalRigSig α) [UnitalRig s] (a b : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)
  | `(0) => `(s.zero)
  | `(1) => `(s.one)

/-- All words up to length 3. -/
example :
    1 + (a + b) * (1 + (a + b) * (1 + (a + b) * (1 + 0))) =
      1 + b * b * b + b * b * a + b * a * b + b * a * a + a * b * b + a * b * a + a * a * b +
      a * a * a + b * b + b * a + a * b + a * a + b + a := by
  reflect s

/-! This is a law if addition is idempotent, as for languages. -/

/--
it is not a law of UnitalRig for the atoms
  [a, b]
-/
#guard_msgs (substring := true) in
example : (1 + a + b) ^ 4 = 1 + (a + b) + (a + b) ^ 2 + (a + b) ^ 3 + (a + b) ^ 4 := by reflect s

end UnitalRig

section Ring
variable {α : Type _} (s : RingSig α) [Ring s] (a b c d x y z : α)

local notation "⟦" x ", " y "⟧" => x * y - y * x
local notation "⦃" x ", " y "⦄" => x * y + y * x
local notation "⦃" x ", " y ", " z "⦄" => x * y * z + z * y * x

-- The standard polynomial of degree 4.
local notation "S₄(" a ", " b ", " c ", " d ")" =>
  a * b * c * d - a * b * d * c - a * c * b * d + a * c * d * b + a * d * b * c - a * d * c * b -
  b * a * c * d + b * a * d * c + b * c * a * d - b * c * d * a - b * d * a * c + b * d * c * a +
  c * a * b * d - c * a * d * b - c * b * a * d + c * b * d * a + c * d * a * b - c * d * b * a -
  d * a * b * c + d * a * c * b + d * b * a * c - d * b * c * a - d * c * a * b + d * c * b * a

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)
  | `(-$x) => `(s.neg $x)
  | `($x - $y) => `(s.add $x (s.neg $y))
  | `(0) => `(s.zero)

/-- Glennie's identity. It is not a law of Jordan algebras. -/
example :
    ⦃x * (y * z * y) * x, z, ⦃x, y⦄⦄ - x * (y * (z * ⦃x, y⦄ * z) * y) * x =
      ⦃y * (x * z * x) * y, z, ⦃y, x⦄⦄ - y * (x * (z * ⦃y, x⦄ * z) * x) * y := by
  reflect s

/-- The standard polynomial is a combination of commutators. -/
example : S₄(a, b, c, d) = ⦃⟦a, b⟧, ⟦c, d⟧⦄ - ⦃⟦a, c⟧, ⟦b, d⟧⦄ + ⦃⟦a, d⟧, ⟦b, c⟧⦄ := by reflect s

/-! The Amitsur-Levitzki identity is a law of 2 by 2 matrices over a commutative ring. -/

/--
it is not a law of Ring for the atoms
  [a, b, c, d]
-/
#guard_msgs (substring := true) in
example : S₄(a, b, c, d) = 0 := by reflect s

/-! Hall's identity is a law of 2 by 2 matrices over a commutative ring. -/

/--
it is not a law of Ring for the atoms
  [x, y, z]
-/
#guard_msgs (substring := true) in
example : ⟦⟦x, y⟧ ^ 2, z⟧ = 0 := by reflect s

end Ring

section UnitalRing
variable {α : Type _} (s : UnitalRingSig α) [UnitalRing s] (a b c x y z : α)

local notation "⟦" x ", " y "⟧" => x * y - y * x
-- The standard polynomial of degree 4.
local notation "S₄(" a ", " b ", " c ", " d ")" =>
  a * b * c * d - a * b * d * c - a * c * b * d + a * c * d * b + a * d * b * c - a * d * c * b -
  b * a * c * d + b * a * d * c + b * c * a * d - b * c * d * a - b * d * a * c + b * d * c * a +
  c * a * b * d - c * a * d * b - c * b * a * d + c * b * d * a + c * d * a * b - c * d * b * a -
  d * a * b * c + d * a * c * b + d * b * a * c - d * b * c * a - d * c * a * b + d * c * b * a

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)
  | `(-$x) => `(s.neg $x)
  | `($x - $y) => `(s.add $x (s.neg $y))
  | `(0) => `(s.zero)
  | `(1) => `(s.one)

/-- This inverts `1 - b * a` if `(b * a) ^ 6` is zero. -/
example :
    (1 - b * a) * (1 + b * (1 + a * b + (a * b) ^ 2 + (a * b) ^ 3 + (a * b) ^ 4) * a) =
      1 - (b * a) ^ 6 := by
  reflect s

/-- The standard polynomial of degree 4 is zero if one of its values is one. -/
example : S₄(1, a, b, c) = 0 := by reflect s

/-! The same for a substitution in Hall's identity. -/

/--
it is not a law of UnitalRing for the atoms
  [x, y, z]
-/
#guard_msgs (substring := true) in
example : ⟦⟦x + 1, y⟧ * ⟦x, y + 1⟧, z⟧ + 1 = 1 := by reflect s

end UnitalRing

section CommSemiring
variable {α : Type _} (s : SemiringSig α) [CommSemiring s] (a b u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)

/-- The binomial theorem. -/
example :
    (a + b) ^ 8 =
      a ^ 8 + 8 • (a ^ 7 * b) + 28 • (a ^ 6 * b ^ 2) + 56 • (a ^ 5 * b ^ 3) +
      70 • (a ^ 4 * b ^ 4) + 56 • (a ^ 3 * b ^ 5) + 28 • (a ^ 2 * b ^ 6) + 8 • (a * b ^ 7) +
      b ^ 8 := by
  reflect s

/-- The determinant of a product of 2 by 2 matrices, without negation. -/
example :
    (u₁ * v₁ + u₂ * v₃) * (u₃ * v₂ + u₄ * v₄) + (u₁ * u₄ * (v₂ * v₃) + u₂ * u₃ * (v₁ * v₄)) =
      (u₁ * v₂ + u₂ * v₄) * (u₃ * v₁ + u₄ * v₃) + (u₁ * u₄ * (v₁ * v₄) +
      u₂ * u₃ * (v₂ * v₃)) := by
  reflect s

/-! The middle coefficient should be 70. -/

/--
it is not a law of CommSemiring for the atoms
  [a, b]
-/
#guard_msgs (substring := true) in
example :
    (a + b) ^ 8 =
      a ^ 8 + 8 • (a ^ 7 * b) + 28 • (a ^ 6 * b ^ 2) + 56 • (a ^ 5 * b ^ 3) +
      69 • (a ^ 4 * b ^ 4) + 56 • (a ^ 3 * b ^ 5) + 28 • (a ^ 2 * b ^ 6) + 8 • (a * b ^ 7) +
      b ^ 8 := by
  reflect s

end CommSemiring

section UnitalCommSemiring
variable {α : Type _} (s : UnitalSemiringSig α) [UnitalCommSemiring s] (a : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)
  | `(1) => `(s.one)

/-- Every number below 16 has one binary expansion. -/
example :
    (1 + a) * (1 + a ^ 2) * (1 + a ^ 4) * (1 + a ^ 8) =
      1 + a + a ^ 2 + a ^ 3 + a ^ 4 + a ^ 5 + a ^ 6 + a ^ 7 + a ^ 8 + a ^ 9 + a ^ 10 + a ^ 11 +
      a ^ 12 + a ^ 13 + a ^ 14 + a ^ 15 := by
  reflect s

/-! One power is there twice and another is missing. -/

/--
it is not a law of UnitalCommSemiring for the atoms
  [a]
-/
#guard_msgs (substring := true) in
example :
    (1 + a) * (1 + a ^ 2) * (1 + a ^ 4) * (1 + a ^ 8) =
      1 + a + a ^ 2 + a ^ 3 + a ^ 4 + a ^ 5 + a ^ 6 + a ^ 7 + a ^ 8 + a ^ 9 + a ^ 10 + a ^ 11 +
      a ^ 12 + a ^ 13 + a ^ 15 + a ^ 15 := by
  reflect s

end UnitalCommSemiring

section CommRig
variable {α : Type _} (s : RigSig α) [CommRig s] (a b c d e f : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)
  | `(0) => `(s.zero)

/-- A sum of three cubes, without negation. -/
example :
    a ^ 3 + b ^ 3 + c ^ 3 + (a + b + c) * (a * b + b * c + c * a) + 0 =
      (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) + 3 • (a * b * c) := by
  reflect s

/-- Lagrange's identity, without negation. -/
example :
    (a ^ 2 + b ^ 2 + c ^ 2) * (d ^ 2 + e ^ 2 + f ^ 2) + 2 • (a * e * (b * d) + a * f * (c * d) +
    b * f * (c * e)) =
      (a * d + b * e + c * f) ^ 2 + ((a * e) ^ 2 + (b * d) ^ 2) + ((a * f) ^ 2 + (c * d) ^ 2) +
      ((b * f) ^ 2 + (c * e) ^ 2) := by
  reflect s

/-! This is a law of the tropical rig, with maximum as addition and addition as multiplication. -/

/--
it is not a law of CommRig for the atoms
  [a, b]
-/
#guard_msgs (substring := true) in
example : (a + b) ^ 5 + 0 = a ^ 5 + b ^ 5 := by reflect s

end CommRig

section UnitalCommRig
variable {α : Type _} (s : UnitalRigSig α) [UnitalCommRig s] (a b c d e f g h : α)

-- Continuants, the numerators of continued fractions.
local notation "K(" a ", " b ")" => a * b + 1
local notation "K(" a ", " b ", " c ")" => K(a, b) * c + a
local notation "K(" a ", " b ", " c ", " d ")" => K(a, b, c) * d + K(a, b)
local notation "K(" a ", " b ", " c ", " d ", " e ")" => K(a, b, c, d) * e + K(a, b, c)
local notation "K(" a ", " b ", " c ", " d ", " e ", " f ")" =>
  K(a, b, c, d, e) * f + K(a, b, c, d)
local notation "K(" a ", " b ", " c ", " d ", " e ", " f ", " g ")" =>
  K(a, b, c, d, e, f) * g + K(a, b, c, d, e)
local notation "K(" a ", " b ", " c ", " d ", " e ", " f ", " g ", " h ")" =>
  K(a, b, c, d, e, f, g) * h + K(a, b, c, d, e, f)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)
  | `(0) => `(s.zero)
  | `(1) => `(s.one)

/-- Euler's identity for continuants. -/
example :
    K(a, b, c, d, e, f, g, h) =
      K(a, b, c, d) * K(e, f, g, h) + K(a, b, c) * K(f, g, h) := by
  reflect s

/-- Continuants are symmetric. -/
example : K(a, b, c, d, e, f, g, h) = K(h, g, f, e, d, c, b, a) := by reflect s

/-! This is a law of the tropical rig, with maximum as addition and addition as multiplication. -/

/--
it is not a law of UnitalCommRig for the atoms
  [a]
-/
#guard_msgs (substring := true) in
example : (a + 1) ^ 5 + 0 = a ^ 5 + 1 := by reflect s

end UnitalCommRig

section CommRing
variable {α : Type _} (s : RingSig α) [CommRing s] (a b c d w x y z : α)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)
  | `(-$x) => `(s.neg $x)
  | `($x - $y) => `(s.add $x (s.neg $y))
  | `(0) => `(s.zero)

/-- Euler's identity for four squares. -/
example :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) =
      (a * w - b * x - c * y - d * z) ^ 2 + (a * x + b * w + c * z - d * y) ^ 2 + (a * y - b * z +
      c * w + d * x) ^ 2 + (a * z + b * y - c * x + d * w) ^ 2 := by
  reflect s

/-! This is a law in characteristic 7. -/

/--
it is not a law of CommRing for the atoms
  [a, b]
-/
#guard_msgs (substring := true) in
example : (a + b) ^ 7 = a ^ 7 + b ^ 7 := by reflect s

end CommRing

section UnitalCommRing
variable {α : Type _} (s : UnitalRingSig α) [UnitalCommRing s] (a b c d x : α)

local notation "det(" a ", " b ", " c "; " d ", " e ", " f "; " g ", " h ", " i ")" =>
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

local macro_rules
  | `($x + $y) => `(s.add $x $y)
  | `($x * $y) => `(s.mul $x $y)
  | `(-$x) => `(s.neg $x)
  | `($x - $y) => `(s.add $x (s.neg $y))
  | `(0) => `(s.zero)
  | `(1) => `(s.one)

/-- The Vandermonde determinant. -/
example :
    b * c ^ 2 * d ^ 3 - b * c ^ 3 * d ^ 2 - b ^ 2 * c * d ^ 3 + b ^ 2 * c ^ 3 * d +
    b ^ 3 * c * d ^ 2 - b ^ 3 * c ^ 2 * d - a * c ^ 2 * d ^ 3 + a * c ^ 3 * d ^ 2 +
    a * b ^ 2 * d ^ 3 - a * b ^ 2 * c ^ 3 - a * b ^ 3 * d ^ 2 + a * b ^ 3 * c ^ 2 +
    a ^ 2 * c * d ^ 3 - a ^ 2 * c ^ 3 * d - a ^ 2 * b * d ^ 3 + a ^ 2 * b * c ^ 3 +
    a ^ 2 * b ^ 3 * d - a ^ 2 * b ^ 3 * c - a ^ 3 * c * d ^ 2 + a ^ 3 * c ^ 2 * d +
    a ^ 3 * b * d ^ 2 - a ^ 3 * b * c ^ 2 - a ^ 3 * b ^ 2 * d + a ^ 3 * b ^ 2 * c =
      (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c) := by
  reflect s

/-- The determinant of a product of 3 by 3 matrices. -/
example (e f g h i a' b' c' d' e' f' g' h' i' : α) :
    det(a * a' + b * d' + c * g', a * b' + b * e' + c * h', a * c' + b * f' + c * i';
      d * a' + e * d' + f * g', d * b' + e * e' + f * h', d * c' + e * f' + f * i';
      g * a' + h * d' + i * g', g * b' + h * e' + i * h', g * c' + h * f' + i * i') =
    det(a, b, c; d, e, f; g, h, i) * det(a', b', c'; d', e', f'; g', h', i') := by
  reflect s

/-- Degen's identity for eight squares. -/
example (e f g h p q r t u v w : α) :
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2) * (p ^ 2 + q ^ 2 + r ^ 2 + t
      ^ 2 + u ^ 2 + v ^ 2 + w ^ 2 + x ^ 2) = (a * p - q * b - r * c - d * t - u * e - f * v - g
      * w - x * h) ^ 2 + (q * a + b * p + t * c + v * e + h * w - d * r - f * u - x * g) ^ 2 +
      (r * a + c * p + q * d + w * e + f * x - b * t - g * u - v * h) ^ 2 + (b * r + t * a + d *
      p + v * g + x * e - q * c - h * u - f * w) ^ 2 + (u * a + e * p + q * f + r * g + h * t -
      b * v - c * w - x * d) ^ 2 + (b * u + v * a + d * w + f * p + h * r - x * c - q * e - t *
      g) ^ 2 + (c * u + w * a + b * x + f * t + g * p - v * d - r * e - q * h) ^ 2 + (v * c + d
      * u + x * a + q * g + h * p - b * w - f * r - t * e) ^ 2 := by
  reflect s

/-! This is a law of the integers modulo 7. -/

/--
it is not a law of UnitalCommRing for the atoms
  [x]
-/
#guard_msgs (substring := true) in
example :
    x * (x - 1) * (x - 2 • 1) * (x - 3 • 1) * (x - 4 • 1) * (x - 5 • 1) * (x - 6 • 1) =
      x ^ 7 - x := by
  reflect s

end UnitalCommRing
