/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BatteriesEquational.Identities
public meta import Lean.Meta.AppBuilder

/-! The `@[reflect]` attribute, which makes a theory available to the `reflect` tactic. -/

open Lean Meta

namespace Equational.Reflection

/-- A theory with a `reflect` theorem. -/
public meta structure Theory where
  /-- The theorem. -/
  thm : Name
  /-- The type of signatures, such as `GroupSig`. -/
  sig : Name
  /-- The class of models, such as `Group`. -/
  cls : Name
  /-- The class of terms with a normal form, such as `Group.Reflect`. -/
  reflect : Name
  /-- Whether products distribute over sums and `reflect` may keep sums in products as atoms. -/
  lazy : Bool := false
  /-- For a lazy theory, whether multiplication is commutative. -/
  comm : Bool := false
deriving Inhabited

/-- The theories with a `reflect` theorem. -/
public meta initialize theoryExt : SimpleScopedEnvExtension Theory (Array Theory) ←
  registerSimpleScopedEnvExtension {
    addEntry := Array.push
    initial := #[] }

/-- `@[reflect]` marks the `reflect` theorem of a theory for use by the `reflect` tactic. The
theorem must have the form
```
theorem reflect {α} (s : Sig α) [Theory s] (xs : List α) {a b : α}
    [Reflect s a xs] [Reflect s b xs] : Reflect.expr s a = Reflect.expr s b → a = b
```
The tactic learns the operations from the instances of `Reflect`.

`@[reflect lazy]` allows the tactic to keep sums as atoms until they must be broken up. The
signature must have operations `add` and `mul`, and may have `zero`, `one` and `neg`. The laws of
the theory must be the ones that hold for these operations in all rings, or in all commutative
rings, and the fields of `Reflect` must be `expr` and `eval_eq`. -/
meta initialize registerBuiltinAttribute {
  name := `reflect
  descr := "make a theory available to the `reflect` tactic"
  add := fun thm stx kind => MetaM.run' do
    let type := (← getConstInfo thm).type
    forallTelescope type fun args _ => do
      let bad {α} : MetaM α :=
        throwError "`@[reflect]` expects a theorem of the form\n  \
          ∀ \{α} (s : Sig α) [Theory s] (xs : List α) \{a b : α} \
          [Reflect s a xs] [Reflect s b xs], \
          Reflect.expr s a = Reflect.expr s b → a = b"
      unless args.size == 9 do bad
      let head (i : Nat) : MetaM Name := do
        let some c := (← inferType args[i]!).getAppFn.constName? | bad
        return c
      let opt := stx[1][0]
      let lazy := opt.getId == `lazy
      unless opt.isMissing || lazy do throwErrorAt opt "`@[reflect]` has only the option `lazy`"
      let comm ← if lazy then
          pure (← synthInstance? (← mkAppM ``OpComm #[← mkProjection args[1]! `mul])).isSome
        else pure false
      let thy := { thm, sig := ← head 1, cls := ← head 2, reflect := ← head 6, lazy, comm }
      theoryExt.add thy kind }

end Equational.Reflection
