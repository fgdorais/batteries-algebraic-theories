/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Meta.Basic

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
deriving Inhabited

/-- The theories with a `reflect` theorem. -/
public meta initialize theoryExt : SimpleScopedEnvExtension Theory (Array Theory) ←
  registerSimpleScopedEnvExtension {
    addEntry := Array.push
    initial := #[] }

/-- `@[reflect]` marks the `reflect` theorem of a theory for use by the `reflect` tactic. The theorem
must have the form
```
theorem reflect {α} (s : Sig α) [Theory s] (xs : List α) {a b : α} [Reflect s a xs] [Reflect s b xs] :
    Reflect.expr s a = Reflect.expr s b → a = b
```
The tactic learns the operations from the instances of `Reflect`. -/
meta initialize registerBuiltinAttribute {
  name := `reflect
  descr := "make a theory available to the `reflect` tactic"
  add := fun thm _ kind => MetaM.run' do
    let type := (← getConstInfo thm).type
    forallTelescope type fun args _ => do
      let bad {α} : MetaM α := throwError "`@[reflect]` expects a theorem of the form\n  ∀ \{α} (s : Sig α) [Theory s] (xs : List α) \{a b : α} [Reflect s a xs] [Reflect s b xs], \
        Reflect.expr s a = Reflect.expr s b → a = b"
      unless args.size == 9 do bad
      let head (i : Nat) : MetaM Name := do
        let some c := (← inferType args[i]!).getAppFn.constName? | bad
        return c
      theoryExt.add { thm, sig := ← head 1, cls := ← head 2, reflect := ← head 6 } kind }

end Equational.Reflection
