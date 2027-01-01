/-
Copyright © 2027 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Meta.AppBuilder

/-! The `@[generic_point]` attribute, which makes a theory available to the `generic_point`
tactic. -/

open Lean Meta

namespace Equational.GenericPoint

/-- A theory with a generic point. -/
public meta structure Theory where
  /-- The theorem. -/
  thm : Name
  /-- The type of signatures, such as `GroupSig`. -/
  sig : Name
  /-- The class of models, such as `Group`. -/
  cls : Name
  /-- The type of terms, such as `Group.Term`. -/
  term : Name
  /-- The value of a term, such as `Group.Term.eval`. -/
  eval : Name
  /-- Whether the point can have symbols as coordinates. -/
  mixed : Bool
deriving Inhabited

/-- The theories with a generic point. -/
public meta initialize theoryExt : SimpleScopedEnvExtension Theory (Array Theory) ←
  registerSimpleScopedEnvExtension {
    addEntry := Array.push
    initial := #[] }

/-- `@[generic_point]` marks a theorem for use by the `generic_point` tactic. It must have the form
```
theorem generic_point {α} (s : Sig α) [Theory s] (f : Nat → α) {a b : Term}
    (h : check a b = true) : a.eval s f = b.eval s f
```
where `Term` is an inductive type with a constructor for variables, which takes a number, and a
constructor for each operation. The tactic learns the operations from `eval`, and the kernel
computes `check a b`.

It can also have the form
```
theorem generic_point {α} (s : Sig α) [Theory s] (f : Nat → α) {n : Nat} {a b : Term}
    (h : check n a b = true) : a.eval s f = b.eval s f
```
for a theory with the operations of a rig or a ring. Then the tactic chooses `n`: the first `n`
variables become numbers and the others stay symbols. -/
meta initialize registerBuiltinAttribute {
  name := `generic_point
  descr := "make a theory available to the `generic_point` tactic"
  add := fun thm _ kind => MetaM.run' do
    forallTelescope (← getConstInfo thm).type fun args type => do
      let bad {α} : MetaM α :=
        throwError "`@[generic_point]` expects a theorem of the form\n  \
          ∀ \{α} (s : Sig α) [Theory s] (f : Nat → α) \{a b : Term}, \
          check a b = true → a.eval s f = b.eval s f"
      let mixed := args.size == 8
      unless args.size == 7 || mixed do bad
      let a := if mixed then 5 else 4
      let head (e : Expr) : MetaM Name := do
        let some c := e.getAppFn.constName? | bad
        return c
      let some (_, lhs, _) := type.eq? | bad
      unless lhs.getAppArgs == #[args[0]!, args[1]!, args[3]!, args[a]!] do bad
      let typeHead (i : Nat) : MetaM Name := do
        head (← inferType args[i]!)
      let thy : Theory :=
        ⟨thm, ← typeHead 1, ← typeHead 2, ← typeHead a, ← head lhs, mixed⟩
      theoryExt.add thy kind }

end Equational.GenericPoint
