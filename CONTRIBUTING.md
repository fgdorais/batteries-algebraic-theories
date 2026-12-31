# Contributing

Bug reports, questions and pull requests are welcome. For anything larger than a small fix, please
open an issue first, so that we can agree on the design before you write the code. The
[to-do list](TODO.md) has some ideas.

If a tactic fails on an equation that is a law, or is too slow, then an `example` that shows it makes
the best bug report. Please include the Lean version.

## Requirements

Every contribution must meet these.

- **License.** Contributions are released under the [Apache 2.0 license](LICENSE), and by
  contributing you agree to this. Only submit work that you have the right to release this way. If
  you adapt code from elsewhere, then its license must allow it, and the file must credit the source.
- **Axioms.** Proofs may use only the three standard axioms of Lean: `propext`, `Classical.choice`
  and `Quot.sound`. This rules out `sorry`, `native_decide` and new axioms. The command
  `lake check` checks this for the whole project, and `#print axioms` shows which axioms a theorem
  uses.
- **Dependencies.** Batteries is the only dependency.

## Building and testing

With [elan](https://github.com/leanprover/elan) installed, Lake downloads the right version of Lean.

```sh
lake build --wfail   # build the library and the tests; warnings count as errors
lake lint            # run Batteries' linter
lake check           # check the axioms, and check all proofs again in the kernel
```

The tests are examples that are checked when they are built, so the first command also runs them.
Every pull request is built this way. The other two do not run automatically, so please
run them yourself. `lake check` takes a minute or two. It works on macOS, and on Linux with
`bubblewrap` installed.

## Pull requests

- Keep each pull request to one purpose, and base it on `main`. The `nightly-testing` branch gets
  the changes from there.
- Start the title with the kind of change, a colon and a space, as in `feat: free rings`. The kind is
  one of `feat`, `fix`, `perf`, `refactor`, `style`, `doc` and `chore`, without a scope. A check
  enforces this. Pull requests are squashed, so the title becomes the commit message.
- Add tests for new features and fixed bugs. Examples go in `BatteriesEquationalTest`, not in the
  library.
- The examples in the README are also in
  [Readme.lean](BatteriesEquationalTest/Readme.lean). Change them in both places.
- If you complete an item of the to-do list, then remove it from the list.
- Leave the toolchain, `lake-manifest.json` and the workflows in `.github` alone. They come from the
  [Batteries cell template](https://github.com/leanprover-community/batteries-cell-template), and the
  workflows keep the versions in step with Batteries.

## Code

### Modules

- Every file is a `module`, and starts with the copyright header and a docstring that says what the
  file is for. New files are imported in `BatteriesEquational.lean` or `BatteriesEquationalTest.lean`,
  or in a file that these import.
- Import what the mathematics needs and no more. For example, the theory of rigs imports semirings,
  but not unital semirings.
- Mark each declaration `public` or not. Do not use `public section` to export everything at once.
- Use `@[expose]` only if other modules must compute with the definition, as for signatures and the
  operations on normal forms. Otherwise, keep the body hidden and prove lemmas about it.

### Names and variables

- Declarations are in the `Equational` namespace.
- Structures are arguments, not instances: a signature `s` with an instance such as `[Group s]`.
- Types are Greek letters, such as `α` and `β`, also when they carry a ring. The structure is in the
  signature, not in the type.
- The name of a signature says which structure it describes, as `Int.sig` and `Function.sig` do.
- `variable` commands go right after a `namespace` or a named `section` command, and nowhere else.
- Use `universe` commands only when they are necessary.

### Style

For anything not listed here, follow the code around yours.

- Lines have at most 100 characters.
- Use `lia` or `grind` instead of `omega`.
- Give definitions, classes and tactics a docstring. The linter reports the missing ones.
