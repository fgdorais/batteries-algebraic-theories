/-
Copyright © 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean.Elab.Command
meta import Lean.Elab.Command

/-! A linter for the style of the source files of the library and its tests. Building this module
checks every file and warns about each problem. These are the rules:

- A line has at most 100 characters.
- `lia` or `grind` replaces `omega`.
- `<|` replaces `$`.
- A `←` in a list of rewriting rules is followed by a space.
- A `variable` command comes right after a `namespace` or a named `section` command.
- The arms of a declaration by cases, or of a `match` that starts its line, are not indented.

The linter reads the text of the files and does not parse them. Where the text is not enough to
decide, it says nothing. It lives in its own library so that Lake can run it again whenever a source
file changes: see `needs` in `lakefile.toml`. -/

open Lean

namespace Equational.Style

/-- A problem in a file: the line and column, both counted from 1, and a message. -/
meta structure Problem where
  /-- The line, counted from 1. -/
  line : Nat
  /-- The column, counted from 1. -/
  col : Nat
  /-- What is wrong. -/
  msg : String

/-- Where `mask` is in the text. -/
meta inductive State where
  /-- In code. -/
  | code
  /-- In a comment that ends with the line. -/
  | lineComment
  /-- In a block comment, with the number of comments around it. -/
  | blockComment (depth : Nat)
  /-- In a string. -/
  | string
  /-- In a raw string with the given number of `#`. -/
  | rawString (hashes : Nat)

/-- Whether a character can be part of a name. -/
meta def isNameChar (c : Char) : Bool :=
  isIdRest c || c == '.'

/-- Replaces comments, strings and characters by spaces, so that only code is left, in the same
position as before. -/
meta partial def mask (text : String) : String :=
  go .code ' ' text.toList ""
where
  /-- `prev` is the character before the rest of the text. -/
  go (state : State) (prev : Char) (rest : List Char) (acc : String) : String :=
    match state, rest with
    | _, [] => acc
    | .lineComment, '\n' :: cs => go .code '\n' cs (acc.push '\n')
    | _, '\n' :: cs => go state '\n' cs (acc.push '\n')
    | .code, '-' :: '-' :: cs => go .lineComment ' ' cs (acc ++ "  ")
    | .code, '/' :: '-' :: cs => go (.blockComment 0) ' ' cs (acc ++ "  ")
    | .code, '"' :: cs => go .string ' ' cs (acc.push ' ')
    | .code, 'r' :: cs =>
      let hashes := cs.takeWhile (· == '#')
      match cs.drop hashes.length with
      | '"' :: cs' =>
        if isNameChar prev then go .code 'r' cs (acc.push 'r')
        else go (.rawString hashes.length) ' ' cs' (acc ++ blank (hashes.length + 2))
      | _ => go .code 'r' cs (acc.push 'r')
    | .code, '\'' :: '\\' :: c :: cs =>
      if isNameChar prev then go .code '\'' ('\\' :: c :: cs) (acc.push '\'')
      else
        let body := cs.takeWhile (· != '\'')
        go .code ' ' (cs.drop (body.length + 1)) (acc ++ blank (body.length + 4))
    | .code, '\'' :: c :: '\'' :: cs =>
      if isNameChar prev then go .code '\'' (c :: '\'' :: cs) (acc.push '\'')
      else go .code ' ' cs (acc ++ "   ")
    | .code, c :: cs => go .code c cs (acc.push c)
    | .blockComment depth, '/' :: '-' :: cs => go (.blockComment (depth + 1)) ' ' cs (acc ++ "  ")
    | .blockComment 0, '-' :: '/' :: cs => go .code ' ' cs (acc ++ "  ")
    | .blockComment (depth + 1), '-' :: '/' :: cs => go (.blockComment depth) ' ' cs (acc ++ "  ")
    | .string, '\\' :: '\n' :: cs => go .string '\n' cs (acc ++ " \n")
    | .string, '\\' :: _ :: cs => go .string ' ' cs (acc ++ "  ")
    | .string, '"' :: cs => go .code ' ' cs (acc.push ' ')
    | .rawString hashes, '"' :: cs =>
      if (cs.takeWhile (· == '#')).length ≥ hashes then
        go .code ' ' (cs.drop hashes) (acc ++ blank (hashes + 1))
      else go state ' ' cs (acc.push ' ')
    | _, _ :: cs => go state ' ' cs (acc.push ' ')
  /-- A string of `n` spaces. -/
  blank (n : Nat) : String := "".pushn ' ' n

/-- The words of a line of code, without attributes. -/
meta def words (line : String) : List String :=
  let ws := (line.split Char.isWhitespace).toList.map (·.toString) |>.filter (· ≠ "")
  if ws.head?.any (·.startsWith "@[") then (ws.dropWhile (!·.endsWith "]")).drop 1 else ws

/-- The number of spaces at the start of a line. -/
meta def indent (line : String) : Nat :=
  (line.toList.takeWhile (· == ' ')).length

/-- The words that can come before the keyword of a declaration or a section. -/
meta def modifiers : List String :=
  ["public", "private", "protected", "noncomputable", "meta", "partial", "nonrec", "unsafe"]

/-- The keywords of declarations that can be given by cases. -/
meta def declKeywords : List String :=
  ["def", "abbrev", "theorem", "instance", "example", "opaque"]

/-- Whether a line of code is a `namespace` or a named `section` command. -/
meta def opensScope (line : String) : Bool :=
  match (words line).dropWhile fun w => modifiers.contains w || w == "@[expose]" with
  | ["namespace", _] | ["section", _] => true
  | _ => false

/-- The problems with single words and symbols in a line of code. -/
meta def symbolProblems (n : Nat) (line : String) : Array Problem :=
  go 1 ' ' ' ' line.toList #[]
where
  /-- `prev` is the character before column `col`, and `last` the last one that is not a space. -/
  go (col : Nat) (prev last : Char) (rest : List Char) (acc : Array Problem) : Array Problem :=
    match rest with
    | [] => acc
    | c :: cs =>
      let acc :=
        if c == 'o' && "omega".toList.isPrefixOf rest && !isNameChar prev && prev != '`' &&
            !(rest.drop 5).head?.any isNameChar then
          acc.push ⟨n, col, "use `lia` or `grind` instead of `omega`"⟩
        else if c == '$' && prev.isWhitespace && cs.head?.all Char.isWhitespace then
          acc.push ⟨n, col, "use `<|` instead of `$`"⟩
        else if c == '←' && (last == '[' || last == ',') && cs.head?.any (!·.isWhitespace) then
          acc.push ⟨n, col, "write a space after `←`"⟩
        else acc
      go (col + 1) c (if c.isWhitespace then last else c) cs acc

/-- The column where the arms that follow some lines of code must start, if the lines tell. The
lines are those from the last one that is not indented, in order. -/
meta def armIndent? (lines : Array String) : Option Nat := do
  let last ← lines.back?
  let ws := words last
  if ws.getLast? == some "with" && (ws.head? == some "match" ||
      lines.size == 1 && ws.contains "match") then
    return indent last
  let ws := lines.toList.flatMap words
  let keyword ← (ws.dropWhile modifiers.contains).head?
  guard <| declKeywords.contains keyword
  guard <| !ws.any [":=", "where", "with", "fun", "by", "|"].contains
  return 0

/-- The problems of a file. -/
meta def problems (text : String) : Array Problem := Id.run do
  let mut out := #[]
  -- The lines of code from the last one that is not indented.
  let mut command : Array String := #[]
  let mut n := 0
  for (line, code) in (text.splitOn "\n").zip ((mask text).splitOn "\n") do
    n := n + 1
    if line.length > 100 then
      out := out.push ⟨n, 101, s!"the line has {line.length} characters, more than 100"⟩
    let some word := (words code).head? | continue
    out := out ++ symbolProblems n code
    if word == "variable" && !(command[0]?.any opensScope && command.size == 1) then
      out := out.push ⟨n, indent code + 1,
        "`variable` must come right after a `namespace` or a named `section` command"⟩
    if word == "|" then
      if let some i := armIndent? command then
        if indent code ≠ i then
          out := out.push ⟨n, indent code + 1, s!"the arms must start in column {i + 1}"⟩
    command := if indent code == 0 then #[code] else command.push code
  return out

/-! Tests of the linter. -/

/-- The lines and columns of the problems of a file. -/
meta def positions (text : String) : List (Nat × Nat) :=
  (problems text).toList.map fun p => (p.line, p.col)

-- Characters are counted, not bytes.
#guard positions ("".pushn 'α' 100) == []
#guard positions ("".pushn 'α' 101) == [(1, 101)]

#guard positions "  omega" == [(1, 3)]
#guard positions "x (by omega)" == [(1, 7)]
#guard positions "omega_nat my.omega `omega omega'" == []

#guard positions "f $ x" == [(1, 3)]
#guard positions "f $\n  x" == [(1, 3)]
#guard positions "`(f $x $(y) $[$z]*)" == []

#guard positions "rw [←h, ←h, ← h]" == [(1, 5), (1, 9)]
#guard positions "f (←get)" == []

-- Comments, strings and characters are not code.
#guard positions "-- omega\n/- omega /- omega -/ omega -/ omega" == [(2, 31)]
#guard positions "\"omega \\\" omega\" omega" == [(1, 18)]
#guard positions "r\"\\\" omega" == [(1, 6)]
#guard positions "r#\"\" omega\"# omega" == [(1, 14)]
#guard positions "'\"' omega '\\'' omega '\\\"' omega" == [(1, 5), (1, 16), (1, 27)]
#guard positions "h' omega h'" == [(1, 4)]

#guard positions "section A\n\n/-! A comment. -/\nvariable (a)" == []
#guard positions "@[expose] public section A\nvariable (a)" == []
#guard positions "namespace A.B\nvariable (a)" == []
#guard positions "section\nvariable (a)" == [(2, 1)]
#guard positions "section A\nvariable (a)\nvariable (b)" == [(3, 1)]
#guard positions "section A\nopen B\nvariable (a) in" == [(3, 1)]

#guard positions "def f : A → B\n| a => b" == []
#guard positions "def f : A → B\n  | a => b\n  | c => d" == [(2, 3)]
#guard positions "@[simp, a b] public theorem f\n    (x : A) :\n    A → B\n  | a => b" == [(4, 3)]
#guard positions "def f := match a with\n  | a => b" == [(2, 3)]
#guard positions "  match a with\n  | a => b" == []
#guard positions "  match a with\n    | a => b" == [(2, 5)]
-- The arms have to be indented here, or the rule says nothing about them.
#guard positions "def f := do\n  let x ← match a with\n    | a => b" == []
#guard positions "inductive A\n  | a" == []
#guard positions "def f : A where\n  g\n    | a => b" == []

/-! The check of the files. -/

/-- The directories to check. The file with the same name is checked too. -/
meta def libraries : List System.FilePath :=
  ["BatteriesEquational", "BatteriesEquationalTest", "BatteriesEquationalStyle"]

run_cmd
  for library in libraries do
    let files ← if ← library.isDir then library.walkDir else pure #[]
    for file in #[library.addExtension "lean"] ++ files.qsort (·.toString < ·.toString) do
      if file.extension == some "lean" then
        for p in problems (← IO.FS.readFile file) do
          logWarning m!"{file}:{p.line}:{p.col}: {p.msg}"

end Equational.Style
