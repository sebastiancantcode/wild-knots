import Lean

/-!
Count project constants reachable from one theorem by following dependencies
in its kernel type and body. Use `lean --run scripts/Reach.lean MODULE THEOREM [--list]`.
The optional list prints TSV rows giving module, name, first and last line.
-/

open Lean

namespace Reach

def project (m : Name) : Bool := (`WildKnot).isPrefixOf m || (`Simple).isPrefixOf m || (`Product).isPrefixOf m

def declModule (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  env.header.moduleNames[i.toNat]?

def closure (env : Environment) (root : Name) : IO (Std.HashSet Name) := do
  let mut visited : Std.HashSet Name := {}
  let mut todo := #[root]
  while let some n := todo.back? do
    todo := todo.pop
    if visited.contains n then continue
    let some m := declModule env n | continue
    if !project m then continue
    let some c := env.find? n | throw (IO.userError s!"missing declaration {n}")
    visited := visited.insert n
    for dep in c.getUsedConstantsAsSet do todo := todo.push dep
  return visited

def report (env : Environment) (root : Name) (listing : Bool) : IO Unit := do
  let used ← closure env root
  if used.isEmpty then
    throw (IO.userError s!"no project declaration found for {root}")
  let mut mods : Std.HashSet Name := {}
  let mut lines : Std.HashSet (Name × Nat) := {}
  let mut ranges : Std.HashSet (Name × Nat × Nat × Nat × Nat) := {}
  let mut ranged := 0
  for n in used.toArray.qsort Name.lt do
    let some m := declModule env n | continue
    mods := mods.insert m
    let some r := declRangeExt.find? (level := .exported) env n <|>
      declRangeExt.find? (level := .server) env n | do
        if listing then IO.println s!"{m}\t{n}\t0\t0"
        continue
    ranged := ranged + 1
    ranges := ranges.insert (m,r.range.pos.line,r.range.pos.column,r.range.endPos.line,r.range.endPos.column)
    let first := r.range.pos.line
    let last := r.range.endPos.line - (if r.range.endPos.column = 0 then 1 else 0)
    if listing then IO.println s!"{m}\t{n}\t{first}\t{last}"
    for i in [first:last+1] do lines := lines.insert (m,i)
  IO.eprintln s!"{root}: {mods.size} modules, {used.size} kernel constants, {ranged} with source ranges, {ranges.size} distinct ranges, {lines.size} unique lines"

end Reach

def main (args : List String) : IO Unit := do
  let moduleName :: thm :: options := args |
    throw (IO.userError "usage: lean --run scripts/Reach.lean MODULE THEOREM [--list]")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := moduleName.toName}] {} (loadExts := false) (level := .private)
  Reach.report env thm.toName (options.contains "--list")
