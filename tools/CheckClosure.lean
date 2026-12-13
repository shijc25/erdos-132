import Lean

open Lean

/- Audit the constants in the types and values reachable from the conjunction.
   Run in a fresh process with "lake env lean --run tools/CheckClosure.lean"
   after building Erdos132. This file is not imported by the proof. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mod := `Erdos132
  let root := `OMA.S_erdos_132.main
  let env ← Lean.importModules #[{module := mod}] {} 0
  let some idx := env.getModuleIdx? mod | throw (IO.userError "missing project module")
  let mut todo := [root]
  let mut seen : NameSet := {}
  let mut localCount := 0
  let mut total := 0
  let mut axms : List Name := []
  let mut uns := 0
  let mut part := 0
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throw (IO.userError s!"missing declaration {n}")
    total := total + 1
    if env.getModuleIdxFor? n == some idx then localCount := localCount + 1
    if c.isAxiom then axms := n :: axms
    if c.isUnsafe then uns := uns + 1
    if c.isPartial then part := part + 1
    for dep in c.getUsedConstantsAsSet do
      if !seen.contains dep then todo := dep :: todo
  let axioms := (axms.map (·.toString)).mergeSort
  IO.println s!"root={root}"
  IO.println s!"constants={total}"
  IO.println s!"project={localCount}"
  IO.println s!"unsafe={uns}"
  IO.println s!"partial={part}"
  IO.println s!"axioms={axioms}"
  unless axioms == ["Classical.choice", "Quot.sound", "propext"] && uns == 0 && part == 0 do
    throw (IO.userError "unexpected dependencies")
