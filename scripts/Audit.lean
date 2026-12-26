module
meta import Lean

/-!
# Axiom closure of the entire local library

Load the private parts of the modules in a fresh read-only environment.
An ordinary module import can omit private declarations and theorem bodies.
Walk both types and values, including opaque values. Reject a missing constant
as well as an unexpected axiom. The individual application tests also run
Lean's own axiom reporter. Neither operation is a second kernel check.
-/

open Lean

set_option maxHeartbeats 200000000 in
run_cmd do
  let env ← importModules #[{module := `Solution}] {} (level := .private)
  let kernel := env.checked.get
  let mut todo : Array Name := #[]
  let mut seen : NameSet := {}
  let mut encountered : NameSet := {}
  for root in [`Kirchhoff, `Weights, `Damping, `Unified, `Solution] do
    let mut modules : Nat := 0
    let mut decls : Nat := 0
    let mut thms : Nat := 0
    for name in env.header.moduleNames, data in env.header.moduleData do
      unless root.isPrefixOf name do continue
      modules := modules + 1
      for ci in data.constants do
        decls := decls + 1
        if ci.isTheorem then thms := thms + 1
        todo := todo.push ci.name
    if modules == 0 || (root != `Solution && thms == 0) then
      throwError m!"Missing local declarations for {root}."
    logInfo m!"{root}: {modules} modules, {decls} declarations, {thms} theorems."
  let total := todo.size
  while let some name := todo.back? do
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := kernel.find? name | throwError m!"Missing constant: {name}"
    if ci.isAxiom then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError m!"Unexpected axiom: {name}"
      encountered := encountered.insert name
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  logInfo m!"Dependency closure: {seen.size} constants. Axioms: {encountered.toList}."
  logInfo m!"Audited {total} local declarations."
