module
meta import Lean
meta import Lake.Check.Compare
meta import Lake.Check.Util

/-!
# Compare the compiled statements with Lake's declaration checker

Load the modules in separate environments. Collect the constants required
for statement comparison by name and invoke Lake.Check.compareAt directly.
The export, kernel replay, sandbox and independent checkers used in a full
verification are outside this local test.
-/

open Lean

set_option maxHeartbeats 200000000 in
run_cmd do
  let raw ← IO.FS.readFile "comparator.json"
  let .ok cfg := Json.parse raw | throwError "Invalid JSON."
  let .ok names := cfg.getObjValAs? (Array String) "theorem_names"
    | throwError "Missing theorem list."
  let targets := names.map String.toName
  let spec ← importModules #[{module := `Challenge}] {} (level := .private)
  let sol ← importModules #[{module := `Solution}] {} (level := .private)
  if spec.header.moduleNames.contains `Solution || sol.header.moduleNames.contains `Challenge then
    throwError "The two environments must be independent."
  let mut n : Nat := 0
  let mut d : Nat := 0
  let mut entries : Array Name := #[]
  for mod in spec.header.moduleNames, data in spec.header.moduleData do
    unless mod == `Challenge do continue
    for x in data.constants do
      let k := x.name
      unless k.getPrefix == `Kirchhoff.Registration do continue
      if x.isTheorem then
        unless targets.contains k do throwError m!"Theorem missing from comparator.json: {k}"
        n := n + 1
      else
        unless x.value?.isSome do throwError m!"Expected a concrete definition: {k}"
        entries := entries.push k
        d := d + 1
  unless n > 0 && n == names.size && d > 0 do throwError "Incomplete theorem list."
  let mut left : Std.HashMap Name ConstantInfo := {}
  let mut right : Std.HashMap Name ConstantInfo := {}
  let mut todo := targets ++ entries
  while let some k := todo.back? do
    todo := todo.pop
    if left.contains k then continue
    let some x := spec.checked.get.find? k | throwError m!"No specification for {k}."
    let some y := sol.checked.get.find? k | throwError m!"No implementation for {k}."
    left := left.insert k x
    right := right.insert k y
    if targets.contains k then
      unless x.isTheorem && y.isTheorem do throwError m!"Expected a pair of theorems for {k}."
      todo := todo ++ x.type.getUsedConstants
    else
      let deps := (Lake.Check.runForUsedConsts (m := StateM (Array Name)) x
        (fun name => modify (·.push name))).run #[]
      todo := todo ++ deps.2
  let result := Lake.Check.compareAt ⟨left, #[]⟩ ⟨right, #[]⟩ targets #[] entries
  if let .error err := result then throwError err
  logInfo m!"Compared {n} theorem types and {d} definitions over {left.size} constants."
