import Lean.Replay

/-!
Run after the build with `lake env lean --run Replay.lean`.
Use the same kernel replay API as Lean's leanchecker, batching the project
as one unit over its external imports. The aggregate directly imports
every project file. This script is separate from the proof library.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (root, _) ← readModuleData (← findOLean `ForestBCR)
  let mut modules : NameSet := {}
  let mut deps : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for imp in root.imports.push { module := `ForestBCR } do
    unless (`ForestBCR).isPrefixOf imp.module do continue
    modules := modules.insert imp.module
    let (data, _) ← readModuleData (← findOLean imp.module)
    for dependency in data.imports do
      unless (`ForestBCR).isPrefixOf dependency.module do
        deps := deps.insert dependency.module
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
      decls := decls.insert ci.name ci
  let base ← importModules (deps.toArray.map fun n => {module := n}) {} 0
  for mod in base.header.moduleNames do
    if (`ForestBCR).isPrefixOf mod then throw <| IO.userError s!"Unexpected import {mod}"
  for (n, _) in decls do
    if base.contains n then throw <| IO.userError s!"Declaration already present {n}"
  IO.println s!"Replaying {decls.size} declarations from {modules.toArray.size} modules including the aggregate"
  let result ← base.toKernelEnv.replay decls
  for (n, _) in decls do
    unless (result.find? n).isSome do throw <| IO.userError s!"Missing {n}"
  IO.println s!"Lean kernel replay accepted all {decls.size} declarations"
