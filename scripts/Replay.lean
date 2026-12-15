import Lean.Replay

/-!
Replay project declarations in an environment containing only the
external imports. Run with lake env lean --run scripts/Replay.lean after building.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `RandomLift}] {}
  let mut deps : NameSet := {}
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut mods := 0
  for i in [:env.header.moduleNames.size] do
    if (`RandomLift).isPrefixOf env.header.moduleNames[i]! then
      mods := mods + 1
      let md := env.header.moduleData[i]!
      for imp in md.imports do
        unless (`RandomLift).isPrefixOf imp.module do
          deps := deps.insert imp.module
      for ci in md.constants do
        unless ci.isUnsafe || ci.isPartial do
          declarations := declarations.insert ci.name ci
  let imports := deps.toList.toArray.map fun n => ({module := n} : Import)
  let base ← importModules imports {}
  for n in base.header.moduleNames do
    if (`RandomLift).isPrefixOf n then
      throw <| IO.userError s!"Unexpected project dependency in base environment: {n}"
  let fresh := declarations.filter (fun n _ => (base.toKernelEnv.find? n).isNone)
  let target := `RandomLift.Local.local_law_and_delocalization
  unless fresh.contains target do throw <| IO.userError "Main theorem missing"
  -- A fresh elaborator environment per module keeps private names local.
  -- The checked kernel environment is retained across module boundaries.
  let mut checked := base
  for i in [:env.header.moduleNames.size] do
    if (`RandomLift).isPrefixOf env.header.moduleNames[i]! then
      let mut part : Std.HashMap Name ConstantInfo := {}
      for ci in env.header.moduleData[i]!.constants do
        if fresh.contains ci.name && (checked.toKernelEnv.find? ci.name).isNone then
          part := part.insert ci.name ci
      let next ← checked.replay part
      checked := Environment.ofKernelEnv next.toKernelEnv
  let mut thms := 0
  for (n,ci) in fresh do
    unless (checked.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Missing replayed declaration: {n}"
    if let .thmInfo _ := ci then thms := thms + 1
  IO.println s!"Lean kernel replay passed for {fresh.size} declarations ({thms} theorems) in {mods} project modules."
  IO.println s!"Rechecked {target}."
