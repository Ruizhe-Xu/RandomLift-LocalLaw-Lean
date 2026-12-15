import RandomLift
import Lean.Elab.Command

/-! Enumerate theorem constants in the compiled project. Keep their actual
kernel names, including names introduced for private and auxiliary proofs. -/
open Lean Elab Command

set_option pp.privateNames true
set_option pp.universes true
set_option format.width 120
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut total := 0
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    unless (`RandomLift).isPrefixOf modName do continue
    for n in env.header.moduleData[i]!.constNames do
      if seen.contains n then continue
      let some (.thmInfo ci) := env.find? n | continue
      seen := seen.insert n
      total := total + 1
      logInfo m!"THEOREM {modName} {n} : {ci.type}"
  if total == 0 then throwError "No theorem signatures found"
  logInfo m!"THEOREM_COUNT {total}"
