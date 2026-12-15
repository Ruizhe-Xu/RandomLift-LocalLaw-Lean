import RandomLift
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Traverse the kernel theorem declarations of *every* project module, including private
declarations and auxiliary proofs. Any theorem using an extra axiom or sorryAx fails
the audit even if that declaration is unused by the final theorem. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut mods : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if (`RandomLift).isPrefixOf modName then
      mods := mods + 1
      for name in env.header.moduleData[i]!.constNames do
        match env.find? name with
        | some (.thmInfo _) => names := names.push name
        | some (.axiomInfo a) =>
          if !a.isUnsafe then throwError "New axiom {name}"
        | _ => pure ()
  let (_, state) := ((names.forM CollectAxioms.collect).run env).run {}
  if mods < 2 ∨ names.isEmpty then throwError "Empty audit"
  for ax in state.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {mods} modules, {names.size} theorem declarations. Axioms: {state.axioms}"

#print axioms RandomLift.Local.finite_joint_law
#print axioms RandomLift.Local.delocalization
#print axioms RandomLift.Residual.improve_of_comparison
#print axioms RandomLift.Green.improve
#print axioms RandomLift.Exposure.typical

#print axioms RandomLift.Local.residual_probability
#print axioms RandomLift.Local.reduction
#print axioms RandomLift.Local.result_of_collar
#print axioms RandomLift.Green.constructed
#print axioms RandomLift.Local.green_probability
#print axioms RandomLift.Local.random_lift
#print axioms RandomLift.Local.random_lift_exists
#print axioms RandomLift.Local.blueprint
#print axioms RandomLift.Local.one_point
#print axioms RandomLift.Local.uniform_law
#print axioms RandomLift.Local.local_law_and_delocalization
