import RandomLift
import Lean.Elab.Command
import Lean.Util.FoldConsts

/-!
Run with `lake env lean ProofRouteAudit.lean` after building RandomLift.

Every route tests reachability in the graph of declaration values. We inspect
proof terms and the definitions they use, including private helpers. Importing
a module or mentioning a result in a declaration's type alone adds no edge.
These checks track the proof architecture. They do not certify that a lemma is
logically indispensable or replace the separate axiom audit.
-/

open Lean Elab Command
namespace ProofRouteAudit

/-- Identify project declarations by their defining module, including private names. -/
def belongsToProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`RandomLift).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

/-- Read each body once, retaining only references within the project. -/
def valueGraph (env : Environment) : NameMap (Array Name) := Id.run do
  let mut graph : NameMap (Array Name) := {}
  for i in [:env.header.moduleNames.size] do
    if (`RandomLift).isPrefixOf env.header.moduleNames[i]! then
      for n in env.header.moduleData[i]!.constNames do
        let some info := env.find? n | continue
        let some body := info.value? (allowOpaque := true) | continue
        let deps := body.getUsedConstants.filter (belongsToProject env)
        graph := graph.insert n deps
  return graph

partial def visit (graph : NameMap (Array Name)) (n : Name) : StateM NameSet Unit := do
  unless (← get).contains n do
    modify (·.insert n)
    if let some deps := graph.find? n then
      for dep in deps do visit graph dep

/-- Each entry gives the label, theorem, required dependencies and exclusions. -/
def routes : List (String × Name × List Name × List Name) := [
  ("Adaptive exposure and good geometry", `RandomLift.Exposure.typical,
    [`RandomLift.Exposure.multiple_bound, `RandomLift.Exposure.many_bound,
     `RandomLift.Exposure.adaptive, `RandomLift.Exposure.branch_ratio], []),
  ("Stability at large modulus", `RandomLift.Local.BoundedStability.extend,
    [`RandomLift.Local.high_stability, `RandomLift.Tree.Branch.high_bound,
     `RandomLift.Algebra.residual_diff], []),
  ("Detection and cancellation under rematching", `RandomLift.Residual.improve_of_comparison,
    [`RandomLift.Residual.regular_of_omega, `RandomLift.Residual.detect_lift,
     `RandomLift.Residual.transfer_single, `RandomLift.Residual.cancellation], []),
  ("Residual probability from tree comparison", `RandomLift.Local.residual_probability,
    [`RandomLift.Residual.tree_comparison, `RandomLift.Local.RStep.count,
     `RandomLift.Residual.improve_of_comparison],
    [`RandomLift.Green.improve, `RandomLift.Green.constructed]),
  ("Green bound from weighted completions", `RandomLift.Green.improve,
    [`RandomLift.Green.code_bound, `RandomLift.Green.Draw.detect,
     `RandomLift.Sampling.transfer_le, `RandomLift.Green.rare], []),
  ("Original and switched collars", `RandomLift.Green.constructed,
    [`RandomLift.Local.collar_of_accepted, `RandomLift.Green.Ready.finish,
     `RandomLift.Green.Sites.canonical_enlarged, `RandomLift.Green.Sites.canonical_return], []),
  ("Green probability from coded samples", `RandomLift.Local.green_probability,
    [`RandomLift.Green.constructed, `RandomLift.Sampling.Core.code_exists,
     `RandomLift.Local.GStep.count, `RandomLift.Green.improve],
    [`RandomLift.Residual.improve_of_comparison]),
  ("Joint improvement at one energy", `RandomLift.Local.one_point,
    [`RandomLift.Local.residual_probability, `RandomLift.Local.green_probability],
    [`RandomLift.Local.BoundedStability.extend, `RandomLift.Local.empirical_stability]),
  ("Energy net and vertical continuation", `RandomLift.Continuation.uniform_good,
    [`RandomLift.Continuation.Domain.energy_net, `RandomLift.Continuation.Tests.vertical,
     `RandomLift.Continuation.Tests.continuum], []),
  ("Finite local law with both switching bounds", `RandomLift.Local.finite_local_law,
    [`RandomLift.Local.RStep.count, `RandomLift.Local.GStep.count,
     `RandomLift.Local.empirical_stability, `RandomLift.bipartite_balance,
     `RandomLift.Continuation.uniform_good], []),
  ("Finite probabilities with geometric loss", `RandomLift.Local.finite_joint_law,
    [`RandomLift.Exposure.typical_estimate, `RandomLift.Local.finite_local_law,
     `RandomLift.Continuation.full_law], []),
  ("Eigenvector bound from the Ward identity", `RandomLift.Local.delocalization,
    [`RandomLift.eigentest, `RandomLift.ward], []),
  ("Conditional reduction and initialization", `RandomLift.Local.result_of_collar,
    [`RandomLift.Local.green_ready, `RandomLift.Local.reduction,
     `RandomLift.Local.direct_start, `RandomLift.Local.finite_local_law],
    [`RandomLift.Green.constructed]),
  ("Joint law for prescribed parameters", `RandomLift.Local.random_lift,
    [`RandomLift.Local.result_of_collar, `RandomLift.Green.constructed,
     `RandomLift.Local.BoundedStability.extend, `RandomLift.Exposure.typical,
     `RandomLift.Continuation.full_law], []),
  ("Choice of admissible parameters", `RandomLift.Local.random_lift_exists,
    [`RandomLift.Local.parameters_exist, `RandomLift.Local.random_lift], []),
  ("Blueprint goal", `RandomLift.Local.blueprint,
    [`RandomLift.Local.random_lift_exists, `RandomLift.Local.JointLaw.paper], []),
  ("Uniform exceptional event", `RandomLift.Local.uniform_law,
    [`RandomLift.Local.random_lift, `RandomLift.Continuation.Tests.continuum], []),
  ("Explicit estimates on a single event", `RandomLift.Local.local_law_and_delocalization,
    [`RandomLift.Local.random_lift_exists, `RandomLift.Local.PaperEvent.explicit,
     `RandomLift.Local.replace, `RandomLift.Local.power_law,
     `RandomLift.Local.delocalization, `RandomLift.separated_eigenvectors], [])
]

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let graph := valueGraph env
  for (label, root, required, forbidden) in routes do
    -- Validate exclusions too, so a renamed theorem cannot silently pass.
    for n in root :: (required ++ forbidden) do
      let some (.thmInfo _) := env.find? n
        | throwError "Expected a checked theorem in {label}: {n}"
      unless belongsToProject env n do
        throwError "Theorem outside the project in {label}: {n}"
    let (_, deps) := (visit graph root).run {}
    for n in required do
      unless n != root && deps.contains n do
        throwError "Required proof dependency missing in {label}: {n}"
    for n in forbidden do
      if deps.contains n then
        throwError "Excluded proof dependency appears in {label}: {n}"
    logInfo m!"ROUTE_PASS {label}: {root}"
  logInfo m!"PROOF_ROUTE_COUNT {routes.length}"

end ProofRouteAudit
