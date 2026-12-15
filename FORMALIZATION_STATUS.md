# Formalization status

[`RandomLift.Local.local_law_and_delocalization`](RandomLift/Paper/Results.lean) proves the four blueprint conclusions on the same event, conditional on [two Dyson inputs](EXTERNAL_ARGUMENTS.md). The proof constructs the switching comparisons and proves the probability estimates. The physical solution, its regularity bounds and stability for the selected branch remain explicit hypotheses.

## Local verification record

The reorganized sources were built and audited with Lean **4.19.0** on Linux. The local run used cached dependencies at the revisions in [`lake-manifest.json`](lake-manifest.json), including Mathlib [`c44e0c8`](https://github.com/leanprover-community/mathlib4/commit/c44e0c8ee63ca166450922a373c7409c5d26b00b). The [GitHub workflow](.github/workflows/lean.yml) produces its own reports when it runs.

| Check | Result |
|---|---|
| Library build | 151 modules including the root import |
| Source correspondence | 38 article labels and 119 blueprint labels |
| [Axiom audit](scripts/AxiomAudit.lean) | 2,804 theorem entries across modules. Global axioms were `propext`, `Classical.choice` and `Quot.sound`. |
| [Signature audit](scripts/SignatureAudit.lean) | 2,795 distinct theorem names including private proofs and generated auxiliary theorems |
| [Proof dependencies](ProofRouteAudit.lean) | 18 checks passed |
| [Lean kernel replay](scripts/Replay.lean) | 4,188 declarations rechecked, including all 2,795 distinct theorems and the main result |

The module count comprises 21 foundational files, 105 auxiliary files, 21 files that assemble the paper results, and four import modules. The axiom traversal visits theorem entries as stored by each module. The signature inventory deduplicates by kernel name. These counts include auxiliary proofs that Lean generates during elaboration. They measure a different quantity from the number of results in the article.

## What the checks establish

- The [source checks](scripts/verify.py) follow project imports from `RandomLift.lean`, check the two correspondence tables and verify the hash of the blueprint. They also reject the tokens `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `unsafe` and `implemented_by` anywhere in a project module, including comments.
- The [axiom audit](scripts/AxiomAudit.lean) traverses dependencies of all project theorem constants, including those outside the main theorem's proof. It rejects additional global axioms.
- The [proof route checks](ProofRouteAudit.lean) traverse declaration bodies. For example, the one-point conclusion must reach both switching estimates, and the main theorem must reach the power and eigenvector estimates. Some routes also exclude dependencies. Reachability records the proof used. It does not establish logical necessity.
- The [kernel replay](scripts/Replay.lean) begins with an environment containing only external imports. It rechecks the project's safe, nonpartial declarations in import order and verifies that each resulting name is present. This is a second pass through the Lean kernel.

The [fidelity review](FIDELITY_REVIEW.md) describes the alternative proofs and restricted intermediate estimates. The [public signatures](scripts/Statements.lean) expose the mathematical assumptions carried by the theorem types. These hypotheses do not appear in `#print axioms`.

## Running the checks

With the pinned toolchain available, run `lake exe cache get` once to obtain the Mathlib build cache. Then run

```bash
python3 scripts/verify.py
```

The command builds the library and reruns every audit. Lake reuses unchanged dependencies. Use `--prepare` to check the source inventory without Lean, `--incremental` to request the default build mode explicitly, or `--audit-only` to fail if any Lake target needs rebuilding. Each invocation clears the previous reports produced by the script. The preparation step alone does not produce a verification pass.

For individual checks after `lake build`, the commands are

```bash
lake env lean scripts/Statements.lean
lake env lean scripts/AxiomAudit.lean
lake env lean scripts/SignatureAudit.lean
lake env lean ProofRouteAudit.lean
lake env lean --run scripts/Replay.lean
```

The generated `validation/` directory is excluded from Git. A full run writes `verification.json`, the input hashes in `inputs.json`, a `theorem_inventory.json` mapping kernel names to modules, and separate logs for the build, Lean version, statements, axioms, signatures, proof routes and replay. The workflow uploads these files as a run artifact.
