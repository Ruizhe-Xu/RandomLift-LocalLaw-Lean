# Paper theorem entry points

Import the [main results](RandomLift/Paper/Main.lean) and inspect the event on one lift alongside its probability bound.

```lean
import RandomLift.Paper.Main

#print RandomLift.Local.EstimatesOnLift
#check RandomLift.Local.local_law_and_delocalization
```

[`EstimatesOnLift`](RandomLift/Paper/Results.lean) specifies the inequalities with their constants. [`local_law_and_delocalization`](RandomLift/Paper/Results.lean) gives the quantifier order, proves positivity of the power exponent and bounds the probability of this **single event**. The proof assumes [two deterministic Dyson inputs](EXTERNAL_ARGUMENTS.md).

The tables use labels from the [original manuscript](source/main.tex) and identifiers from the [separate expanded blueprint](source/main.formalized.tex). All Lean names omit the prefix `RandomLift.`.

## Main conclusions

| Manuscript | Blueprint | Where to look in Lean |
|---|---|---|
| `thm.main`, equation `eq.main` | `M.quantitative` | [`Local.Quantitative` and `Local.replace`](RandomLift/Full/Consequences.lean) give the entrywise estimate for the physical [`Local.localGreen`](RandomLift/Local.lean). |
| `thm.main`, equation `eq.main 2` | `M.quantitative` | The second conjunct of [`Local.Quantitative`](RandomLift/Full/Consequences.lean) bounds [`Qvertex`](RandomLift/Empirical.lean) separately for every base vertex. |
| `thm.main.intro` | `M.power` | [`Local.power_law`](RandomLift/Full/Consequences.lean) gives the power bound for $\eta\le1$. [`Local.powerRate`](RandomLift/Paper/Results.lean) gives the positive exponent. |
| `thm.delocalization.intro` | `M.delocalization` | [`Local.delocalization`](RandomLift/Full/Consequences.lean) uses the diagonal [`eigentest`](RandomLift/Resolvent.lean). [`separated_eigenvectors`](RandomLift/Full/Spectrum.lean) removes the separate spectral interval condition. |
| `prop:structure` combined with the three conclusions | `M.full` | The final bound in [`Local.local_law_and_delocalization`](RandomLift/Paper/Results.lean) gives the unrestricted probability of good geometry and all estimates together. |

## Choosing an interface

| Goal | Declaration |
|---|---|
| Use explicit estimates without any auxiliary grid or regime | [`Local.local_law_and_delocalization`](RandomLift/Paper/Results.lean) |
| Supply a particular admissible choice of $\beta,C_\ell,a,b_0$ | [`Local.Parameters` and `Local.random_lift`](RandomLift/Paper/Theorem.lean) |
| Obtain admissible parameters together with a canonical regime and the uniform bootstrap event | [`Local.random_lift_exists` and `Local.JointLaw`](RandomLift/Paper/Theorem.lean), [`Local.PaperEvent`](RandomLift/Paper/Statement.lean) |
| Check the original blueprint goal with the all-height stability hypothesis | [`Local.BlueprintGoal`](RandomLift/Paper/Blueprint.lean) and its proof [`Local.blueprint`](RandomLift/Paper/Theorem.lean) |

## Proof landmarks

| Manuscript or blueprint step | Lean declarations |
|---|---|
| Labelled lift model and `def:barOmega` | [`Lift`, `edgePerm` and `liftGraph`](RandomLift/Model.lean), [`barOmega`](RandomLift/Geometry.lean), [`Local.goodSet`](RandomLift/Paper/Asymptotic.lean) |
| `prop:structure` | [`Exposure.typical`](RandomLift/Full/GeometryRate.lean) |
| `def:empirical-Q-p` and `e:bipartite-balance-final` | [`Qedge`, `empirical_reconstruction` and `bipartite_balance`](RandomLift/Empirical.lean) |
| `def:ext` and `M.local` | [`Local.patch`, `Local.slots`, `Local.ext` and `Local.localGreen`](RandomLift/Local.lean) |
| `def:parameters` and `e:def-epsilon-star` | [`Scale.epsilon` and `Scale.star`](RandomLift/Scale.lean), [`Local.parameters_exist`](RandomLift/Paper/Theorem.lean) |
| `def:Omega` and `def:Omega-minus` | [`Local.tests`](RandomLift/Local.lean) specialized to [`Continuation.Tests.Omega`](RandomLift/Continuation.lean) with factors $1$ and $1/2$ |
| `prop:bootstrap-start` | [`Local.direct_start`](RandomLift/Full/HighDyson.lean) |
| `prop:residual-improvement` and `prop:green-improvement` | [`Local.residual_probability`](RandomLift/Paper/Asymptotic.lean), [`Green.constructed`](RandomLift/Paper/Builder.lean), [`Local.green_probability`](RandomLift/Paper/Theorem.lean) |
| Both improvements at one deterministic spectral point | [`Local.one_point`](RandomLift/Paper/OnePoint.lean) |
| `prop:bootstrap` and uniform continuation | [`Local.empirical_stability`](RandomLift/Full/Stability.lean), [`Continuation.Tests.vertical` and `Continuation.Tests.continuum`](RandomLift/Continuation.lean), [`Local.uniform_law`](RandomLift/Paper/UniformLaw.lean) |

The [fidelity review](FIDELITY_REVIEW.md) explains which proof steps use alternative arguments, how the two probability laws differ and where the analytic hypotheses enter.
