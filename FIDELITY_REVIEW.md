# Fidelity to the manuscript and scope of the proof

The [original manuscript](source/main.tex) by Jiaoyang Huang and Ruizhe Xu states a quantitative local law, a power bound and eigenvector delocalization for random lifts. The [expanded blueprint](source/main.formalized.tex) is a separate document. It assigns identifiers to the proof steps and includes a corollary for the unrestricted lift law. Its 119 identifiers index definitions, external inputs, intermediate arguments and conclusions. Several steps share a Lean proof, and some use different intermediate statements.

The [main Lean theorem](RandomLift/Paper/Results.lean) proves the four conclusions `M.quantitative`, `M.power`, `M.delocalization` and `M.full` together, conditional on [two Dyson inputs](EXTERNAL_ARGUMENTS.md). The [entry point index](PAPER_ENTRYPOINTS.md) matches the results to the manuscript’s theorem and equation labels.

## What the estimates mean

Fix a finite connected simple base graph $H$ of minimum degree at least three, write $D$ for its maximum degree, and choose $0<\gamma<1$. Write $L=\log_{D-1}N$, $R=\lfloor\gamma L/4\rfloor$ and $r=\lfloor R/50\rfloor$. The spectral domain is

$$
z=E+\mathrm i\eta,\qquad E\in[-D,D],\qquad
|E-\tau|\ge\delta\ \ (\tau\in S),\qquad \eta\ge L^{b_0}/N.
$$

For the manuscript, $S$ is the set of singular energies and $\delta>0$. [`BlueprintGoal`](RandomLift/Paper/Blueprint.lean) includes this positivity condition. The general theorem uses $\delta$ only through the separation test and the hypotheses on the resulting domain. Regular edges and cusps are treated through the error function. The caller supplies their locations and the singular set.

**Quantitative local law.** For each ordered pair $x,y$, the comparison in `eq.main` uses the induced union of the two radius-$r$ balls. [`localGreen`](RandomLift/Local.lean) fills each missing directed edge with the physical weight of its type. Vertices outside the patch contribute an isolated $-zI$ block, so the matrix can keep the full lift as its index set. The comparison depends on the observed neighbourhood. Once that neighbourhood and the physical data are fixed, it is deterministic.

The second estimate in `thm.main` concerns the mean of the diagonal Green’s function over each fibre. [`Qvertex`](RandomLift/Empirical.lean) averages over the $N$ sheets of a fixed type. The directed ratio `Qedge` enters the proof at the intermediate comparison stage. Both final inequalities use the same $\varepsilon_*$, written as [`Scale.star` applied to `Scale.epsilon`](RandomLift/Scale.lean). A maximum over an empty set of edges or cusps contributes zero.

**Power law.** The additional upper cutoff $\eta\le1$ applies only to `thm.main.intro`. The quantitative estimates continue to all larger heights. The formal exponent is

$$
\alpha=\min\{\kappa/6,1/15\},\qquad
\kappa=-\frac{\gamma}{200}\log_{D-1}\beta.
$$

[`Parameters`](RandomLift/Paper/Theorem.lean) makes the choices of $\beta,C_\ell,a,b_0$ compatible with decay, sampling and the lower height cutoff. In particular, $1/4\le\beta<1$, $a\ge12$ and $b_0\ge10a$. Lean proves that such a choice exists before the probability exponent is selected.

**Delocalization.** The event already holds simultaneously at every admissible energy when a lift is selected. [`spectrum_bound`](RandomLift/Full/Spectrum.lean) places the eigenvalue in $[-D,D]$. At $z=\lambda+\mathrm iL^{b_0}/N$, the [diagonal estimate](RandomLift/Resolvent.lean)

$$
|u_x|^2\le\eta\,\Im G_{xx}(\lambda+\mathrm i\eta)
$$

applies to every complex unit vector with $Au=\lambda u$. This gives the bound of order $L^{b_0/2}/\sqrt N$ simultaneously on every qualifying eigenspace, including those of repeated eigenvalues.

## Conditioning and quantifier order

[`Lift`](RandomLift/Model.lean) stores one permutation per undirected edge. A linear order on the base selects the stored orientation, and reversing the edge inverts the permutation. Uniform counting on this product implements independent uniform permutations. The base is connected. The lift may have several components, so [balls](RandomLift/Geometry.lean) explicitly require reachability.

The event $\bar\Omega$ requires every induced radius-$R$ ball to have at most one cycle and at most $N^\gamma$ centres to have a cyclic ball. Let $\mathcal E_N$ denote the estimates in `EstimatesOnLift`. The main theorem fixes the scale parameters and a constant $A>0$ before quantifying over $q\in\mathbb N$. For each $q$, all sufficiently large $N$ satisfy $\mathbb P(\bar\Omega)\ge1/2$ and, with $C_D=4(2D+2)^2$,

$$
\begin{aligned}
\mathbb P(\mathcal E_N\mid\bar\Omega)&\ge1-C_DN^{-q},\\
\mathbb P(\bar\Omega\cap\mathcal E_N)&\ge1-AN^{\gamma-1}-C_DN^{-q}.
\end{aligned}
$$

The first line is the law used in the three manuscript theorems. The second combines it with [the geometric estimate](RandomLift/Full/GeometryRate.lean) from `prop:structure`. The unrestricted failure bound retains the cost of bad geometry.

## Changes to intermediate arguments

| Step | Formal treatment and scope |
|---|---|
| Short cycles and typical geometry | [Exploration](RandomLift/Exposure.lean) from separated centres bounds collisions and gives [the required probability estimate](RandomLift/Typical.lean). The proof bypasses the expectation formula for ordered families of disjoint short cycles in `F.cycles`. |
| Universal cover and path weights | [Finite forest identities](RandomLift/Full/ForestFrame.lean), [decay estimates](RandomLift/Full/Decay.lean) and [cycle updates](RandomLift/Full/Cycle.lean) give the needed bounds. The construction avoids an infinite-cover operator. The manuscript’s Perron normalization and the full set of moment estimates for its path-sum kernel are outside this proof. |
| Localization and return after switching | The [local comparison](RandomLift/Full/EnlargedComparison.lean) treats the neighbourhoods used by the switching argument. For `G.return` the proof uses two errors bounded by $\varepsilon/(16L)$ each. It does not establish a separate little-$o$ version of this step. |
| Improvement at one point | [`one_point`](RandomLift/Paper/OnePoint.lean) bounds the probability, under the full lift law, of good geometry and the weak tests together with failure of either the $\varepsilon/(2L^3)$ residual test or the $\varepsilon/L$ entry test. The bound is $2/N^{q+2}$. |
| Passage to the continuum | [`Admissible`](RandomLift/Local.lean) tracks the nonzero directed denominators and invertibility of the empirical extensions. [Vertical induction](RandomLift/Continuation.lean) propagates control through every intermediate height, providing the path required by stability. The probability estimate uses a finite grid. [`uniform_law`](RandomLift/Paper/UniformLaw.lean) then controls failure anywhere on the continuous domain. |

## Checking the proof boundary

[`result_of_collar`](RandomLift/Paper/Blueprint.lean) is an intermediate reduction with a construction hypothesis. [`Green.constructed`](RandomLift/Paper/Builder.lean) and [`Parameters.collar`](RandomLift/Paper/Theorem.lean) discharge that hypothesis. The final theorem requires no switching construction, concentration bound or continuation argument from the caller.

The [external arguments](EXTERNAL_ARGUMENTS.md) are ordinary theorem parameters. A Lean axiom audit concerns global constants used in proof terms. To establish the scope of a conditional theorem, also inspect its type and unfold the definitions of the hypotheses and event.
