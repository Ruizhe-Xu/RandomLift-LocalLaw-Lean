# Local Law and Eigenvector Delocalization for Random Lifts — Lean 4 Formalization

A Lean 4 and Mathlib formalization of **Local Law and Eigenvector Delocalization for Random Lifts** by **Jiaoyang Huang and Ruizhe Xu**.

[Main theorem](RandomLift/Paper/Results.lean) · [Paper entry points](PAPER_ENTRYPOINTS.md) · [External arguments](EXTERNAL_ARGUMENTS.md) · [Blueprint PDF](source/RandomLift-Blueprint.pdf) · [Verification](FORMALIZATION_STATUS.md)

**Verification scope.** The formalization establishes the local law and eigenvector estimates for random lifts, taking the regularity estimates for the physical Dyson solution and a bounded-domain stability theorem as external mathematical inputs. The construction of the random lift, the switching argument, and the probability estimates are formalized within this project. 
The precise external assumptions are documented in [External arguments](EXTERNAL_ARGUMENTS.md). A related, independent formalization is available in the [non-symmetric Dyson equations project](https://github.com/Ruizhe-Xu/Non-symmetric-Dyson-Equations).

## Main results
Let $H$ be a finite connected simple graph with minimum degree at least three and maximum degree $D$. A random $N$-lift of $H$ is constructed by assigning an independent uniform permutation of the $N$ sheets to each edge.

Let $A$ be the adjacency matrix of the random lift and define its Green's function by

$$
G(z)=(A-zI)^{-1},\qquad z=E+\mathrm{i}\eta.
$$

We establish the following two main results.

Local law. We establish a quantitative entrywise approximation of the Green's function $G_{xy}(z)$ by the Green's function of a suitable local subgraph containing $x$ and $y$, with effective boundary weights determined by the Dyson solution. The estimates hold uniformly for $E\in[-D,D]$ at a fixed positive distance from the singular energies, down to spectral scales of order $(\log N)^{b_0}/N$. For $\eta\leq 1$, the entrywise error is of order $(N\eta)^{-\alpha}$ for some $\alpha>0$. In particular, the local law applies not only in the regular bulk but also near regular spectral edges and cusps.

Lean formalization: [`Quantitative` and `power_law`](https://github.com/Ruizhe-Xu/RandomLift-LocalLaw-Lean/blob/main/RandomLift/Full/Consequences.lean).

Eigenvector delocalization. As a consequence of the local law, we establish complete eigenvector delocalization. Every normalized eigenvector $u$ whose eigenvalue stays a fixed positive distance from the singular energies satisfies

$$
|u|_\infty\lesssim
\frac{(\log N)^{b_0/2}}{\sqrt N}.
$$

Lean formalization: [`delocalization`](https://github.com/Ruizhe-Xu/RandomLift-LocalLaw-Lean/blob/main/RandomLift/Full/Consequences.lean).

## Manuscript versions

- [`source/main.tex`](source/main.tex) preserves the original article. The [source directory](source/README.md) includes the bibliography and four figures. The [article index](CORRESPONDENCE.md#manuscript-labels-in-source-order) covers 38 labelled definitions and results.
- [`source/main.formalized.tex`](source/main.formalized.tex) is the expanded proof blueprint. Its [119 labelled steps](CORRESPONDENCE.md) link to definitions, external inputs, Lean proofs and alternative arguments. The [machine-readable index](source/blueprint.json) records dependencies.

## AI-generated formalization

ChatGPT (OpenAI) generated the Lean formalization from the authors' manuscript and subsequent guidance. The [paper entry points](PAPER_ENTRYPOINTS.md) identify the statements to inspect when comparing the formalization with the article.

## Status and qualifications

All 151 modules built locally with Lean 4.19.0. Kernel replay checked 4,188 declarations, including 2,795 distinct theorem names. All 18 [proof-dependency checks](ProofRouteAudit.lean) passed. The only global axioms reported were `propext`, `Classical.choice` and `Quot.sound`. The [verification record](FORMALIZATION_STATUS.md) explains the counting conventions and the scope of these checks.

## Build and verification

The project pins Lean 4.19.0 in [`lean-toolchain`](lean-toolchain) and the corresponding Mathlib revision in [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json). With Elan, Git and Python 3.9 or later installed, run these commands in the repository root.

```bash
lake exe cache get
lake build
python3 scripts/verify.py
```

To inspect the public statement in Lean, use

```lean
import RandomLift.Paper.Main

#print RandomLift.Local.EstimatesOnLift
#check RandomLift.Local.local_law_and_delocalization
#print axioms RandomLift.Local.local_law_and_delocalization
```

The [GitHub Actions workflow](.github/workflows/lean.yml) runs on pushes and pull requests to `main` and on manual dispatch. It uploads fresh reports from `validation/`. See [the verification guide](FORMALIZATION_STATUS.md#running-the-checks) for individual commands and report files.

## Repository structure

| Path | Contents |
|---|---|
| [`RandomLift.lean`](RandomLift.lean) and [`RandomLift/`](RandomLift/) | Full project import and foundational modules |
| [`RandomLift/Paper/`](RandomLift/Paper/) and [`RandomLift/Paper.lean`](RandomLift/Paper.lean) | Theorem statements and their assembly |
| [`RandomLift/Full/`](RandomLift/Full/) and [`RandomLift/Full.lean`](RandomLift/Full.lean) | Auxiliary geometry, matrix estimates, sampling, switching and continuation proofs |
| [`PAPER_ENTRYPOINTS.md`](PAPER_ENTRYPOINTS.md) and [`CORRESPONDENCE.md`](CORRESPONDENCE.md) | Theorem guide and complete blueprint map |
| [`EXTERNAL_ARGUMENTS.md`](EXTERNAL_ARGUMENTS.md) and [`FIDELITY_REVIEW.md`](FIDELITY_REVIEW.md) | Analytic assumptions and changes to intermediate proofs |
| [`source/`](source/) | Article, blueprint and source assets |
| [`scripts/verify.py`](scripts/verify.py) and [`ProofRouteAudit.lean`](ProofRouteAudit.lean) | Reproducible local and CI checks |
