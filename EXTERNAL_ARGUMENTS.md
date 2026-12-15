# Explicit external mathematical arguments

The random lift theorem is conditional on two deterministic inputs about the non-backtracking Dyson equation. The first supplies the physical solution and the estimates used on the regular domain. The second controls approximate solutions along a selected branch. Both enter the type of [`Local.local_law_and_delocalization`](RandomLift/Paper/Results.lean).

| Expanded blueprint | Lean declarations | Manuscript references |
|---|---|---|
| `T.regularity` | [`Physical`](RandomLift/Local.lean), [`RegularPoint`](RandomLift/Full/RegularDomain.lean), [`Regular`](RandomLift/Full/DomainInputs.lean) | `lem:NB-Dyson-existence` and `lem:NB-Dyson-regularity` |
| `T.stability` | [`BoundedStability`](RandomLift/Paper/BoundedStability.lean), [`BranchBound`](RandomLift/Full/Stability.lean) | `lem.stability2` |

The declarations in the table belong to `RandomLift.Local`. The [manuscript](source/main.tex) and the [expanded blueprint](source/main.formalized.tex) describe the analytic results in greater generality. This page records the hypotheses used by the Lean theorem.

## 1. Physical solution and regularity

Let $H$ be the base graph and $D$ its maximum degree. For $\Im z>0$, `Physical H` supplies a vertex value $m_i(z)$ and a directed value $m_{ij}(z)$ for each edge $i\sim j$, all with positive imaginary part. Directed values vanish on nonedges. With the initial vertex written first, the equations are

$$
-\frac{1}{m_i}=z+\sum_{j\sim i}m_{ij},
\qquad
-\frac{1}{m_{ij}}=z+\sum_{\substack{k\sim j\\k\ne i}}m_{jk}.
$$

The finite set $S$ of excluded energies and a separation parameter $\delta$ determine [`energies`](RandomLift/Full/Spectrum.lean),

$$
I=\{E\in[-D,D]\mid |E-\tau|\ge\delta\text{ for every }\tau\in S\}.
$$

For the manuscript take $\delta>0$. The two finite sets of regular edges and cusps are supplied separately in [`Scale.Bands`](RandomLift/Scale.lean). The caller identifies these sets with the spectral data of the base graph.

`Regular m S δ J c` supplies $J\ge 1$, $c>0$ and the following bounds for $z=E+\mathrm i\eta$ with $E\in I$ and $\eta>0$.

- At every height, $|m_i(z)|\le J$.
- For $|z|\le 2D$, both $|m_i(z)|$ and $|m_{ij}(z)|$ are at least $3c$. In addition, $1\le J|m_i(z)|$ and $|m_{ij}(z)|\le J$.
- In the same disk, there exists $s=s(z)>0$ such that $s\le\Im m_{ij}(z)\le Js$ on every directed edge and $\Im m_i(z)\le Js$ at every vertex.

In particular, $s(z)$ may tend to zero. The proof derives a uniform path decay factor from these bounds. It does not require a uniform positive lower bound on the imaginary parts.

The construction and uniqueness of the physical solution, its measure representation and the spectral classification of singularities lie outside this development. No theorem in the companion Dyson project is imported to produce the two inputs.

## 2. Stability of a selected branch

Fix $E\in I$ and $t>0$ with $|z_t|\le 2D$, where $z_s=E+\mathrm i s$. Let $0<b\le c_0$. The premise `BoundedStability` tests **arbitrary** continuous families of directed weights $q_s$ on $[t,\infty)$. For each $s\ge t$, the weights vanish on nonedges, are nonzero on edges, and satisfy

$$
\|q_s-m(z_s)\|_\infty\le c_0,
\qquad
\max_{i\sim j}\left|
-\frac{1}{q_{s,ij}}-z_s-\sum_{\substack{k\sim j\\k\ne i}}q_{s,jk}
\right|\le b .
$$

At the initial point there must be nonzero vertex values $v_i$ satisfying

$$
-\frac1{v_i}=z_t+\sum_{j\sim i}q_{t,ij},
\qquad
\sum_i\sigma_i(v_i-m_i(z_t))=0
$$

for every complex weight $\sigma$ with $\sigma_i=-\sigma_j$ on adjacent vertices. This includes the signs of a bipartition. The disk restriction applies to the initial point. The path conditions extend along the entire upward ray, so the branch can be restricted to any required finite interval.

The conclusion `BranchBound` gives at least one of the following bounds on $\|q_t-m(z_t)\|_\infty$.

| Case | Upper bound |
|---|---|
| Stable estimate | $Cb$ |
| Some $\tau$ in `B.edges` | $Cb/(b+\lvert z_t-\tau\rvert)^{1/2}$ |
| Some $\tau$ in `B.cusps` | $Cb/(b+\lvert z_t-\tau\rvert)^{2/3}$ |

The [proof of `BranchBound.star_le`](RandomLift/Full/Stability.lean) combines these alternatives into the error function `Scale.star`. [`high_stability` and `BoundedStability.extend`](RandomLift/Paper/BoundedStability.lean) handle $|z|\ge 2D$ by contraction and extend the estimate to all heights with constants $\min(c_0,1/4)$ and $\max(C,1)$.

## 3. Where the assumptions are used

[`empirical_reconstruction` and `bipartite_balance`](RandomLift/Empirical.lean) prove the vertex equation and the exact cancellation for the empirical coordinates. [`empirical_stability`](RandomLift/Full/Stability.lean) supplies the continuous family from the Green’s function of a finite lift. [Continuation](RandomLift/Continuation.lean) and [large-modulus initialization](RandomLift/Full/HighDyson.lean) provide control along the ray. In particular, the stability input contains no assumption on the probability of a successful switching or on the local law.

To inspect the hypotheses, print the declarations in a Lean file.

```lean
import RandomLift.Paper.Main

#print RandomLift.Local.Physical
#print RandomLift.Local.RegularPoint
#print RandomLift.Local.Regular
#print RandomLift.Local.BoundedStability
#print RandomLift.Local.BranchBound
#check RandomLift.Local.local_law_and_delocalization
#print axioms RandomLift.Local.local_law_and_delocalization
```

The last command reports the global axioms used by the proof term. The preceding commands expose the mathematical data and assumptions quantified in the theorem.
