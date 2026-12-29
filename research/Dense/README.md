# Dense rotation and the first correction at critical twist

This is a one-sided smooth vacuum theorem at a degenerate horizon with a **dense** stationary projection. It gives two sufficient conditions. One is arithmetic with a size restriction. The other is radial with no arithmetic condition. Neither assumes bounds on repeated derivatives in any angular direction. They extend parts of the [periodic theorem](../Critical/README.md) to a setting without a common period.

## Statement

Use its hypotheses, constant first trace cut, normalized quantities, and positive side, replacing periodicity by the following. The section flow of $S$ is dense in a two-torus $G$ of isometries of the cut. The commuting intrinsic field $K$ belongs to its Lie algebra. In dimension five this membership follows from the rank argument in [Degenerate collar](../DegenerateCollar/README.md). Use the same two inequalities
$$
         q_*\ge0\ \text{ on }\operatorname{Ann}(S),
          \qquad q_1>0\ \text{ on nonzero equality directions there}. \tag{1}
$$
Here $q=a-z^2$ and $q_1=\partial_\rho q|_0$ in the notation of the periodic theorem. We are concerned with equality somewhere, since the strict case is already covered for every angular slope. At equality $K,S$ are independent as elements of the torus algebra. Extend the section action by keeping the Gaussian variables $u,r$ fixed. It is an isometry to all orders at zero. Pointwise norms use fixed smooth positive metrics.

For a nontrivial character $j$ of $G$ write $i m_j,i n_j$ for the infinitesimal actions of $S/c,K/c$ respectively. Thus $m_j\ne0$. Set $x=\rho^{-1/2}$. Let $U$ denote the triple of differences of $\gamma,h,F$ from their angular averages over $G$ at $u=0$.

**Theorem.** There are finite constants $A_0,D_0$ such that either one of the following conditions suffices for $\partial_u$ and the entire section torus to be Killing symmetries on a smaller positive collar.

1. $\displaystyle \liminf_{|m_j|\to0,\ j\ne0}|m_j n_j|>D_0$.
2. $\displaystyle \sup_M |U(s,\cdot)|=O(\exp(-A_0 x))$, with $s=-\log\rho$ and $M$ the section.

The constants can be chosen from the limiting data, their first normalized transverse derivatives and the stationary direction. For fixed such data and fixed $S_0$ one choice works for all $S=\Lambda S_0$ with $\Lambda\ge1$. The size of the resulting collar may depend on the full smooth solution and on $\Lambda$. In particular:

* For a badly approximable line of rotation, a sufficiently large angular speed at fixed horizon data suffices. This is a hypothesis on the **given** stationary field. One cannot freely rescale its projection relative to the generator in an unknown metric.
* Without arithmetic restrictions it suffices that in these coordinates the three fields have **radial only** Gevrey bounds $C^{k+1} k!^p$ through all orders at fixed angle, uniformly, with $1\le p<3$. Indeed $U$ is flat and has the same bounds, after adjusting $C$, for $\rho$ derivatives. Taylor's theorem gives $C^{k+1} k!^{p-1}\rho^k$. For $p>1$ choose $k$ the integer part of $(2C\rho)^{-1/(p-1)}$ and bound $k!\le k^k$. For $p=1$ take $k\to\infty$ at fixed small $\rho$. In particular condition 2 concerns actual decay, and requires no a priori derivative bound if the decay is given.

## Proof and scope

1. [Projection](Projection.md) uses the linearization about the torus average. The mean metric need not be vacuum. Its error and the source at all nontrivial characters are at least quadratic in the noninvariant metric. One radial integration still bounds the linearized angular, trace, and shift equations with this source.
2. [Characters](Characters.md) controls the angular commutator with either sign of the product $m_j n_j$. It gives a common capped weight and initial exponential decay under condition 1. The constants are uniform in the asserted sense.
3. [Improvement](Improvement.md) uses different weights on different characters. This changes the exponential rate on the quadratic source by $O(1/\lambda)$ for a weight parameter $\lambda$. The cost is compatible with bootstrapping a single sufficiently fast exponential bound to all bounds, and finally with exact vanishing. No conclusion about convergence in a complex angular variable is needed.
4. [Tests](Tests.md) gives a smooth vacuum example of condition 1, and explains the [Lean comparisons](Dense.lean) and [exact checks](check.py).

The horizon jets use [Chruściel, Theorem 1.3](https://arxiv.org/abs/2612.43415). The gauge and the limiting symmetric angular operator use [Zhou v2, §2](https://arxiv.org/abs/2611.11495v2). The [periodic result](../Critical/README.md) discusses the opposite sign in the scalar counterexample of [the prescribed-shell result](../../TruthMines/Results/FiveDimDegenerateHawkingRigidity/README.md). The proof here uses the vacuum nonlinearity, in particular to change the weights on different angular modes. Compare [the logarithmic derivative criterion](../LogarithmicContinuation/README.md), which allows supercritical twist but requires stronger control in different variables.

These are local paper results, with formal and symbolic checks of parts. They do not address the supercritical case of the asymptotically flat extremal ring, all critically rotating smooth metrics, or the unrestricted timelike continuation problem for the exterior.
