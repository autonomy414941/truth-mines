# Nearest-neighbor forests and conditional Neumann bounds

The geometric refinement and numerical estimates are unconditional. The spectral
results assume the four inequalities in `ConvexNeumannDomain` (Kröger, Voronoi–Payne–Weinberger,
Filonov and Szegő–Weinberger). The spectrum, volume and Bessel parameter are inputs.
Lean does not construct the Neumann Laplacian or verify these hypotheses for a domain.
The three-dimensional application requires the parameter to equal π.

## Main Results

1. **All-Scale Nearest-Neighbor Forest Convex Separation Ladder (`NearestNeighborForestLadder.lean`)**:
   In any real inner product space $E$, every finite $\rho$-separated subset $P \subseteq \Omega$ ($M = |P| \ge 2$) of a convex set $\Omega \subseteq E$, integer $L \ge 0$, and scale $s > 0$ with $(L + 1)s \le \rho$ admits a finite $s$-separated refinement $Q \subseteq \Omega$ ($P \subseteq Q$) of cardinality
   $$|Q| \ge M + L \left\lfloor \frac{M + 1}{2} \right\rfloor = M + L \left\lceil \frac{M}{2} \right\rceil,$$
   replacing the triangle-inequality $(2L + 1)s \le \rho$ separation penalty by an exact bipartite nearest-neighbor ray forest (`exists_bipartite_nearestNeighbor_index` and `norm_sub_nearestNeighbor_ray_ge`).

2. **Sharpened Two-Sided $O(d^2)$ Convex Neumann Eigenvalue Ratio Bounds (`ConvexNeumannRatioAndCountingBounds.lean`)**:
   For spectral data satisfying the hypotheses above and indices $k \ge l \ge 2$, the proof gives
   $$\left(\frac{\pi}{16 j_d}\right)^2 \left(\frac{k}{l}\right)^{2/d} \mu_l \le \mu_k \le \left(\frac{8 j_d}{\pi}\right)^2 \left(\frac{k}{l}\right)^2 \mu_l, \qquad \mu_{l + \lceil l / 2 \rceil} \le \left(\frac{8 j_d}{\pi}\right)^2 \mu_l,$$
   where $j_d \ge \pi\sqrt{d}/2$ is the first positive zero of $J_{d/2 - 1}$. This uniformly reduces the global upper-bound constant $(12 j_d / \pi)^2$ ($144$ in $d = 3$) of `experiments/neumann-counting-convex-domains` Theorem 1 down to $(8 j_d / \pi)^2$ ($64$ in $d = 3$, a $9/4 = 2.25\times$ reduction across all $k \ge l \ge 2$ and all $d \ge 2$), while making Funano's $c d^4$ (`arXiv:2305.04398`) and $c d^{10}$ (`arXiv:2603.16135`) bounds explicit at $O(d^2)$.

3. **Exact $\zeta(3)$ / $\pi^2$ Multi-Scale Convex Neumann Counting Constant (`BesselZeroAndWeylConstants.lean`, `ConvexNeumannRatioAndCountingBounds.lean`)**:
   Integrating all scales $m(j, N) = 2 + \lfloor (N - j) / \lceil j / 2 \rceil \rfloor$ against Kröger's Riesz-$1$ inequality (and Szegő–Weinberger with $A_d \ge 2$ when $N(\lambda) = 1$) proves that for every $d \ge 2$ and $\lambda > 0$:
   $$N^-(\lambda) \ge \frac{1}{1 - \Sigma_* (\pi / (4 j_d))^2} \cdot \frac{2}{d + 2} C_W(d) |\Omega| \lambda^{d/2}, \qquad \Sigma_* := 2\zeta(3) - \frac{\pi^2}{3} + 1 \approx 0.1142456726,$$
   more than doubling the single-cut Riesz-mean saving $1/18 \approx 0.055556$ (`1/9 < \Sigma_*`) of `experiments/neumann-counting-convex-domains` Theorem 2 in every dimension $d \ge 2$ (`forestLadderConstant_lt_normalizedLadderSum` holds strictly for every integer $N \ge 2$). In dimension $d = 3$, `besselJ_one_half_pi_eq_zero_and_pos_on_Ioo` verifies $J_{1/2}(\pi) = 0$ ($j_3 = \pi$) directly from Mathlib's `Complex.besselJ`, yielding the explicit constant $\frac{32}{75 + 5\pi^2/3 - 10\zeta(3)} \approx 0.4028767 > \frac{141}{350} > \frac{576}{1435} > \frac{2}{5}$.

| Dimension / Regime | Kröger (1992) | `neumann-counting-convex-domains` (2026-12-03, paper) | This Formalization (Pure-Kernel Lean 4) |
| :--- | :---: | :---: | :---: |
| Global ratio upper constant ($k \ge l \ge 2$) | — | $(12 j_d / \pi)^2$ ($144$ at $d = 3$) | **$(8 j_d / \pi)^2$ ($64$ at $d = 3$)** |
| Riesz-$1$ saving coefficient on $(\pi / (4 j_d))^2$ | $0$ | $1 / 18 \approx 0.055556$ | **$2\zeta(3) - \pi^2/3 + 1 \approx 0.114246$** |
| Explicit $d = 3$ convex Neumann counting factor | $2 / 5 = 0.400000$ | $576 / 1435 \approx 0.401394$ | **$> 141 / 350 \approx 0.402857$ ($\approx 0.402877$)** |


## Modules

- `Statement.lean`: Public definitions and the three headline `Claim.*` propositions.
- `Solution.lean`: Kernel-checked proofs of all three headline claims.
- `BesselZeroAndWeylConstants.lean`, `NearestNeighborForestLadder.lean`, `SpectralCountingAndReductions.lean`, `ConvexNeumannRatioAndCountingBounds.lean`: Internal proof modules.

## Open Questions (Retired Legacy Declarations)

Three unproved open conjectures from the retired `Questions.lean` workflow are omitted from `Statement.lean`: `ConvexNeumannPolyaConjecture`, `FunanoDimensionFreeNeumannRatioConjecture`, and `SharpConvexNeumannDoublingConjecture`.
