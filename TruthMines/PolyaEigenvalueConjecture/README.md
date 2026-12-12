# Pólya's Eigenvalue Conjecture: Nearest-Neighbor Forest Ladders, Sharpened Convex Neumann Bounds, and Laptev Reductions

This directory (`TruthMines/PolyaEigenvalueConjecture/`) provides a pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only) formalization of structural reductions, method barriers, and strict quantitative improvements for **Pólya's Eigenvalue Conjecture** and the **Neumann Laplacian spectrum of convex domains** across all dimensions $d \ge 2$.

## Main Results

1. **All-Scale Nearest-Neighbor Forest Convex Separation Ladder (`NearestNeighborForestLadder.lean`)**:
   In any real inner product space $E$, every finite $\rho$-separated subset $P \subseteq \Omega$ ($M = |P| \ge 2$) of a convex set $\Omega \subseteq E$, integer $L \ge 0$, and scale $s > 0$ with $(L + 1)s \le \rho$ admits a finite $s$-separated refinement $Q \subseteq \Omega$ ($P \subseteq Q$) of cardinality
   $$|Q| \ge M + L \left\lfloor \frac{M + 1}{2} \right\rfloor = M + L \left\lceil \frac{M}{2} \right\rceil,$$
   replacing the triangle-inequality $(2L + 1)s \le \rho$ separation penalty by an exact bipartite nearest-neighbor ray forest (`exists_bipartite_nearestNeighbor_index` and `norm_sub_nearestNeighbor_ray_ge`). The threshold $\lceil 3M/2 \rceil$ at $\rho = 2s$ is proved geometrically optimal on $[0, 2s] \subset \mathbb{R}$ (`card_separated_twoScale_interval_le_three`).

2. **Sharpened Two-Sided $O(d^2)$ Convex Neumann Eigenvalue Ratio Bounds (`ConvexNeumannRatioAndCountingBounds.lean`)**:
   For every nonempty bounded convex open $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) with Neumann eigenvalues $0 = \mu_1 < \mu_2 \le \mu_3 \le \cdots$ and all $k \ge l \ge 2$:
   $$\left(\frac{\pi}{16 j_d}\right)^2 \left(\frac{k}{l}\right)^{2/d} \mu_l \le \mu_k \le \left(\frac{8 j_d}{\pi}\right)^2 \left(\frac{k}{l}\right)^2 \mu_l, \qquad \mu_{l + \lceil l / 2 \rceil} \le \left(\frac{8 j_d}{\pi}\right)^2 \mu_l,$$
   where $j_d \ge \pi\sqrt{d}/2$ is the first positive zero of $J_{d/2 - 1}$. This uniformly reduces the global upper-bound constant $(12 j_d / \pi)^2$ ($144$ in $d = 3$) of `experiments/neumann-counting-convex-domains` Theorem 1 down to $(8 j_d / \pi)^2$ ($64$ in $d = 3$, a $9/4 = 2.25\times$ reduction across all $k \ge l \ge 2$ and all $d \ge 2$), while making Funano's $c d^4$ (`arXiv:2305.04398`) and $c d^{10}$ (`arXiv:2603.16135`) bounds explicit at $O(d^2)$.

3. **Exact $\zeta(3)$ / $\pi^2$ Multi-Scale Convex Neumann Counting Constant (`BesselZeroAndWeylConstants.lean`, `ConvexNeumannRatioAndCountingBounds.lean`)**:
   Integrating all scales $m(j, N) = 2 + \lfloor (N - j) / \lceil j / 2 \rceil \rfloor$ against Kröger's Riesz-$1$ inequality (and Szegő–Weinberger with $A_d \ge 2$ when $N(\lambda) = 1$) proves that for every $d \ge 2$ and $\lambda > 0$:
   $$N^-(\lambda) \ge \frac{1}{1 - \Sigma_* (\pi / (4 j_d))^2} \cdot \frac{2}{d + 2} C_W(d) |\Omega| \lambda^{d/2}, \qquad \Sigma_* := 2\zeta(3) - \frac{\pi^2}{3} + 1 \approx 0.1142456726,$$
   more than doubling the single-cut Riesz-mean saving $1/18 \approx 0.055556$ (`1/9 < \Sigma_*`) of `experiments/neumann-counting-convex-domains` Theorem 2 in every dimension $d \ge 2$ (`forestLadderConstant_lt_normalizedLadderSum` holds strictly for every integer $N \ge 2$). In dimension $d = 3$, `besselJ_one_half_pi_eq_zero_and_pos_on_Ioo` verifies $J_{1/2}(\pi) = 0$ ($j_3 = \pi$) directly from Mathlib's `Complex.besselJ`, yielding the explicit constant $\frac{32}{75 + 5\pi^2/3 - 10\zeta(3)} \approx 0.4028767 > \frac{141}{350} > \frac{576}{1435} > \frac{2}{5}$.

4. **Non-Weakening Reductions & Method Barriers (`SpectralCountingAndReductions.lean`, `MethodBarriers.lean`)**:
   Formalizes counting/strict-counting/eigenvalue equivalences, homothety invariance, Pólya's (1961) congruent-tiling reductions, Aizenman–Lieb Beta-integral Riesz-mean lifting via `TruthMines.Core.BetaIntegral.real_betaIntegral_eq`, Laptev's (1997) Cartesian-product theorem for both Dirichlet Pólya and $\alpha$-scaled Neumann bounds, the Kröger Riesz-$1$ step-profile sharpness barrier at $2/(d+2)$, the higher-order Riesz-$\gamma$ Markov ceiling $< 1$, and the disconnected $M$-component obstruction.

| Dimension / Regime | Kröger (1992) | `neumann-counting-convex-domains` (2026-12-03, paper) | This Formalization (Pure-Kernel Lean 4) |
| :--- | :---: | :---: | :---: |
| Global ratio upper constant ($k \ge l \ge 2$) | — | $(12 j_d / \pi)^2$ ($144$ at $d = 3$) | **$(8 j_d / \pi)^2$ ($64$ at $d = 3$)** |
| Riesz-$1$ saving coefficient on $(\pi / (4 j_d))^2$ | $0$ | $1 / 18 \approx 0.055556$ | **$2\zeta(3) - \pi^2/3 + 1 \approx 0.114246$** |
| Explicit $d = 3$ convex Neumann counting factor | $2 / 5 = 0.400000$ | $576 / 1435 \approx 0.401394$ | **$> 141 / 350 \approx 0.402857$ ($\approx 0.402877$)** |

## Module Architecture

| Module | Role |
| :--- | :--- |
| `NearestNeighborForestLadder.lean` | Bipartite nearest-neighbor index theorem, 4-point ray distance inequality, all-scale convex separation ladder, 1D optimality |
| `BesselZeroAndWeylConstants.lean` | Weyl/Kröger/Szegő–Weinberger $A_d \ge 2$, $\Sigma_* = 2\zeta(3) - \pi^2/3 + 1$ series & Abel summation, universal discrete ladder bound $\forall N \ge 2$, `Complex.besselJ` $j_3 = \pi$ |
| `SpectralCountingAndReductions.lean` | Discrete spectra, 3-way Pólya equivalences, 1D interval witnesses, homothety, Pólya tiling, Aizenman–Lieb Beta lifting, Laptev Cartesian products |
| `ConvexNeumannRatioAndCountingBounds.lean` | Lebesgue `volume_ball` packing, maximal $\rho$-separated sets, Voronoi rank-nullity Step 1, $(8 j_d / \pi)^2$ ratio bounds, $\zeta(3)$ counting theorem |
| `MethodBarriers.lean` | Kröger Riesz-$1$ step barrier, higher-order Riesz Markov ceiling $< 1$, disconnected $M$-component obstruction |
| `Questions.lean` | `@[open_question]` registry of settled theorems and open frontier conjectures |

## References

* Hermann Weyl, *"Über die asymptotische Verteilung der Eigenwerte"*, *Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl.* (1911), 110–117.
* George Pólya, *"On the eigenvalues of vibrating membranes"*, *Proc. London Math. Soc.* (3) **11** (1961), 419–433, `https://doi.org/10.1112/plms/s3-11.1.419`.
* H. F. Weinberger, *"An isoperimetric inequality for the $N$-dimensional free membrane problem"*, *J. Rational Mech. Anal.* **5** (1956), 633–636.
* L. E. Payne, H. F. Weinberger, *"An optimal Poincaré inequality for convex domains"*, *Arch. Rational Mech. Anal.* **5** (1960), 286–292, `https://doi.org/10.1007/BF00252910`.
* Michael Aizenman, Elliott H. Lieb, *"On semi-classical bounds for eigenvalues of Schrödinger operators"*, *Phys. Lett. A* **66** (1978), 427–429, `https://doi.org/10.1016/0375-9601(78)90385-7`.
* Pawel Kröger, *"Upper bounds for the Neumann eigenvalues on a bounded domain in Euclidean space"*, *J. Funct. Anal.* **106** (1992), 353–357, `https://doi.org/10.1016/0022-1236(92)90052-K`.
* Ari Laptev, *"Dirichlet and Neumann eigenvalue problems on domains in Euclidean spaces"*, *J. Funct. Anal.* **151** (1997), 531–545, `https://doi.org/10.1006/jfan.1997.3155`.
* N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, *"Pólya's conjecture for Euclidean balls"*, *Invent. Math.* **234** (2023), 129–169, `https://arxiv.org/abs/2203.07696`.
* Nikolay Filonov, *"On the Pólya conjecture for the Neumann problem in planar convex domains"*, *Comm. Pure Appl. Math.* **78** (2025), 537–544, `https://arxiv.org/abs/2309.01432`.
* Rupert L. Frank, Simon Larson, *"Semiclassical inequalities for Dirichlet and Neumann Laplacians on convex domains"*, *Comm. Pure Appl. Math.* **79** (2026), 762–822, `https://arxiv.org/abs/2410.04769`.
* Kei Funano, *"A universal inequality for Neumann eigenvalues of the Laplacian on a convex domain in Euclidean space"*, `https://arxiv.org/abs/2305.04398`, and *"A note on the distribution of Neumann eigenvalues of the Laplacian on a Euclidean convex domain"*, `https://arxiv.org/abs/2603.16135` (2026).
