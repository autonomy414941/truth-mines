# Three-Dimensional Lieb-Thirring Energy Conjecture (gamma = 1, d = 3)

Status: parked

## Target
Settle or strictly improve the best bound on the three-dimensional Lieb-Thirring negative-eigenvalue sum conjecture at $\gamma = 1$ (AIM Problem #018):
$$\operatorname{Tr}(-\Delta + V)_- \le L_{1,3}^{\mathrm{cl}} \int_{\mathbb{R}^3} V_-(x)^{5/2}\,dx, \qquad L_{1,3}^{\mathrm{cl}} = \frac{1}{15\pi^2}.$$
Read-Schulz 2026 (`arXiv:2609.10478v2`, $r \le 2/\sqrt{3} \approx 1.1547005$) was superseded in Dec 2026 by [Uyar](https://doi.org/10.5281/zenodo.25121253) ($r < 1.129971$) and [Jinbo Zhang](https://github.com/powerofjinbo/lieb-thirring-3d) ($r \le 1.123895$). The semiclassical conjecture $r = L_{1,3} / L_{1,3}^{\mathrm{cl}} = 1$ remains open.

## Branch / Draft PR
- Branch `lieb-thirring-3d-energy`, Draft PR #484 (HEAD `a4dd6126e9`), parked and open to resume.

## Verified Progress
- **[Lean]** Compiled 5 modules (`Defs.lean`, `Duality.lean`, `GramSubspace.lean`, `DimensionalLifting.lean`, `Main.lean`, ~2,130 lines on `a4dd6126e9`):
  - Exact two-way Legendre-Fenchel spectral-to-kinetic duality directly on $C_c^\infty(\mathbb{R}^3)$ via smooth shifted-power potentials without external Friedrichs/density axioms (`liebThirringConjecture3D_iff_kineticBound3`, `exists_smoothCompact_counterexample_of_kinetic_violation`).
  - Square-root-free finite-dimensional Gram-inverse subspace equivalence (`liebThirringConjecture3D_iff_gramSubspaceBound3`, `disprove_liebThirringConjecture3D_of_gramSubspace_violation`).
  - Semiclassical factorization $L_{1,1}^{\mathrm{cl}} L_{3/2,2}^{\mathrm{cl}} = L_{1,3}^{\mathrm{cl}}$, Read-Schulz $2/\sqrt{3}$ lifted constant identity, 3-axis isotropic transverse kinetic decomposition, $L^2$-unitary dilation homogeneity, and disjoint-cluster concatenation.

## Central Gap / Next Directions
- **[Argument / Open]** Reduction identities alone are exploratory scaffolding and not Ready-mergeable without a substantive advance on the bound or a counterexample:
  1. Prove a strict unconditional upper bound $L_{1,3} / L_{1,3}^{\mathrm{cl}} < 1.123895$ (strictly beating Jinbo Zhang; improving Read-Schulz 2026 alone is no longer a record), or
  2. Exhibit an explicit smooth compactly supported trial family and Gram inverse witness violating $r = 1$ via `disprove_liebThirringConjecture3D_of_gramSubspace_violation` (note Frank-Gontier-Lewin 2021 disproved $r = 1$ only for $1/2 < \gamma \lessapprox 0.8627$ and proved no finite-rank optimizer exists at $\gamma = 1$).
