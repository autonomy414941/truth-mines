# Three-Dimensional Lieb–Thirring Energy Conjecture ($\gamma = 1, d = 3$)

This directory builds the formal Lean 4 reduction and structural analysis framework for the open
three-dimensional Lieb–Thirring conjecture for the sum of negative eigenvalues ($\gamma = 1$,
Lieb & Thirring 1976; AIM Problem #018):

$$\operatorname{Tr}(-\Delta + V)_- \stackrel{?}{\le} L_{1,3}^{\mathrm{cl}} \int_{\mathbb{R}^3} V_-(x)^{5/2}\,dx,
  \qquad L_{1,3}^{\mathrm{cl}} = \frac{1}{15\pi^2},$$

for real-valued smooth compactly supported potentials $V \in C_c^\infty(\mathbb{R}^3)$.

## Context and State of the Art

* **Semiclassical target ($r = 1$)**: $L_{1,3} = L_{1,3}^{\mathrm{cl}} = \frac{1}{15\pi^2}$,
  equivalently the 3D fermionic kinetic-energy constant
  $K_3 = K_3^{\mathrm{cl}} = \frac{3}{5}(6\pi^2)^{2/3}$.
* **Best published upper bounds on $r = L_{1,3} / L_{1,3}^{\mathrm{cl}}$**:
  * Lieb & Thirring (1976): $4\pi \approx 12.566$.
  * Eden & Foias (1991), Dolbeault, Laptev & Loss (2008): $\pi / \sqrt{3} \approx 1.8138$.
  * Frank, Hundertmark, Jex & Nam (2021): $1.456$.
  * Corso & Ried (2025): $1.44655$.
  * Read & Schulz (2026, `arXiv:2609.10478v2`): $\frac{2}{\sqrt{3}} \approx 1.1547005$, via the
    sharp 1D operator-valued bound $L_{1,1} = \frac{4}{3\sqrt{3}\pi} = \frac{2}{\sqrt{3}} L_{1,1}^{\mathrm{cl}}$
    combined with Laptev–Weidl dimension lifting at $(d=2, \gamma=3/2)$.
* **Lower-bound / structural behavior**:
  Frank, Gontier & Lewin (2021, `arXiv:2002.04964`, `arXiv:2010.02981`) disproved the semiclassical
  conjecture in $d = 3$ only for $1/2 < \gamma \lessapprox 0.8627$, proved strict rank-doubling
  $L_{1,3}^{(2N)} > L_{1,3}^{(N)}$ (so no finite-rank optimizer exists at $\gamma = 1$), and showed
  equality of the full-space and periodic optimal constants.

## Module Overview

* `Defs.lean`: Ground definitions on `Space3 = ℝ × (ℝ × ℝ)` (`IsSmoothCompact3`, `negPart`,
  `gradNormSq3`, `schrodingerEnergy3`, Green's identity bridge `schrodingerEnergy3_eq_laplacian_inner`
  to `-\Delta u`, `IsOrthonormalFamily3`, `finiteRankNegTrace3`, `familyKinetic3`, `familyDensity3`,
  `LiebThirringSpectralBound3`, `LiebThirringKineticBound3`, `LiebThirringConjecture3D`), exact Weyl
  phase-space volume calculation `weyl_phase_space_constant_3d`, Legendre constant identity
  `classical_legendre_constant_eq`, and constructive non-vacuity `exists_orthonormalFamily3_of_card`
  for every $N \in \mathbb{N}$.
* `Duality.lean`: Exact two-way Legendre–Fenchel duality (`kineticBound3_iff_spectralBound3`,
  `ratio_spectralBound3_iff_kineticBound3`, `liebThirringConjecture3D_iff_kineticBound3`), using a
  smooth compactly supported shifted-power approximation
  $V_\delta(x) = -\frac{5}{3} K ((\rho_\psi(x) + \delta)^{2/3} - \delta^{2/3}) \in C_c^\infty(\mathbb{R}^3)$
  so that both implications hold directly on $C_c^\infty(\mathbb{R}^3)$ without external Friedrichs
  or density axioms (`exists_smoothCompact_counterexample_of_kinetic_violation`).
* `GramSubspace.lean`: Square-root-free basis-invariant finite-dimensional subspace reduction
  (`GramSubspaceBound3`, `kineticBound3_iff_gramSubspaceBound3`,
  `liebThirringConjecture3D_iff_gramSubspaceBound3`,
  `disprove_liebThirringConjecture3D_of_gramSubspace_violation`), expressing the kinetic energy and
  density of the orthonormalized span of any smooth compactly supported trial family $f_1, \dots, f_N$
  purely via a witness inverse $M = G(f)^{-1}$ as $\operatorname{Tr}(M K(f))$ and
  $\rho_{M,f}(x) = \sum_{j,k} M_{jk} f_j(x) f_k(x)$.
* `DimensionalLifting.lean`: Semiclassical factorization
  $L_{1,1}^{\mathrm{cl}} L_{3/2,2}^{\mathrm{cl}} = L_{1,3}^{\mathrm{cl}}$
  (`semiclassical_lifting_product_eq`), Read–Schulz lifted constant identity
  (`read_schulz_lifting_constant_eq`), arbitrary orthonormal-frame and isotropic 3-axis transverse
  kinetic decompositions (`frame_kinetic_decomposition_3d`, `three_axis_transverse_kinetic_sum`),
  1D+2D Fubini slice trace decomposition (`slice_negTrace_decomposition_x1`), and exact
  $L^2$-unitary dilation $\psi_\lambda(x) = \lambda^{3/2} \psi(\lambda x)$ with simultaneous
  $\lambda^2$-homogeneity (`IsOrthonormalFamily3.dilate`, `familyKinetic3_dilate`,
  `integral_familyDensity3_five_thirds_dilate`).
* `Main.lean`: Unit-density scale-normalized equivalence (`ScaleNormalizedKineticBound3`,
  `kineticBound3_iff_scaleNormalizedKineticBound3`), master four-way equivalence
  (`liebThirringConjecture3D_equivalences`), and disjoint-support multi-cluster concatenation
  (`disjoint_cluster_orthonormalFamily3`, `disjoint_cluster_kinetic_add`,
  `disjoint_cluster_density_five_thirds_add`).
