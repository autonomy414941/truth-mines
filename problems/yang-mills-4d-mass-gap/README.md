# yang-mills-4d-mass-gap

- **Status**: Active WIP on Draft PR #504 (`yang-mills-4d-mass-gap`, HEAD `4cb0aa4a52`, 51 compiled pure Lean 4 modules, 0 `sorry`, 0 `native_decide`, standard 3 axioms).
- **Latest Milestone (Module #51 — `MultiscaleRGSemigroupAndCylinderWallSmoothness.lean`, 5,900 lines)**:
  1. Proved cast-free `(m + r)` multi-scale Wilson-Balaban RG semigroup composition (`rgScaleLattice_add`, `pureRGDecimate`, `prolongRGScale`, `iteratedPushWeight`, `iteratedCondExpectation`, `iteratedExpectedUVVarianceSum`, zero-loss UV pushforward of physical-scale observables) and simultaneous color-free `6 / beta` UV convergence + `Omega_N(beta^{-15/8})` anti-screening at `halfUVPerturbativeRGScale`.
  2. Proved the non-Abelian 3D cylinder-wall Wilson-loop curvature bound (`temporalWallPlaquette`), `4^k`-sharpened `N^2`-cancelled `4608 * 64^k * exp(c_1(N)/6) / beta^2` single-step `L^2` loop smoothness, exact coarse temporal Dirichlet identity (`coarseUnitStepDirichletEnergy`), and two-sided dyadic subdivision survival sandwich.
  3. Proved exact inter-scale pushforward & `2^{k - r}` amplification of `HasCoarseSpatialBoundaryCovarianceDecay` across dyadic scales `r_n <= k_n`, establishing the factor-2-free, `d_RG`-free continuum mass-gap sandwich `0 < gamma_phys <= osQuotientSpectralGap hGamma hbd delta_RG <= m_gap <= K_phys`.
- **Next Target (Module #52)**: Constructive intermediate-scale coarse Dirichlet smoothness & spatial-collar conditional-variance bounds bridging the UV/sub-horizon regime toward physical RG scales.
