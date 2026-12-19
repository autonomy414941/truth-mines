# yang-mills-4d-mass-gap

Status: open

## Active Branch & Draft PR
- **Draft PR**: `#504` (`yang-mills-4d-mass-gap`, HEAD `fe66867bf2`, 53 compiled pure Lean 4 modules, 0 `sorry`, 0 `native_decide`, standard 3 axioms `{propext, Classical.choice, Quot.sound}` only).

## Latest Milestone (Module #53 — `MultiSiteCollarCoercivityAndStaticVarianceAmplification.lean`, 6,057 lines)
1. **Direct-Trace Stokes-Area-Free Loop Smoothness & Multi-Spoke Static Coarse Variance Amplification (`directTraceCylinderWall_and_multiSpoke_staticVariance_amplification`)**:
   - Proved the universal matrix trace–Frobenius inequality `(X.trace.re / N - Y.trace.re / N)^2 <= frobNormSq (X - Y) / N`, bypassing temporal-wall Stokes area factors at physical IR block scales to yield `N`-cancelled `(96 * (R^2 + S^2) * exp(c_1(N)/6)) / beta` single-fine-step loop smoothness and the unified UV–IR `min ((4608 * 64^m * 256^r * exp(c_1(N)/6)) / beta^2) ((192 * 4^m * 16^r * exp(c_1(N)/6)) / beta)` intermediate-scale coarse temporal Dirichlet envelope.
   - Harvested all `4 * (2^k - 2)` disjoint links around a coarse `2^k x 2^k` plaquette (`k >= 2`), `3 * (2^k - 1)` disjoint links across the 3 orthogonal planar spokes of `zeroSliceCubicScalarPlaquette`, and `6 * (2^k - 1)` disjoint links across all 6 spatial spokes (`±e_1, ±e_2, ±e_3`) of `zeroSliceOctahedralScalarPlaquette` (`k >= 1`), achieving `2x`, `3x`, and `6x` sharpened static coarse variance floors and `beta`-free `blockFoldedTransfer` contraction factors (`sharpenedSpatialPlaquetteCollarContractionFactor`, `sharpenedCubicGlueballCollarContractionFactor`, `sharpenedOctahedralGlueballCollarContractionFactor`).
2. **Multi-Site & Joint Two-Slice `beta`-Free Collar Coercivity with Schur `|S|`-Free Spatial Clustering (`multiSiteAndTwoSliceCollar_betaFree_varianceRatio_and_schurClustering`)**:
   - Defined periodic `L^infty`-separated coarse sublattices (`IsCoarseLInfSeparated d S`, explicit `d`-spaced sublattice witness of cardinality `(M 1 / d) * (M 2 / d) * (M 3 / d)`), and proved sign-cancellation-free arbitrary-coefficient (`forall c_0`, `forall c_plus c_minus`) multi-site single-slice (`k_0 = 0`) and joint two-slice (`1 <= k_0 < Mfine`, `{x_0 = k_0, x_0 = 2 Mfine - k_0}` inside `IsFoldedBoundarySpatialLink Mfine k_0`) orthogonal sum-of-squares `blockFoldedTransfer` fluctuation lower bounds and `(M, beta, k_0, ell, c_plus, c_minus)`-independent variance-ratio floor `multiSiteTwoSliceCollarContractionFactor N r S.card`.
   - Proved the `|S|`-independent, 4D-volume-uniform Schur `ell^2 -> ell^2` spatial-clustering upgrade (`schurClusteredTwoSliceCollarContractionFactor`), replacing `S.card` by the finite 3D geometric factor `((1 + q_sp) / (1 - q_sp))^3`.
3. **Sharpened `8^k / beta` Static-Variance Continuum Mass-Gap Bridge (`sharpened8PowStaticVariance_and_fineCollar_continuum_massGap_bridge`)**:
   - Defined `sharpenedStaticGlueballVarianceFloor` (`<= V_sharp_floor n = (192 * 8^{k_n} * exp(c_1(N)/6)) / (K_phys * d_RG * beta_n)` at `r' = 0`), proving an exponential `(24 * 16^{k_n}) / beta_n -> +infty` reduction relative to Module #52's threshold and `Omega_N(32^{k_n} / beta_n) -> +infty` headroom beneath `V_ceil n`, while closing `osChannelClass hGamma none != 0` and `0 < gamma_phys <= osQuotientSpectralGap hGamma hbd delta_RG <= m_gap <= K_phys`.

## Next Target (Module #54)
- Extend intermediate-scale `2^r` fine-collar conditional-variance ratio coercivity from separated linear combinations toward overlapping multi-site and nonlinear polynomial/bounded-oscillation collar observables, and tighten constructive equal-time coarse `0^{++}` variance lower bounds toward `sharpenedStaticGlueballVarianceFloor`.
