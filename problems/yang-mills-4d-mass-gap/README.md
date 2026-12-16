# 4D Yang-Mills Existence and Mass Gap

Status: open

## Target
Establish rigorous constructive-QFT / lattice-to-continuum foundations and mass-gap estimates for 4D `SU(N)` Yang-Mills theory (Draft PR `#504`).

## Central gap
Proving weak-coupling (`beta -> infinity`) spatial-volume-uniform fixed-physical-thickness (`ell(beta) = ceil(d_blk / a(beta))`) centered two-region gauge-invariant slab covariance contraction (`HasCenteredGaugeInvariantSlabCovarianceDecay`, equivalently interior-slab conditional-variance Poincare floor `HasGaugeInvariantSlabConditionalVarianceFloor`, with a single `q_0 in (0, 1)` across all spatial dimensions `L_1, L_2, L_3 >= L_min`) together with sub-horizon UV log growth `(m_k ln(C_k(0)/C_k(m_k))) / M_k -> 0` and uniform positive-time doubling `c_0 C_k(m_k) <= C_k(2 m_k)` (`c_0 > 0`) as `a_k -> 0`.

## Progress & Verified Infrastructure (`df62bfa69a`, 25 Lean 4 modules, `0 sorry`)
- Exact 4D periodic `SU(N)` Haar-Wilson foundation (`SUNHaar`, `SUNCasimir`, `Lattice4DWilson`), Dyson-Schwinger Casimir plaquette bounds (`CasimirPlaquetteScaling`, `PlaquetteThermodynamics`), Simon-Yaffe `Z_N^R` perimeter-type decay, site-hyperplane OS reflection positivity, and unconditional even-loop Bachas concavity (`UnconditionalLoopConfinement`).
- Exact 4D `SU(N)` mid-plane link reflection positivity (`LinkReflectionPositivity`: `wilsonExpectationC_linkReflect_pos`), all-order unshifted and shifted OS Hankel positivity, unit-step three-point log-convexity and monotonicity, and strict all-coupling (`beta > 0`) positive-time non-vanishing `0 < C_{P_{12}}(tau)` and `0 < C_{P_cubic}(tau)` on every even-time 4D torus.
- Direct multiscale slab collapse, Elitzur pure-gauge zero-mode annihilation, centered covariance, and interior-slab Poincare floor (`CenterNeutralClusterGap`, Section 6): proved `blockFoldedTransfer_eq_foldedTransfer_last`, `blockFoldedTransfer_sub_pastGaugeProject_eq_zero` (`= 0` for `ell >= 2` at all `beta`), centered covariance-variance equivalence `hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance` (valid for arbitrary non-zero-mean gauge-invariant `h, g`, with spatial-volume-uniform witness `hasCenteredGaugeInvariantSlabCovarianceDecay_zero_coupling` across all 4D tori at `beta = 0, q = 0 < 1`), and Pythagorean conditional-variance Poincare floor equivalence `hasBlockTransferContraction_iff_slabConditionalVarianceFloor` (`(1 - q^2) Var_beta(h) <= E_beta[(h - foldedTransfer M (s ell + ell - 1) beta h)^2]`).
- Unconditional subsequential positive-time continuum limit & spatial-volume-uniform fixed-physical-thickness bridge (`ContinuumMassGapBridge`, Sections 8-9): proved `exists_subseq_positiveTimeOrigin_cubicPlaquette_stieltjes` via Tychonoff sequential compactness of `[0, 1]^N` with zero limit or contraction hypotheses (`H(0) = 1`, `0 <= H(n) <= 1`, `IsStieltjesHankelPositiveCorrelator H`, `Antitone H`), proved `tendsto_ceil_div_twoLoopLatticeSpacing_mul` (`ell_k = ceil(d_blk / a_k)`), and proved `exists_subseq_positiveTimeOrigin_massGap_of_uniformPhysicalSlab_and_doubling` / `exists_subseq_positiveTimeOrigin_massGap_of_uniformPhysicalSlabConditionalVarianceFloor_and_doubling`, establishing `0 < c_0^n <= H(n) <= exp(-((-ln q_0)/d_blk) n delta)` and the two-sided finite positive continuum mass-gap sandwich `0 < (-ln q_0)/d_blk <= m_gap <= (-ln c_0)/delta < +infinity`.
- Strong-coupling `Z^4` single-link Dobrushin infrastructure (`0 < beta < 1/72`, `SingleLinkDobrushin`, `VolumeUniformClusterGap`, `UniqueInfiniteVolumeLimit`): subsequence-free anisotropic thermodynamic convergence and unit-prefactor `L^2` decay `0 <= G_Phi(tau) <= G_Phi(0) * (72 * beta)^tau` for all `C^0` local zero-slice spatial observables (within the classical strong-coupling regime covered up to `beta < N^2 / 48` by Shen-Zhu-Zhu 2023, `arXiv:2204.12737`).

## Ruled out
- Single-slice Doeblin or single-slab `Z_N` center-disorder bounds in the `beta -> infinity` continuum limit (`cylinderMassGap_div_twoLoopSpacing_tendsto_zero`, `singleSlab_centerRate_div_twoLoopSpacing_tendsto_zero`: physical decay rate vanishes as `beta -> infinity`).
- Unshifted `n = 0` positive-time renormalization `lim C_k(n m_k) / C_k(m_k)` for unsmeared local 4D composite fields (violated by `t = 0` UV contact divergence `C_k(0) / C_k(m_k) -> +infinity`; resolved by the positive-time-origin formulation `H(n) = lim C_k((n + 1) m_k) / C_k(m_k)`).
- Pure-gauge zero-action valley obstruction to `HasBlockTransferContraction` for `ell >= 2` (ruled out by `blockFoldedTransfer_sub_pastGaugeProject_eq_zero`, `hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance`, and `hasBlockTransferContraction_iff_slabConditionalVarianceFloor`).
- Deriving `H(1) > 0` solely from finite-lattice positivity `C_k(m_k) > 0` and sub-horizon UV log growth `(m_k ln(C_k(0)/C_k(m_k))) / M_k -> 0` (counterexample `C_k(t) = exp(-t), m_k = k, M_k = k^3` collapses to `H = 1_{n=0}`; requires uniform positive-time doubling `c_0 C_k(m_k) <= C_k(2 m_k)` with `c_0 > 0`).

## Next
Attack weak-coupling (`beta > 0` large / `beta -> infinity`) spatial-volume-uniform interior-slab conditional-variance Poincare floor (`HasGaugeInvariantSlabConditionalVarianceFloor`) at fixed physical block thickness `ell(beta) = ceil(d_blk / a(beta))` via multiscale RG / Brascamp-Lieb / non-perturbative vortex-disorder variance bounds on `SU(N)` gauge-invariant observables, together with uniform positive-time lower bounds `c_0 C_k(m_k) <= C_k(2 m_k)`.

## Branch / PR
Draft PR `#504` (`fork/yang-mills-4d-mass-gap`, commit `df62bfa69a`).
