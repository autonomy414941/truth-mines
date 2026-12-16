# 4D Yang-Mills Existence and Mass Gap

Status: open

## Target
Establish rigorous constructive-QFT / lattice-to-continuum foundations and mass-gap estimates for 4D `SU(N)` Yang-Mills theory (`open-problems.md` #4, Draft PR `#504`).

## Central gap
Proving weak-coupling (`beta -> infinity`) spatial-volume-uniform multiscale slab covariance contraction (`HasGaugeInvariantSlabCovarianceDecay` at physical block thickness `ell_k ~ tau_phys / a(beta_k)` with `-ln(q_k) / (ell_k * a_k) >= m_phys > 0` uniformly in spatial 3-volume `L_1 L_2 L_3`) and positive-time continuum correlator existence with non-vanishing decay ratio `H(1) = lim C_k(2 m_k) / C_k(m_k) > 0` as `a_k -> 0`.

## Progress & Verified Infrastructure (`764142068e`, 25 Lean 4 modules, `0 sorry`)
- Exact 4D periodic `SU(N)` Haar-Wilson foundation (`SUNHaar`, `SUNCasimir`, `Lattice4DWilson`), Dyson-Schwinger Casimir plaquette bounds (`CasimirPlaquetteScaling`, `PlaquetteThermodynamics`), Simon-Yaffe `Z_N^R` perimeter-type decay, site-hyperplane OS reflection positivity, and unconditional even-loop Bachas concavity (`UnconditionalLoopConfinement`).
- Exact 4D `SU(N)` mid-plane link reflection positivity (`LinkReflectionPositivity`: `wilsonExpectationC_linkReflect_pos`), all-order unshifted and shifted OS Hankel positivity, unit-step three-point log-convexity and monotonicity, and strict all-coupling (`beta > 0`) positive-time non-vanishing `0 < C_{P_{12}}(tau)` and `0 < C_{P_cubic}(tau)` on every even-time 4D torus.
- Direct multiscale slab reduction & Elitzur pure-gauge zero-mode annihilation (`CenterNeutralClusterGap`, Section 6): proved `blockFoldedTransfer_eq_foldedTransfer_last` (collapsing `ell`-fold transfer iteration identically to a single direct slab conditional expectation across thickness `ell - 1`), `blockFoldedTransfer_sub_pastGaugeProject_eq_zero` (`= 0` for `ell >= 2` at all `beta`), and `hasBlockTransferContraction_iff_gaugeInvariantSlabCovariance` (reducing `HasBlockTransferContraction` iff to two-region `L^2` covariance decay of globally `SU(N)` gauge-invariant observables separated by buffer thickness `ell - 1`).
- UV-safe positive-time-origin continuum bridge (`ContinuumMassGapBridge`, Section 8): formulated `H(n) = lim C_k((n + 1) m_k) / C_k(m_k)` starting at positive physical time `delta > 0` (avoiding `t = 0` UV contact-term divergence `C_k(0) / C_k(m_k) -> +infinity` whenever `(m_k ln(C_k(0)/C_k(m_k))) / M_k -> 0`), proving `H(0) = 1`, parity-free `IsStieltjesHankelPositiveCorrelator H`, `0 <= H(n) <= exp(-m_phys * n * delta)`, and (under `H(1) > 0`) strict all-`n` positivity and two-sided effective-mass convergence.
- Strong-coupling `Z^4` single-link Dobrushin infrastructure (`0 < beta < 1/72`, `SingleLinkDobrushin`, `VolumeUniformClusterGap`, `UniqueInfiniteVolumeLimit`): subsequence-free anisotropic thermodynamic convergence and unit-prefactor `L^2` decay `0 <= G_Phi(tau) <= G_Phi(0) * (72 * beta)^tau` for all `C^0` local zero-slice spatial observables (infrastructure within the classical strong-coupling regime covered up to `beta < N^2 / 48` by Shen-Zhu-Zhu 2023, `arXiv:2204.12737`).

## Ruled out
- Single-slice Doeblin or single-slab `Z_N` center-disorder bounds in the `beta -> infinity` continuum limit (`cylinderMassGap_div_twoLoopSpacing_tendsto_zero`, `singleSlab_centerRate_div_twoLoopSpacing_tendsto_zero`: physical decay rate vanishes as `beta -> infinity`).
- Unshifted `n = 0` positive-time renormalization `lim C_k(n m_k) / C_k(m_k)` for unsmeared local 4D composite fields (violated by `t = 0` UV contact divergence `C_k(0) / C_k(m_k) -> +infinity`; resolved by the positive-time-origin formulation `H(n) = lim C_k((n + 1) m_k) / C_k(m_k)`).
- Pure-gauge zero-action valley obstruction to `HasBlockTransferContraction` for `ell >= 2` (ruled out by `blockFoldedTransfer_sub_pastGaugeProject_eq_zero` and `hasBlockTransferContraction_iff_gaugeInvariantSlabCovariance`).

## Next
Attack spatial-volume-uniform two-region `L^2` covariance decay (`HasGaugeInvariantSlabCovarianceDecay`) across fixed physical buffer thickness `(ell_k - 1) a_k ~ tau_phys > 0` via multiscale RG / Brascamp-Lieb / cluster-expansion control of gauge-invariant Wilson slab expectations, together with uniform positive-time lower bounds on `C_k(2 m_k) / C_k(m_k)`.

## Branch / PR
Draft PR `#504` (`fork/yang-mills-4d-mass-gap`, commit `764142068e`).
