# Planar Dirichlet Laplacian Eigenvalue Ratio Bounds

End-to-end Lean 4 formalization of the planar Dirichlet Laplacian eigenvalue ratio upper bounds from [`papers/dirichlet-eigenvalue-ratio-bounds/main.tex`](../../../papers/dirichlet-eigenvalue-ratio-bounds/main.tex).

## Main Formally Verified Results

For every bounded open planar domain $\Omega \subset \mathbb{R}^2$ equipped with a weak first-three Dirichlet spectrum `S : DirichletFirst3Spectrum Ω` satisfying the sole external spectral theorem `hAB : S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant` (Ashbaugh–Benguria 1992, $\lambda_2 / \lambda_1 \le j_{1,1}^2 / j_{0,1}^2$):

* **Theorem 1.1 (`planar_dirichlet_eigenvalue_ratio_bounds`, `planar_dirichlet_third_eigenvalue_ratio_lt`, `planar_dirichlet_sum_eigenvalue_ratio_lt`)**:
  $$\frac{\lambda_3(\Omega)}{\lambda_1(\Omega)} < \frac{3775663}{1024000} < 3.6872, \qquad \frac{\lambda_2(\Omega) + \lambda_3(\Omega)}{\lambda_1(\Omega)} < \frac{5400747}{1024000} < 5.2742,$$
  improving the standing published upper bounds $3.83103$ (Ashbaugh–Benguria 1996) and $5.3507$ (Chen–Zheng 2011).
* **Theorem 1.2 (`planar_dirichlet_certified_curve_lt`)**: On each of the 13 certified rational subintervals `I ∈ certifiedIntervalSpecs` covering $[189/125, 2539/1000]$, $\lambda_3 / \lambda_1 < t_I(\lambda_2 / \lambda_1)$, certified in the Lean 4 kernel across all 360 dual semidefinite certificate pairs and BSP parameter-domain covers.
* **Corollary 1.3 (`planar_dirichlet_reciprocal_gap_sum_ratio_lt`, `planar_dirichlet_reciprocal_gap_sum_ratio_le`)**: Under the planar reciprocal-gap inequality $\frac{\lambda_1}{\lambda_2 - \lambda_1} + \frac{\lambda_1}{\lambda_3 - \lambda_1} \ge \frac{2}{K - 1}$ (Li–Tang–Zhang 2026 preprint),
  $$\frac{\lambda_2(\Omega) + \lambda_3(\Omega)}{\lambda_1(\Omega)} < \frac{1345251}{256000} < 5.2549.$$

## Architecture

| Module | Contents |
| --- | --- |
| [`BesselZeroRatio.lean`](BesselZeroRatio.lean) | First positive zeros $j_{0,1}, j_{1,1}$ defined directly from Mathlib's `Complex.besselJ`, `ashbaughBenguriaConstant`, and rational enclosure $K < \frac{367067281}{144576576} < \frac{2539}{1000}$ |
| [`SobolevCalculus.lean`](SobolevCalculus.lean) | Planar $H^1_0(\Omega)$ / $W^{1,1}_0(\Omega)$ norm-closure calculus, `InnerProductSpace.Laplacian` compatibility, integration by parts without boundary regularity, and $u_1^\beta \in H^1_0(\Omega)$ for $\beta > 1$ |
| [`YangInequality.lean`](YangInequality.lean) | `DirichletFirst3Spectrum Ω`, first-principles proof of Yang's first inequality in dimension $2$, and the low-ratio regime $\lambda_2 / \lambda_1 \le 189 / 125$ |
| [`RelaxedSystem.lean`](RelaxedSystem.lean) | Shared 29-moment affine semidefinite specification $\mathcal{S}(x, t; C)$ (`buildRelaxedSystem`, `SatisfiesRelaxedSystem`) |
| [`VariationalMoments.lean`](VariationalMoments.lean) | All $H^1_0(\Omega)$ integration-by-parts moment identities, $11 \times 11$ / $3 \times 3$ / $2 \times 2$ PSD Gram blocks, adapted orthonormal frame existence, secant inequalities, and Proposition 4.4 (`exists_true_moments_satisfying_relaxed_system`) |
| [`MomentCertificateEngine.lean`](MomentCertificateEngine.lean) | Exact integer shifted-Cholesky + strict diagonal dominance PSD soundness (`pdWitness_trace_nonneg`), `Acc30` dual Farkas accumulation, segment multiplier-sharing interpolation (`checkCellPairCert_unsat_on_segment`), and BSP domain coverage (`certified_interval_excludes_all_cells`) |
| [`CertificateBatching.lean`](CertificateBatching.lean) | `mkRat`-based kernel-reducible rational builders, proof-free `Bool`/`StrictVal` WHNF evaluators, compact upper-triangular witnesses, and `certified_interval_of_batch` |
| [`*Certs.lean`](Onset3Over2Certs.lean) (19 modules) | Kernel-verified dual SDP certificate pairs (360 pairs total, at most 25 pairs per module) and BSP cover trees for the 13 certified subintervals of $[189/125, 2539/1000]$ |
| [`MainBounds.lean`](MainBounds.lean) | End-to-end proofs of Theorem 1.2, Theorem 1.1, and Corollary 1.3 |
| [`Statement.lean`](Statement.lean), [`Statement/Bessel.lean`](Statement/Bessel.lean), [`Solution.lean`](Solution.lean) | Canonical `TruthMines.Results` definitions, 5 `Claim.*` propositions, and `Solution` proofs |
| [`Questions.lean`](Questions.lean) | Registrations of the three settled bounds and the open conjectures $\lambda_3 / \lambda_1 \le 35 / 11$ and $(\lambda_2 + \lambda_3) / \lambda_1 \le 2 K$ |
