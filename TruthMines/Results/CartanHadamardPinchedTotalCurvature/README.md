# Pinched total curvature and the four-dimensional Pfaffian

## Main Contributions

### 1. Constructive All-Dimension Berger-Karcher Polarization Bounds (`AlgebraicCurvatureAndPinchedPfaffian.lean`, `NewtonTransformsAndFiveDimPinching.lean`)
- Formalizes general $n$-dimensional algebraic curvature tensors (`AlgebraicCurvatureTensor n`), sectional curvature pinching (`IsPinchedCurvature`), Ricci and scalar curvatures, Kulkarni-Nomizu shape-operator products (`halfKulkarniNomizu`), and hyperplane pullbacks.
- Proves the exact 24-term Berger-Karcher polarization identity (`bergerPolarization_identity`) and derives explicit dimension-free unit-vector sup-norm bounds:
  $$|(R - R_{-1})(x, y, z, w)| \le 2 (1 - \lambda) \quad (-1 \le K_R \le -\lambda \le 0), \qquad |R(x, y, z, w)| \le 2 b^2 \quad (-b^2 \le K_R \le 0),$$
  together with $\|R - R_{-1}\|_F^2 \le 4 n^4 (1 - \lambda)^2$ (`explicit_pinched_deviation_entry_bound`, `explicit_pinched_frobenius_deviation_bound`, `explicit_nonpos_pinched_entry_bound`). These replace the non-constructive finite-dimensional compactness constant $c_n$ in Lemma 2.1 and Theorem 1.1 of Ghomi (`arXiv:2608.12020`).

### 2. Sharp Pinched Four-Dimensional Singer-Thorpe Pfaffian Bound (`AlgebraicCurvatureAndPinchedPfaffian.lean`)
- Establishes the Singer-Thorpe Hodge-quaternion identity $\mathrm{Pf}_4(R) = \frac{1}{6}(\|A^+\|_F^2 + \|A^-\|_F^2 - 2\|Z_R\|_F^2)$ (`fourDimPfaffian_singer_thorpe_identity`) and a square-root-free quaternion decomposable two-plane realization (`quaternion_decomposable_sectional_realization`).
- Proves that every $R \in \mathcal{R}_4$ with $-1 \le K_R \le -\lambda$ satisfies
  $$\mathrm{Pf}_4(R) \le 1 - 2\lambda \left(1 + \frac{\mathrm{Scal}_R}{12}\right) - \left(1 + \frac{\mathrm{Scal}_R}{12}\right)^2 - \frac{5}{9}\|Z_R\|_F^2$$
  (`sharp_pinched_fourDim_pfaffian_bound`), recovering Ville (1987) and Ghomi (`arXiv:2608.12020`, Lemma 2.4) at $\lambda = 0$ (`ville_ghomi_fourDim_pfaffian_corollary`), strictly improving their bound whenever $\lambda > 0$ and $\mathrm{Scal}_R > -12$ (`sharp_pinched_fourDim_pfaffian_strict_improvement`), and attaining exact equality $\mathrm{Pf}_4(R_{-\lambda}) = \lambda^2$ on every space form.

### 3. Pointwise Pfaffian-Codazzi Coupling and Improved Five-Dimensional Total-Curvature Pinching Threshold (`NewtonTransformsAndFiveDimPinching.lean`)
- Addresses Ghomi's October 2026 AMS Sectional Talk open problem (*"Improve $\lambda_4, \lambda_5$? Both proofs discard information"*) for the five-dimensional diameter-free Willmore-Saleemi **total-curvature** inequality $\mathcal{G}(\Gamma) \ge |\mathbf{S}^4|$.
- Combines quaternion-aligned hyperplane frames (`quatExtendUnitVec`), the $2 \times 2$ mixed normal-tangent curvature discriminant $b_k^2 \le r_k (1 - \lambda - r_k)$ (`pinched_two_by_two_offdiag_sq_bound`), and our sharp 4D Pfaffian bound to prove the unconditional pointwise coupled estimate
  $$\mathrm{Pf}_4(R|_{T\Gamma}) + \frac{\lambda}{6}\|(\mathrm{Ric}_R(\nu))^\top\| \le 1 + \frac{\sqrt{5} - 2}{4}\lambda(1 - \lambda)$$
  (`fiveDim_coupled_pfaffian_ricci_bound`), strictly improving Ghomi's uncoupled bound $1 + \frac{1}{4}\lambda(1 - \lambda)$ for every $0 < \lambda < 1$.
- Restricts `SurfaceIntegral` to an explicit vector-subspace domain `dom` of integrable functions (`SurfaceIntegral.ofFiniteMeasure` instantiates it via Mathlib Bochner integration on `MeasureTheory.Integrable · μ` for any finite measure $\mu$), proves the pointwise 4D Gauss-Pfaffian decomposition $\mathrm{Pf}_4(R_{\mathrm{tan}} + \frac{1}{2} A \owedge A) = GK + \frac{1}{3} L + \mathrm{Pf}_4(R_{\mathrm{tan}})$ (`fourDimPfaffian_gauss_equation_identity`), and conditionally on the explicit Gauss-Bonnet and Hsiung-Minkowski integral hypotheses of `FiveDimConvexHypersurfaceModel` derives the defect bound
  $$\mathcal{G}(\Gamma) - |\mathbf{S}^4| \ge \frac{(4 + \sqrt{5})\lambda^2 - (\sqrt{5} - 2)\lambda - 4}{4}\,|\Gamma|$$
  (`fiveDim_total_curvature_defect_theorem`), lowering Ghomi's five-dimensional Willmore-Saleemi total-curvature pinching threshold from $\lambda_5^{\mathrm{Ghomi}} = \frac{1 + \sqrt{113}}{14} \approx 0.8307247$ to
  $$\lambda_5^\star = \frac{\sqrt{5} - 2 + \sqrt{73 + 12\sqrt{5}}}{2(4 + \sqrt{5})} < \frac{410023}{500000} = 0.820046 < \frac{1 + \sqrt{113}}{14}$$
  (`fiveDim_total_curvature_pinched_theorem`, `fiveDim_strict_excess_below_ghomi_threshold`).

The integral conclusion uses the Gauss–Bonnet identity and both Hsiung–Minkowski
inequalities as hypotheses in `FiveDimConvexHypersurfaceModel`. The pointwise bound
and the comparison of thresholds are unconditional. The model inequality at 4/5 (`FiveDimFourFifthsPinchedTotalCurvatureQuestion` from the retired legacy `Questions.lean` workflow) remains open and is omitted from `Statement.lean`.

## Modules

- `Statement.lean`: Public definitions and the three headline `Claim.*` propositions.
- `Solution.lean`: Kernel-checked proofs of all three headline claims.
- `AlgebraicCurvatureAndPinchedPfaffian.lean` and `NewtonTransformsAndFiveDimPinching.lean`: Internal proof modules.
