# Pinched Total Curvature, Singer-Thorpe Pfaffian Bounds, and the Cartan-Hadamard Conjecture

Pure-kernel Lean 4 formalization (`TruthMines.CartanHadamardPinchedTotalCurvature`) advancing the **Willmore-Saleemi Total Curvature Conjecture** (1966) and the **Cartan-Hadamard Isoperimetric Conjecture** under negative sectional-curvature pinching, building on and strictly strengthening M. Ghomi, *Total curvature and isoperimetric inequalities in pinched negatively curved manifolds* ([arXiv:2608.12020](https://arxiv.org/abs/2608.12020), August 2026), M. Ghomi, *Isoperimetric and total curvature inequalities in Cartan-Hadamard manifolds with nullity* ([arXiv:2605.24638](https://arxiv.org/abs/2605.24638), October 2026), M. Ville (*Bull. Soc. Math. France* 115, 1987), and R. Geroch (*Proc. Amer. Math. Soc.* 54, 1976).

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

### 3. Pointwise Pfaffian-Codazzi Coupling and Improved Five-Dimensional Pinching Threshold (`NewtonTransformsAndFiveDimPinching.lean`)
- Directly addresses Ghomi's October 2026 AMS Sectional Talk open problem (*"Improve $\lambda_4, \lambda_5$? Both proofs discard information"*).
- Combines quaternion-aligned hyperplane frames (`quatExtendUnitVec`), the $2 \times 2$ mixed normal-tangent curvature discriminant $b_k^2 \le r_k (1 - \lambda - r_k)$ (`pinched_two_by_two_offdiag_sq_bound`), and our sharp 4D Pfaffian bound to prove the pointwise coupled estimate
  $$\mathrm{Pf}_4(R|_{T\Gamma}) + \frac{\lambda}{6}\|(\mathrm{Ric}_R(\nu))^\top\| \le 1 + \frac{\sqrt{5} - 2}{4}\lambda(1 - \lambda)$$
  (`fiveDim_coupled_pfaffian_ricci_bound`), strictly improving Ghomi's uncoupled bound $1 + \frac{1}{4}\lambda(1 - \lambda)$ for every $0 < \lambda < 1$.
- Proves the pointwise 4D Gauss-Pfaffian decomposition $\mathrm{Pf}_4(R_{\mathrm{tan}} + \frac{1}{2} A \owedge A) = GK + \frac{1}{3} L + \mathrm{Pf}_4(R_{\mathrm{tan}})$ (`fourDimPfaffian_gauss_equation_identity`) and derives the end-to-end Hsiung-Minkowski Newton-transform defect bound
  $$\mathcal{G}(\Gamma) - |\mathbf{S}^4| \ge \frac{(4 + \sqrt{5})\lambda^2 - (\sqrt{5} - 2)\lambda - 4}{4}\,|\Gamma|$$
  (`fiveDim_total_curvature_defect_theorem`), lowering the five-dimensional diameter-free total-curvature and Cartan-Hadamard pinching threshold from $\lambda_5^{\mathrm{Ghomi}} = \frac{1 + \sqrt{113}}{14} \approx 0.8307247$ to
  $$\lambda_5^\star = \frac{\sqrt{5} - 2 + \sqrt{73 + 12\sqrt{5}}}{2(4 + \sqrt{5})} < \frac{410023}{500000} = 0.820046 < \frac{1 + \sqrt{113}}{14}$$
  (`fiveDim_total_curvature_pinched_theorem`, `fiveDim_strict_excess_below_ghomi_threshold`).

### 4. Conullity-Four Sharpness and Six-Dimensional Geroch & Transgression Barriers (`ConullityFourAndSixDimGerochBarriers.lean`)
- **Conullity-four sharpness (`arXiv:2605.24638v2`)**: Proves that $R_{\mathbb{H}^4(-c^2) \times \mathbb{R}^{n-4}}$ has $-c^2 \le K \le 0$ and exact nullity $\mu = n - 4$, yet satisfies $\mathrm{Pf}_4(R^\Gamma) = (c^2 - \varepsilon^2)^2 > \varepsilon^4 = GK$ on every umbilical convex patch with $0 < \varepsilon < c / \sqrt{2}$ (`conullityFour_fiveDim_pointwise_pfaffian_exceeds_gaussKronecker`, `conullityFour_allDim_pointwise_transgression_barrier`), demonstrating sharpness of Ghomi's threshold $\mu \ge n - 3$.
- **Negative bivector-operator barrier vs. explicit $SO(3)$-invariant 6D Geroch SOS certificate**:
  - Proves via spectral triple-wedge factorization (`sixDimOperatorPfaffian_conj_diagonal`) that every symmetric operator $M \preceq -\lambda I_{15}$ on $\Lambda^2(\mathbb{R}^6)$ ($\lambda \ge 0$) satisfies $\mathrm{Pf}_6(M) \le -\lambda^3 \le 0$ (`sixDim_negative_operator_pfaffian_bound`).
  - Constructs an explicit 33-term $SO(3)$-invariant algebraic curvature tensor `gerochPinchedSixTensor` $\in \mathcal{R}_6$ certified by closed-form degree-four polynomial sum-of-squares identities to satisfy $-1 \le K_R \le -1/61 < 0$ across all two-planes in $\mathbb{R}^6$ while having strictly **positive** six-dimensional Gauss-Bonnet Pfaffian $\mathrm{Pf}_6(R) = 471 / 226981 > 0$ (`sixDim_geroch_pinched_positive_pfaffian_theorem`), together with an explicit Plucker 4-form modification flipping $\mathrm{Pf}_6$ from $\le -1 < 0$ to $+471 > 0$ without altering any sectional curvature (`sixDim_plucker_modification_pfaffian_sign_flip`).
- **Six-dimensional Hsiung-Minkowski thin-slab divergence and bounded-curvature rescue**: Proves unboundedness of $\mathcal{M}_1 / (|\Omega| + \mathcal{M}_3)$ on strictly convex 5-hypersurface profiles (`sixDim_note_thin_tube_ratio_unbounded_barrier`, formalizing Ghomi `arXiv:2608.12020`, Note 7.3) and derives an explicit pinching threshold $\lambda_6(C_6, \Lambda) = 1 - \frac{15}{8 C_6 (1 + \Lambda)}$ under bounded mean-curvature-to-volume ratio $\mathcal{M}_1 \le \Lambda |\Omega|$ (`sixDim_bounded_curvature_inradius_pinching_rescue`).

## Module Layout

- `AlgebraicCurvatureAndPinchedPfaffian.lean` — Algebraic curvature tensors, constructive Berger-Karcher polarization bounds, Hodge-quaternion Singer-Thorpe decomposition, and sharp pinched 4D Pfaffian theorem.
- `NewtonTransformsAndFiveDimPinching.lean` — Orthonormal completeness, quaternion hyperplane frame extension, $2 \times 2$ pinched curvature discriminant, pointwise 4D Gauss-Pfaffian decomposition, and improved 5D pinching threshold $\lambda_5^\star < 410023 / 500000$.
- `ConullityFourAndSixDimGerochBarriers.lean` — Conullity-four sharpness on $\mathbb{H}^4(-c^2) \times \mathbb{R}^{n-4}$, Kulkarni-Kostant-Kashiwada 6D operator Pfaffian barrier, $SO(3)$-invariant 6D Geroch pinched positive-Pfaffian SOS certificate, Plucker sign-flip theorem, and 6D Hsiung-Minkowski thin-slab barrier and rescue.
- `Questions.lean` — Frontier registration (`@[open_question, search_keys ...]`) of open and settled propositions.
