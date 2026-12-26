# The circular unitary ensemble (Dyson)

Classical eigenvalue theory of the actual compact unitary group with normalized
Haar probability. The shared full-group Weyl formula and continuous spectral
descent live in [SUNWeylIntegration/Unitary.lean](../SUNWeylIntegration/Unitary.lean)
and use the existing determinant-one Weyl formula, rank-one unitary group,
normalized U(N) Haar and native unitary spectral diagonalization.

Let `FullTorus N = Fin N → UN 1`; each coordinate has the actual rank-one
unitary Haar probability, identified with unit complex numbers by `un1Entry`.
For the genuine Haar U(N) spectrum in uniform order, the law `cueLaw N`
has density
\[
   \frac{1}{N!}|\det(z_i^j)|^2
\]
with respect to that product probability Haar measure. This is the ordinary
Weyl density in circle coordinates (Lebesgue angular coordinates introduce
one factor \(1/(2\pi)\) per coordinate).

## Main declarations

All CUE declarations are in the namespace
`TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble`.

- **Kernel.lean**: `kernel N z w = ∑_{m=0}^{N-1} z^m \bar w^m`;
  `kernel_reproduce`, `correlationDeterminant_full`,
  `correlationDeterminant_nonneg`, `correlationDeterminant_zero_of_rank_lt`,
  `correlationDeterminant_integral_step` and
  `correlationDeterminant_marginal`. The exact projection-kernel recursion
  integrates out one point without dividing by a minor, hence includes
  repeated coordinates and singular Gram matrices.
- **Law.lean**: `cueLaw_probability`, `cueLaw_relabel`,
  `cue_uniform_ordered_spectrum` give the actual probability measure,
  permutation invariance and the full continuous-test characterization for
  uniformly ordered eigenvalues. In that theorem the central continuous
  function on U(N) is exactly the arithmetic average of the test over all
  permutations of any actual unitary diagonalization, so no abstract
  stochastic process or arbitrary eigenvalue law is assumed.
  `cue_marginal_integral` and `cue_correlation` prove every k-point
  factorial marginal (N=m+k, including k=0):
  \[
     \rho_{N,k}(z)=\det[K_N(z_i,z_j)]_{i,j<k}.
  \]
- **BulkLimit.lean**: `microscopic_kernel_limit` and
  `microscopic_correlation_limit` give, for every fixed k and all real
  coordinates \(x_i\), including collisions,
  \[
    N^{-k}\rho_{N,k}(e^{2\pi i x_i/N})
      \longrightarrow
      \det[\operatorname{sinc}(\pi(x_i-x_j))]_{i,j<k}.
  \]
  The finite geometric average converges with a unit-modulus phase,
  which cancels exactly in the determinant. Here Mathlib's continuous
  \(\operatorname{sinc}\) takes value 1 at zero. This is the pointwise
  fixed-order correlation limit, not a claim about convergence of point
  processes in distribution or a new physical result.

- **TraceMoments.lean**: `tracePower_mixed_moment` proves the sharp
  stable-range Diaconis–Shahshahani/Diaconis–Evans mixed moments:
  for \(a,b\) nonnegative integer vectors indexed by powers \(j=1,\ldots,k\),
  \[
     \mathbb E\prod_j (\operatorname{Tr}U^j)^{a_j}
       \overline{(\operatorname{Tr}U^j)^{b_j}}
       = \mathbf 1_{a=b}\prod_j j^{a_j} a_j!,
  \]
  whenever \(N\geq\max(\sum_j j a_j,\sum_j j b_j)\), and
  `tracePower_mixed_moment_unequal` proves zero at **every** positive
  rank when the two weighted degrees differ. The Haar projection and
  ordinary stable-range Gram inverse come from the accepted
  Schur–Weingarten API. The permutation trace counts actual conjugators
  in the symmetric group, and its centralizer order gives the factorials.
- **TracePolynomials.lean**: `eventual_trace_polynomial` proves eventual
  exact expectation equality for every polynomial in the trace powers
  and their conjugates against the finite product of independent complex
  normals. The new
  `TruthMines.Core.Probability.ComplexGaussian.cGaussian_realProd`
  identifies the radial Lebesgue law of variance \(v>0\) with two
  independent actual real Gaussian laws of variance \(v/2\).
- **TraceFluctuations.lean**: `traceLaw_tendsto_gaussianLaw` proves
  joint weak convergence of the actual pushforward of Haar U(N), with
  genuine Euclidean real and imaginary coordinates, to that product
  normal. Taylor remainders on the imaginary axis and elementary
  Gaussian moment bounds yield pointwise characteristic function
  convergence; Mathlib's Lévy theorem then proves weak convergence.
  This is a joint distribution theorem for all fixed finite orders,
  not just moment convergence, and not a Yang–Mills mass-gap claim.

- **TraceNorm.lean**: `traceCombination_norm_bound` establishes the
  all-rank Hilbert-space norm contraction for arbitrary finite holomorphic
  trace polynomials. It uses the genuine (possibly singular) Schur–Weingarten
  Gram projection, actual group-algebra conjugation averaging, weighted
  degree orthogonality, and the stable moments of TraceMoments.lean.
- **SzegoExponent.lean**: `traceExpNorm_le` and `traceExpNorm_tendsto`
  prove the sharp uniform normalized Haar exponential estimate and the
  exact limit for every finite analytic Fourier polynomial. Weighted
  homogeneous truncations are essential: this is not an inference from
  weak Gaussian convergence alone.
- **SzegoToeplitz.lean**: `heine_szego` proves the Heine–Szegő identity
  for every integrable complex symbol, with the true Toeplitz matrix
  indexed by the standard integer Fourier coefficients, and the actual
  product-symbol expectation under the CUE law.
- **SzegoFejer.lean**, **SzegoFejerApproximation.lean**: the genuine
  normalized nonnegative Fejér kernel, its exact triangular Fourier
  coefficients, L1 contraction, approximation, and a.e.-convergent
  subsequence for integrable logarithms.
- **SzegoLimit.lean**, **SzegoStrongLimit.lean**:
  `strong_szego_finite`, `strong_szego_finite_complex`, and
  `strong_szego_infinite` give the **sharp strong Szegő theorem**
  on the actual circle Haar probability, including general real
  integrable L with integrable exp L and both finite and infinite
  positive-frequency energy. In the finite case the normalized genuine
  Toeplitz determinant tends to
  `exp (∑' j, (j+1) * |Lhat(j+1)|²)`; in the infinite case it diverges
  to positive infinity. `normalizedToeplitzDet_coe` identifies the positive
  real determinant with the actual complex Toeplitz determinant.
  Rotation invariance, Jensen's inequality and Fatou's lemma are applied
  to the true CUE law, not to an auxiliary limiting measure.

- **LogKernel.lean**, **LogKernelBoundary.lean**, **LogEnergy.lean**:
  the circle Coulomb logarithm, its controlled radial approximation and
  exact cosine Fourier coefficients, atomlessness and Haar integrability,
  and negative definiteness of radial energy on differences of
  probabilities. Corrected potentials of atomless measures converge
  uniformly to continuous genuine logarithmic potentials.
- **GrossWittenWeights.lean**, **GrossWittenArc.lean**,
  **GrossWittenPotential.lean**, **GrossWittenEquilibrium.lean**:
  the full-circle weak phase and the arc-supported strong phase,
  using the actual normalized Haar density and semicircle pushforward.
  The exact singular logarithmic potential is computed on and outside
  the support; its effective-field inequality holds everywhere with
  equality almost everywhere under the equilibrium probability.
- **LogEnergySmoothing.lean**, **LogGasProduct.lean**,
  **LogGasPartition.lean**, **LogGasLimit.lean**: Fejér smoothing and
  energy convergence, exact empirical and independent torus samples,
  the Vandermonde-squared log-gas identity, finite-rank upper and lower
  bounds, and the variational free-energy limit under the stated
  equilibrium conditions.
- **GrossWittenLimit.lean**: `gross_witten_wadia` proves the full
  classical **Gross–Witten–Wadia large-rank single-plaquette free
  energy** for the genuine normalized Haar U(N) integral of
  exp(N t Re Tr U), for every nonnegative t, with limit t²/4 for
  t ≤ 1 and t − (log t)/2 − 3/4 for t ≥ 1. The exact source coupling
  convention λ = 2/t is supplied by `gross_witten_wadia_source_coupling`
  for every positive λ. This is the classical single-plaquette
  theorem, not a higher-dimensional continuum gauge-theory claim.

- **LargeDeviationEnergy.lean**, **LargeDeviationSmoothing.lean**,
  **LargeDeviationEmpirical.lean**, **LargeDeviationUpper.lean**,
  **LargeDeviationCorrection.lean**, **LargeDeviationLower.lean**:
  the true extended logarithmic energy (infinite diagonal cost),
  its monotone continuous approximations on the native space of weak
  probabilities, Fejér approximation without increasing the energy
  cost, the iid empirical weak law, compact uniform closed-set estimates,
  and the open-set estimates using an explicitly bounded mean pair
  error and Markov's inequality.
- **LargeDeviationLaw.lean**, **LargeDeviationRate.lean**,
  **LargeDeviationEquilibrium.lean**, **LargeDeviation.lean**: `hiai_petz_large_deviation` is the full
  **Hiai–Petz unitary empirical spectral large-deviation theorem**.
  The actual unitary spectral counting map is continuous and independent
  of the diagonalization, and its law under normalized
  exp(N Tr V(U))-tilted Haar U(N) is exactly the Vandermonde law. In the
  full weak probability topology, for every continuous real V = −Q,
  the theorem gives the finite normalized pressure, the exact extended
  rate −Σ(P) − ∫ V dP + pressure, compact sublevels, a unique zero-rate equilibrium,
  and both open-set liminf and closed-set limsup bounds at speed N².
  In particular no regularity of equilibrium measures is assumed, and
  zero-probability events use log(0) = −∞.


## References

- P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University
  Press (2010), §2.2.1 (circular unitary ensemble).
- P. J. Forrester and B.-J. Shen, *Finite size corrections in the bulk for
  circular beta ensembles*, Forum of Mathematics, Sigma 14:e105 (2026),
  §1.1, equations (1.1)–(1.5),
  [DOI: 10.1017/fms.2026.10240](https://doi.org/10.1017/fms.2026.10240).
  The Fourier projection kernel used here differs from their centered
  angular kernel by a diagonal phase and the choice of probability Haar;
  both factors are explicitly accounted for in the determinant and
  microscopic normalization.

- P. Diaconis and M. Shahshahani, *On the eigenvalues of random matrices*,
  Journal of Applied Probability 31A (1994), 49–62, Lemma 1 and
  Theorems 1–2, [DOI: 10.1017/S0021900200106989](https://doi.org/10.1017/S0021900200106989).
- P. Diaconis and S. N. Evans, *Linear functionals of eigenvalues of random
  matrices*, Transactions of the American Mathematical Society 353
  (2001), 2615–2633, Theorem 2.1(a) and §4.

- B. Simon, *The sharp form of the strong Szegő theorem*, Contemporary
  Mathematics 387 (2005), Theorem 1.1, [arXiv:math/0402110](https://arxiv.org/abs/math/0402110).

- D. J. Gross and E. Witten, *Possible third-order phase transition in the
  large-N lattice gauge theory*, Physical Review D **21** (1980),
  446–453, equations (8), (14), (30), (32), (33),
  [DOI: 10.1103/PhysRevD.21.446](https://doi.org/10.1103/PhysRevD.21.446).

- F. Hiai and D. Petz, *A large deviation theorem for the empirical
  eigenvalue distribution of random unitary matrices*, Ann. Inst. H.
  Poincaré Probab. Statist. 36(1) (2000), 71–85, main theorem pp. 73–74,
  equations (1.1)–(1.2),
  [DOI: 10.1016/S0246-0203(00)00116-3](https://doi.org/10.1016/S0246-0203(00)00116-3).

### Semicircle moments

`SemicircleMoments.lean` uses the existing `semicircleHaar` weight and exact rank-one unitary Fourier orthogonality to evaluate every moment. The native real pushforward `semicircleLaw σ` is a probability measure supported in the interval of radius `2 * |σ|`, with all odd moments zero and even moments `catalan m * σ^(2*m)`, including variance `σ²`. This is the moment realization used in the scalar free central limit theorem (Nica–Speicher, Theorem 8.10, and Proposition 2.15).

**Full orbital law.** [OrbitalLaw.lean](OrbitalLaw.lean) upgrades the
continuous class-function Weyl formula to equality of probability measures
on the actual group. In `unHaar_eq_cue_orbital`, the independent product
of normalized Haar eigenvector frame and the existing unordered CUE
eigenvalue law is pushed forward by `conjugationParam` to the actual
normalized Haar measure on $U(N)$. The proof averages continuous test
functions and applies uniqueness of regular finite Borel measures, so no
regularity restriction on spectra or measurable diagonalization choice is
required.
