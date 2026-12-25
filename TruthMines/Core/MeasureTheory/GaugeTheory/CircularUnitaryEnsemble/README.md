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
