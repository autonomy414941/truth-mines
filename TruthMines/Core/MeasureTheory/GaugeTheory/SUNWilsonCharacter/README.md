# Exact Wilson character expansion for SU(N)

Classical lattice gauge theory for every **positive integer N**, on the
native special-unitary matrix group, its normalized Haar probability,
and all of its genuine continuous finite-dimensional unitary irreducibles.
The coefficient evaluation holds at every real coupling; the positive
uniform expansion and actual lattice partition apply for nonnegative
coupling.

References:
- J.-M. Drouffe and J.-B. Zuber, *Strong coupling and mean field methods
  in lattice gauge theories*, Physics Reports 102 (1983), 1–119,
  [Appendix A.3, eq. (A.32), p. 111](https://www.lpthe.jussieu.fr/~zuber/MesPapiers/dz_PR83.pdf).
- J. Smit, *Introduction to Quantum Fields on a Lattice*, Cambridge
  University Press, Ch. 5, eqs. (5.70)–(5.74), the Wilson character
  expansion and its Haar coefficients,
  [DOI: 10.1017/9781009402705.006](https://doi.org/10.1017/9781009402705.006).
- R. Oeckl and H. Pfeiffer, *The dual of pure non-Abelian lattice gauge
  theory as a spin foam model*, Nucl. Phys. B 598 (2001), 400–426,
  [eq. (3.8)](https://arxiv.org/abs/hep-th/0008095), the finite
  invariant-link-projector partition formula.

## Formulas

Write k_0 < ... < k_(N-1), k_0 = 0, for the genuine irreducible
labels of the existing `SUNWeylCharacter.weylIrrepEquiv`. Let χ_k
be its ordinary character and d_k its dimension. The unshifted
coefficient of exp(β Re Tr(g)/N) equals
$$
 c_k(\beta) = \sum_{q\in\mathbb Z}
 \det\left[I_{|q+k_i-j|}(\beta/N)\right]_{0\le i,j<N}.
$$
In the usual descending partition notation the corresponding exponents
are k_i = λ_(N-1-i)+i. Reversing both row and column orders and
transposing gives Drouffe–Zuber's determinant, with a common shift summed over all
integers. No U(N)-only q=0 truncation is made. The modified Bessel
function is the existing `SU2WilsonBessel.modifiedBesselI`, defined
by the angular integral.

For the native one-face Wilson weight
W(g) = exp[-β(1−Re Tr(g)/N)], its coefficient is
w_k = exp(−β)c_k. For β≥0, w_k is nonnegative real and the exact
absolute uniform series satisfies
$$
 W(g) = \sum_k w_k\chi_k(g),\qquad \sum_k w_k d_k=1.
$$
The **unshifted** version has dimension-weighted sum exp(β).
The shifted version is the one used by the native finite lattice action.

## Main declarations

Names are in `TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter`.

- `hasSum_modifiedBesselI_laurent`: the ordinary modified Bessel
  angular integral equals the Laurent generating coefficients, for
  every integer exponent and every real argument, absolutely summable.
- `hasSum_wilson_torus_moment`: product Fourier series integrated
  against any Laurent monomial on the actual determinant-one torus;
  only the common integer exponent shifts survive.
- `wilson_coefficient_toeplitz`: exact genuine irreducible coefficient
  and absolute convergence of the integer-sector determinant sum.
- `wilsonCoefficient_nonneg`, `hasSum_wilson_character`, and
  `summable_wilson_character_norm`: the complete nonnegative,
  absolutely uniformly convergent unshifted character expansion.
- `nativeCoefficient_eq_toeplitz`, `hasSum_nativeWeight`,
  `hasSum_nativeDimension`: the actual shifted Wilson kernel and
  its dimension-weighted normalization.
- `native_wilson_partition_duality`: the full native periodic 4D
  partition function, expressed as an absolutely convergent sum over
  all actual irreducible face labels of finite link invariant
  projectors. No plaquette-independence hypothesis is made.
- `nativeCoefficient_su2`, `nativeToeplitz_su2`,
  `nativeRelativeCoefficient_su2`: exact agreement with the
  established SU(2) spin coefficient and modified Bessel ratio.

## Construction and reuse

The two absolutely convergent ordinary exponential series are
regrouped by the difference of exponents, and ordinary cosine
orthogonality identifies the grouped coefficients with the existing
angular-integral Bessel function. The existing determinant-one
torus monomial Haar rule and Weyl character/integration formulas
give the single integer-sector determinant sum by ordinary
permutation reindexing. The existing Wilson positive feature
expansion implies positivity of all finite Gram matrices; the
existing compact-group Bochner theorem and central Fourier algebra
then prove absolute uniform synthesis with its identity normalization.
The lattice application uses the existing generic compact-group
quadrangle contraction of true Haar link projectors, and the actual
Wilson action and Haar product. No new representation model or
intertwiner projector is introduced.

This package is the classical all-N coefficient identity and
finite-lattice character expansion, not a new external result,
continuum reconstruction, or mass-gap proof.

## Scalar phase and ordinary Bessel series

The same Laurent expansion now also supplies
`hasSum_modifiedBesselI_taylor` (the absolutely convergent ordinary
Taylor series of the already-defined angular-integral Bessel function),
`hasSum_phase_wilson_torus` and `hasSum_phase_wilson_torus_moment`
for a fixed unit-modulus scalar multiplying the matrix trace, and
`hasSum_phaseWilson_trivial_toeplitz` for its central trivial
coefficient with every integer sector retaining its scalar phase power.
The ordinary Wilson statements are the phase-one specializations.
The fixed-charge equal-mass compact unitary partition integral uses
this phase-resolved result directly to select one sector by scalar
Haar orthogonality.
