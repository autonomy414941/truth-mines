# Whole-space Euclidean Schauder resolvent

This chapter proves, on the actual bounded big Hölder spaces of
[`HolderSpaces`](../../HolderSpaces/README.md), the classical isomorphism
`(lam I − Δ) : C_b^{m+2,α}(E,F) ≃ C_b^{m,α}(E,F)`.
Here E is any finite-dimensional real inner-product space, F is a real
Banach space, m is a natural number, lam > 0 and 0 < α < 1. The norm
is the canonical maximum of the derivative sup norms and the top
Hölder seminorm. The isomorphism is continuous linear in both directions.

There is no shared-universe constraint on E and F: the induction admits the
continuous-linear-map codomain in a sufficiently large universe, and the
native isometric ULift of the values transports the result to any codomain
universe.

The inverse acts by the Bochner integral

    R_lam f(x) = ∫₀^∞ e^(−lam t) ∫_E K_t(x−y) f(y) dy dt,
    K_t(z) = (4πt)^(−dim(E)/2) exp(−‖z‖²/(4t)).

The scalar kernel has unit mass for genuine Euclidean volume. The proof
first bounds every iterated Gaussian derivative by a polynomial times
a Gaussian and proves the exact weighted moment scaling. Constant
cancellation gives the derivative smoothing rate t^((α−j)/2).
The second derivative resolvent difference is estimated by integrating
the second-derivative bound below ‖x−y‖², and the third-derivative
difference bound above that time. This produces the same exponent α,
rather than a smaller exponent.

The time equation and fundamental theorem of calculus establish the
right inverse. Differentiating translated bounded continuously
differentiable input under the integral establishes derivative
commutation; induction proves the full m+2 estimate, and commutation
with the Laplacian gives the left inverse. The argument uses no smooth
density assertion in the big Hölder norm and no assumed elliptic
solvability.

## Main interfaces

| Module | Declarations |
| --- | --- |
| `HeatKernel`, `HeatKernelMoments`, `HeatKernelDomination`, `HeatEquation` | Gaussian normalization, weighted derivative moments, compact-positive-time envelopes, actual Laplacian and time derivative |
| `HeatConvolution`, `HeatEstimates`, `HeatTime` | `heatConvolve_eq_convolution`, `iteratedFDeriv_heatConvolve`, `norm_heatJet_succ_le`, `heatConvolve_hasDerivAt_time` |
| `ResolventJet`, `ResolventHolder`, `ResolventEquation` | `heatResolvent`, `resolventJet_two_holderWith`, `heatResolvent_eq` |
| `ResolventCommutation`, [`HolderSpaces.Inclusion`](../../HolderSpaces/Inclusion.lean), `ResolventHigher` | genuine derivative commutation, successive-order inclusion, `resolvent_bounded_data`, `heatResolventHolder` |
| `EuclideanResolvent` | `shiftedLaplaceCLM`, `heatResolventCLM`, both inverse identities, `euclideanSchauderEquiv`, and pointwise formulas for it and its inverse |

The direct bound is `‖R_lam f‖ ≤ schauderBound E lam α * ‖f‖`,
where the finite constant is defined from the actual Gaussian moments
and exponential time moments. All source and target spaces are
`BoundedHolder`, not smooth or finite-dimensional approximations.

## Literature and prior formalizations

A. Lunardi gives the classical scalar whole-space regularity estimate
and heat-resolvent representation in
[*How to use interpolation in PDE’s* (Helsinki, August 2003), Lecture 2,
Theorem 2.0.5 and equation (2.1), p. 19](https://people.dmi.unipr.it/alessandra.lunardi/LectureNotes/Helsinki2003.pdf#page=19).
Theorem 2.0.5 is a scalar regularity estimate, not itself the isomorphism
statement. Its equation (2.1) supplies the representation. The actual scalar
whole-space shifted-Laplacian inverse on Hölder spaces follows from
[*Linear and nonlinear diffusion problems* (Cortona, July 2004),
Proposition 3.1.4, Example 3.1.7 and the explicit operator statement on p. 40](https://people.dmi.unipr.it/alessandra.lunardi/LectureNotes/Cortona2004.pdf#page=40),
where the part of the Laplacian in the Hölder space has domain two orders
higher and retains the positive resolvent set. The explicit positive-shift
heat transform is on [p. 39](https://people.dmi.unipr.it/alessandra.lunardi/LectureNotes/Cortona2004.pdf#page=39).
The scalar higher-order regularity extension is stated on [Helsinki p. 20](https://people.dmi.unipr.it/alessandra.lunardi/LectureNotes/Helsinki2003.pdf#page=20).
This chapter proves the
corresponding classical isomorphism directly, including finite higher orders
and Banach-valued functions, using the distance-dependent time split.

Mathlib supplies Euclidean volume, Gaussian integration, its native
Laplacian, iterated Fréchet calculus, Hölder predicates, Bochner dominated
differentiation, and the improper-integral fundamental theorem. The actual kernel-centered
convolution is identified with Mathlib’s scalar convolution by
`heatConvolve_eq_convolution`, using `convolution_lsmul_swap`.
TruthMines already supplies shifted Gaussian integrability and the
bounded Hölder Banach spaces. Neither existing layer provided this
whole-space Schauder inverse. The adjacent weak `H²` and maximum
principle chapters do not establish the bounded Hölder resolvent. The
abstract strongly continuous contraction-semigroup resolvent in Core
`C0Semigroup/Generator.lean` also does not supply the Hölder gain. Heat
evolution is not strongly continuous on every bounded continuous function
in the sup norm or on the full big Hölder space in its own norm; here the
time integral is taken pointwise and regularity is proved directly. The
Fourier heat multiplier in [`Core/Analysis/FluidKinetic/NavierStokes/StrongBKM.lean`](../../FluidKinetic/NavierStokes/StrongBKM.lean) concerns the
3-torus rather than Euclidean heat convolution.

External formalization work includes the Tau Ceti Schauder theory,
in particular its [scalar Laplacian Hessian estimate](https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/TauCeti/Analysis/PDE/Regularity/Hessian/Schauder/Laplacian.lean#L107-L120)
and the documented
[Tau Ceti variable-coefficient parabolic Cauchy isomorphism](https://github.com/TauCetiProject/TauCeti/blob/cd41bffcb343151b3e58c89392e206b11fe78c1c/TauCeti/Analysis/PDE/Parabolic/Holder/CauchyProblem.lean).
This is an independent MIT implementation on the existing TruthMines
spaces, not a first-formalization claim or a dependency on that library.

Scope of the Euclidean result: it covers the constant-coefficient whole-space shifted
Laplacian, not the variable-coefficient, boundary, compact-manifold or
weighted radial sphere-product Fredholm theorems. Uniqueness is proved
in the indicated bounded Hölder target space, not a separate regularity
theorem for every bounded classical or distributional solution. Those
stronger statements require separate comparisons. The weighted angular
case is treated independently below.

## Global scalar Schauder estimate on round sphere products

The compact chapter concerns **arbitrary real functions** on the
actual round product

    M = S^{i+1}(1/k) × S^{j+1}(1),   i,j ∈ ℕ, k > 0.

It is not restricted to zonal functions. The underlying compact set
is the genuine Euclidean sphere product, with radial projection from
the two nonzero factors. For each smooth compact cutoff equal to one
on a neighborhood of M, `SphereProductHolder` is the closed Banach
subspace of ambient bounded Hölder functions satisfying the literal
cutoff homogeneous-extension formula. Restriction is injective and
its range consists exactly of the actual functions with local big
Hölder regularity in the four product stereographic charts. The
charts and their inverse use Mathlib's native sphere stereographic
maps. `changeCutoffEquiv` fixes the underlying sphere functions and
gives equivalent complete norms for all admissible choices of cutoff.
The class is therefore the ordinary manifold big Hölder class, not
only a class of smooth or polynomial functions. A fixed family of four
compact chart cutoffs gives a norm equivalent to the embedded norm,
with uniform upper and lower bounds for the sum of the genuine chart
Hölder norms (`exists_sphereProductHolder_atlasNormEquivalence`).

The actual Laplacian on M is implemented by the Euclidean Hessian of
the degree-zero radial extension. The normal directions have zero
second radial derivative; an adapted orthonormal basis exists and
its remaining vectors are tangent to the product. The adapted tangent-trace formula sums only over vectors orthogonal
to both normals and identifies the genuine scalar round-product
Laplacian (`laplaceCLM_adaptedTangentTrace`). The
shifted operator is a continuous linear map from order m+2 to m.

The full a priori theorem `exists_intrinsicSphereProductSchauder` holds
for every natural m, 0 < α < 1, k > 0 and **every real shift ν**, on the
entire actual Hölder space:

    ‖u‖_{C^{m+2,α}(M)} ≤ C (‖(Δ_M − ν)u‖_{C^{m,α}(M)} + ‖u‖_{C⁰(M)}).

The two Hölder norms are the equivalent embedded norms above, and the
lower term is the true supremum over M. The proof extends the given
function radially, localizes within an arbitrarily thin annulus, and
uses the Euclidean resolvent to absorb the small order-two coefficient
errors. The order-one cutoff commutator is an exact native continuous
linear map. Compactness of uniform derivative jets on common compact
support and lower-order interpolation remove its lower-order norm.
No approximation-density hypothesis in the highest big Hölder norm
is used.

This is the actual scalar round-product specialization of the
a priori inequality in Olivier Biquard,
[*An introduction to geometric analysis* (2 December 2025), §21,
Theorem 21.4(2), equation (21.9), printed p. 44](https://webusers.imj-prg.fr/~olivier.biquard/iag2025.pdf#page=44),
with order d=2 and the operator Δ_M − ν, with sign convention adjusted
as above. The source also gives a distributional regularity
statement and an orthogonal range decomposition (21.10) for general
elliptic operators. The round-product specialization below establishes
positive-shift solvability, the Fredholm index for every real shift,
and the exact constant kernel and mean-zero range at shift zero.
It does not assert the distributional regularity theorem or identify
the nonzero negative-shift eigenvalues. For the classical local freeze/absorb/interpolate method,
see Robert Haslhofer, *PDE II – Schauder estimates*, Theorem 0.1 and
equations (0.17)–(0.21), [pp. 1, 3](https://www.math.toronto.edu/roberth/pde2/schauder_estimates.pdf#page=3).
The implementation uses the already formalized whole-space resolvent
and the actual localized equation, without assuming the compact
estimate.

| Main modules | Interfaces |
| --- | --- |
| `SphereProductHolder`, `SphereProductExtension` | `sphereProduct`, `SphereProductHolder`, `exists_restrict_iff`, `changeCutoffEquiv` |
| `SphereProductCharts`, `SphereProductAtlasHolder` | genuine Mathlib stereographic charts, `exists_sphereProductHolder_iff_atlas`, `exists_sphereProductHolder_atlasNormEquivalence` |
| `SphereProductLaplace`, `SphereProductTangentTrace` | `laplaceCLM`, `laplaceCLM_homogeneous`, `exists_sphereAdaptedBasis`, `laplaceCLM_tangentTrace`, `laplaceCLM_adaptedTangentTrace` |
| `SphereProductSchauder`, `SphereProductIntrinsicNorm` | `exists_sphereProductSchauder_lower`, `exists_sphereProductSchauder`, `exists_intrinsicSphereProductSchauder` |

## Full round-product solvability and Fredholm index

For arbitrary (not necessarily invariant or zonal) functions on M:

* `positiveShiftEquiv` constructs the actual continuous linear
  isomorphism C^{m+2,α}(M) ≃ C^{m,α}(M) induced by Δ_M − ν for ν > 0.
* `sphereProduct_fredholm_index_zero` proves the native Fredholm
  predicate and index zero for **every real ν**, including potential
  negative spectral shifts.
* At ν = 0, `zeroShift_range_eq_mean_ker` and
  `zeroShift_kernel_constants` identify the exact range as the
  kernel of the ordinary surface probability mean and the exact
  kernel as the line of constant functions. The normalized isomorphism
  `zeroShiftMeanZeroEquiv` acts by the actual Laplacian on the two
  closed mean-zero spaces. The mean is taken against
  the product of actual normalized surface measures on the two spheres,
  transported by genuine linear isometries and the specified radius.

The maximum principle gives ‖u‖∞ ≤ ν⁻¹‖(Δ_M − ν)u‖∞ at positive
shift. Independent transverse and axial directions are arbitrary:
powers of any unit coordinate are obtained by a true reflection
isometry, and their Laplacians lower the relevant degree by two.
Mathlib's bounded-total-degree multivariate polynomial space proves
finite dimensionality of the corresponding power-mode spaces. Their
actual shifted operators are surjective at positive shift by injectivity
and finite-dimensionality.

For general Hölder data, extend radially with the compact cutoff
and average translations with the normalized kernel
(max(1 − ‖x‖²/R², 0))^(n+1), choosing the fixed radius R larger than the
distances between the support and the sphere product. Mathlib's
`tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn`
provides the peak-function limit. The existing affine Hölder averaging
theorem gives uniform actual big Hölder bounds; convolution restricted
to the sphere is a polynomial power-mode function because the cutoff
in this kernel is inactive on the relevant compact pair of points.
Bounded finite-dimensional solutions have a subsequence of convergent
ambient jets and solve the literal shifted equation on the whole
product. No highest-norm density of smooth functions is assumed.

Strict lower-order inclusion is compact in the true Hölder norm.
The general compact-parametrix and index theorem already proved in
[Core Fredholm](../../../OperatorTheory/Fredholm/README.md) therefore
extends the positive-shift Fredholm index to every real shift.

For zero shift, the existing genuine sphere latitude disintegration
in [Core Von Mises–Fisher](../../../Probability/VonMisesFisher/README.md)
and integration of the derivative of a boundary-vanishing trigonometric
polynomial give the exact mean recurrence of the sphere power modes.
Their unshifted operator has mean zero. Induction on the polynomial
degree expresses every finite power-mode forcing as an operator image
plus one constant. After correcting the bounded polynomial approximants
by their true means, the native Fredholm package provides uniformly
bounded exact solutions in its complementary source. Passing to a
compact jet limit gives every mean-zero datum. Index zero and the
nonzero constant kernel yield equality of the entire range and the
mean-zero hyperplane, with kernel precisely the constants.

| Main modules | Interfaces |
| --- | --- |
| `SphereProductMaximum` | intrinsic uniform maximum principle, positive-shift coercivity |
| `SphereProductPowerModes`, `SphereProductModeSpace`, `SphereProductModeLifts`, `SphereProductFiniteSolve` | genuine arbitrary-direction finite invariant spaces and their positive-shift solutions |
| `CompactPolynomialKernel`, `SphereProductPolynomialApprox` | bounded polynomial approximation via native peak functions |
| `SphereProductSolvability` | `positiveShiftEquiv`, compact strict order loss, `sphereProduct_fredholm_index_zero` |
| `SphereProductMean`, `SphereProductZeroShiftFinite`, `SphereProductZeroShift` | true surface mean, `zeroShift_range_eq_mean_ker`, `zeroShift_kernel_constants`, `zeroShiftMeanZeroEquiv` |

## Zonal application: weighted angular Schauder and Fredholm

The zonal subspace consists of functions constant on the two latitudes,
equivalently invariant under the actual independent transverse
orthogonal actions O(i+1) × O(j+1), including at the poles.
The actual angular-coordinate space `EvenPeriodic2 m α` (separately
even and 2π-periodic) is continuously linearly isomorphic to this
closed subspace via the genuine homogeneous lift and circle restriction.
The result is not restricted to cosine polynomials. Uniformly bounded
Fejér polynomial approximants converge in every uniform derivative jet;
common compact support gives subsequential ambient jet convergence
with the same big Hölder bound. Passing the actual Hessian expression
to the limit proves operator conjugacy, including the polar axes.

The native operator from order m+2 to order m agrees on the nonpolar
cell with

    k² (∂θ² + i cot θ ∂θ) + ∂y² + j cot y ∂y − ν.

The cotangent terms extend through the poles by the actual removable
division formula on the even functions, without an imposed boundary
condition. The nonzonal compact estimate gives the full angular
Schauder estimate for all domain members and all real shifts.

For positive ν, the operator is a continuous linear isomorphism.
At ν = 0 its kernel is precisely the constants, and its range is
precisely the functions with zero weighted mean for sinⁱ θ sinʲ y on
[0,π]². The restriction to weighted-mean-zero spaces is a continuous
linear isomorphism. It is Fredholm of index zero for every real shift in
Mathlib's genuine Fredholm sense. These are actual proved solvability
statements for the zonal application, not assumed consequences of a
general compact PDE theorem. The two zero-shift ranges use the same normalized mean on invariant
functions, by the exact comparison `zonalLift_surfaceMean`. The
positive-shift inverse uses the convention Δ_M − ν rather than ν − Δ_M.

For angular existence we retain a separate constructive argument:
weighted integration by parts proves the exact kernel theorem. The operator acts triangularly on cosine monomials, so every
polynomial forcing can be solved (with the weighted mean removed when
needed). Genuine Fejér approximations of the forcing have bounded
Hölder norms and uniformly convergent jets, not highest-norm density.
The compact estimate supplies uniform bounds on the normalized
polynomial solutions; sequential compactness gives a genuine
solution. The nonpolar differential equation passes by convergence of
the first two jets, and continuity and the separate reflections and
periods give the equation everywhere.

| Main modules | Interfaces |
| --- | --- |
| `ZonalHolderLift`, `SphereProductZonal`, `SphereProductZonalAction`, `SphereProductZonalRestrict`, `SphereProductZonalOperator` | actual zonal lift at finite regularity, `zonalHolderEquiv`, `zonalLaplace_conjugacy` |
| `AngularFromSphere`, `AngularOperator` | `exists_weightedAngular_schauder_allShifts`, `weightedAngularOperator`, `weightedAngularOperator_apply_of_nonpolar` |
| `AngularMean`, `AngularGreen`, `AngularKernel` | `angularMeanCLM`, `AngularMeanZero`, native weighted energy and kernel identities |
| `CosineOperator`, `PolynomialSolves` | triangular action, exact polynomial solution |
| `FejerProbability`, `FejerModes`, `FejerJets`, `FejerPolynomials` | `fejerPolynomial_mem`, `fejerPolynomial_norm`, `fejerPolynomial_uniform_jets` |
| `AngularCoercivity`, `AngularSolves` | `exists_angular_coercive`, `exists_weightedAngular_solution` |
| `AngularFredholm`, `AngularAllRealFredholm`, `SphereProductAngularMean` | `weightedAngularEquiv_pos`, `weightedAngularEquiv_zero`, `weightedAngular_range_zero`, `weightedAngular_ker_zero_eq`, `weightedAngular_isFredholm_index_zero`, `weightedAngular_isFredholm_index_zero_allShifts`, `zonalLift_surfaceMean` |

The angular expression and eigenvalues are the classical Gegenbauer
case (parameter i/2) and Chebyshev case i=0:
[NIST DLMF Table 18.8.1, rows 4–5](https://dlmf.nist.gov/18.8.T1).
The proof computes the actual monomial action directly. For the
general compact theorem, see Biquard's equation (21.9) above and
his separate range theorem (21.10). Here the full round-product a priori estimate, positive-shift
solvability, all-real Fredholm index, and zero-shift range and kernel
are proved for arbitrary functions; the angular operator is identified
with the actual invariant subspace by the finite-regularity conjugacy.

The implementation reuses Mathlib's actual stereographic projections,
Fréchet derivatives, orthonormal bases, Laplacian, compactness and
Fredholm API, and the already proved Core Fejér mass and tail estimates
in [Core Bott](../../../OperatorTheory/OperatorAlgebras/CStarKTheory/Bott.lean).
The finite-regularity Hölder product, division, and compactness machinery
is described in [HolderSpaces](../../HolderSpaces/README.md).
The existing [SmoothDivision](../../SmoothDivision/README.md) handles
smooth scalar Hadamard division and Whitney even-function factorization;
the present estimates retain finite order and the exact Hölder exponent,
with free transverse variables. This is a classical analysis foundation,
not a new elliptic regularity claim or a proof of a nonlinear problem.

Released under the MIT License.
