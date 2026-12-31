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

## Weighted angular Schauder and nonnegative-shift Fredholm theorem

The additional chapter proves the classical solvability theorem on the
actual even-even, separately 2π-periodic bounded Hölder Banach spaces
`EvenPeriodic2 m α`. For arbitrary natural numbers i, j and m, k > 0,
0 < α < 1 and ν ≥ 0, its native continuous linear operator from order
m+2 to order m agrees, on the nonpolar cell, with

    k² (∂θ² + i cot θ ∂θ) + ∂y² + j cot y ∂y − ν.

The cotangent terms are extended through the poles by the actual
removable division formula on the even functions. They are not left
undefined, and no boundary conditions are hidden in the solver. For
positive ν the operator is a continuous linear isomorphism. At ν = 0
its kernel is precisely the constants, and its range is precisely
the functions with zero weighted mean for sinⁱ θ sinʲ y on [0,π]².
The restriction to the weighted-mean-zero spaces is itself a
continuous linear isomorphism. In both cases it is Fredholm of index
zero, in Mathlib's genuine Fredholm sense. The full Schauder estimate
holds on every member of the native domain.

The proof first establishes the exact weighted integration-by-parts
identity. The resulting kernel theorem is unconditional. On cosine
monomials the operator is triangular in total degree, so every
polynomial forcing can be solved (subtracting its weighted mean if
needed). For the compact elliptic estimate, the homogeneous zonal
lifts of these polynomials are smooth on genuine ambient products
away from the zero radial vectors, including every polar axis of the
spheres. Four stereographic charts give uniform Hölder lift bounds;
restriction to genuine pairs of great circles bounds the angular
norm by the ambient norm. The full ambient Hessian calculation gives
the weighted angular operator exactly. A thin annulus around the
product of spheres allows the coefficient errors in the Euclidean
partial Laplacians to be extended with arbitrarily small zeroth
Hölder norm. The order-one cutoff commutators are explicit. The
whole-space Euclidean result above absorbs the order-two errors, and
compact lower-order interpolation removes the cutoff error norm.

For existence the genuine Fejér kernels already present in Core
produce uniformly bounded cosine polynomials whose actual jets
converge uniformly. No density in the highest big-Hölder norm is
asserted. Compactness of the bounded jet balls retains the exact
Hölder bound in a subsequential limit of the normalized polynomial
solutions. Pointwise convergence of the first two jets passes the
ordinary nonpolar equation to the limit; continuity and the two
reflection and period symmetries establish it everywhere. The
resulting genuine solvability and kernel/range descriptions give
the asserted isomorphisms and Fredholm index.

| Main modules | Interfaces |
| --- | --- |
| `AngularDivision`, `AngularOperator` | `weightedAngularOperator`, `weightedAngularOperator_apply_of_nonpolar` |
| `AngularMean`, `AngularGreen`, `AngularKernel` | `angularMeanCLM`, `AngularMeanZero`, native weighted energy and kernel identities |
| `CosineOperator`, `PolynomialSolves` | triangular action, exact polynomial solution |
| `ZonalGeometry` through `ZonalCutoffEquation`, `AngularSchauder` | actual homogeneous lift, ambient equation, and compact Schauder bound |
| `FejerProbability`, `FejerModes`, `FejerJets`, `FejerPolynomials` | `fejerPolynomial_mem`, `fejerPolynomial_norm`, `fejerPolynomial_uniform_jets` |
| `AngularCoercivity`, `AngularSolves` | normalized coercive bound and `exists_weightedAngular_solution` |
| `AngularFredholm`, `AngularEstimateAll` | `weightedAngularEquiv_pos`, `weightedAngularEquiv_zero`, `weightedAngular_range_zero`, `weightedAngular_ker_zero_eq`, `weightedAngular_isFredholm_index_zero`, `exists_weightedAngular_schauder_estimate` |

The classical spherical coefficient and eigenvalue can also be read
from the Gegenbauer differential equation with parameter i/2, or the
Chebyshev case when i = 0: [NIST DLMF Table 18.8.1, rows 4–5](https://dlmf.nist.gov/18.8.T1),
which cites Szegő, *Orthogonal Polynomials*, equations (4.7.5) and
the corresponding special cases. Our proof instead computes the true
monomial action. For the classical freeze/absorb/interpolate method,
see Robert Haslhofer, *PDE II – Schauder estimates*, Theorem 0.1 and
equations (0.17)–(0.21), [pp. 1, 3](https://www.math.toronto.edu/roberth/pde2/schauder_estimates.pdf#page=3).
That is a general local elliptic estimate, not this exact angular
Fredholm statement. For comparison with the general compact-manifold
theorems, see J. L. Kazdan, *Applications of Partial Differential Equations to Problems
in Geometry*, Theorem 2.2(a) ([printed p. 16](https://www2.math.upenn.edu/~kazdan/japan/japan.pdf#page=25))
and Theorem 2.4(b,d) ([printed p. 18](https://www2.math.upenn.edu/~kazdan/japan/japan.pdf#page=27)),
also Corollary 2.5(a)(ii) ([printed p. 19](https://www2.math.upenn.edu/~kazdan/japan/japan.pdf#page=28)).
For smooth-coefficient elliptic operators on compact boundaryless
manifolds these supply the higher-order compact Hölder estimate,
solvability orthogonal to the adjoint kernel, and the Hölder-space
range decomposition.

The angular differential expression is the classical invariant
expression on the product of round spheres of dimensions i+1 and j+1,
with first radius 1/k. Invariance is under O(i+1) × O(j+1) on the
transverse coordinates; when a factor is a circle, O(1) includes the
reflection that enforces evenness. Its angular volume density is
proportional to the stated product of sine powers. The formal
sphere-lift calculation and its uniform bounds apply to cosine
polynomials only. The headline Lean theorem concerns all functions
in the actual even-periodic angular Hölder model; it does not assert
a full-space Hölder isomorphism with functions on manifolds.

The nonnegative shift regime is the natural positive-parameter
resolvent of the nonpositive Laplacian and its unshifted, normalized
Poisson problem. With our sign convention Lν = Δ − νI, the
positive-shift inverse is the negative of the conventional resolvent
(νI − Δ)⁻¹ (the convention used for the Euclidean resolvent above). The negative spectral shifts and their nonconstant eigenspace
kernels are not covered. The direct angular proof establishes both
endpoints of this regime without assuming the general compact theorem.
The implementation reuses Mathlib's native
Chebyshev identity, Fréchet derivatives, orthonormal basis and
Laplacian, compactness tools and Fredholm API, and the already proved
Core Fejér mass and tail estimates in
[`Core/OperatorTheory/OperatorAlgebras/CStarKTheory/Bott.lean`](../../../OperatorTheory/OperatorAlgebras/CStarKTheory/Bott.lean).
The ordinary big-Hölder product, division and compactness machinery
is described in [HolderSpaces](../../HolderSpaces/README.md).
The existing [SmoothDivision](../../SmoothDivision/README.md) handles
smooth scalar Hadamard division and Whitney even-function factorization;
the estimates here retain finite order and the exact Hölder exponent,
with free transverse variables and uniform bounds. They do not
re-prove the smooth-only factorization theorem.
This is a classical analytic foundation; it is not a new elliptic
regularity claim or a proof of a nonlinear geometric problem.

Released under the MIT License.
