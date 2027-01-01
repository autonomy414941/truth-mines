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

Scope: this chapter covers the constant-coefficient whole-space shifted
Laplacian, not the variable-coefficient, boundary, compact-manifold or
weighted radial sphere-product Fredholm theorems. Uniqueness is proved
in the indicated bounded Hölder target space, not a separate regularity
theorem for every bounded classical or distributional solution. Those
stronger statements require separate comparisons.

Released under the MIT License.
