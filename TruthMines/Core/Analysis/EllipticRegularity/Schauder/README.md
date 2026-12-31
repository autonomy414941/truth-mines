# Whole-space Euclidean Schauder resolvent

This chapter proves, on the actual bounded big Hölder spaces of
[`HolderSpaces`](../../HolderSpaces/README.md), the classical isomorphism
`(lam I − Δ) : C_b^{m+2,α}(E,F) ≃ C_b^{m,α}(E,F)`.
Here E is any finite-dimensional real inner-product space, F is a real
Banach space, m is a natural number, lam > 0 and 0 < α < 1. The norm
is the canonical maximum of the derivative sup norms and the top
Hölder seminorm. The isomorphism is continuous linear in both directions.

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
| `HeatConvolution`, `HeatEstimates`, `HeatTime` | `heatConvolve`, `iteratedFDeriv_heatConvolve`, `norm_heatJet_succ_le`, `heatConvolve_hasDerivAt_time` |
| `ResolventJet`, `ResolventHolder`, `ResolventEquation` | `heatResolvent`, `resolventJet_two_holderWith`, `heatResolvent_eq` |
| `ResolventCommutation`, [`HolderSpaces.Inclusion`](../../HolderSpaces/Inclusion.lean), `ResolventHigher` | genuine derivative commutation, successive-order inclusion, `resolvent_bounded_data`, `heatResolventHolder` |
| `EuclideanResolvent` | `shiftedLaplaceCLM`, `heatResolventCLM`, both inverse identities, `euclideanSchauderEquiv`, and pointwise formulas for it and its inverse |

The direct bound is `‖R_lam f‖ ≤ schauderBound E lam α * ‖f‖`,
where the finite constant is defined from the actual Gaussian moments
and exponential time moments. All source and target spaces are
`BoundedHolder`, not smooth or finite-dimensional approximations.

## Literature and prior formalizations

The classical Euclidean argument and heat-resolvent representation
are described in A. Lunardi,
[*How to use interpolation in PDE’s* (Helsinki, August 2003), Lecture 2,
Theorem 2.0.5 and equation (2.1), p. 19](https://people.dmi.unipr.it/alessandra.lunardi/LectureNotes/Helsinki2003.pdf#page=19).
The present proof uses the same whole-space resolvent representation and
a direct distance-dependent split for the endpoint Hölder estimate.

Mathlib supplies Euclidean volume, Gaussian integration, its native
Laplacian, iterated Fréchet calculus, Hölder predicates, Bochner dominated
differentiation, and the improper-integral fundamental theorem.
TruthMines already supplies shifted Gaussian integrability and the
bounded Hölder Banach spaces. Neither existing layer provided this
whole-space Schauder inverse. The adjacent weak `H²` and maximum
principle chapters do not establish the bounded Hölder resolvent.

External formalization work includes the Tau Ceti Schauder theory,
in particular its Laplacian and interior Hessian estimates under
`TauCeti/Analysis/PDE/Regularity/Hessian/Schauder` (listed by
[ModernMath](https://modernmath.com/partial-differential-equations/schauder-estimates/))
and the documented
[Tau Ceti variable-coefficient parabolic Cauchy isomorphism](https://github.com/TauCetiProject/TauCeti/blob/cd41bffcb343151b3e58c89392e206b11fe78c1c/TauCeti/Analysis/PDE/Parabolic/Holder/CauchyProblem.lean).
This is an independent MIT implementation on the existing TruthMines
spaces, not a first-formalization claim or a dependency on that library.

Scope: this chapter covers the constant-coefficient whole-space shifted
Laplacian, not the variable-coefficient, boundary, compact-manifold or
weighted radial sphere-product Fredholm theorems. Those require separate
analytic and geometric comparisons.

Released under the MIT License.
