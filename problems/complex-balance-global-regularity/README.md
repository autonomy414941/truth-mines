# Classical regularity of complex-balanced reaction–diffusion systems

Status: open

On a smooth bounded domain, for smooth compatible strictly positive data and positive species-dependent constant diffusion coefficients with no flux, do deterministic complex-balanced mass-action systems always have a global classical solution? The dimension and the finite reaction orders are unrestricted.

* Source checks. [Agresti, Kniely and Tang](https://arxiv.org/abs/2608.13332) identify global classical existence as open and obtain a result under transport noise. [The December boundary barrier](https://hexagonmath.org/abs/2612.01565v1) concerns convergence of conservative renormalized solutions. [OpenAI family 149](https://github.com/openai/math/blob/main/CONTENTS.md) treats the spatially homogeneous problem. None supplies the deterministic a priori estimate in question.
* Plan (argument to test). Adapt the auxiliary-polynomial and weighted Gram estimates of Alpöge–Anonymous–Claude to construct high-moment Lyapunov densities compatible with arbitrary unequal diffusion, or establish which properties prevent such a construction. Compare against entropy estimates and intermediate sums. Target a dimension- and degree-independent resolution or a substantial class for which no continuation estimate is known.

## Local polynomial obstruction (argument)

For the quartic detailed-balanced equation with reaction vector −(1,1,−1,−1) times ((x₁x₂)²−(x₃x₄)²), sufficiently separated positive diagonal diffusivities D rule out any coercive degree ≥2 local polynomial density satisfying both pointwise reaction growth at most linear in the density and nonnegative diffusion dissipation. This holds even for a nonzero nonnegative C² homogeneous leading part on the open cone of any real degree p≥2. The threshold is independent of p. Proof in log. The issue is that positivity of the symmetrized D-Hessian product forces an almost diagonal Hessian. Along the equilibrium manifold even that small freedom cannot balance the derivatives of a high power. This says nothing against solutions themselves. Looking for a nonlocal or scale-dependent way around the obstruction.

## Direction change (unverified argument)

Attempt a counterexample on a Neumann interval. Prescribe a positive profile blowing up like a small inverse power of the remaining time. Express its total and diffusivity-weighted total as compatible derivatives of a common potential. Realize the required reaction field along that profile by finitely many homogeneous detailed-balanced polynomial exchanges. Normalize by the blowing-up factor, then use an auxiliary-polynomial cone to get a uniform bound on the degrees needed for the nonnegative multipliers. This is essential because the homogeneity of the reaction is linked to the blowup exponent. Working on exact realization and Lean checks.

## Progress on exact realization (Lean, local checks in progress)

The construction now has a proof of the general synthesis criterion. Given uniform nonnegative polynomial certificates for bounds on the normalized profiles, the net transfer and individual motions, one obtains a finite detailed-balanced system at every sufficiently large homogeneous order. The coefficient functions may vary with the inverse blowup exponent, but the expression trees are fixed. The signed transfer construction uses certified geometric approximation and costs at most 6/M per unit. The totals satisfy the formal derivative identity and the proposed two driving profiles provide net transfer at least 1/2 in the extended cone. Remaining work includes the auxiliary profiles, the specialization to an actual classical solution and the endpoint argument.

## Positive singular trajectory (Lean, local checks)

All eight auxiliary-coordinate tests and the two residual profiles now check. The finite network theorem gives 14 species with a common homogeneous order, a positive detailed-balance point, and the prescribed vector field. Chose [−π,π] for an interior singularity. For the lifted trajectory Lean checks smoothness, strict positivity, initial compatibility, both zero-flux conditions, the classical PDE, and divergence of one coordinate to +∞ at the origin as time tends up to 1/16. Next check classical uniqueness to exclude any other classical solution with the same initial functions, then audit and review.
