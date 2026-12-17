# From angular isolation to the one-primary distinct-site limit

This transfer removes the need to prove angular Hessian
nondegeneracy. It uses the earlier pole exclusions as hypotheses and
does not independently validate their arithmetic or the collision charts.

Let the primary mass and multiplier be one and the satellite masses
be S w_i. Subtract the primary equation from each satellite equation.
In primary-centred coordinates the residual is
```
R_i=q_i-q_i/r_i^3
    -S sum_(j!=i) w_j (q_i-q_j)/r_ij^3
    -S sum_j w_j q_j/r_j^3 .
```
At a distinct, nonzero limiting configuration with S tending to zero
these equations force all limiting radii to be one. Suppose also all
limiting w_i are positive. Use holomorphic polar coordinates near
that point, with bilinear dot products and the distance square roots
chosen at the physical limit. Fix the first angle to eliminate
rotation. The five radial projections at S=0 are r_i-r_i^(-2);
their Jacobian in the radii is 3 times the identity. Solve them
holomorphically in the four relative angles and nearby parameters.

The projection of R_i onto J q_i, with J positive rotation by pi/2,
has an exact factor S, before solving for the radii. At S=0 its
quotient is sum_(j!=i) w_j sin(theta_j-theta_i)(d_ij^(-3)-1).
Multiplication by w_i makes this the derivative of the coorbital
potential in theta_i. Retain only rows i=2,...,5. At the limit
rotation invariance recovers the omitted row; at positive S the
physical solutions are a subset of the selected rows' zero set,
so no redundancy assertion at positive S is needed.

If the limiting physical angular point is complex isolated, choose
a small closed complex ball in the angle chart with no zeros on
its boundary. The nonvanishing persists as parameters vary.
Each nearby zero set inside the ball is then a compact complex
analytic subset of the chart, and therefore finite by the maximum
principle. This excludes a sequence of nonisolated physical
solutions approaching this type of limit, even at a singular
limiting angular Hessian.

For the isolation input, any complex angular curve through the
physical point has constant signed potential: its differential on
the smooth curve is the sum of the stationary rows times the
logarithmic circle-variable differentials. The constant is real
because the curve contains the physical point, not because its
other points need be real. The signed-distance cover has finite
fibres over the circle ratios, so some ratio is nonconstant and
has a projective zero or pole. The previous projective analysis
and common- and mixed-phase exclusions address these poles.
In the mixed reduction the vertex sign change is legitimate for
every edge pattern: multiply the three edge signs first by their
product, giving a pattern of product +1, then write it as the
three pair-products of vertex signs. The global sign multiplies
the alternating energy by +/-1 and does not affect its zero test.
The same vertex change permutes the allowed relative cross signs
rather than dropping any of them.

Subject to independent audit of those inputs, this joins the
distinct-site branch to the earlier coalescence and proper-support
charts. If all those charts hold, a finite subcover of the compact
normalized satellite simplex gives a single positive threshold
for S/m_primary, uniformly in the satellite ratios. This assembly
does not prove any finiteness statement in the interior of the
positive six-body mass simplex.
