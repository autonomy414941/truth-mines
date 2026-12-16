# Arithmetic-free local isolation for several three-light cluster regimes

This is a separate, conditional real-variable route, not part of
the resonant draft or a solution for arbitrary light masses. Compare
Moczurad and Zgliczyński, arXiv:2109.09110v1, Theorem 8, Lemmas
9–10, Theorem 11, Conclusion 13 and §§6.1–6.2. Their Theorem 11
lifts a nondegenerate anisotropic solution at fixed positive
normalized light mass ratios. The exclusion below is uniform
along the indicated sequences even if one or two mass ratios
vanish. No claim of publication priority is made.

Let three fixed positive heavy bodies converge, in normalized
physical planar central configurations, to a real three-body
central configuration q*. The heavy slice Jacobian off rotation
is nonsingular: the equilateral case is a sum of strictly convex
functions of squared distances with all first derivatives zero,
and a rigid triangle; in the collinear case the vertical block is
I-L on centred coordinates with position eigenvalue one, and a
second eigenvalue one would force all distances cubed equal.
The horizontal block is I+2L, positive definite. These facts were
also used in the harmonic first-order energy estimates.

For lights converging to the same point p*, call them a cluster.
No light converges to a heavy and p* is a restricted equilibrium,
by the cited compactness/limit results; these can also be obtained
by the direct positive mass-weighted projection cuts. Let P_n(p)
be the residual force field from the position term and all masses
outside the cluster, so that its derivative converges uniformly on a fixed local neighbourhood
to the derivative of the restricted field. On line segments shrinking to p*,
it therefore converges uniformly to the real symmetric restricted Hessian H. It is smooth
over a fixed neighbourhood of p*, even if the other light cluster
collapses elsewhere. Write T(e)=I-3ee^t for unit e, and
g(z)=z/|z|^3, whose derivative is T(e)/|z|^3.
The exact cluster equations are

    P_n(p_i) = sum_{j != i} mu_j g(p_i-p_j).

Assume H nonsingular unless stated otherwise. Coordinate changes
that combine the two positions of a pair into its mass-weighted
centre and its difference are uniformly bounded as relative
masses approach zero. The same centre/difference combination of
rows is exact, uniformly bounded and invertible.

## At most two lights at the restricted equilibrium

For a singleton the limit Jacobian is H. For a pair subtract
the exact two rows; with p_i-p_j=r e this gives

    [integral DP_n along the segment] e = (mu_i+mu_j)/r^3 e.

The coefficient has positive finite limit after subsequence,
because H is invertible, so e approaches an eigenaxis e_+ of
a positive eigenvalue lambda. The limit matrix in centre and
difference variables is diagonal by blocks: H in the centre,
H-lambda T(e_+) in the difference. The latter eigenvalues are
3 lambda and eta-lambda (eta is the other eigenvalue of H).
Thus this pair is nonsingular when H has simple spectrum,
without any lower bound on either light mass fraction.

## Three lights: control of the external scale

Let S=sum mu_i, R=max r_ij, pbar be the light centre. Sum the
exact scalar products with mu_i(p_i-pbar). Internal gravity
gives sum_{i<j}mu_i mu_j/r_ij. The left side is bounded in
absolute value by a uniform derivative bound C times
sum_i mu_i |p_i-pbar|^2. The latter is
S^-1 sum_{i<j}mu_i mu_j r_ij^2. Cancelling the positive common
pair-mass sum yields S/R^3<=C, without assuming comparable
light masses or distances.

If all distances are comparable to R, subtract the weighted
cluster mean from the force equations and rescale positions by
R. Along a subsequence write X_i for the limit positions and
w_i for the limiting nonnegative mass fractions (sum one),
lambda for lim S/R^3. Then

    H X_i = lambda sum_{j != i} w_j g(X_i-X_j).

Distinct limit positions exist by the distance comparability.
Nonsingular H and unit limiting diameter imply lambda>0.
All original normalized derivative weights mu_j/r_ij^3 are
bounded and converge along this subsequence. Thus the limit
Jacobian of the real configurations is the Jacobian of the
displayed system with force weights lambda*w_j, even when
some w_j=0.

If there is a much shorter pair, there is only one by the
triangle inequality. Write its mass sum m, centre c, difference
d, short distance r=o(R), and let the third mass be mu_3.
Take the pair centre row and subtract the third row. The exact
right side is S times the pair-weighted average of g(p_i-p_3).
The left side is P_n(c)-P_n(p_3)+O(r^2) by smoothness.
After division by R the two sides give H e=lambda e with e
the outer direction, lambda=lim S/R^3>0 and |c-p_3|/R->1.
Now subtract the inner pair's rows, absorbing the third body
into its external field. At this scale its derivative tends to

    H_eff=H-theta lambda T(e),   theta=lim mu_3/S.

The coefficient nu=m/r^3 is bounded from the exact
difference equation. Since r/R->0 and S/R^3->lambda>0,
m/S = nu (r/R)^3 /(S/R^3) ->0. Thus theta=1.
If eta is the other eigenvalue of H, H_eff has eigenvalues
3 lambda and eta-lambda. If eta!=lambda, it is invertible,
and nu tends to a positive eigenvalue of H_eff with inner
axis f. If eta!=4 lambda as well, the two eigenvalues of
H_eff are distinct. The limiting pair centre and difference
Jacobian blocks are then H_eff and H_eff-nu T(f).
Both are invertible. Cross derivatives between those blocks
vanish because their external derivatives coincide up to o(1)
(the contribution from body 3 varies by O(r/R) after the
bounded factor mu_3/R^3). Centre cancels the mutual force
exactly, and the mutual force in difference variables
depends only on d. The third row's derivatives towards the
pair are O(m/R^3)->0; its own diagonal is H. Thus the full
cluster block is triangular up to the two stated diagonal
blocks. This excludes nested-distance triple degeneracy for
simple-spectrum regular H with no positive eigenvalue ratio
4 or 1/4. No relative light mass lower bounds were used.

## Comparable-distance triple: cases decided here

* If H is indefinite, choose axes lambda_+>0>lambda_-.
  Apply the maximum principle to the negative-axis equation
  in the rescaled limit. A positive maximum has nonnegative
  right side and negative left side, impossible; likewise a
  negative minimum. This uses only w_j>=0, so zero fractions
  do not present exceptions. Hence the entire limit is on
  the positive axis. The derivative splits into lambda_+ I+2L
  and lambda_- I-L, where L is the directed weighted
  nonnegative graph Laplacian with off-diagonal entries
  -lambda w_j/r_ij^3, diagonal row sum. Both operators are
  strictly diagonally dominant after multiplying the second
  by -1. Thus all indefinite H triple clusters are covered
  (including the nested regime above). If H is negative
  definite the limiting moment identity already excludes
  the comparable regime; the nested and pair spectra
  exclude the others.
* If precisely one limiting fraction is positive, its
  limit position is zero because the equations in its row
  have zero gravitational weights. It supplies diagonal
  H, and each other body's row is a single-source
  anisotropic restricted equilibrium H X=lambda g(X).
  It is on a positive eigenaxis, with derivative
  H-lambda T(e)/|X|^3 and the same nonzero eigenvalues
  3 lambda_e and eta-lambda_e as in the two-body check.
  The resulting block is triangular because both test
  masses are zero. Thus this weight boundary is regular
  for simple-spectrum H.
* If precisely two fractions alpha,beta=1-alpha are
  positive, their two-body block is regular as before;
  the third row decouples as a restricted test problem.
  When their pair uses the larger positive eigenvalue,
  normalize the gap to one and that eigenvalue to one.
  The two positions are (-beta,0),(alpha,0), and the
  transverse eigenvalue ratio is rho<1. For an on-axis
  test point the diagonal entries are 1+2S0 and rho-S0,
  with S0=alpha/r1^3+beta/r2^3>1. Between the two sources
  both distances are <1. Outside, S0>1 follows from
  x(S0-1)=alpha beta(r2^-3-r1^-3), whose right-hand
  side has the sign of exterior x. For an off-axis test
  point, the vertical force gives S0=rho. Its Hessian
  is diag(1-rho,0) plus 3 sum_j w_j r_j^-5 v_j v_j^t,
  where v_j is the vector to the source. The source
  vectors span the plane off-axis, so it is positive
  definite. The pair-larger-eigenvalue weight boundary
  is therefore also regular.

The unresolved comparable-distance regimes are the positive
definite H case with all three normalised weights positive,
and the two-positive boundary where their pair chooses the
smaller eigenvalue. Degenerate/repeated restricted Hessians
and positive ratio 4 in the nested analysis also require
separate checks; the statement does not assert that these
degeneracies persist at actual nonzero masses.

## Why this is enough for local exclusion of positive-dimensional fibres

Use a fixed local rotation slice in heavy coordinates, and
project the heavy residual to it with the heavy mass metric.
All light equations are retained. The heavy block tends to
the nonsingular heavy reduced Jacobian. Its derivatives
with respect to light variables vanish with light masses
(the heavy-light distances are bounded below); any
centre/difference transformations above are uniformly
bounded. Different clusters do not collide, so off-cluster
light derivatives likewise vanish. Every proved cluster
limit is therefore a nonsingular diagonal block of an
otherwise block-triangular full limit (heavy columns in
the light rows need not vanish). Hence all sufficiently
late original configurations are isolated in their local
rotation slice. This is enough to preclude any sequence
of points on positive-dimensional physical fibres in those
regimes. It is not a global count and makes no claim that
all restricted equilibria for a given heavy triple meet
the Hessian hypotheses.

The remaining positive-definite isotropic/anisotropic
comparably sized triangle problem is precisely where a
better analysis could remove reliance on the arithmetic
pole regime. The present proof supplies no such removal
for general resonant six-body fibres.
