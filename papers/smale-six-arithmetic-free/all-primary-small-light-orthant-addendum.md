# A small-light orthant for every fixed positive primary triple

**Draft candidate for a restricted regime of Smale's sixth problem.**
For each fixed \(A,B,C>0\) there is an \(\varepsilon(A,B,C)>0\)
such that for every \(0<\mu_1,\mu_2,\mu_3<\varepsilon(A,B,C)\)
the physical planar central configurations with masses
\[
(A,B,C,\mu_1,\mu_2,\mu_3)
\]
are finite up to translation, rotation, and dilation. No assumption
is made on the three light mass ratios or on arithmetic. This is a
pointwise sufficiently-small-mass result, not an effective uniform
threshold, a count, or finiteness for all positive six-body masses.
The analytic small-light charts across this Draft still require
independent review; the certificate below checks the remaining
restricted-site classification, not the full continuation theorem.

## Restricted-site classification

The position-space simple closed analytic curve of degenerate
equilateral restricted sites follows from
[Barros–Leandro (2011)](https://doi.org/10.1137/100789701).
The [discriminant arc addendum](restricted-discriminant-arc-addendum.md)
uses that result with a reproducible dyadic computation to prove that
each labelled positive primary mass vector has at most one degenerate
restricted site. It checks radial transversality and strict mass
ordering, and excludes all kernel-cubic zeros outside the independently
certified symmetric cusp neighbourhood. It also verifies the needed
mass bounds on the retained cubic boxes, so the classification no longer
depends on the intended middle-region FTZ run in Section 7.3. The local
contraction below completes the uniqueness of the cubic site, and
the nonzero reduced quartic there distinguishes cubic from quadratic
reduced force.

The independent audit found that the published FTZ middle-region image
repeats the neighbouring interval. We do not interpret that as a
mathematical counterexample; the replacement above removes the
derivative and connectedness certification from the dependency list.

The existing response-free result covers root order two. The
missing test is to identify **all** order-three sites. In
particular we do not assume that a drawing of the critical curve
or numerical evidence of a pitchfork proves uniqueness of the
order-three primary ratio.

## Two-dimensional certificate for the order-three case

Use an equilateral triangle of side one and the edge basis based
at vertex zero. Its fundamental metric matrix is
\[
G=\begin{pmatrix}1&1/2\\1/2&1\end{pmatrix}.
\]
For test position \(z=(x,y)\), let its affine barycentric
coordinates be \(\xi=(1-x-y,x,y)\), and set
\(v_i=z-P_i,\ g_i=Gv_i,\ R_i=|v_i|^2\).
Define \(M=\sum_i m_i\) and \(W=\sum_i m_i/R_i^{3/2}\).
The restricted force equation at \(z\), expressed in
barycentric coordinates, says
\[
(M-W)\xi_i=m_i(1-R_i^{-3/2}).
\]
In the interior of the triangle, \(0<R_i<1\), so we may
normalize all source masses by the same factor to make
\(M-W=-1\). Thus at that position the **only** primary mass
ratios are represented by
\[
m_i=\frac{\xi_i R_i^{3/2}}{1-R_i^{3/2}},\qquad
q_i=\frac{m_i}{R_i^{5/2}}=\frac{\xi_i}{R_i(1-R_i^{3/2})}.
\]
This reduction trades four mass and position variables for
two position variables. When evaluating a field derivative
the masses at that position are held fixed. Only after
defining that derivative as a function of \(z,m\) do we
substitute the displayed masses and differentiate the composite
map for localization.

In this basis the Hessian of the test potential is
\(H=-G+3\sum_iq_i g_i g_i^{\mathsf T}\). The third derivative
of the potential in direction \(k\) is
\[
T(k)=\sum_i q_i\left(9(g_i\cdot k)(k^{\mathsf T}Gk)
 -15(g_i\cdot k)^3/R_i\right).
\]
At a singular equilibrium, the Hessian has rank one, since its
orthonormal trace is \(2M+W>0\). Both vectors
\((-H_{12},H_{11})\) and \((H_{22},-H_{12})\) belong to
the kernel if \(\det H=0\); at least one is nonzero.
A reduced force root of order at least three requires both
cubics on these vectors to vanish: the third derivative of
the reduced potential agrees with the ambient third derivative
along the kernel at the critical point. This follows from the
chain rule because the gradient and the Hessian applied to
the tangent kernel vector vanish. We use these equations only
as necessary conditions for the certificate.

To bound the search domain, first normalize the total mass to
one. A test site inside the triangle cannot be within \(1/5\)
of a primary of mass at least \(.11\): that source's
acceleration is at least \(11/4\), whereas the centrifugal
force has norm at most one and the other attractions together
are at most \(25/16\). Hence every \(R_i>1/25\).
Also \(|z-P_i|\le1-\xi_i\), so \(\xi_i\le4/5\).
The squared distances are convex on the resulting capped
barycentric simplex, whose vertices are permutations of
\((4/5,1/5,0)\). Evaluation at those vertices gives
\(R_i\le21/25\). This keeps all interval denominators
uniformly separated from zero without relying on the
diagram of the spatial critical locus.

By permutation we may restrict to \(x\le y\le1-x-y\)
in the initial square \([0,1/2]^2\). The accompanying
integer dyadic interval replay rejects boxes outside the
ordered simplex or mass domain, or those excluding a zero
in \(\det H\) or at least one necessary cubic. The computations
use rounded dyadic endpoints for all operations, including
square roots by integer arithmetic. Of 38,872 terminal boxes,
only boxes contained in \([.2149,.2151]^2\) need be retained.
There, interval automatic differentiation of
\[
 (\det H,\ T(-H_{12},H_{11}))
\]
gives, after multiplication by the fixed rational preconditioner
in the replay, a bound strictly below \(.437\) on the maximum
row sum of the absolute error from the identity. The mean
value integral proves injectivity of this two-component map
throughout the retained square, so there is at most one zero.

The earlier exact reflection-axis replay supplies existence:
the horizontal-Hessian event at height
\(.49369872754<y_{\rm axis}<.49369872755\) above the base
has a kernel-direction third derivative zero by reflection,
and its two equal barycentric coordinates are
\((1-2y_{\rm axis}/\sqrt3)/2\) in the retained square.
The pitchfork replay bounds the fourth reduced potential
derivative strictly negative there. Thus the unique candidate
is precisely the already treated symmetric primary ratio
\((1,1,c_P)\), with \(c_P=0.271686396094\ldots\), up to
permutation and scaling. The proof does not rely on the
numerical saddle-node claims elsewhere on the critical curve.

## Assembly of the small-light regime

* For all Euler primary configurations, the Euler restricted-site
  addendum proves regular simple Hessians for all fixed positive
  primary masses.
* At a Lagrange primary configuration with no singular restricted
  site, the regular-simple cluster argument applies, except at
  the three ratios in the global scalar-Hessian classification.
  The separate equal-primary and unequal scalar-site addenda
  handle those exact ratios and verify regularity at their
  other sites.
* At any singular Lagrange mass vector there is just one singular
  site. The preceding classification either identifies it with
  the already resolved exact symmetric pitchfork or makes it
  an ordinary fold covered by the response-free addendum.
  There cannot be a further regular scalar exception at this
  mass vector, since the three scalar ratios have no singular
  restricted site by their exact certificates.

Thus the existing compactness and blow-up classification gives
local isolation along any sequence of positive trailing triples
tending to zero at fixed primary masses, including when internal
light fractions vanish at unrelated rates. Each fixed physical
fibre is semialgebraic in a normalized rotational slice; if
infinite it contains nonisolated points. Choosing such points
along a sequence of counterexamples would contradict the local
isolation charts. This is the pointwise small-light quantifier
stated above, not an argument from generic masses.

## Replay and comparison

Run verify-restricted-cubic-site.py and
verify-symmetric-axis-events.py (the latter also supplies the
exact height and mass ratio used here). The integer interval
certificate does not rerun the cited restricted classification
or prove the earlier analytic blow-up charts in a kernel.

[Xia (1991)](https://doi.org/10.1016/0022-0396(91)90137-X)
is essential historical precedent; [Moeckel's account](https://var.scholarpedia.org/article/Central_configurations)
describes an inductive regime of successively smaller masses.
The candidate here asks for a whole positive three-light
orthant at each fixed heavy triple, not a hierarchy of light
masses. No priority claim is made without comparing the full
original Xia statement.
[Moczurad–Zgliczyński](https://arxiv.org/abs/2109.09110)
give the clustered limiting equations and nondegenerate
continuation; the present draft addresses additional singular
and zero-fraction light limits. This is separate from
[Tomar's generic-mass finiteness result](https://hexagonmath.org/2611.00377v1).
