# Equal-primary / equal-satellite six-body finiteness candidate

**Candidate.** There is a real epsilon>0 such that the physical planar
central configurations with masses (1,1,1,mu,mu,mu) are finite modulo
orientation-preserving similarity for every 0<mu<epsilon. We do not
estimate epsilon. This lies in the three-equal-mass exceptional set of
[Tomar, Theorem 1.1 and Remark 6.14](https://hexagonmath.org/pdf/2611.00377v1#page=2).
The main new step is to split the rotationally degenerate light
clusters at the center of an equilateral heavy triple. The exact
certificates here do not formalize the analytic reductions.

## Reductions and certificate

Normalize the multiplier to the value of the limiting heavy shape
and fix its oriented rotation in an orthogonal affine slice. The
energy is the Newtonian potential plus multiplier times half the
mass-weighted squared coordinate norm. Translation stationarity
imposes the center of mass condition. Near the limiting heavy shape,
heavy stationarity in the five-dimensional slice and full light
stationarity imply the remaining equation by rotation invariance:
the missing heavy component is orthogonal to the slice, and its
pairing with the actual rotational vector is nonzero unless that
component vanishes. The heavy Hessian in this slice is invertible
for every heavy central configuration, as proved in the quarter
restricted-Hessian addendum (the primary-shape argument there is
not specific to the quarter mass ratio).

The compactness and restricted-limits theorem of
[Moczurad–Zgliczyński, Theorem 8 and Section 4](https://arxiv.org/html/2109.09110v1)
reduces all sequences of such configurations with mu→0 to the
finitely many heavy shapes (one Euler order up to permutations and
reflection, one equilateral shape up to reflection), and clusters
at restricted critical points. Within a cluster, the external
field has bounded derivatives, and its regular restricted Hessian
is available from the certificate below. For equal light masses,
the two- and three-member clusters have all distances comparable
to δ=mu^(1/3). In a two-member cluster the subtraction identity
gives this immediately. In a triple, let r and R denote the
smallest and largest edges. The centered moment equation gives
mu/R³ bounded, using an upper bound O(R²) for the external centered
moment, while the potential term is at least mu/R. If r/R→0,
subtracting the short-pair equations shows mu/r³ is bounded:
the third-body field contributes O(mu/R³) to the difference
quotient. Thus mu/R³→0. The difference of the third-body and
short-pair-average equations, divided by R, then gives H e=0
for a unit limit direction e, contradicting invertibility. With
all distances comparable the same difference quotient shows
mu/R³ is bounded away from zero. The common center approaches the
external restricted root within O(δ²+mu), by the mean equation
and the invertible restricted Hessian. The heavy and singleton
variables shift by O(mu) at noncolliding separated roots,
by their regular equations.

The exact dyadic interval checker verifies the following simultaneously:
- for the Euler heavy shape every restricted critical point has a
  regular, simple Hessian;
- for the equilateral heavy shape this holds at every restricted
  critical point other than the center;
- at every off-center equilateral restricted critical point z,
  the first-order Hessian splitting at the center due to a light
  singleton at z, allowing heavy and central positions to move,
  is nonzero.

The equilateral sites are v_j=(1,0),(-1/2,±sqrt(3)/2),
L=1/sqrt(3), and the center Hessian is h I with h=L+3/2.
The checker proves positive definite Hessian on the center square
[-1/128,1/128]^2 (the center is a known stationary point by symmetry).
Strict convexity excludes any second stationary point in that square.
The leaves, classified as collision / force / regularity and splitting /
center, are (8,1750,188,4) for equilateral primaries, maximum depth 22,
and (12,468,40,0) for collinear primaries, maximum depth 20.
The outer region and collision neighborhoods are analytically excluded
as in the quarter addendum: sites in [-1,1]^2, L>=1/2, pair distances
>1/4, mass sum 3, no roots outside [-4,4]^2 or at distances <1/64
from a site. The center square is the only permitted exception to the
nonzero discriminant check. Its scalar Hessian at the center is also
computed in [The number of planar central configurations of four
bodies, Section 6.9](https://hexagonmath.org/pdf/2611.00378v2#page=38).

At noncentral restricted sites, singletons and pairs are covered by
the regular/simply diagonalizable Hessian argument in the companion
local-Jacobian note. The comparable triple at such a site uses the
complex isolated central-fibre argument of the companion
binary-intermediate manuscript. The same normalized equations apply
when more than one light cluster is present: cross-cluster forces
are O(mu) with bounded derivatives, and after dividing relative
equations by δ the limiting Jacobian remains block diagonal in
light shapes, with regular heavy and center equations. Here a
noncentral triple necessarily uses all three light bodies.

## Two lights at the equilateral center, one elsewhere

Let μ=δ³. For the moment treat μ and the signed half-gap t as
independent parameters; write the pair positions as p±t e_θ and
ignore the mutual pair potential when solving normal equations in
heavy variables q, pair-center p, and singleton z. Its contribution
does not depend on any of these variables. Divide the p and z
stationarity equations by 2μ and μ respectively. They extend
analytically to μ=0,t=0. At that point their derivatives in p,z
are H(0),H(z), invertible; the heavy equations have invertible
slice Hessian and zero p,z blocks. The implicit function theorem
gives an analytic profile in μ,t,θ, even in t. At t=0, the
profile is independent of θ. By the envelope identity its t²
coefficient in the smooth energy is μ times
e_θᵀ H_eff(μ) e_θ, where H_eff is the Hessian of the external
central field at the collapsed pair in the solved q,p,z variables.
Thus at μ=0 the quadratic term is h, constant in angle. After
the same normalization its t⁴ coefficient is constant in angle
at μ=0: the homogeneous polynomial of degree four in the vector
t e_θ is invariant under 120° rotation and reversal. The symmetry
for this coefficient is valid even though a singleton is present:
after division by μ and removal of t-independent terms, the μ=0
problem is the fixed symmetric heavy field and the singleton
decouples. The t⁶ and subsequent coefficients are bounded on a
neighborhood.

Here is the exact first-order derivative of H_eff used by the
interval checker. Terms from the two lights collapsed at the
center are 120° invariant and have zero trace-free contribution.
For the off-center singleton, put
f_j=(z-v_j)/|z-v_j|³ and let u=-K^+ f. Here the heavy inverse on
the slice is
K^+=(P_translation+P_dilation/3+2P_shear/3)/L;
the complementary rotational projector is omitted.
The displacement of the pair center is
p_1=-(sum_j (I-3v_j v_jᵀ)u_j+z/|z|³)/h.
In the Hessian derivative, add the direct singleton Hessian
at 0 and, for each j, the derivative of the primary-dependent
Hessian at s=-v_j in direction p_1-u_j. For a unit s this derivative
is the contraction of
3(δ_ab s_c + δ_ac s_b + δ_bc s_a) − 15 s_a s_b s_c.
The checker evaluates (H_xx−H_yy,H_xy) of this sum and proves
it does not contain zero simultaneously at any allowed z.
The inverse formula is checked symbolically by projecting onto
translation, dilation, rotation and the two-dimensional shear plane.

Now set t=δ r and μ=δ³ and restore the mutual energy μ²/(2t).
Divide the energy minus t-independent terms by δ⁵ (positive δ).
Its zeroth-order radial profile is h r²+1/(2r) with a positive
nondegenerate critical radius. Solve for r analytically. The first
angle-dependent term after radial elimination has order δ³, is
proportional to r_0² e_θᵀ tf(H_eff'(0)) e_θ, and is nonzero.
Indeed lower-order terms through order δ² are angle-independent,
and the first change in radial stationarity caused by the
angle term cannot change its own coefficient. Hence for small
positive δ the reduced angular derivative has isolated zeros.
This rules out a positive-dimensional physical family here.

## Three lights at the equilateral center

Write light coordinates as δ y_i, without imposing a center
condition on the y variables, and eliminate heavy q by the IFT.
After deleting constants and scaling by δ⁵, the leading light
energy is
E_0(y)=h/2 sum_i |y_i|² + sum_{i<j} 1/|y_i-y_j|.
All its critical points are the ordinary equal-mass three-body
central configurations with multiplier h: equilateral and Euler,
with the rotation circle left free. In the full y space the
kernel consists exactly of rotations; the translation directions
have Hessian eigenvalue h. The proof for the centered variables
is the primary Hessian argument already used above.

The order δ term in the light energy is
E_1=k sum_i Re(y_i³), using complex coordinates and k=15/8.
The first heavy displacement term does not affect that coefficient.
More explicitly let G(q,y,δ) be sum of the light external
potentials and write the heavy-profile correction as
−(δ⁶/2) G_q(q_0,y,δ)ᵀ K^+ G_q(q_0,y,δ)+O(δ⁹).
At δ=0 its δ⁶ coefficient is independent of y. Its δ⁷
coefficient depends linearly on the sum of the y_i, so it
vanishes on either limiting rotation orbit. Therefore the
coefficient E_2 on the orbit is the direct degree-four
restricted term alone, invariant under 120° rotation and reversal,
hence constant in the angle. These facts suffice even if E_2
off the orbit depends on the heavy response.

For the equilateral light orbit of circumradius a the
order δ angular coefficient is 3 k a³ cos(3θ), up to choice
of reference orientation. It is nonconstant.

For the Euler light orbit take y=(-R,0,R) rotated through θ,
with R³=5/(4h). E_1 vanishes on the entire orbit. The normal
profile through order δ² is E_2 minus
one half of the quadratic contraction of the E_1 gradient with
the inverse normal Hessian. Besides translation components
whose contraction is angle-independent, the gradient is
k R² (1,-2,1) tensor (cos(3θ),-sin(3θ)) in axial/transverse
coordinates. In these two modes the Hessian eigenvalues are
h+2(3/R³)=29h/5 and h−3/R³=−7h/5. Consequently the coefficient
of cos(6θ) in the order δ² profile is
−(3/2) k² R⁴ (5/(29h)+5/(7h)), which is nonzero.
The invertible normal Hessian makes normal elimination uniform
along the compact limiting orbit. The first nonconstant angular
coefficient makes the analytic angular equation nontrivial for
every sufficiently small positive δ, so its critical points are
isolated. Both three-light center configurations are thus covered.

## Conclusion and replay

There are finitely many limiting heavy shapes, restricted sites
(all regular, isolated, and uniformly away from poles), and
cluster allocations. For every converging sequence as μ→0,
the local procedures give finite physical fibres near its
limiting resolutions, including the circles when the limiting
Hessian is scalar. A sequence of positive-dimensional physical
fibres would admit non-isolated points along a subsequence
which contradict these local descriptions. The fixed-positive-mass
physical space, with the stated normalization and slicing, is
semialgebraic; if every point is isolated its cardinality is
finite. This proves the candidate conditional on the companion
local-fibre arguments and the analytic bridges above.

Run the integer-only `python3 verify-equal-heavy-restricted.py`
and the exact symbolic (SymPy) `python3 verify-equal-heavy-angular.py`.
The checks are not a kernel proof. The earlier
[Moczurad–Zgliczyński, Theorem 11](https://arxiv.org/html/2109.09110v1)
assumes a nondegenerate limiting anisotropic light configuration,
so it cannot be directly applied to the rotational cases here.
No claim is made about global priority, arbitrary masses, or the
magnitude of epsilon.
