# Equal primaries and arbitrary fixed positive light ratios

**Draft extension.** Let K be any compact subset of the open ratio
simplex {w_i>0, sum w_i=1}. Then there is epsilon(K)>0 such that for every
w in K and 0<mu<epsilon(K), the planar physical central configurations of
(1,1,1,mu w_1,mu w_2,mu w_3) are finite up to orientation-preserving
similarity. This includes each fixed positive ratio, not just equal
satellites. It does not assert a single threshold near the boundary of
the simplex, nor give an effective value.

This note extends the preceding equal-heavy/equal-light addendum. It uses
its checked restricted Hessian certificate, including the first-order
splitting due to an off-center singleton, and the same companion
complex-fibre argument at noncentral sites. Details below replace the
equal-weight uses in the central rotational analysis.

## Scale and compactness

Fix any sequence with mu→0 and w in K and pass to a limit w* in K.
All weights have uniform positive lower bounds on this sequence.
The same comparison proof as in the equal-heavy/equal-light addendum
applies using weighted means. In a triple of maximum diameter R
the centered moment identity bounds mu/R³ above (any fixed pair has
weight product bounded below). If a unique short pair has distance
r=o(R), subtracting its equations gives mu/r³ bounded, since the
third-body difference quotient is O(mu/R³). Then mu/R³→0, while
subtracting the third equation and weighted pair mean, and dividing by
R, gives a unit null vector for the regular restricted Hessian. A
similar difference excludes mu/R³→0 with all distances comparable.
Thus the rescaling by delta=mu^(1/3) has a collision-free finite-size
cluster limit for each cluster of size greater than one. The
weighted center is O(delta²+mu) from its limiting restricted site
by the mean equation and regularity, exactly as before.
At a simple restricted Hessian a pair is isolated, and the
comparable triple is covered by the companion conic argument for
positive weights. The limiting normalized equations and the
local-fibre arguments allow the weights as analytic parameters
near w*. The only new cases are the central clusters below.

## Pair at the equilateral center, singleton at a different site

Let a,b be the pair weights and c the singleton weight. Use the
weighted-center coordinates p+(b/(a+b))t e and
p-(a/(a+b))t e, with e=(cos theta,sin theta), so t is the full
pair gap. Let beta be an independent parameter multiplying all
light weights in the equations for heavy positions, p, and the
singleton z. Remove the singular pair mutual term, which has no
derivatives in these variables. Normalize the p and z equations by
their masses and use the same IFT as before. This gives an
analytic smooth-energy profile in (beta,t,e) near t=0, uniformly
in e and nearby a,b,c. Subtract its value at t=0. The difference
is divisible by beta t²: the coefficient of t vanishes
identically by weighted center cancellation and the envelope
identity, while at beta=0 the original smooth energy is
independent of t. Write this difference as beta t² V(beta,t,e).
The constant term in t is
V(beta,0,e)=ab/[2(a+b)] e^T H_eff(beta)e.

For delta and beta still independent, define the radial profile
r² V(beta,delta r,e)+ab/r, and recover the physical energy divided
by delta^5 by setting beta=delta³ and t=delta r.
At (beta,delta)=(0,0) there is a unique positive stationary radius
r_0, with r_0³=(a+b)/h and positive radial Hessian. Eliminate r
analytically near it. At beta=0, V is the fixed equilateral field
with p eliminated; the singleton is decoupled and all profiles
are invariant under angle rotation by 2 pi/3. This is also valid
at nonzero delta; equivalently, the beta-linear part of the
undivided energy contains the fixed heavy light potentials only,
where stationary p and z are uncoupled and heavy motion does not
contribute to first order. Thus both components of the mode-2
Fourier coefficient of the profiled energy vanish identically
at beta=0. Its beta derivative at (0,0) is the mode-2 coefficient of
r_0² ab/[2(a+b)] e^T H_eff'(0)e by stationarity of the radius.
The center-collapsed pair contributes no trace-free Hessian term
by equilateral symmetry; the singleton contributes c times the
nonzero splitting certified in the preceding addendum.
Hence this Fourier coefficient is beta times a vector tending to a
nonzero value, including when the pair weights vary. It cannot
vanish at the physical values beta=delta³ near the limiting ratio.
This bypasses a comparison between a possibly small unequal-pair
cubic harmonic and the singleton-induced term.

## Three lights at the equilateral center

Use the weighted metric sum_i w_i u_i dot v_i and coordinates delta y_i.
After heavy elimination the scaled energy through the relevant orders
has the same structure as before:
E_0=h/2 sum_i w_i |y_i|² + sum_{i<j} w_i w_j/|y_i-y_j|,
E_1=k sum_i w_i Re(y_i³), k=15/8;
the order-delta² term restricted to a centered rotation orbit
is the direct quartic alone, angle-independent by equilateral
symmetry and homogeneous degree four. For the heavy-motion check,
the order-delta term contributed by the heavy displacement is
constant in y; the next term is linear in the weighted first
moment, which vanishes on the orbit. The same envelope expansion
and normal IFT as before apply because all ordinary positive
three-body central configurations at fixed h are nondegenerate
modulo rotations, including unequal masses. In particular at
any Euler ordering, the two adjacent-difference off-diagonal
entries of the weighted Laplacian are strictly negative, and the
positive-gap eigenvector is at the smaller eigenvalue h. This
also shows the other centered eigenvalue ell is strictly larger.

**Equilateral orbit.** Before centering take the three complex vertices
v_i as the cube roots of unity and put s=sum_i w_i v_i. Then the
weighted complex third moment after centering, before multiplying
by the common radius cubed, is
sum_i w_i(v_i-s)^3=1-3|s|²+2s³.
If it vanished, s³ would be real; on rotating by a cube root of
unity, s would be real, say r. Since s is strictly inside the
triangle, -1/2<r<1. There the expression is
(1-r)²(1+2r)>0, a contradiction. Thus the first-order
mode 3 of the profiled energy is nonzero, locally uniformly
in the ratios.

**Euler orbit.** Take x_i as centered real axial coordinates. With
rotation by theta, E_1 on the orbit is k times
M_3 cos(3 theta), where M_3=sum_i w_i x_i³. If this moment is
nonzero at w*, the first-order mode 3 persists. Otherwise
the order-delta normal gradient is
3k (x_i²)_i tensor (cos(3 theta),-sin(3 theta)).
Its translation projection contributes an angle-independent
quadratic contraction, since both translation eigenvalues
are h. Subtracting the weighted constant leaves g=(x_i²-M_2)_i,
M_2=sum_i w_i x_i². This g is weighted-orthogonal to x by
M_3=0, hence is in the ell eigendirection of the weighted
Laplacian. It is nonzero because three distinct real sites
cannot have identical squares. The corresponding normal
Hessian eigenvalues are h+2 ell>0 and h-ell<0 in axial
and transverse directions. The normal-elimination correction
therefore has mode-6 cosine coefficient
-9 k² ||g||²/4 * [1/(h+2 ell)-1/(h-ell)],
strictly nonzero. The direct quartic has no such mode.
In a sequence with w tending to this root of M_3, use
mode 6, not a dominance bound for the total angular function:
E_1 has no mode 6 at any ratio, and the mode-6 coefficient of
the second-order profiled term is continuous and nonzero at w*.
It follows that the angular profile is nonconstant for all
sufficiently small delta along that sequence. The compact
rotation orbit and analyticity make the angular zero sets
finite in the physical fibres.

## Status

These local arguments exclude a sequence of non-isolated
physical solutions with mu→0 and w in K, by the same
semialgebraic compactness argument as the equal-weight
version. The arithmetic/interval checks are unchanged and
reusable; this extension of the angular reduction is
analytic, not formalized. In particular the proof does not
reach ratios tending to the boundary, where the argument
against a nested short pair is no longer uniform.
The primary comparisons in the preceding addendum continue
to apply: Tomar's generic sufficient condition excludes
every mass vector with three equal masses, and the
nondegenerate-limit continuation theorem in
Moczurad–Zgliczyński does not cover the rotation circles above.
