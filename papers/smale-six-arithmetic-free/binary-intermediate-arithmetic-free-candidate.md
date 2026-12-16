# Planar six-body finiteness near a binary with an intermediate third mass

**Research proof candidate.** This is a real-analytic route independent
of the finite-place arguments in the resonant-mass draft. It is not a
solution for arbitrary positive masses or a Lean formalization.

The [exceptional binary addendum](exceptional-binary-hessian-addendum.md) removes
the restriction on A,B in the initial theorem below.

## Statement and closest comparison

Fix positive masses A,B with

    A B/(A+B)^2 != 16/75.

There is c0>0 such that for every fixed 0<c<c0, there is eps(c)>0
such that all real positive triples 0<mu_i<eps(c) have finite
physical planar central-configuration fibre for masses
(A,B,c,mu_1,mu_2,mu_3), modulo translations, rotation, and positive
scaling. No ordering, relative comparability, algebraicity, or
non-Archimedean valuation is imposed on the three mu_i. In
particular A=B is allowed. The first two masses and c are fixed
when describing the full three-dimensional real light orthant.

The comparison is not Tomar's generic six-body finiteness or
Liu--Liu's generic fixed-mass results. Xia, *Central configurations
with many small masses*, JDE 91 (1991), 168–179,
https://doi.org/10.1016/0022-0396(91)90137-X, studies hierarchical
small masses; the original accessible publisher record does not
show the theorem pages. Corbera--Cors--Llibre--Moeckel, *Bifurcation
of relative equilibria of the (1+3)-body problem*, introduction p.2,
https://www-users.cse.umn.edu/~rmoeckel/research/Bifurcations1%2B3BP.9.pdf#page=2,
describe Xia's assumption that each additional mass is sufficiently
small relative to the preceding one. The claim here includes
comparable and arbitrarily disparate last-three masses under one
threshold. No priority is assumed. Moczurad--Zgliczyński,
https://arxiv.org/html/2109.09110v1 §§4–6, give the physical cluster
limit and an anisotropic continuation theorem for fixed positive
mass ratios at a nondegenerate limiting solution. Their §7 treats
computer-assisted binary examples with equal light masses. The
new bridge proposed here is finite local complex fibres and a
separate angular resolution in a singular, unequal-scale limit,
rather than requiring a nondegenerate anisotropic configuration
for each interior ratio.

## 1. Anisotropic three-body configurations: complex isolation

Write the anisotropic equations as

    H p_i = sum_{j != i} w_j (p_i-p_j) r_ij^(-3),

where H=diag(a,b) is a real nonsingular Hessian with distinct
eigenvalues, w_i>0, sum w_i=1, and near each real solution
the distance roots are complexified using the analytic branch
equal to its positive real distance at that solution. Centre
the positions using w (automatic since H is invertible).
Suppose first H is positive definite.

On the two-dimensional mass-centred label space with its
positive mass metric, let v_e represent the difference of an
edge's two label coordinates. Then

    L = sum_e w_i w_j s_e v_e v_e^t,     s_e=r_ij^(-3)

is the symmetric force Laplacian. The three rank-one forms
v_e v_e^t span the symmetric forms: two edge vectors are
independent and the third is their sum or difference, so a
symmetric quadratic form tested to zero on all three has
both diagonal values and its mixed value zero. Hence the
s_e are linear coordinates on the symmetric 2x2 matrices.
The Gram matrix G = x x^t+y y^t is uniquely determined
by the three squared distances d_e=v_e^t G v_e, say

    G=sum_e D_e d_e,       d_e^3=s_e^(-2).

None of the real symmetric dual matrices D_e is scalar:
its squared-distance tests are (1,0,0) in some order, whereas
a nonzero scalar matrix would give no zero test.

At a noncollinear solution the independent column vectors
x,y are eigenvectors of L with eigenvalues a,b. Therefore

    tr L=a+b,     det L=ab,     [L,G]=0.

The matrices with these trace/determinant conditions form a
smooth affine complex conic, isomorphic after real linear
coordinates to X^2+Y^2=((a-b)/2)^2. A coordinate s_e on the
trace plane is a nonconstant affine function with real
nonzero gradient, taking value (a+b)/2 at its scalar centre
since the total w is one. Its zero line therefore meets the
conic at finite points, with multiplicity one or two.
No other s_f can vanish at any of these points: two zero
coordinates would make L rank at most one, contrary to
ab!=0.

Consider any local cube-root choices of the d_e on the conic
away from the finite zero set. The scalar commutator equation
(one independent entry) is sum_e [L,D_e] d_e=0. It cannot
hold identically on any connected branch of the finite
root cover. If it did, continue that analytic identity to
a punctured neighbourhood of a point with s_e=0, using
connectedness of the conic minus finitely many points.
A loop about that point multiplies d_e by a nontrivial
third phase (the zero multiplicity of s_e is one or two);
the other terms are single-valued. Subtract the two identities:
[L,D_e] d_e would be identically zero there. This is
impossible because D_e is nonscalar, and that commutator's
linear function of L does not vanish identically on the
nondegenerate conic. The multiple-zero case requires no
special mass assumption; its multiplicity two gives the same
nontrivial monodromy.

Thus the algebraic commutator zero set on the finite cover
is zero-dimensional and finite. For each Gram matrix L,G
so obtained, eigenvectors x,y have uniquely specified
directions and finitely many scales/signs. Even over the
complex numbers their two distinct L-eigenaxes are
nonisotropic because a one-dimensional isotropic line in
a complex bilinear plane is its own orthogonal complement,
incompatible with an independent perpendicular eigenaxis.
Therefore there are finitely many complex noncollinear
solutions with nonzero distances. At a real collinear solution
any complex collinear solution close to it is on the same
H axis (rank one and distinct eigenvalues). That scalar
system has invertible Jacobian at the real solution by the
positive horizontal Hessian a I+2L or b I+2L. The finite
noncollinear set cannot give a local positive-dimensional
component there. Hence every real anisotropic solution is
complex-isolated, even if its *transverse* real Jacobian
is singular. If H is indefinite, a real noncollinear
solution with all w positive is already impossible because
L on the centred space is positive definite, and the
indefinite case is covered locally by the maximum principle
in the preceding arithmetic-free-local-jacobian note.

### Boundary of the weight simplex

With one dominant limiting weight, its position is zero
by the nonsingular H. The other two are separate test
particles in a single-centre anisotropic field. A test
configuration has to lie on one positive axis; the derivative
in the two directions has eigenvalues 3 lambda and eta-lambda,
nonzero for distinct H eigenvalues.

With two limiting positive weights alpha,beta, alpha+beta=1,
the pair is isolated and lies on one positive eigenaxis.
The third body is a test body in its two-centre anisotropic
field. Rescale the gap and axial eigenvalue to one, putting
the two sources at (-beta,0),(alpha,0), and let rho be the
other eigenvalue divided by the axial eigenvalue, so rho!=1.
The axial equation on the real line is strictly monotone
(derivative 1+2 sum w_i/r_i^3); therefore it is locally
complex-isolated on that axis. An off-axis test, or an
off-axis complex branch near an axial test, must satisfy

    R1=r_1^(-3)=rho+(1-rho)x/alpha,
    R2=r_2^(-3)=rho-(1-rho)x/beta,
    R1^(-2/3)-R2^(-2/3)-2x-(beta-alpha)=0.

The first two equalities follow from the horizontal equation
and the vertical equation divided by the nonzero y. At any
real solution where this branch can accumulate, R1,R2 are
positive unit numbers. If the axial solution has
sum w_i/r_i^3 != rho, such an accumulation is already absent.
Otherwise, locally choose the positive branches of their
powers. The third derivative of the last left side is
nonzero at the real point: the two affine slopes are nonzero
and opposite, so the two -80/27 times slope-cubed times
R_i^(-11/3) contributions, with the alternating minus sign,
have the same nonzero sign. Thus the scalar analytic equation
is not identically zero; local solutions in x are isolated,
and then y^2 is fixed by its distance equation. This covers
all weight-boundary comparable-distance cases and needs no
test-body nondegeneracy assertion.

### Using complex isolation in the full system

For a triple cluster of comparable mutual distances let
S=sum mu_i, delta=S^(1/3), w_i=mu_i/S, pbar its weighted
centre and X_i=(p_i-pbar)/delta. The moment estimate and
rescaled difference argument in arithmetic-free-local-jacobian.md
give a bounded noncollision limit of X_i and some limit
w_i>=0 with sum one. In detail they show S/diameter^3 is
bounded, and if its limit were zero the rescaled equation
would give H times all relative positions zero, incompatible
with unit rescaled diameter. Thus switching from diameter to
delta preserves a positive, finite distance scale.

Use the weighted cluster-centre equation, and for the
relative equations subtract the weighted mean of the
external-force terms and divide by delta. The analytic
continuation at delta=0 exists by Taylor expansion, since
the mutual forces are delta times the rescaled ones.
The eliminated centre relation sum w_i X_i=0 can solve
for a label with nonzero limiting w_i. The same label's
relative force row is redundant by weighted cancellation.
On the heavy rotation slice, the central fibre at
(delta,w)=(0,w*) consists locally of an isolated heavy
three-body solution, an isolated regular restricted
equilibrium for pbar, then the now complex-isolated
anisotropic three-body solutions (with the boundary cases
just checked). Hence it is locally isolated as a complex
analytic set. This suffices even in the absence of an
invertible relative Jacobian: choose a small complex ball
on whose boundary there are no central-fibre zeros.
Uniform continuity keeps the boundary zero-free for
nearby parameters; each nearby zero set inside is then
a compact complex analytic subset of affine space and is
finite. (A positive-dimensional compact complex analytic
subset there is impossible by the maximum principle on
coordinate functions.) Thus no positive-dimensional
physical component can pass through a sequence in this
comparable-distance cluster regime. This argument makes
no global assertion about other complex branches.

## 2. The nested distance case at the ratio four

The earlier local Jacobian note handles short-pair/long-cross
triples unless the regular simple eigenvalues are lambda>0
and eta=4 lambda, the outer pair uses lambda, and both
effective inner eigenvalues are 3 lambda. It shows without
any light mass ratio assumption that the short pair's mass
fraction tends to zero, the third light dominates the outer
scale, the outer normalized distance tends to lambda^(-1/3),
and the inner normalized distance to (3 lambda)^(-1/3).
Here we break the surviving inner angular mode, allowing
arbitrary speed of either scale and arbitrary short-pair
mass fraction endpoints.

Let S=rho^3 be total light mass, w=tau^3 the short-pair
fraction and alpha,beta=1-alpha its internal weights.
For analytic calculations regard rho,w,tau,alpha as
independent parameters and set w=tau^3 only on the actual
mass family. Use a heavy rotation slice q, and its locally
analytic restricted equilibrium p*(q) (H is invertible).
In coordinates p=p*(q)+rho times an outer coordinate,
put the third light at z and the short pair at
x+beta tau y, x-alpha tau y. Define the analytic external
potential

    phi(q,rho,X)=[G_q(p*(q)+rho X)-G_q(p*(q))]/rho^2,

with its Taylor value at rho=0. Before using this chart, the dominant
singleton's equation places it at the moving restricted centre up to
O(rho w): its forcing by the short pair is O(S w/rho^2)=O(rho w),
since their gap is comparable to rho, and the restricted field has a
uniformly invertible derivative near p*(q). Hence z=O(w) tends to zero.
Together with the outer relative limit this gives x tending to
lambda^(-1/3) e, as required by the following implicit solve. Here
G_q(p)=|p|^2/2+sum_heavy m_j/|p-q_j|. Put
psi(x)=phi(x)+(1-w)/|x-z| (suppress q,rho,z,w arguments).
At outer scale the full potential is

    F_H(q)+rho^3 G_q(p*(q))
      +rho^5 [W0(q,x,z)+w alpha beta tau^2 J(q,x,z,y)],

where W0=(1-w)phi(z)+w psi(x). The expression is physically
exact when w=tau^3. The pair's averaged external term
and mutual term give the analytic expansion

    J=1/|y| + (1/2) D^2 psi[y^2]
        +tau (beta-alpha) D^3 psi[y^3]/6
        +tau^2 (alpha^3+beta^3) D^4 psi[y^4]/24
        + O(tau^3).

Here derivatives are in x. Taylor's pair weights make
factor alpha beta tau^2 exact; the analytic remainder is
uniform even at alpha=0,1. There are no collisions near
the outer limit, and y is confined near its nonzero
limiting radius, so the distance branches all extend
analytically.

Eliminate q,z,x by the implicit function theorem,
dividing the z-equation by rho^5(1-w) and the x-equation by
rho^5 w, which extend analytically at zero. At
rho=w=tau=0, their triangular derivative blocks are the
heavy slice Hessian, H at z=0, and K0=3 lambda I at the
pair centre x0=lambda^(-1/3) e. There are no assumptions
about derivatives of alpha, the relative rates rho/tau,
or the rate at which alpha might approach equality.
The following expansion of the eliminated potential uses
only analytic envelopes. Insert an independent real
parameter epsilon in place of alpha beta tau^2, and
write v_epsilon=(q,z,x) for the solved variables and
v0 for the baseline epsilon=0. The derivative of the
critical value in epsilon is exactly rho^5 w J(v_epsilon,y).
Integrate in epsilon and divide by rho^5 w epsilon.
This extends analytically and shows the effective energy,
apart from a parameter-only value, is

    J(v0,y) - (alpha beta tau^2/8)
             <B0[y,y],K0^-1 B0[y,y]> + o(tau^2),

uniformly on a fixed small annulus of y. Here
B0=D^3 psi0, and the correction is computed as follows.
At the outer limit only x moves in the derivative
of v_epsilon, with derivative
-K0^-1 D_x J limit; degree-zero J has
D_x J limit=B0[y,y]/2. The term of epsilon/2 from the
integral therefore gives the displayed negative
coefficient. The suppressed dependence on rho,w,tau
in that correction is o(tau^2), including its y
derivatives, by analyticity. No division by an
endpoint relative mass is needed.

Let K be the actual baseline D^2_x psi evaluated at v0,
let lambda0=tr K/2 and A0=K-lambda0 I. The trace
sets radial reference r0=lambda0^(-1/3) tending to
(3lambda)^(-1/3). Write y=r e_theta. In the radial
equation the reference term lambda0 r^2/2+1/r has
second derivative 3lambda0 at r0. Thus the radius can
be eliminated analytically, shifting by O(D), with

    D=||A0||+tau |beta-alpha|+tau^2.

The resulting angular reduced potential differs,
apart from a constant, from the same expansion
at r=r0 by O(D^2). This follows from the zero first
radial derivative of the reference term, and O(D)
first radial derivatives of the perturbation.
Uniformity includes angular derivatives.

There are three competing angular modes before
taking limits. The trace-free quadratic has pure
mode two. The cubic D^3 psi0 is the derivative
of the inverse-distance term because the harmonic
field is linear. Put R0=lambda^(-1/3), measured
along e. Then for y=(X,Y),

    B0[y,y]=R0^-4(-6X^2+3Y^2,6XY),
    D^3 psi0[y^3]=R0^-4(-6X^3+9XY^2),
    D^4 psi0[y^4]=R0^-5(24X^4-72X^2Y^2+9Y^4).

The cubic has nonzero mode three (-15/4 times
R0^-4 r0^3 in cosine convention). If alpha=beta=1/2
the direct quartic's mode four is +35/256,
and the (x)-centre correction is -15/256, in common
units R0^-5 r0^4. Indeed |B0[y,y]|^2=R0^-8(36X^4+9Y^4)
and K0^-1=R0^3 I/3. The net coefficient is 5/64, nonzero.
Changing the sign of e only changes the sign of the
odd harmonic. All these coefficients have exact symbolic
checks in verify-angular-and-binary.py.

Along any putative sequence with nonisolated physical
solutions now divide the nonconstant angular energy by D
and take a subsequence. If tau^2/D has positive limit,
then alpha->1/2 and the limiting mode-four coefficient
is nonzero. Otherwise if tau(beta-alpha)/D has nonzero
limit, mode three is nonzero. Otherwise A0/D has a
nonzero limit and mode two is nonzero. Because the
other displayed terms have different highest modes, the
selected leading angular profile is nonconstant in all
cases. It cannot come from locally constant angular
functions along the sequence. For fixed masses the
radial and all q,z,x variables have already been
eliminated: a locally infinite solution set would give
infinitely many zeros of the one-variable analytic angular
derivative, hence an identically constant local profile.
Uniform expansions on overlapping angular intervals
(or the compact annulus) allow taking the nonconstant
limit on the interval of the selected cluster direction.
This contradicts the existence of the nonisolated
sequence. The proof includes arbitrary rates of rho,tau
and of alpha approaching 0,1 or 1/2.

Consequently, for any fixed heavy triple such that *all*
restricted equilibria around all its normalized heavy
configurations have nonsingular H with distinct eigenvalues,
three infinitesimal lights cannot give infinite positive
physical fibres for arbitrarily small masses. If some
lights are separated into clusters of size one or two,
the earlier invertible cluster Jacobian applies directly.
With a triple cluster either distances are comparable
(section 1 and its boundary cases), or a unique short
pair is present. The latter is covered by the earlier
Jacobian except at the ratio-four case just resolved.
No case imposes a light mass-ratio condition. Compactness
and semialgebraicity then turn exclusion of a sequence
of nonisolated physical points into a common threshold
with finite fibres.

## 3. Nonempty application: the intermediate heavy mass

For fixed A,B>0, let c tend to zero in any sequence of
normalized physical three-body configurations. The two
big masses converge up to rotation to their binary,
with positive gap. The third avoids both primaries:
otherwise its force from one fixed primary would be
unbounded while all other terms in its force row remain
bounded. It therefore converges to one of the five
restricted binary equilibria. A test equilibrium for
the three-heavy configuration is uniformly bounded by
its force equation and cannot approach one of the big
primaries, since the intermediate heavy is separated
from them. Its limit is a point of the binary restricted
field, possibly the same as the intermediate heavy's limit.

With binary scaled gap one and total mass normalized,
the axial restricted Hessian eigenvalues are
1+2S0 and 1-S0 with S0>1 as in section 1 (strict
inequality inside the gap is immediate, and outside it
follows from the barycentric sign calculation). The
two triangular Hessians have trace 3 and determinant
(27/4) A B/(A+B)^2, by summing the two rank-one
direction forms at the equilateral distances. They are
positive and distinct: determinant <=27/16<9/4.
Their eigenvalue ratio is 4 precisely when the determinant
is 36/25, i.e. when A B/(A+B)^2=16/75. The nonresonance
hypothesis thus excludes a ratio-four binary Hessian.
For equal primaries the two triangular eigenvalues are
3/4 and 9/4.

If a test equilibrium stays away from the third heavy,
its Hessian tends to that binary Hessian. If it approaches
the third heavy, subtract the exact binary-field equation
of the third heavy from the test equation. For displacement
d e between test and heavy c this gives

    [average derivative of the binary field] e = (c/d^3)e.

Its limit is a positive eigenvalue lambda of the same
binary Hessian, and its direction is the associated axis;
the derivative remains bounded and nonsingular in the
limiting average, so c/d^3 has neither zero nor infinite
limit. The test Hessian itself tends to H-lambda T(e),
with eigenvalues 3lambda and eta-lambda. These are
nonzero and distinct since the original Hessian is
regular, simple, and does not have positive ratio four.
If a sequence c->0 admitted a singular or repeated
restricted Hessian, one of the preceding subsequences
would contradict it. Thus for all sufficiently small
fixed c, *all* normalized three-heavy configurations
have the restricted Hessian condition used above.

Combining sections 1–3 proves the stated candidate for
a nonempty family of positive real mass vectors, with
no p-adic condition or mutual hierarchy of the final
three masses. A proof assessment should focus on the
complex-isolation/finite-projection bridge and the
uniform angular normal form through alpha=0,1. This is
not a proof of equal-hessian restricted equilibria, the
excluded binary ratio, or the original all-mass problem.
