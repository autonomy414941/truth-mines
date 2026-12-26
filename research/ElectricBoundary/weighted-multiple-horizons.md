# Weighted sections, the outer spectral term and the vanishing of the periods

w-8c2f. Proposed paper proof. This uses linear-dilaton-current.md,
weighted-electric.md and electric-boundary-compact.md in that order.
The current is not the direct test refuted in linear-dilaton-current.md
§5. This note supplies the exhaustion and geometry. I distinguish the
following claim from the unrestricted multiple-horizon conjecture.

**Claim.** In the smooth I⁺-regular one-ended stationary vacuum setting
of connected-horizon.tex, allow a finite positive number of future
horizon components. On every rotating component of **positive** mean
surface gravity suppose

    ∫ (e_H)_+² dA ≤ 4π,                                                        (1)

where the scalar e_H is given on the original horizon cut by
weighted-electric.md (7)–(8). Then every individual period of Θ₀
vanishes. In particular no assumption (1) is needed if *each rotating
component has zero mean gravity*, with arbitrary nonrotating companions.
The proof allows either sign of each Komar mass, and uses neither
a global second symmetry nor orthogonal nontrapping. Together with
the separate vanishing-period argument this gives a single Kerr
exterior in that class. A general proof of (1) for positive-mean
rotating components is missing.

## 1. Normalizations and inputs

Use mass one. For the original product, regularity, topology, f<1,
and end conventions use connected-horizon.tex §§2–3 and §13. For the
local collars use komar-support.md §1 with mixed-collars-correction.md
§1 and the abstract two-sided tube construction for #999 described
in rotating-throat-revised.md §3. In particular a rotating component
has a collar with K=T−Y Killing, Y periodic Killing commuting with K,
and constant surface gravity κ≥0 for K. This local input, including
the meaning of the comparison of mean surface gravities, is external
to the graph argument. On nonrotating components K=T and no other
field is required. In the unconditional subcase with all rotating
components mean-degenerate only #999 is needed for a rotating collar.
For the vacuum near-horizon classification use Chruściel arXiv:2305.07329,
Theorem 3.2 and the intrinsic classification cited there.

Write m=√(2R), u=(1−f)⁻¹, z=uψ, R=2u/(1+z²), c=Rz, ℓ=−log m.
Letters for these functions and the metric G match weighted-electric.md.
Use r for a radius at infinity and L for its cutoff, reserving the
tensor L of that note for the final equality argument. The graph
equation used here is zero mean curvature in

    Ĝ=m^(−2/3)G,         G=g/u−(u+1)α².

The induced metric for the spinor argument will instead be h̄=h/m²
where h is induced by G.

The cones of G are wider than the original cones, since the rank-one
coefficient C=(1−(1−f)²)/f=2−f is positive. There is a stationary
temporal coordinate τ with the following specified end gauges. Here
is a way of avoiding a global causality assertion for an unbounded
lapse at infinity. Use the subcritical comparison metrics of
stationary-penrose.md §§1–5 and the stationary temporal coordinates
there. On any fixed compact spatial range, including all inner collars
up to the horizons, their C_λ=(1−P(λf,λψ))/f is strictly larger than
2−f for λ sufficiently close to one. Indeed at λ=1 this follows for
f>0 from P≤(1−f)⁴ and for f<0 from the negative side profile strictly
above (1−f)². At f=0 the limiting coefficient is 4+8ψ²/3. The sign of
the cones follows also by the inverse formula for stationary temporal
covectors. Choose a large fixed outer sphere first. Normalize such a
coordinate against the desired outer time at one point on the sphere.
The difference is uniformly bounded there because the coordinate is
temporal for G on the sphere and there are bounded-time G-timelike
arcs both ways on its cylinder. Clip it between the desired time plus
and minus a positive function, initially larger than this bound and
then decreasing to zero with |r b'(r)| small. The bounds stay temporal
by the end estimates below. This needs only a fixed finite outer range,
so λ can be chosen to cover that range. Likewise clip near each inner
end using |b'|≤c/s or c/s² respectively, with c small and the end
coordinates below. Those integrals diverge. Stationary smoothing at the
compact transitions is legitimate by convexity and the strict timelike
margin, by mollification on the spatial quotient with a partition of
unity. The result agrees with the desired end times. For the compact
middle one has two-way timelike access to the fixed outer cylinder
using original timelike paths. Finitely many tubes give a common
slightly larger compact range for the paths from any fixed compact
middle set. This uses no primitive for Θ₀.

## 2. End geometries

On the rest end use the radial connection gauge of connected-horizon.tex,
and choose the spatial translation killing the mass dipole. For a fixed
0<ν<1, decreased as necessary, the expansions we use are

    g=−f(dτ+ϑ)²+γ/f,      γ=δ+O_*(r^(−1−ν)),
    f=1−2/r+2/r²+O_*(r^(−2−ν)),        ψ=2 J·ω/r²+O_*(r^(−2−ν)),
    ϑ_r=0,       ϑ_A=r⁻¹ Θ_A(ω)+O_*(r^(−1−ν)),                               (2)

where ω is unit direction, A angular, and Θ is dual to a rotation of
the round sphere. To get the additional term beyond §2 there, use
Δ_γ f=f⁻¹(|df|²−|dψ|²). The Euclidean right side becomes
4/r⁴+O_*(r^(−4−ν)) after moving the metric errors, and Δ(2/r²)=4/r⁴.
The Newton expansion through the dipole gives the asserted formula
after translation. The curl formula and the dipole of ψ give Θ by
radial integration. In particular the leading angular divergence
vanishes. Now with t=u−1 one has

    G=−t(dτ+ϑ)²+γ/t,     t=(r−1)/2+O_*(r^−ν),
    m²=2(r+1)+O_*(r^−ν),       tm²=r²(1+O_*(r^(−1−ν))).

At a nondegenerate component take stationary ingoing Gaussian null
coordinates (v,λ,y) for K, K=∂v, Y tangent to the cuts. The horizon
has λ=0, the exterior λ>0. Set λ=κs²/2 and v=τ+log(s)/κ.
The resulting G in corotating coordinates has

    G_ττ=−κ²s²+O(s⁴),   G_τs=O(s³),   G_τA=O(s²),
    G_ss=1+O(s²),       G_sA=O(s),     G_AB=q_AB+O(s²),                        (3)

if native G-Gaussian coordinates are used. Indeed K remains Killing
with the same κ and null direction. Its dual on the horizon scales
by 1/u, the derivative of its squared norm by the same factor since
g(T,K)=0 there. The area form of q agrees with the original one
by the determinant formula. The new Gaussian construction commutes
with the rotations. One has m=m_H(y)+O(s²). The coordinate vector
for τ at fixed corotating coordinates is K, while T=K+Y. The graph
will be written along T, accounting for this angular shift.

At a degenerate component use the original ingoing gauge
λ=Γ(y)s as in the near-horizon limit. In regular coordinates after
v=τ−1/(c₀² s), φ=ϕ−(k₀/c₀²)log s, the leading metric of G is

    Γ₁[−c₀²(s dτ)²+c₀^(−2)(ds/s)²]+q_yy dy²+q_ϕϕ(dϕ+k₀s dτ)²,               (4)

with error O(s) in that coframe and regular sphere frames, retaining
its order under all angular and s∂s derivatives. Here c₀>0 and k₀ are
constants, unrelated to c above. In the original limit the horizon
data have this form before the rank-one change. Under the dilation,
K shrinks to zero and T limits to Y. For Y≠0 it is an axial field of
the near-horizon section. Thus the base metric and meridian entry
are multiplied by 1/u_H and the axial entry by u_H, by the rank-one
formula. For Y=0 the leading metric is unchanged, including when
there is no actual rotation in the open collar. In that case the
logarithmic angular change rotates the remainder, with precisely
the indicated derivative control. One has m=m_H+O(s), with m_H
invariant under the leading rotation. This proves (4). Use the end
times τ of (2)–(4) in §1. In (3)–(4) the projected normal of T
to each stationary cut s=constant, τ=constant is future timelike
of magnitude comparable to s. For (4) use the timelike reference
field K−k₀s∂ϕ there. All leading formulas are uniform at the poles
in smooth angular coordinates.


## 3. Compact graphs

Take r=L, s=ε at every inner end, and zero height at every cut. For a
T-graph τ=w define D=√|det G|, F(p)=√(−G⁻¹(dτ−p,dτ−p)) on the
temporal sheet and

    A(p)=−(D/m) F_p(p),        div A(dw)=(1−λ₁) div A(0),    0≤λ₁≤1.           (5)

The divergence is in coordinate densities. The negative Hessian of F
in spatial p is positive definite by reverse Cauchy, since two
proportional covectors with T component one coincide. This is the
volume integrand for Ĝ. Thus (5) is a prescribed-mean-curvature
equation in Ĝ with smooth stationary source, zero for λ₁=1. Its
Dirichlet linearization is invertible on each compact spacelike
solution.

Here are the boundary and height estimates needed to continue from
w=0. They adapt the compact Dirichlet proof of rotating-throat-revised.md
and nonrotating-finite-cuts.md to the weight and to the nonflat outer
end of G.

**Energy and coarse heights.** On the exterior r≥r₀,

    A(p)=(√det γ) √t/m · (ϑ+p)^♯_γ / √(1−t²|ϑ+p|²_γ).

Thus |dw|≤C/r, the coercivity is uniform from below in Cartesian
coordinates and A(0)=O(r⁻²). Put E=∫_{r≥r₀}|dw|² in Euclidean
coordinates. At r=r₀ the mean absolute height is at most C√E by
radial integration from the zero outer value, and oscillation is
bounded. The height on the fixed middle region is at most C(1+√E)
by integrating d(τ−w) on the two-way access paths. Increase L and
decrease ε first to include all these paths.

At a rotating end an angular flux from the difference T−K=Y is
independent of the angle on radial probes, so has zero divergence.
More explicitly, in stationary coordinates with T as time vector,
dτ is the same, meridional inverse entries and g^{iτ} for meridional
i are unchanged, and the additional angular entry is proportional to
Y with invariant coefficient. This assertion is needed only for
radial probes and at zero. Thus both the divergence estimates and
the boundary tilts can be computed in (3)–(4).

On the nondegenerate ends the barriers below already bound the height
in terms of the fixed height at s₀ for any fixed solution bounds.
For the coarse estimate before the energy bound use the extremum
over the rotation angle. Along each fixed meridian point the upper
and lower angular extrema are locally Lipschitz functions of s. At
an extremum Yw=0. Since K is timelike for small positive s, the
graph condition then bounds |w_s| by C/s. In fact d(τ−w)(K)=1
there and K has norm of order s, with bounded boost relative to the
time normal and ∂s bounded in the corresponding frame. Use the same
estimate directly when Y=0. This costs at most C|log s| in height.

On a degenerate end use the upper and lower profiles
±[C(1+√E)+B log(s₀/s)]. For a radial test w with bounded derivatives
s w' and (s∂s)²w, one has

    div A(dw)=div A(0)+a(y) ∂s(s³w')+O_B(s²),      a(y)>0,    div A(0)=O(s).

Indeed in (4) the inverse entries G^{ss}, G^{sA}, G^{sτ} are
s²(a₀+O(s)), O(s²), O(s) respectively. The inverse angular-time
entry has leading order s⁻¹ times a rotation with invariant coefficient
in corotating coordinates. Also F(dw)/F(0)=1+O_B(s²). The factors
D and m have smooth positive limits with controlled errors. The
angular leading flux has zero divergence. Thus a large fixed B and
then small s₀ give strict comparison on this end, and the coarse
height bound costs the same logarithm. For (3), div A(0)=O(s²)
by the corresponding inverse entries and D of order s.

Multiplication of (5) by w gives

    c E ≤ ∫ (A(dw)−A(0))·dw = −λ₁ ∫ A(0)·dw.

The end at infinity costs C√E. Integrate by parts on the rest with
zero inner boundary data. The fixed interface terms and the compact
middle cost C(1+√E), as do the inner ends by the integrable logarithms
and the stated bounds on div A(0). Thus E is bounded independently of
both cutoffs. All comparisons are on the given spacelike sheet and
follow by the interior extremum test or the monotonicity in p.

**The outer barrier.** Write M for a fixed bound for |w| at r₀,
enlarged to be ≥1. For L sufficiently large use the profiles

    ± 2M [(r₀/r)^d − (r₀/L)^d],        d=δ₀/(2M),

where δ₀ is small and fixed. For the upper profile put
β=δ₀(r₀/r)^d=−rw'. The leading divergence is
−(1−d)β/(2r²). Errors, including the source, are bounded by
C[r⁻³+(β²+r⁻¹)β/r²] by the displayed flux and the radial gauge.
Choose δ₀ small and r₀ large before using its height bound M, since
1/(rβ)≤1/(r₀δ₀). The opposite profile has opposite strict sign.
Both are spacelike and comparison gives |Lw_r|≤δ₀(r₀/L)^d at L.
The T lapse divided by m there is at most 1/2+o(1), uniformly as
L→∞, by (2) and the formula n=1/F(dw). Here and below choose the
access paths for the final fixed radii.

**Inner barriers.** In the following formulas M₀ bounds the actual
height at s=s₀ with the energy already bounded. In (4) use

    w₊=B_ε[1−(ε/s)³]−B log(s/ε),        B_ε=2(M₀+1+B log(s₀/ε)).

The leading divergence correction is
−a(3B_ε ε³/s²+2Bs). The same inverse calculation as above gives
error O(s²(1+B+B_ε(ε/s)³)³) including scaled derivatives inside the
flux calculation. To see the orders, put b=1+B+B_ε(ε/s)³. The
relative denominator error is O(s² b²), the radial flux error
O(s³ b+s⁴ b³), angular error O(s² b²) and each scaled derivative
has the same bound. Compare the divergence error to s b using
s(B_ε(ε/s)³)²≤ε B_ε². Choose B large, s₀ small, then ε small.
In (3) use

    P₀=A₀(ε/s)²−B s²,        κs w₊'=P₀/√(1+P₀²),       w₊(ε)=0.

The leading radial flux is s κ √det(q) P₀/m_H. Its derivative
is −κ √det(q) (A₀(ε/s)²+3Bs²)/m_H. The error in divergence is
O(s²) for bounded P₀ and s P₀', by (3), with the additional angular
shift dropped as above. On A₀(ε/s)²≤1 first take B large and s₀
small with Bs₀²≤1. Then choose A₀ large enough to dominate M₀
at s₀ for small ε, using the logarithmic height gain on
ε≤s≤ε√(A₀/2). On A₀(ε/s)²≥1 one has s≤√A₀ ε, so the O_{A₀}(s²)
errors are absorbed by shrinking ε. Both profiles and their negatives
are strict barriers on their respective ends. They give n≤Cε and
uniformly bounded boost at each cut relative to the τ-normal. For (4)
the boost even tends to zero in rapidity, with error O(ε |log ε|).
On (3) the resulting height bound on the entire end is independent
of ε, since the integral for w₊ is bounded for fixed A₀.

**Closedness on a fixed truncation.** Use the compact Dirichlet
argument of rotating-throat-revised.md, subsections 'Angle bound for
both equations' and 'Fixed domains and ellipticity up to the cuts',
with the single metric Ĝ. For clarity, in a compact slab let V₀ be
the unit τ-normal, v the boost of the graph normal against V₀ and
η=arcosh v where v>2. For each small b>0 the Codazzi and normal
variation formulas give, with second form k̂ and intrinsic derivatives,

    Δv ≥ (1−b)|k̂|²v−C_b v³,      |∇η|≤max |k̂_i|+Cv,       |Δτ|≤Cv².

See also Radu arXiv:2610.09729 (B.8)–(B.10). The prescribed trace
and its ambient first derivatives are bounded on fixed cuts.
Cauchy on the other two eigenvalues gives
|k̂|²≥(3/2−b) max |k̂_i|²−C_b. Consequently
Δη≥c|∇η|²−Cv². Add a constant to τ to make it positive on the
fixed slab. A maximum of η+μ log τ at v>2 in the interior would
give 0≥(cμ²−μ)|∇τ|²/τ²−C(1+μ)v², impossible for large μ since
|∇τ|²≥c'v². The boundary tilts now suffice. This controls the
normal in regular timelike graph coordinates, without assuming a
positive lower bound for n in advance.

The limit of a sequence along (5) is therefore locally a smooth
spacelike graph over a timelike transversal, also at the prescribed
faces. Use timelike fields tangent to the cylinders there. Each
short vertical meets a graph at most once by temporality of τ−w.
The uniform slope bounds and continuation inside a slightly larger
chart give fixed disks or half-disks as in the cited compact argument.
In those charts the local equation is uniformly elliptic with
smooth coefficients on a fixed compact spacelike range. Tangential
difference quotients at a face, the normal flux recovery and Schauder
estimates as there give smooth subsequential convergence. A connected
Hausdorff limit is obtained by compactness. Its Ĝ lapse is nonnegative
and positive on the cuts by the timelike normal-plane projections.
The Jacobi equation for the stationary prescribed mean curvature is
linear homogeneous with bounded smooth zeroth order coefficient on
the limit. The tangential variation cancels that of the source.
Harnack gives a positive lapse. Thus stationary projection is locally
invertible and is one-to-one and onto, since a missing preimage is
excluded by bounded heights and two distinct preimages would persist
on the approximators. This proves closedness. Openness and the
solution w=0 at λ₁=0 give a solution at λ₁=1.



## 4. Uniform geometry of the maximal solutions

From now on use only λ₁=1. The weighted trace equation and the lapse
identity of weighted-electric.md apply. The end bounds of §3 imply

    0<N=n/m≤1/2+o(1).

In particular N<0.6 for large cutoffs, and the coefficient in
weighted-electric.md (2) is then strictly positive. On the outer end
the tilt relative to T/√t has cosh equal to n/√t, arbitrarily near
one uniformly for r large. It follows that h̄ is uniformly equivalent
there to dσ²+dΩ², σ=log r. In fact in these coordinates the relative
norm of t(dw+ϑ) in γ is small by the flux formula, and
h̄=γ/(tm²)−t(dw+ϑ)²/m².

Some additional angle controls are needed since a bound for n is not
itself a bound for the normal in the ergoregion. In (4) work in a
scaled shell 1/2<s/s₁<2, in corotating coordinates with time s₁τ.
The reference metric Ĝ and its orthonormal frames have bounded geometry
there. The whole solution has |s₁ τ|≤C s₁(1+|log s₁|) by the coarse
barriers. To apply the angle proof locally take instead of the positive
time in the logarithm

    b=s₁ τ+a(1/4−(log(s/s₁))²)

on {b>0}, for a small fixed a>0. Its differential is uniformly
timelike, it is negative at the lateral shell edges and bounded below
by a positive constant in a smaller central shell for s₁ small. In
the computation use the original τ-normal to measure v. Uniform
timelikeness gives |∇b|²≥c v² at large v, and |Δb|≤C v² in the
scaled coordinates. The maximum proof for η+μ log b therefore
bounds v at the center. If the shell meets a prescribed inner cut
use the already bounded tilt there. The bound is uniform in s₁ and
both cutoffs.

At the nondegenerate ends one can use the original τ, whose height
is uniformly bounded. Include those entire ends in the single angle
estimate on the region bounded by a fixed cylinder on the outer end
and fixed small cuts on the degenerate ends. For (3) the derivatives
of the reference normal of orders one and two in its orthonormal
frames are O(s⁻¹), O(s⁻²), the curvature is O(s⁻²) or better, and
the first and second derivatives of τ are O(s⁻¹), O(s⁻²), with
−Ĝ⁻¹(dτ,dτ)≥c/s². These follow directly by using s dτ, ds and
smooth sphere frames. Thus the same angle inequalities hold with
the error Cv² in Δη and Δτ replaced by Cv²/s² and the term Cv
in the gradient bound by Cv/s. The maximum proof is unchanged
because |∇τ|²≥c v²/s² for v>2. Away from these ends all estimates
have the ordinary bounded coefficients. This gives a uniform angle
bound across the compact region as well as (3). Very large constants
depending on the fixed transition region are harmless.

On each fixed compact interior strip the timelike graph compactness
argument of §3 now applies off the moving boundaries. To see that the
T lapse is bounded below there, include the strip in a fixed connected
compact projected region reaching a sphere where T is timelike, with
room for slightly larger charts on every side. Its graph has a
connected Hausdorff subsequential limit by the height estimate.
The limit lies on smooth overlapping spacelike disks by the angle
bound and local estimates, with unique vertical intersections. At a
zero of the limiting nonnegative lapse the homogeneous lapse equation
and Harnack give vanishing on the local disk. Its zero set in the
connected compact limit is both open and closed, impossible since
T is timelike at the reference sphere. This also proves the lower
bound by contradiction along any sequence. Consequently the compact
regions have smooth subsequential convergence as actual T graphs,
with uniform equivalence and bounded e. The same proof with L fixed
uses an interior reference sphere. Through r=L for fixed L the angle
is already bounded directly by timelikeness and the lapse bound.
There is thus no degeneration in the compact trace estimate of
electric-boundary-compact.md §3 as ε decreases.

Here are precise collar identifications for use in that estimate.

* In (3) write the graph over corotating coordinates by lines of K
  at each (s,y). These lines are timelike. They hit the graph exactly
  once since τ−w is increasing there, with a bounded height difference
  for each fixed s, and they stay in the cylinder. The angle control
  and (3) make h̄ uniformly equivalent to a fixed product ds²+q
  and bound e. For the latter, dA and its dual have bounded components
  in the normal frame by (3): differentiate A=G(T,·) including the
  smooth tangential Y. Each dτ component of dA has the needed factor
  s. Thus the collar of this end has uniformly bounded length.
* In (4) use the coordinates constant on the lines of K−k₀s∂ϕ
  at each s. The same intersection argument applies. On scaled shells
  the change of angle from the s-dependent rotation with speed k₀s
  has bounded derivatives in scaled time, and the ds/s correction
  on the graph is O(s(1+|log s|)). Uniform angle makes the induced
  metrics equivalent to the product in ρ=−log s and regular angles.
  In fact on shrinking scaled shells the graphs converge in C¹ to
  the slice of zero scaled time. In the timelike coordinates just
  described the functions tend uniformly to zero. The uniform angle
  and elliptic graph estimates of §3 on the scaled shells then give
  C¹ convergence, including up to a face with zero data if present.
  The same argument applies in smooth sphere charts at the poles.
  The form dA is uniformly bounded in the scaled geometry, since T
  has coefficients Y+O(s) in these coordinates, and the rescaled
  fields and their first derivatives have limits. In particular
  e is bounded and its inward component tends to that of the
  limiting product in these frames.

At the fixed collar interfaces these representations and the stationary
graph have uniformly comparable area measures by the compact estimates.
This suffices for the matching trace bounds.
For (5) of electric-boundary-compact.md it will suffice to realize
each limiting **value of R** on sequences with n→0. In the stationary
representation of the limiting graph, for every s and every orbit
of Y choose a maximum of its height on that orbit. There Yw=0, so
G(Y,ν)=0 and n=−G(K,ν)=O(s) by the bounded angle in the regular
frames of (3) or the scaled frames of (4). The argument is automatic
at fixed points and if Y=0. Both f and ψ, hence R, are constant on
each such orbit by invariance and periodicity. Thus every limiting
value is realized as claimed. This avoids a regularity assumption on
the closure of the limiting graph at a bifurcation sphere.


## 5. The boundary term at both types of end

Use j for the h-unit normal to a sphere in the graph toward the outer
region and j̄=m j. Define

    P₀=C−z V/(1+z²),       A₀=C−z V/(2(1+z²)).

The boundary potential for h̄ has an exact formula on any sphere:

    q_j̄=H_h̄/2+e(j̄)=m [H_h/2−n P₀(j)+m A₀(j)].                               (6)

Indeed the H law under conformal change gives m(H_h/2+l(j)),
and (4) of linear-dilaton-current.md cancels the cross product in
l+e. Both C(j) and U(j), hence also P₀(j) and A₀(j), are independent
of the choice of normal-plane boost. They equal combinations of
the pullbacks of ℂ and P divided by the area form.

On each inner cut H_h=O(ε) uniformly. In (3) both normal expansions
of that cut have this order: in the radial direction differentiate
the even angular metric with the O(s) correction for G_sA, and for
the time normal use that the shift from K is O(s²) and divide its
angular divergence by a lapse of order s. In (4) the limiting cut
has zero expansions in both normals, since its metric is independent
of radius and the leading angular shift is Killing. The errors are
O(s) in the scaled frame. The boosts of §3 are bounded in both
cases. Thus the actual q_j̄ and the induced metric at the cut converge
to

    m_H e_H,                m_H⁻² q,                                          (7)

with error O(ε). This uses n=O(ε) on the cut. One may compute the form
pullbacks in the ingoing gauge by stationarity, using the angular
rotation of (4) if needed. Since q has the original area form, (1)
or weighted-electric.md §3 gives the required inequality for the
positive part of (7). In the long collar case if the bound for the
positive part is equality then e_H is nonnegative. In fact that
case has κ=0, where the estimate was for its full square. In (4)
the inward component of e consequently has nonpositive limit:
by scaled C¹ convergence the limiting normal frame is the one on
the zero slice, l has zero radial component there, the cross term
is as in (6), and the ρ direction is opposite to the outward normal
up to a positive factor. This verifies the small-error alternative
of electric-boundary-compact.md, for example with b=1/2.

At infinity all estimates in the rest of this section are in the
gauge (2). The sphere at r=L, τ=0 has h̄ metric round up to
O_*(L^(−1−ν)). Indeed its metric is the restriction of
γ/(tm²)−t ϑ²/m². We need q_j̄ to have the same accuracy, not just
an O(1/L) error. Here are details of that cancellation.

Let ν₀ be the G-unit future normal of the stationary slice and j₀
the outward radial unit normal in that slice. Put n₀=−G(T,ν₀).
Then n₀=√t(1+O(r⁻²)). From P=d(−t(dτ+ϑ))/2 one obtains

    E(j₀)=1/4+O(r^(−1−ν)),       U(j₀)=O(1/r).

For the first formula the leading frame consists of the stationary
observer T/√t and horizontal radial vector √t ∂r. Their contraction
is t_r/2. The γ errors have order r^(−1−ν), while the boost O(1/r)
to the slice frame costs O(1/r²) in this electric component since
the magnetic components are O(1/r). The formulas for C,V give

    m² A₀(j)=1+O(r^(−1−ν)),       m² P₀(j)=1+O(r^(−1−ν)).

Indeed m²/u=4/(1+z²), z=O(1/r) and V(j)=O(1/r²).
If H(W) denotes the expansion along a normal W of this sphere in G,

    m H(j₀)/2 = (m√t/2) [2/r−t_r/t]+O(r^(−1−ν))
               = n₀/m+O(r^(−1−ν)),          m H(ν₀)=O(r^(−1−ν)).

For the radial formula take the derivative of the sphere area density,
with the angular correction from γ_{rA} of order r^(−1−ν) in the
scaled formula. The cancellation in the second equality uses both
r−1 and r+1 in (2). For the time-normal formula, decompose T into
n₀ν₀ and the slice shift. Its angular part to order 1/r is a
constant multiple of the rotation dual to Θ, with zero round
divergence. The radial part in the unit radial direction divided by
m has order O(r^(−2−ν)) since ϑ_r=0. The expansion of T itself
is zero. This gives the stated time-normal estimate.

Write j=j₀ cosh β+ν₀ sinh β. Then n=n₀ cosh β+O(m r^(−2−ν)),
since β is bounded. Substitution in (6) gives

    q_j̄=1+O(L^(−1−ν)).                                                       (8)

Finally the interior cylindrical condition for the outer derivative
holds. As r becomes large the normal observer boost tends uniformly
to zero in rapidity, in the sense that it can be made arbitrarily
small first by choosing the fixed radius then the cutoffs. In that
observer frame the electric vector has radial component 1/4+o(1)
and the other electric and magnetic components are o(1). The formulas
for C,V show m²|C|_h≤1+o(1), m²|V|_h=o(1). As |B|/m is bounded,
|e|_h̄≤1+o(1). The spatial graph metric in the radial logarithmic
coordinate likewise has |∂σ|_h̄≤1+o(1). This proves the condition
for any fixed 0<δ<ν after enlarging the reference radius. The
spinor test uses (8) at the varying sphere and this weaker interior
estimate in the radial integral.

## 6. Conclusion and precise outstanding scope

Apply electric-boundary-compact.md on these truncations. For each L
the inner cuts can be taken arbitrarily small, after which L tends
to infinity. The positivity of the defect holds on every sufficiently
late truncation by weighted-electric.md (2) and §4 here. Smooth local
convergence, the other metric bounds and all boundary estimates of
the exhaustion lemma were checked in §§4–5. It gives L=0 as a
tensor in the notation of weighted-electric.md, and V=0, on the
interior limit. Consequently 2Rn²−R²+2R is constant on the connected
limit. The orbit maxima argument at the end of §4 gives constant R
on every horizon sphere. For each rotating sphere the period is
therefore zero. For each nonrotating one the integral of ℂ on the
approaching spheres has uniformly bounded total variation: the
components of ℂ are bounded in the indicated frames, the graph tilt
is bounded and the areas in the collar identifications are bounded.
Use the final paragraph of electric-boundary-compact.md to conclude
again that the period vanishes.

This proves the proposed period claim for any number and mixture
of the allowed ends. One may now apply vanishing-periods.md with
mixed-collars-correction.md, charged-spinor-propagation.md and the
compact end estimate of charge-defect-rigidity.md for the single
Kerr conclusion. There is no need to sum squares of individual
charges to get equality. Conversely if even one rotating positive-κ
component fails (1), the above proof does not supply the boundary
index on that component. Weighted-electric.md §3 shows why a
particular pointwise inference from the known profile stability
test would not prove (1) in that case.
