# A period-independent change of metric, a current and a sign test on Schwarzschild

w-8c2f. Paper calculations for the case of nonzero individual periods.
The normalization of ψ and the Komar mass is that of connected-horizon.tex.
The rotated linear dilaton black hole itself is familiar from Clément,
Gal’tsov and Leygnac, arXiv:hep-th/0208225. The points here are the
explicit closed charge on an arbitrary stationary seed, the current (9)
in its three-dimensional data, its two-square reduction and the sign
tests outside that reduction. There is no general multi-horizon
conclusion from this calculation.

## 1. Smooth fields on the whole product

Use the stationary vacuum fields T, f=−g(T,T), α=T♭, F=dα/2,
dψ=2 i_T *F with f<1. There is no choice of primitive for a second
cohomology class. Set

    u=1/(1−f),     z=uψ,      R=2u/(1+z²),       c=Rz,
    ℓ=−log(2R)/2,  η=dc/(2R), k₀=1+z²,         t=u−1.
    G=g/u−(u+1)α⊗α,     A=G(T,·)=u α,       P=dA/2.                     (1)

In particular −G(T,T)=t, its twist is ω=u²dψ, and
tG+A²=fg+α². This is the profile (1−f)² of stationary-penrose.md.
The following two-form is closed globally and has unchanged electric
periods, independent of the individual periods of the Harrison change:

    ℂ=−u⁻¹ *_G P−ψ P=−*F−d(ψ A)/2,         i_T ℂ=−dz/2.                 (2)

Indeed *_G P/u=*F+dψ∧A/2, by the rank-one inverse
G⁻¹=u(g⁻¹+(2−f)T⊗T) and the volume ratio 1/u, or by
separating T and its orthogonal complement when f≠0. The identity
also follows from i_T P=du/2, 2 i_T *_G P=ω and comparison of the
horizontal parts. No denominator involving f remains.

Take a stationary G-spacelike graph with metric h, unit normal ν and
T=n ν+B, n>0. Let K=−G(∇^G ν,·) on tangents, k=tr K. Thus
2nK=ℒ_B h. Use spatial vectors throughout, identifying covectors with h.
Let E=P(ν,·), U=(*_G P)(ν,·), and define

    C+iD=(1+i z)(E+iU)/u,              V=D+z C.
    E=(R/2)(C+z D),       U=(R/2)(D−z C),         div C=div U=0.           (3)

In fact ℂ on the slice is contraction of the h volume form by C.
Write l for the spatial gradient of ℓ, still write η for the spatial
part of η, and use a dot for evaluation of the full differential on ν.
The following identities are convenient:

    ∇n=E+K B,     |B|²=n²+1−R k₀/2,        U=curl B/2,
    l+n C=(nz V+B×V)/k₀,              η=B×C+(n V−z B×V)/k₀,             (4)
    ℓ̇=−B·l/n,       η̇=−B·η/n,           ∇z=2η+2z l.

For example (1−iz)(−l+iη)=n(C+iD)+i B×(C+iD) follows from
du+iω=u²(df+i dψ) and R+ic=2u/(1−iz), using the frame formulas
for P. The first identity is the Killing equation and our sign for K.

## 2. Field equations used in the calculation

Let M(P)=2 P_{ac}P_b{}^c−G_{ab} P²/2 and use full spacetime fields
in the next line, except for C,D on the right:

    Ric_G=(2/u) M(P)+2(dℓ⊗dℓ+η⊗η),
    □_G ℓ=2|η|²_G+R(|D|²−|C|²).                                          (5)

Here is one verification. In the stationary reduction of
stationary-penrose.md §2 substitute x=f, y=ψ, profile (1−x)². The
matrices L̂,S there are u² I/(2x), u² I/4. On changing variables to
du,ω they are I/(2tu), I/(4u²). The mixed entry is the Maxwell
Poynting term, by dω=2u³ df∧dψ=(2/u)du∧ω and the twist curvature identity.
In the timelike frame T=√t e₀, dω=2t *_3 Ric_G(e₀,·) and
du∧ω=4t E∧U, yielding precisely Ric_G(e₀,·)=(4/u)E×U on the spatial frame.
Equivalently in a timelike vertical frame the 00 component is
(|du|²_G+|ω|²_G)/(2tu) and the horizontal block is this scalar times
the identity plus (1/(2u²)−1/(tu))(du²+ω²), with tensor squares.
The remaining scalar tensor (du²+ω²)/(2u²) equals the one in (5).
For the wave identity use □_G=u □_g and G⁻¹=u g⁻¹ on stationary
scalar contractions. Substitution of f □_g(f+iψ)=⟨d(f+iψ),d(f+iψ)⟩_g
gives the stated expression since

    |C|²−|D|²=Re[(1+iz)²⟨du+iω,du+iω⟩_G]/(4tu²).

The calculations are rational contractions with the appropriate volume
density, valid also for spacelike T. One can eliminate all second
derivatives in Ric_G before continuation: use the Killing and vacuum
identities for α and □_g f, with the Hessian of f cancelling in the
stationary reduction. The first-jet algebra then extends at null T.
Equivalently extend by continuity at boundary points of {f≠0}. In the
interior of {f=0}, dψ=0 and F is null of the form α∧w. The difference
of connections in stationary-penrose.md §2 with coefficient 2 gives
Ric_G=4 F_{aℓ}F_b{}^ℓ, also (5). The scalar identity is trivial there.

## 3. The Kerr check

In mass-one Kerr, R is the Boyer–Lindquist radial coordinate,
c=J cos θ and Δ=R²−2R+J². In the usual exterior coordinates (1) gives

    G=−Δ dt_BL²/(2R)+2R[dR²/Δ+dθ²+sin²θ(dφ−J dt_BL/(2R))²].             (6)

Use the t_BL-constant section and denote its outward radial h-unit
vector by e. Then n²=Δ/(2R), B=−J∂φ/(2R), C=e/(2R),
U=−c C, V=0, l=−n C and K=−(B⊗C+C⊗B). Thus the rescaled metric
h̄=exp(2ℓ)h is the round unit cylinder and ℂ=sinθ dθ∧dφ.
In particular the two-form has unit density in the rescaled metric.
This is the calibration even for large rotation, including extremality.
No maximal-slice theorem or global existence of a chosen graph is
implicit in this example.

## 4. A current of first derivatives

Let a=∇log n and define

    Z=(K−kh)B+|B|² C,       Y=l+n C+ℓ̇ B/n,       p=z(R z²+3R−4n²)/(2k₀).

All products with K use h. For arbitrary graphs the identities needed are

    div V=2l·V+4η·C,
    div Z=n(|K|²−k²)+2n C·K B+2n(ℓ̇²+η̇²)−3R B·(C×V),                   (7)
    div Y=2(|η|²−η̇²)+R(|D|²−|C|²)−a·l+n a·C−2ℓ̇ a·B/n.                 (8)

For the first use V=2U/R+2z C and div U=div C=0. For (7), use the
momentum constraint div(K−kh)=−Ric_G(ν,·) and
∇|B|²/2=n K B+B×U. The mixed Maxwell term gives −2R B·(C×V)
and the curl supplies −R B·(C×V). For (8) the stationary wave operator
is n⁻¹ div(n l+ℓ̇ B). Apply (5).

Now put

    J₀=Z+n Y+p V.                                                       (9)

When k=0 and B·C=B·V=0 everywhere (it suffices at the point in
question), the divergence is

    div J₀=n |K+B⊗P₀+P₀⊗B|² + 2n(2R−n²)|V|²/k₀²,
    P₀=C−z V/k₀.                                                      (10)

Indeed apply (7)–(8) and include n a·Y and ∇p·V. The terms linear in
K are 4n P₀·K B. The terms independent of K after substitution of
|B|² in (4) are 2n|B|²|P₀|²+2n(2R−n²)|V|²/k₀². This proves (10).
One needs to control the longitudinal sector and also n²≤2R for
such an argument. The hypothesis on C,V expresses the vanishing
normal derivatives of both scalar potentials, by (4). It is automatic
in ordinary circular coordinates and is not a consequence of the
maximal equation k=0.

One horizon evaluation may be useful. Suppose the data extend
smoothly to a bifurcation surface in the graph, n=0 there, B the
section rotation, ∇n=κ ν_out for ν_out pointing toward the exterior,
and assume the limits needed in (9), for instance a regular circular
bifurcation cut. The area density of the cut is unchanged from g by
the determinant identity for (1). The horizon component of ℓ̇ B
and of −kB is tangent there. The normal flux of (9), in two-form
notation, is

    κ dA + [1−R(1−z²)/k₀] ℂ + (2z/k₀) P.

In fact KB=∇n−E. Contract the last two terms with B and use
i_B ℂ=−dz/2, i_B P=du/2 on the cut. The result is d(c−z)/2.
In particular for nonzero rotation with z_+≠z_− at the two poles,

    (4π)⁻¹∫ J₀·ν_out dA = κ Area/(4π) + m [1−(c_+−c_−)/(z_+−z_−)] .      (11)

Here m=(4π)⁻¹∫ ℂ, and c_±=2z_±/(1+z_±²). Integrate along any
meridian and around the rotations to get (11). For B=0 on the
entire cut the density instead is 2κ[1−(1−z²)/(1+z²)²].
The evaluation requires the stated local cut conditions. It does not
prove a sign for (11). For Kerr the right side of (11) is zero.

## 5. Local maximal graphs already test the missing sign

Take the exterior of mass-one Schwarzschild in (6) and any R>2.
At a point choose the slice normal boosted radially relative to the
static frame, so B=b e is radial with b>0 and n²=(R−2)/2+b².
Here e is the new outward h-unit vector. We still have
C=e/(2R), U=V=z=0 at that point. Prescribe there

    K=−(B⊗C+C⊗B)+(2/3)(B·C)h,         k=0.

These jets are realized on a local analytic G-maximal graph. Fix
its first derivatives and use the invertible affine dependence of
the second form on the graph Hessian. The analytic maximal equation
is elliptic there. Choose analytic Cauchy data for the height and
its first derivative on a coordinate plane realizing every prescribed
second derivative except the pure normal one. The Cauchy–Kowalevski
theorem gives the graph and the equation fixes that last derivative.

Substituting into (7)–(9), now retaining the normal derivatives, gives

    div J₀=−b²(5R−4b²−4)|C|²/(6n).

Thus small nonzero b gives the wrong sign. There is also a direct
test of a charged scalar curvature argument. Write C̄ for the vector
representing ℂ by contraction with the h̄ volume, J₁=2(l+n C), and
J̄₁=exp(−2ℓ) J₁. At the same point,

    exp(2ℓ)[Scal(h̄)/2−|C̄|²_{h̄}+div_{h̄} J̄₁]=−b² |C|²/3.               (12)

To check, use the Hamiltonian constraint, (5) and conformal scalar
curvature. In general the left side reduces to

    (|K|²−k²)/2+ℓ̇²+|η|²+η̇²+R(|D|²−|C|²)+2∇n·C+2l·(l+n C).

Indeed div J₁ cancels −2Δℓ. At the point l=−n C, ℓ̇=b|C|,
η=0 and ∇n=(R/2)C+KB. They give (12). This rules out the direct
local nonnegativity with this divergence, even before a square cost
for J₁. It does not test whether some special global graph has
additional properties, or whether a different comparison works.

For reproducibility the two-square check in (10) can be done with
three-vectors only. Substitute (4) on the right sides of (7)–(8),
take B=(b,0,0), C=(0,C₂,C₃), V=(0,V₂,V₃), K symmetric trace-free,
and ∇p=−2R p_R l+p_n(E+KB)+2p_z(η+z l). Subtract the right side
of (10). Multiplying by k₀² and replacing b² by n²+1−R k₀/2 gives
the zero polynomial. The two tests in §5 instead take C parallel to B.
All these checks are independent of any existence theorem at the ends.
