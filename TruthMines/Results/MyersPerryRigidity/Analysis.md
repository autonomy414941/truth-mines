# Exterior rigidity from the horizon to infinity

This is the analytic part of the proof of [smoothRigidity](Solution.lean).
[Proof.md](Proof.md) treats the reference family, comparison, periodic
symmetry and globalization. Sections 1–2 below construct the normalized
generator and prove all deformation jets vanish. Sections 3–4 construct
the gauges and prove both continuation estimates for the actual metric.
Section 5 lists the Lean declarations joining these results.

## 1. Normalize without a compact Cauchy problem

### The null cylinder in Cartesian coordinates

Use ρ=r−1, Lρ=grad r, Fρ=g(Lρ,Lρ), Nρ=(0,n), Hρ=Hess r
and d=√(−det g). The first part of `Comparison.uniform_geometry`
gives Lρ⁰>0 and Nρ Fρ>0 on the horizon. The following argument is
checked in the Optical modules and `Comparison.total_geodesy`. Use
ν=dr, viewed also as the Cartesian column (0,n), and f=Nρ Fρ.
The radial derivative f agrees with the smooth quotient Fρ/ρ
**on** the horizon. The two extensions need not agree elsewhere.

1. On r=1, dFρ=fν since Fρ vanishes there. Thus Hρ Lρ=(f/2)ν and
   ∇_{Lρ} Lρ=(f/2)Lρ. Put θ=□r−f and A=g⁻¹ Hρ. In vacuum
   `Optics.bochner` gives □Fρ/2=tr(A²)+Lρ(□r). To compute □Fρ,
   differentiate the components of dFρ−fν tangentially. This gives

       Hess Fρ − f Hρ = df ⊗ ν + ν ⊗ w

   for a covector w. Symmetry on (Nρ,Lρ) gives w(Lρ)=Lρ f.
   Hence □Fρ=f□r+2Lρ f, as checked in `box_restriction`. It follows that

       Lρ θ = (f/2) θ − Q,     Q = tr(A²) − 2(f/2)².

2. `Optics.screen_bound` proves Q≥0 with the needed equality case.
   Write k=Hρν−(νᵀHρν/2)ν and B=Hρ−ν⊗k−k⊗ν. Then B kills ν
   and Lρ, and Q=tr((g⁻¹B)²). Reflect the inverse metric by adding
   twice the outer square of Nρ−(g(Nρ,Nρ)+1)Lρ/2. This vector is
   unit timelike and killed by B. The resulting positive definite
   matrix R has RB=g⁻¹B. Thus Q is the quadratic form of R⊗R on B,
   so Q=0 implies B=0 and Hρ vanishes on pairs of tangents.
3. The minimum of θ on the time-zero sphere is a minimum on the
   entire horizon by stationarity. There Lρ θ=0, hence θ≥0 since
   f>0. To prove equality, use the radial projection P(x)=x/r(x)
   on all five coordinates. For χ≥0 a smooth bump equal to one at 1
   and supported in [1/2,3/2], extend the current χ(r)(d Lρ)(P(x))
   by zero near r=0. It is stationary. Its Cartesian divergence is

       χ(r)/r · (d θ)(P(x)).

   Indeed the derivative of χ pairs with Fρ=0 at the projection.
   The differential of P subtracts the derivative in direction y=P(x)
   contracted with ν(y). This contraction is d(y)f(y) by differentiating
   ν·(d Lρ)=d Fρ along y, since ν is constant on rays and dr_y(y)=1.
   The ordinary wave divergence supplies the other term d□r.
   The time derivative vanishes and the spatial support is compact.
   The divergence theorem on ℝ⁴ gives zero integral. Continuity and
   nonnegativity imply pointwise zero. At r=1, d>0 gives θ=0.
   Apply the evolution equation once more to get Q=0 everywhere.

Thus the induced tensor q is preserved by Lρ on the horizon, and
polarization gives total geodesy. The argument uses all horizon angles.
It needs no quotient causality assertion or prior Killing germ.

### Unit surface gravity and the transverse field

The proof of `Surface.normalized` builds the field on the time cover.
Let ℓ=Lρ⁰, b=1/ℓ, f=Nρ Fρ and X=T−bLρ. These formulas are used
on the horizon, where b and f are positive. X is purely spatial,
stationary and tangent. Its Lie derivative of q vanishes on tangent
pairs by total geodesy and stationarity. `Surface.isometric`
checks this using ambient derivatives and a radial retraction.

For the smooth estimates put P(t,x)=(0,x/|x|), with x spatial,
and extend X to r>0 as r X(P). Its flow Φ preserves time and
radius, commutes with P, and acts by isometries of
dr²+dt²+P* q. The metric is positive by the spatial hypothesis.
Every point has a compact invariant neighborhood. This is
`Cylinder.Field.preserves` and `invariant_compact`. Pull b and
a=−bf/2 back by P. Solve

    X B + a B + b = 0,
    B(p) = ∫₀^∞ exp(∫₀ᵗ a(Φᵤ p) du) b(Φₜ p) dt.

Here X also denotes the extension. In Lean the integral is the sum
of its unit intervals. On each compact invariant neighborhood
a≤−c<0. All derivatives of the isometries are bounded uniformly
in time on this set. First bound the frames by metric comparison,
then use the smooth local determination by first jets in
`Returns.model` and a finite cover (`Discount.pullback_bounds`).
The exponential on the nth interval costs at most a polynomial in n
times exp(−cn) at each order, by the chain rule applied to the
partial sums of the unit integrals. `Discount.Data.smooth` gives a
smooth sum. It is positive and stationary. Translation of the
series by one interval makes it a fixed point of the time-one
affine evolution. Uniqueness among continuous fixed points follows
from a maximum on each invariant compact. The evolution law now
makes it a fixed point at every time. Differentiate at zero.

Since TB=0, the equation on the horizon is Lρ B+(f/2)B=1.
Thus V=B Lρ satisfies ∇_V V=V. This uses the radial gradient,
so no derivative estimates on the flow of V enter the series.

For A tangent to the horizon write ∇_A V=ω(A)V. This follows from total geodesy
and nondegeneracy. Use the ambient extension
ω(A)=(∇_A V)⁰/V⁰ near the horizon. To compute curvature,
write ∇_A V=ω(A)V+dr(A)W there for arbitrary A with
W=∇_p V−ω(p)V at p, using dr(p)=1. Differentiate in tangent
directions on the horizon. For tangent A,B the extra second
derivatives of r cancel by symmetry, giving
R(A,B)V=dω(A,B)V. In the trace of A↦R(A,B)V subtract
dr(A)p from A. The transverse contribution is zero because
g(V,R(p,B)V)=0. The tangent part has trace dω(V,B) since
dr(V)=0. Vacuum gives dω(V,B)=0. Differentiating ω(V)=1
tangentially gives Lie_V ω=0 (`Surface.Seed.invariant`).

Raise the ambient covector ω to O. The unique transverse null N
with g(N,A)=ω(A) on all tangents is O−g(O,O)V/2. Indeed
g(O,V)=1, g(V,V)=0, and two such choices differ by a multiple
of V. In particular dr(N)=1/B>0.
In `Tube.Spray.coordinates`, start the geodesic at time t and the
given angle on r=1, with velocity N, and evaluate at affine parameter
s=r−1 in the source coordinates. The signed function on the image
is obtained by the inverse map. The position map fixes the horizon.
Its differential on the face is I+(N−Nρ)⊗dr and is invertible
by dr(N)>0. Apply the inverse function theorem near the time-zero
sphere. As in §3 compactness of pairs gives a single injective
neighborhood. If G is the local inverse there, evaluate G at the
time-zero projection of the image. Translate back by the image
time to get the full inverse. Verify the left inverse
on a uniform band by requiring the source translated by minus its
**image** time to lie in the original neighborhood. These steps give
a signed, open product with s>0 exactly on the exterior by a uniform
positive radial derivative. The width here may depend on the metric.

`Tube.Spray.affine` pushes the velocities to this product.
Carry V by keeping the base dynamics and fixing s, with the smooth
complete base action given by `Cylinder.Field.complete`. The
result is a stationary field Z and a `NormalFlow` in
`Surface.Seed.product`. It agrees with V at s=0 and has the same
acceleration there. Below we use V also for the product extension
where no distinction is needed.

Write N=∂s also for the velocity in the tube. Transport any horizon
field X by the same product rule.
Then [N,X]=[N,Z]=0 and also [N,[Z,X]]=0. The geodesic equation
and metric compatibility give g(N,N)=0 and N g(N,X)=0. At s=0
we have g(N,X)=ω(X), so the same formula holds in the product.
This proves g(N,Z)=1 and

    π(N,X) = Z g(N,X) − g(N,[Z,X]) = 0,     π = Lie_Z g.

Here we used Lie_V ω=0 and propagated the bracket itself. Also
π(N,N)=0, and on the face π(X,Y)=0 by total geodesy. These are
`Adapted.all_cross` and `Adapted.initial`. On the face

    N g(Z,X) = π(N,X) + X g(Z,N) − 2g(∇_X Z,N)
             = −2ω(X)

by metric compatibility, [N,X]=0 and ∇_X Z=ω(X)Z. Thus

    N(π(Z,X)) = Z N g(Z,X) − N g(Z,[Z,X]) = −2π(N,X) = 0

at zero (`Adapted.first_mixed`). No integrability of ker ω or
commuting frame on the sphere is used.

For the auxiliary form solve the skew equation of `Gauge.ode`

    (∇_N A)ᵢⱼ = (∇ⱼN)ᵏ πᵢₖ − (∇ᵢN)ᵏ πⱼₖ,    A|₀=0.

Flow the coupled system from the compact time-zero section and
translate. Its base component agrees with the signed chart by
uniqueness. Applying uniqueness to the negative transpose gives
skew symmetry on the same strip (`Tube.Affine.stationary_gauge`).

## 2. All exterior jets

The proof works in the ambient Cartesian chart. Fix an integer m≥1
and write π=Lie_Z g=s^m H on the entire signed tube. The tensor H
is smooth and stationary, symmetric and zero on N in either slot.
At the first step integrate Nπ along each signed ray. For each
subsequent step do the same with NH after H vanishes on the face.
The identities away from s=0 extend by continuity
(`Tube.Affine.Factor`, JetCoordinate through JetData).
For m=1, §1 gives H(Z,u)=0 on the face for every tangent u.
One can use any transported extension of u to differentiate
π(Z,u)=s H(Z,u) along N there.

### Normalized traces

Use P=ds, n=grad s and F=g(n,n). On the face n=Z since
P(N)=1=g(Z,N) and both P and g(Z,·) vanish on tangents.
Thus ∇_u n=ω(u)Z for tangent u. Symmetry of Hess s gives

    P(∇_N n) = Hess s(N,Z) = Hess s(Z,N) = 1.

Consequently F=0 and NF=2 there. Also □s=tr(∇n)=2. Indeed
subtract the map w↦P(w)N from ∇n. The difference takes N into
the tangent space and its tangential restriction has trace ω(Z)=1.
This is `Adapted.normal_trace` in JetTrace.lean.

### The two leading orders of the Ricci variation

Use indices i,j,a,b in the ambient chart. Repeated raised and
lowered indices are summed. Write Kᵃⱼ=gᵃᵇ Hⱼᵦ. For a tensor W
of type (1,2) define

    D(H)ᵃᵢⱼ = gᵃᵇ (∇ᵢ Hⱼᵦ + ∇ⱼ Hᵢᵦ − ∇ᵦ Hᵢⱼ),
    J(H)ᵃᵢⱼ = Pᵢ Kᵃⱼ + Pⱼ Kᵃᵢ − nᵃ Hᵢⱼ,
    R(W)ᵢⱼ = ∇ₐ Wᵃᵢⱼ − ∇ᵢ Wᵃₐⱼ,
    C(W)ᵢⱼ = Pₐ Wᵃᵢⱼ − Pᵢ Wᵃₐⱼ.

Here J(H) is the symbol of D evaluated on P.
`Palatini.vacuum` traces the two five-dimensional Yano identities
in [IKMetricDeformation5.lean](../FiveDimDegenerateHawkingRigidity/IKMetricDeformation5.lean). It gives R(D(π))=0 since D(π)
is twice the connection variation and the trace of the curvature
Lie derivative is the Lie derivative of the vanishing Ricci tensor.
The two product rules with p=s^m and q=m s^(m−1) give
D(π)=p D(H)+q J(H) and, on multiplying the Ricci identity by s
and cancelling s^(m−1),

    0 = s² R(D(H)) + m s B + m(m−1) Q,
    B = C(D(H)) + R(J(H)),      Q = C(J(H)).

In particular s dq=(m−1)q P also when m=1. Cancellation is
initially off the face. All terms are smooth on the signed tube,
so the equality extends, with all derivatives, through s=0.
See `Palatini.equation` and `Factor.identity`.

The trace J(H)ᵃₐⱼ=Pⱼ tr K yields, for fixed vectors u,v,

    Q(u,v) = P(u) H(v,n) + P(v) H(u,n) − F H(u,v)
             − P(u) P(v) tr K.

At s=0, for tangential v, Q(N,v)=H(v,Z). Thus m≥2 gives
H(v,Z)=0. Together with m=1 and H(N,·)=0 we get H(Z,·)=0
**on the whole face** before any tangential differentiation.
Now take u,v tangent at the point of evaluation and keep them
Cartesian constant along N. Differentiating Q on this pair
gives −2H(u,v), since each differentiated product apart from
F H has two zero factors there. The differentiated identity
therefore gives B(u,v)=2(m−1)H(u,v). These steps are
`Factor.kernel`, `Factor.lead_rate` and `Factor.middle_face`.

### Tangential part and vanishing

On the face, ∇_u(H(Z,·))=0 for tangent u. Also H(∇_u Z,·)=0.
Thus on tangent pairs C(D(H)) is −∇_Z H, which here equals
−Lie_Z H. For R(J(H)), first differentiate the full trace
Pⱼ tr K. On tangent pairs its covariant derivative vanishes by
Hess s(u,v)=ω(u)P(v). In the divergence term, differentiated
K is multiplied by P in one of the two tangent slots. A derivative
of P gives Hess s(u,Kv)=ω(u)H(v,Z)=0 or its transpose. This leaves

    R(J(H)) = −(□s) H − ∇_n H = −2H − Lie_Z H

on the same pairs. The two formulas for B give

    (Lie_Z + m) H = 0

there (`Factor.recursion` in JetCorner.lean). In particular the
coefficient of s^(m−1) in the **undoubled** tangential Ricci
variation is −m(Lie_Z + m)H.

The form g on tangents has radical ℝZ. On the time-zero
section and spatial unit vectors the continuous ratio
|H(u,u)|/g(u,u) is bounded by compactness and spatial positivity.
Use stationarity and homogeneity, then subtract (u⁰/Z⁰)Z
from an arbitrary tangent vector. This changes neither pairing.
Hence |H(u,u)|≤C g(u,u) on the whole horizon.

Transport u by the complete horizon flow of Z. Its differential
preserves g on tangents by §1. The transported pairing f(t) of H
therefore stays bounded and satisfies f′=−m f on ℝ. It vanishes by
backward growth. Polarization, then H(N,·)=0, give H=0 on the face.
This is `Factor.face` in JetVanishing.lean. Divide once more on the
same tube and iterate. For every list of ambient partial derivatives
take a power strictly higher than its length. The merged lemma
`iterPderiv5_radial_pow_zero` in
[NativeBoostFlatQuotients5.lean](../FiveDimDegenerateHawkingRigidity/NativeBoostFlatQuotients5.lean)
finishes `normalJets`. No convergence of a Taylor series is used.

### Coordinate cross-check

In a local flow box Z=∂ᵥ with the three section directions horizontal
at the evaluation point, g^{sv}=1 and g^{sA}=g^{ss}=0 on the face.
The mixed equation for m≥2 and the mixed first jet for m=1 give
πᵥᵢ=O(s^(m+1)) throughout the box, with smooth remainder. With
g^{ss}=2s+O(s²), the leading connection variations for section
indices A,B are

    δΓˢ_AB = −s^m (∂ᵥ H_AB + 2m H_AB)/2 + O(s^(m+1)),
    δΓᵛ_AB = −m s^(m−1) H_AB/2 + O(s^m).

Their s and v derivatives give the coefficient just found. The
full trace and the connection products are accounted for by
`trace_slot`, `div_symbol` and `Factor.kill_corner`. No second
normal derivative of πᵥᵢ enters this tangential coefficient. The
horizontal section is needed at just one point.

The independent symbolic test `checks/jet.py` uses a general null
gauge at a point, with arbitrary angular derivatives of ω including
nonzero dω. It checks the mixed and angular coefficients at m=1,2
and symbolic m, retaining the v slots until their elimination. The
negative control keeps a tangential derivative of a mixed coefficient.
It contributes 2m times that derivative in the doubled diagonal
equation. The test is independent of the Lean induction.

Compare [Petersen–Rácz, Lemma 2.10](https://arxiv.org/abs/1809.02580)
for the transport recurrence at nonzero surface gravity. The merged
five-dimensional degenerate belt construction supplies differential
identities and the ambient flatness calculus. Here the recurrence is
proved from the vacuum identity and unit surface gravity.

## 3. One system on both kinds of shell

The regular construction is checked in `regularGauge` in RegularShell.lean.
There is no convexity input until the Carleman estimate.

* **Geodesics.** `Congruence.exists_affine` constructs D on a full
  band around R. Start at the point of radius R with the given time
  and angle, with velocity (0,n). Evaluate the geodesic at affine
  parameter r−R. Its position map fixes the level and has identity
  derivative there. On the compact time-zero section K the inverse
  function theorem gives local injectivity. On K×K, every off-diagonal
  pair has distinct images. The tube lemma thus gives one injectivity
  neighborhood of K. Invert there and lift the velocity by time
  translations. The velocity is stationary, satisfies ∇_D D=0 and
  has Dr>0 after shrinking. Choose the subband with r>l.
* **Transport.** `Crossing.extend` solves any smooth stationary affine
  system across R from a smooth stationary solution on the inner
  side. Divide the vector field and right hand side by Dr, so the
  flow advances radius at unit speed. Homogenize the equation with
  an extra constant component. For the homogeneous system, choose
  δ>0 so all trajectories with |r−R|<5δ and data in the closed unit
  ball exist smoothly for times |t|<5δ. This uses compactness at time
  zero and translation equivariance. Travel back to r=R−2δ from
  |r−R|<δ. On that fixed launch section the given data are bounded
  modulo time. Rescale them into the unit ball, flow forward and
  undo the scaling. The time of travel is between δ and 3δ.
  Uniqueness gives agreement on the whole inner overlap, with no
  bound at R on the incoming field or its derivatives. In particular
  `Crossing.coincide` keeps the extra component equal to one on a
  smaller band.
* **Transversality.** Put c=g(Z,D) on the known side. Extend by Dc=0,
  then solve for a covector B, initially dual to Z, by

      (∇_D B)ᵢ = Bⱼ ∇ᵢ Dʲ − ∂ᵢ c.

  `Crossing.contraction` gives the precise coordinate identity for
  c=B(D). For an independent c, `Crossing.conservation` gives
  D(B(D))+Dc=0 by the geodesic equation. On the known side the
  Killing equation implies this system with c=B(D), hence Dc=0.
  On the extended side uniqueness for constant transport recovers
  c=B(D). Raising B now gives (Lie_Z g)(D,·)=0.
* **Auxiliary form.** Start with A=0 on the inner side. Expand the
  connection on both lower indices to get the ordinary affine equation
  `Crossing.theta` for `Gauge.ode`. Its forcing vanishes where Z is
  Killing. The negative transpose is another solution. Uniqueness
  therefore proves skew symmetry. This gives the three stationary
  fields in `Crossing.construct`. On the null tube take D=∂s, Z=V
  and solve the same auxiliary equation with zero data at s=0.

Use the fixed Cartesian basis, which descends through integer time
translations. Put b=(B,Bdot,P,∇B,∇Bdot,∇P) for the actual IKFive
fields. For compact K in the open tube S, `Gauge.compactEstimate` in
Continuation.lean proves, in componentwise sum norms,

    |□W| + |D b| ≤ C (|W| + |∂W| + |b|)    on K.

Here □ is the scalar wave operator of g applied componentwise and
D denotes ordinary differentiation along the affine field (called L
in `Gauge`). Use a compact set containing the time-zero section of the strip.
Stationarity of Z, the affine field and the auxiliary form is proved
separately from `Gauge`. Given these three properties,
`Gauge.stationaryFields` propagates them to the
actual slots, using differentiation of translations on open sets in
TimeInvariance. The same calculus supplies time flux invariance and
stationarity of test gradients.

* `StationaryVacuum.toIK` supplies the vacuum and signature input.
  `Gauge.modifiedWave` applies the merged modified curvature wave
  equation. `scalar_of_covariant_wave` separates the principal part.
  The remaining terms involve only W and its first derivatives with
  bounded coefficients.
* `Gauge.firstDerivativeTransport` applies the merged differentiated
  transport theorem. `Gauge.ordinaryTransport` handles the undifferentiated
  slots and conversion to ordinary transport. `Controlled` bounds finite
  sums with smooth coefficients on K. There are 625 wave slots and
  (1+5)(25+25+125)=1050 transport slots.
* `Gauge.flatFields` uses `IKFive.ik_tensors_flat5` and the ambient
  flatness calculus, including the covariant derivative slots. Its inputs
  are flatness of π and of the auxiliary form on a subset of S.
  For the null construction the divisibilities of §2 already give
  all Cartesian derivatives. The ODE with zero
  data gives all jets of the auxiliary form as proved in
  `Gauge.auxiliary_flat`. First A=s q by integration along the rays.
  If A=sʲ q for j≥1, the ODE gives DA=sʲ P since π is flat.
  Multiply the differentiated factorization by s and use Ds=1 to
  get A=s^{j+1}(P−Dq)/j even at zero. Apply the same ambient power
  lemma as in §2. In the regular gauge
  the fields vanish on the known side. `Gauge.smoothFields` supplies
  smoothness even without flatness data.
* `Gauge.killing_of_B_zero` returns Killing once B vanishes. The
  identities require an affine geodesic field. The fixed rays used
  for the radial comparison do not give that field.

## 4. Scalar divergence estimate with the full metric

For stationary components integrate over the entire spatial section
with density d=√(−det g). The four-dimensional spacetime theorem of
#1870 gives a proof pattern for the multipliers. Here the spacetime
divergence is five-dimensional. Stationarity kills the time flux
derivative, leaving four spatial variables. Use the actual metric
everywhere, without a degeneracy, torus or frequency assumption.

The following results are in the `Multiplier` namespace. ScalarCalculus
establishes the product and Hessian identities, using the derivative of
the inverse metric and `nativeScalarWave_divergence5` from the merged
five-dimensional development.

Write R for the defining function (s or r), L=grad R, F=LR, H=Hess R.
Let w be decreasing, σ=−w'/w, Y=σL, μ=σγ, ψ=μ−div Y,
M=σ²F+μ, v=wu. Then w(−□)u=Sv+Kv with
S=−□−M, K=−2Y+ψ. Integrating the cross term gives exactly

    ‖w□u‖² = ‖Sv‖² + ‖Kv‖² + ∫ (Q + Q₀ v²),
    Q = σ[−4H(X,X)+2γ g(X,X)−4(σ'/σ)(XR)²],  X=grad v,
    Q₀ = −□ψ−2Y(M)−2μM.

For example the derivative pairing yields −4∇Y(X,X)+2 div(Y)g(X,X),
and the ψ term contributes 2ψg(X,X)−(□ψ)v². This calculation
differentiates the actual coefficients. Freezing the second-order
operator and estimating its difference by first derivatives would fail.

`wave_identity` proves that d times the pointwise difference of the
two sides is the coordinate divergence of

    d [(4Yv−2ψv)X + 2σ(Mv²−g(X,X))L + v² grad ψ].

The term −4X(σ)XR is kept in that form until the weight is chosen.
In ShellIntegration, `integrated_wave` and `integrated_transport`
prove integrability and zero integral of the respective **differences**.
They use the divergence theorem for a compactly supported C¹ spatial
current on the time-zero slice. For integrable lower energies
we use pointwise domination by the weighted source minus the signed
difference. The support, stationarity and boundary checks are below.
Positive-side support may accumulate on the inner face.

**Horizon.** Use R=s throughout this estimate. Thus L=grad s,
F=s f and H=Hess s for the signed affine parameter s. These are
distinct from Lρ,Fρ,Hρ in Proof.md. On the face L=V because both
pair to one with N and annihilate the horizon tangents on lowering.
Consequently ∇_L L=V there by tangential differentiation. The smooth
factorization of F follows by division in the s coordinate. Since
2∇_L L=grad F, unit gravity gives f=2 on the entire face, so Lf=0
there. In HorizonFace, `face_of_normalized` derives all the geometric
inputs `onFace` from the signed defining function, smooth factorization,
nonzero time component and normalization. In particular the tangential
Hessian vanishes by the change of defining function from r−1 and
`Comparison.total_geodesy`.

Set w=s^{−λ}, σ=λ/s, γ=f/2. Here is the exact rescaling proved in
HorizonScaling, HorizonMargin and HorizonPrincipal. For s>0 small put

    τ=√s,   A=X⁰/L⁰,   Z=X−A L,   α=τA,   b=Xs/τ.

Then Z⁰=0, Zs=τ(b−fα), τX=αL+τZ.
Insert 2H(L,·)=dF and g(L,·)=ds to obtain

    Q/σ = (fα)²−2fαb+4b²−2α² Lf + f g(Z,Z)−4τ α Zf−4H(Z,Z).

This expression extends continuously in the point and in the triple
(Z,α,b), subject to the two closed constraints on Z. On s=0, Z is
tangent and spatial. The last two terms vanish, as does Lf. The
remaining form is strictly positive on nonzero triples by
`singular_block` and spatial positivity.

For explicit quantifier order take a compact part K of the **signed**
tube. On nonempty K times the unit sphere of triples, let B denote the
right-hand side above, with √s set to zero for s<0. Take the minimum
of the continuous function

    max(|s|, min(|L⁰|, max(|Z⁰|, |Zs−τ(b−fα)|, B/(1+|αL+τZ|²)))).

It is positive, including where the constraints have no solutions.
Choose a positive lower bound c. Where `0 < s < c` this ensures L⁰≠0.
On constrained unit triples it gives B≥c|αL+τZ|², and homogeneity removes the unit
restriction. Thus Q≥cλ|X|² uniformly on that side, including for
nonstationary test gradients. This argument requires no moving
screen frame or asymptotic differentiation of the metric.

Put p=3f/2−□s. The full potential simplifies to

    ψ=λp/s,    M=λ(λ+1/2) f/s,
    Q₀=λ²(λ+1/2)(f²−2Lf)/s² − λ□(p/s),
    R₀=s²□(p/s)=s□p−2Lp+(2f−□s)p.

The last expression is smooth on the closed subtube. First shrink
the width on K until f≥1 and 4Lf≤f². This uses f=2 and Lf=0
on the face and compactness. Choose λ>0 with λ²≥4 sup_K |R₀|.
The algebra in `scaled_potential` and `singular_potential` gives Q₀≥λ³/(4s²).
Together these terms also control λ|w∂u|² by the product rule, uniformly
as s decreases to zero.
HorizonWeight checks `logPower_law`, `Horizon.splitting`,
`Horizon.principal_eq`, `Horizon.potential_eq` and the smoothness of
R₀. Given the identities for F, f and Lf above on a compact subset
of the signed tube, `Horizon.compact_potential` chooses one positive
width and an integer threshold for the cubic lower bound.
`Horizon.wave_lower` combines this with `compact_principal` to give
both pointwise lower bounds with the same width and threshold. To
compare gradients in the integrals, use the bounded matrix g to
lower the vector X. In w du=dv+σv ds the extra term is controlled
by λ³v²/s² since ds is bounded.

**Regular shell.** Take R=r, w=exp(λ exp(−βr)), σ=λβ exp(−βr).
The checked argument in Separation, RegularPrincipal and RegularSelection
works on the full time-zero level. First add a multiple of the penalty
P(X)=(Xr)²+g(X,T)² to −4H(X,X). By compactness on the null unit
directions and `strictLevel`, the resulting A is positive on nonzero
null vectors. For Qᵍ(X)=g(X,X), find t with A+t Qᵍ positive on the
unit sphere. Any two directions admit a common t. For opposite signs
Qᵍ(X)=g₁>0 and Qᵍ(Y)=−g₂<0 the two null directions X+uY occur at
roots p>0 and n<0 with pn=−g₁/g₂. Add their A-values with weights
−n,p to cancel the mixed term. This gives g₂A(X)+g₁A(Y)>0, exactly
the strict overlap of the two half-lines. By compactness of the product
of spheres a finite list of t's covers all pairs. Its least member
satisfying all increasing constraints also satisfies every decreasing
one. Indeed the largest member fitting any one decreasing constraint
fits all increasing constraints by the pair property.

Write γ=t/2. The admissible γ form a convex set, allowing the penalty
coefficient to vary. Patch local constants smoothly on the section and
extend along time lines. Increase the common penalty coefficient to
4β so 4βF²−2γF−2LF is positive as well, possible since F>0.
`regular_selection` supplies a neighborhood, one β>0 and a uniform
positive principal bound for all stationary test gradients. The time
part of the penalty vanishes there. Restrict to a compact subband,
using stationarity and compactness of the level. For fixed γ,β put
p=γ+βF−□r. With ψ=σp, RegularWeight proves

    Q₀ = σ³(4βF²−2γF−2LF) + σ²(2βγF−2Lγ−2γ²)
         + σ[−□p+2βLp−(β²F−β□r)p].

`Regular.compact_potential` gives a uniform bound cλ³ for large
integer λ. Together with the principal bound and boundedness of g
on the compact section this also controls λ|w∂u|².

**Transport and cutoff.** For each transport component v=wbᵢ put
k=σ DR. Expand ‖Dv+kv‖². The potential is k²−div(kD), with the
metric density understood. `transport_identity` uses current d v²kD.
For σ=λa/h write k₀=a DR. TransportWeight proves

    h²[k²−div(kD)] = λ² k₀² − λ[h div(k₀D)−k₀ Dh].

The bracket is smooth on the closed tube. Use (a,h)=(1,s) with Ds=1
or (β exp(−βr),1) with Dr>0. Compactness then gives one positive
coefficient of λ² for large λ, as checked in `Transport.horizon`
and `Transport.regular`.

### Cutoffs, currents and absorption

The following steps are checked. Use integers λ=n>0 in both estimates.
Fix the signed tube, metric, stationary gauge and the compact K first.
In the horizon case take a compact part containing every time-zero
slice point with `0 < s < t` for some t>0. For the regular estimate
use the gauge on a band first. Choose γ and β at the level, then
place the compact part of the tube in their neighborhood. Take a
closed subband with positive outward Dr and inner edge in the open
known region.
All constants from `Gauge.compactEstimate` and the cost of lowering
gradients refer to this fixed K. `Horizon.wave_lower` and the
transport estimate give a common width δ and an initial threshold
on K independently of n. For the regular shell use the lower bounds
on K itself.

Write U₀ for the full open strip `q < R < r₊`, with R the defining
function and D the affine field. At the horizon take q=0,
r₊=min(t,δ), p=r₊/2. At a regular target level choose q below
the target, p above it, and r₊>p, all within the chosen band with
a known neighborhood of the lower edge. The inner strip I is `q < R < p`.
With a=(p+r₊)/2, take χ equal to the smooth transition from zero
to one evaluated at (a−R)/(a−p). It is one throughout I and zero
near the upper edge. There is no angular cutoff. Apply the equations
to the cutoff fields (χW,χb) before conjugation.

1. On a regular strip the cutoff fields vanish near both edges.
   At the null face, use `NormalRays.of_product` to form the path
   P(x,t) from the base point to x at signed parameter t s(x). For
   a smooth u set Mⱼ(u)(x)=∫₀¹(1−t)ʲu(P(x,t))dt. Smoothness follows
   locally by the shared parametric interval integral theorem. FlatDivision
   proves u=s M₀(Du) for u zero at the face and
   s M_{j+1}(Du)=(j+1) Mⱼ(u) under the same initial condition.
   For flat u repeat with Dᵏu to get every power (`NormalRays.powers`).
   These are identities on the signed tube.
2. Write a cutoff component u=s^{n+3}qₙ for smooth qₙ. Then
   v=s³qₙ on s>0, grad v has order two, σ, M and ψ have order
   at least −1 and grad ψ at least −2. The wave and transport
   currents have orders at least three and five respectively.
   Weighted squared sources have orders at least two and four.
   SmoothPowers and CurrentPowers prove the power bookkeeping.
   For each n extend the currents from the positive side by zero,
   using (s³+|s|³)/2 times smooth factors. This is C¹ with zero
   derivative on the face. ZeroExtension and ShellTests handle
   compact support in the time-zero slice. No uniform bound for qₙ
   is needed. `strip.regular` handles the boundary. A stationary
   defining function with DR>0 has nonzero spatial differential.
   Failure of adjacent strict exterior points would give a local
   extremum on the slice.
3. `Horizon.carleman` and `Regular.carleman` use the integrated
   identities. If J is a signed defect with zero integral, S the
   nonnegative integrable weighted source and E the nonnegative lower
   energy density, one has 0≤E≤S−J. Thus E is integrable and
   ∫E≤∫S by `estimate_of_balance`. Dropping squares pointwise avoids
   separate integrals of singular squares. The finite slot sums are
   in SystemEnergy. In the following integrals include d and integrate
   over the time-zero slice.
4. Let z be the sum of absolute values of the cutoff wave slots, their
   first derivatives and the cutoff transport slots. Write S₀ for the
   sum of squares of the unweighted scalar wave and transport sources
   of those same fields. This is a fixed smooth function on the signed
   patch. On I, χ=1 and `Gauge.compactEstimate` gives S₀≤C z² after
   squaring. Bound the square of the cost of converting grad v and v
   to w du=dv+σv dR by D₀>0 on K. This uses only the metric, dR
   and fixed finite dimensions.
5. Given any k>0 use `choose_integer` above all thresholds so the
   three coefficients of |grad v|², wave v² and transport v² dominate
   (k+C)D₀ and the wave v² coefficient also dominates (k+C)D₀ σ².
   This is possible by the linear, cubic and quadratic bounds and the
   matching s powers in the singular case. For their summed energy E,
   `size_square` gives (k+C)w² z²≤E. Put ℓ=w(p)². Monotonicity yields

       k ℓ z² + w² S₀ ≤ E               on I,
                 w² S₀ ≤ E + ℓ S₀        on U₀ outside I.

   Integrate with ∫E≤∫w²S₀ and cancel ℓ>0. Thus
   `k ∫_I z² ≤ ∫_{U₀} S₀` for every k>0 with the same finite right side.
   Continuity and positive density imply z=0 on the inner slice.
   This is `Components.vanish`. Stationarity and `Gauge.killing_of_B_zero`
   give Killing throughout I. There is no bound on differentiated
   transition errors depending on n to establish.

`Gauge.regular` in GaugeContinuation.lean uses the open known side
with A=0. `Gauge.null_collar` in NullContinuation.lean uses flatness
of π, the initial value A=0, normalized face data and the signed rays.
The conclusions are Killing on smaller full strips.

* `Gauge.extend_band` uses `Section.thicken` and `regular_selection`
  to get a compact time-zero window about the target R in the band.
  With half-width δ one can take q=R−δ, r₊=R+δ and p=R+δ/2
  capped by the band upper endpoint. `shell_of_gauge` glues by
  agreement on the full overlap. The resulting theorem `shell`
  discharges `ShellGoal` including the gauge construction.
* `SignedTube.positive_strip` constructs K from the time-zero
  projections of the closed half-width product with the compact
  horizon section. `SignedTube.divide` uses the initial moment for
  F=sf. At the face, ds is proportional to dr. Since ds(N)=1 and
  g(V,N)=1, `NormalFlow.gradient` identifies grad s with V.
  `NormalFlow.normalized` differentiates their equality tangentially
  to transfer the acceleration. `germ_of_gauge` supplies the signed
  tube and exterior isometry as described in Proof.md §3.

## 5. How the proof closes

1. `Surface.normalized`, `Tube.Spray.affine` and `Tube.Affine.adapted`
   construct the data of §1. `normalJets` in NormalReduction.lean proves
   `NormalJetsGoal` by §2. `nullGauge_of_jets` uses these results and
   `Tube.Affine.stationary_gauge` for `NullGaugeGoal`. Only A|₀ is
   prescribed. `Gauge.auxiliary_flat` obtains its higher jets.
2. `germ_of_gauge` applies the null estimate to give the exterior
   germ with a signed product. `periodicGerm` selects a periodic
   generator on the time cover before continuing outward. It gives
   an actual radial band on which to start `Sweep.global_field`.
3. The regular estimate proves `shell`. `Sweep.global_field` and
   `globalize` continue the selected symmetry and its period over
   the whole exterior. `rigidity_of_germ` supplies all comparison
   inputs from `Comparison.full_geometry`. It is used by
   `rigidity_of_nullGauge` and then by `rigidity_of_normalJets`.
4. [Solution.lean](Solution.lean) applies `rigidity_of_normalJets`
   to `normalJets`. The intermediate goals are internal propositions
   with proofs. No gauge, germ, local action, continuation estimate
   or recurrence is an input to the result.
