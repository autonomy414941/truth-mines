# Exterior construction and implementation plan

The two internal definitions `ExteriorGermGoal` and `ShellGoal` in
Continuation.lean are proof obligations. This text gives the argument.
The public statement is unchanged. All analysis below uses g itself,
including in the second-order part of each estimate.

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

Write Fρ=ρ fρ by smooth division. On the horizon fρ=f.
Work modulo integer time translations so the horizon is compact and
its smooth vector fields are complete. Put U=Lρ/Lρ⁰.

On the lifted horizon U=T+Y with Y a time-independent Killing field
of the Riemannian metric on the sphere. This follows from the tangential
components of the Lie derivative of q and U⁰=1. On the quotient the U-flow
is an isometry of dt² plus this sphere metric. Put
k=fρ/(2Lρ⁰)−U(log Lρ⁰), so ∇_U U=kU. For its flow Φ define

    H(p) = ∫_{−∞}^0 exp(−∫_s^0 k(Φ_u p) du) ds.

The integral in the exponent before negation is ≥ c|s|−C because
fρ/(2Lρ⁰) has positive minimum and the log term telescopes. Every covariant
derivative of k composed with Φ_u is uniformly bounded by isometry.
Differentiation of the exponential therefore costs only a polynomial
in |s| at each order. H is smooth, positive and stationary. Differentiating
along the flow gives UH+kH=1. Thus V=HU has gravity **one**.
This choice also avoids estimating high derivatives of the Lρ-flow.

Write ∇_A V=ω(A)V on the horizon. Curvature gives
R(A,B)V=dω(A,B)V for tangent A,B. Trace in a null frame (V,N,eᵢ)
with g(V,N)=1. The screen terms g(R(eᵢ,A)V,eᵢ) vanish and
g(R(N,A)V,V)=0. Vacuum gives dω(V,A)=0, hence Lie_V ω=0 since
ω(V)=1. Thus V preserves q+ω². Take the unique null N with
g(N,V)=1, N orthogonal to ker ω. Since V is a positive multiple of Lρ, dρ(N)>0. Affine geodesics
with initial velocity N give a uniform signed tube by compactness.
Extend V by product transport. It commutes with T. In the tube coordinate
s, g_ss=0, g_sA=ω_A by the geodesic equation. Consequently π=Lie_V g
satisfies π_sμ=0 exactly. This uses no integrability of ker ω.

## 2. All exterior jets

In a flow box put V=∂ᵥ, take three commuting section coordinates A,B
and choose the section horizontal at the base point. Extend by s.
At s=0 the section metric is v-independent, g_vA=g_vv=0 and
g_sv=1. The identity for the connection gives
∂s g_vi = −2ω_i for every tangential i since ∂v g_si=∂i g_sv=0.
Thus π_vi has vanishing first jet. The null gauge and total geodesy
give π=0 at zero. These statements hold along the entire flow box.

Use the following coefficient argument. All O(s^j) terms stand for
s^j times smooth functions on a **whole** product flow box. Taylor's
formula with integral remainder supplies such functions for each
finite order. Tangential derivatives preserve the order. Each normal
derivative costs at most one power when the exponent is positive.

1. Write π=s^m(h+sR_m) with m≥1 and extend the leading horizon tensor h
   constantly in s. All its s slots vanish. The Ricci variation in π
   vanishes by naturality. For m≥2 the coefficient of s^{m−2} in
   twice the si equation is m(m−1)h_vi. Only the twice normally
   differentiated term in g^{αβ}∂α∂s π_βi contributes, since π_s*=0
   and g^{sj}=V^j at zero. Thus h(V,·)=0 everywhere, already proved
   for m=1 by ∂s g_vi. In particular π_vi=O(s^{m+1}) as an identity
   of functions **before** differentiating tangentially.
2. At zero g^{sA}=g^{ss}=0 and g^{sv}=1. Differentiating the inverse
   gives g^{ss}=2s+O(s²), and δg^{s·}=O(s^{m+1}) by step 1.
   For C=δΓ the coordinate formula now gives

       C^s_AB = −s^m (∂v h_AB + 2m h_AB)/2 + O(s^{m+1}),
       C^v_AB = −m s^{m−1} h_AB/2 + O(s^m).

   The leading terms come from −g^{sv}∂v π_AB and −g^{ss}∂s π_AB
   in the first line, −g^{vs}∂s π_AB in the second. In particular no
   twice s-differentiated π_vi enters the AB equation. Here ω_A need
   vanish only along the chosen base orbit, where invariance propagates
   horizontality. We use no foliation tangent to ker ω.
3. In ∂j C^j_AB−∂B C^j_Aj, both C^D_AB for screen D and the full
   trace C^j_Aj=∂A(tr_g π)/2 are O(s^m). The latter identity also
   rules out a leading varied trace in the products (the s-trace
   derivative C^j_sj multiplies Γ^s_AB=0 at zero). At the horizontal
   point the potentially leading C^v_AB pairs with Γ^i_iv=0 by the
   invariant volume density or with Γ^D_vA=0 by ∇_A V=ω_A V.
   The other possibilities C^D_sA and C^D_sB pair with Γ^s_DB and
   Γ^s_DA respectively, zero by total geodesy. Thus the order m−1
   coefficient is −m(∂v+m)h_AB.
4. Hence (Lie_V+m)h=0 on the horizon, including the slots involving V
   by step 1. Its pullback grows exponentially in backward flow time
   unless zero. The flow is isometric for q+ω² on the compact horizon,
   so the pullbacks have uniformly bounded norm. This upgrades the
   order by one and proves flatness by induction.

Compare [Petersen–Rácz, Lemma 2.10](https://arxiv.org/abs/1809.02580)
for the transport recurrence. Reuse the finite-order calculus from
`HorizonJetInduction5` where applicable. Its degenerate belt theorem
does not give this nondegenerate induction.

## 3. One system on both kinds of shell

Use the geodesic field D=∂s above. For a regular level R in ShellGoal,
launch unit spacelike outward normals instead from R−η in the known
region. On a fixed neighborhood of R, F>0. The inverse function theorem
with parameters on the time quotient supplies a uniform open tube
|s|<s₀ for starting levels close to R, with Dr≥d>0 throughout after
shrinking. Choose η<d s₀/4 and R−η>l. The tube crosses R and contains
a full band about it by monotonicity, local inversion and compactness.
There is no universal affine crossing time proportional to η with
spin-independent factor three.

In the regular tube extend Z by Jacobi transport from its known first
jet. For J=Lie_Z g and v_i=J_si, the variation of ∇_D D is zero
by Jacobi, so ∂s v_i−∂i v_s/2=0 in geodesic coordinates. Taking
i=s first and then all i gives v=0 by the initial data. On the null
tube take Z=V with the same gauge already proved. Solve the skew
transport equation in `Gauge.ode` with zero initial data. All objects
are stationary by uniqueness. On the regular known side this procedure
returns the original field and zero auxiliary form. On the null tube
the auxiliary form is flat by differentiating its ODE.

Use the fixed Cartesian basis, which descends through integer time
translations. Put b=(B,Bdot,P,∇B,∇Bdot,∇P) for the actual IKFive
fields. For compact K in the open tube S, `Gauge.compactEstimate` in
Continuation.lean proves, in componentwise sum norms,

    |□W| + |D b| ≤ C (|W| + |∂W| + |b|)    on K.

Here □ is the scalar wave operator of g applied componentwise and
D denotes ordinary differentiation along the affine field (called L
in `Gauge`). The Lean compact set can be the lift of a closed subtube
over one time period. Its translates satisfy the same estimate by
stationarity of coefficients, solutions and derivatives. Establish
this by differentiating shift identities on open sets, including the
identity for the inverse and the constant Cartesian frame.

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
  For the null construction transfer the smooth divisibilities of §2 to
  Cartesian ambient derivatives by the chain rule. The ODE with zero
  data then gives all jets of the auxiliary form recursively. Regular
  fields vanish on the known side. `Gauge.smoothFields` supplies
  smoothness even without flatness data.
* `Gauge.killing_of_B_zero` returns Killing once B vanishes. The
  identities require an affine geodesic field. Fixed Cartesian rays are
  reserved for the subsequent Killing transport.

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
current on the time-zero slice. To split into individual integrals,
verify termwise integrability from the cutoff and flatness argument
below. The other inputs to supply are invariance of the time flux,
C¹ regularity and compact support of the spatial zero extension, and
that the complement of the slice lies in the closure of its interior.
The latter follows for the two smooth boundary levels by transversality.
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
Choose a positive lower bound c. Where 0<s<c this ensures L⁰≠0. On constrained unit
triples it gives B≥c|αL+τZ|², and homogeneity removes the unit
restriction. Thus Q≥cλ|X|² uniformly on that side, including for
nonstationary test gradients. This argument requires no moving
screen frame or asymptotic differentiation of the metric.

Put p=3f/2−□s. The full potential simplifies to

    ψ=λp/s,    M=λ(λ+1/2) f/s,
    Q₀=λ²(λ+1/2)(f²−2Lf)/s² − λ□(p/s),
    R₀=s²□(p/s)=s□p−2Lp+(2f−□s)p.

The last expression is smooth on the closed subtube. Choose λ>0
with λ²≥4 sup |R₀|. The algebra in `scaled_potential` and
`singular_potential` gives Q₀≥λ³/(4s²). Together these terms also
control λ|w∂u|² by the product rule, uniformly as s decreases to zero.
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

Choose a smooth cutoff χ depending **only** on s in the null tube
and only on r in the regular band, one on the inner part, zero near
the outer boundary. Apply the equations to χW and χb **before**
conjugating. Commutators contain only fixed coefficients times W,∂W,b
on the outer transition region. In the regular band all fields already
vanish on an inner neighborhood. At the horizon use integers λ=n.
Every smooth flat field equals s^n times another smooth flat field
by integral division. Extend the weighted fields by zero at and below
s=0. This also works for their derivatives and the finitely many
extra negative powers in each current, separately for each n.
Integrate these smooth extended currents over the whole compact
section. No limit through a moving inner cutoff or angular cutoff
is required. Only the PDE and estimates on s>0 are used.

Sum over all slots, with W-energy the squared weighted norms of χW
and ∂(χW) and B-energy that of χb. Cauchy–Schwarz for the finite sums
in `Gauge.compactEstimate` gives a constant independent of n. Divide
both energies and the inequality by the maximum squared weight on the
outer transition. Monotonicity bounds the normalized transition error
by a fixed integral of W,∂W,b. The normalized energies dominate the
unweighted energy E on the fixed inner part. After adjusting fixed
constants this gives for all sufficiently large n

    E ≤ Wₙ+Bₙ,     n Wₙ+n² Bₙ ≤ C(Wₙ+Bₙ)+err.

Use `absorb` and `inner_energy_zero_nat`. Smoothness gives pointwise
vanishing. For the regular target glue by agreement on the known side.
For the germ restrict the original tube as in Proof.md §3. Keep the
product flow on the signed tube, with isometry only on s≥0.

## 5. Handoff order

1. Use `Comparison.full_geometry` in RadialGeometry.lean for all
   radial levels, total geodesy, the rotation point and the two
   initial inequalities. It depends only on the public assumptions.
   ReferenceWitness and VacuumBridge handle the example and the
   connection to the five-dimensional coordinates.
2. Starting at “Unit surface gravity” in §1, implement the normalized
   generator, smooth null tube and normal jet recursion of §§1–2.
3. Use the scalar identities, integrated differences and potential bounds
   in §4. Supply the support,
   regularity and termwise bounds, and apply the coercivity estimates. Construct the gauges in §3, sum over
   components and close the estimates. Discharge both Goal definitions
   in Continuation.lean, including the `HorizonTube` output. Neither
   goal may enter the public assumptions.
4. Construct the lifted periodic germ, propagate by radial Killing jets,
   prove completeness and the exact kernel as in Proof.md. Use the Core
   KillingTransport CoordinateJet rate formulas after matching the
   coordinate conventions. Finish Solution.lean with the sole public
   theorem `smoothRigidity : Claim.smoothRigidity`. Audit all artifacts
   and repeat the prior-art check before proposing a merge.
