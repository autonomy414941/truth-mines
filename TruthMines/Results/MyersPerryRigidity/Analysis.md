# Exterior construction and implementation plan

The two internal definitions `ExteriorGermGoal` and `ShellGoal` in
Continuation.lean are proof obligations. This text gives the argument.
The public statement is unchanged. All analysis below uses g itself,
including in the second-order part of each estimate.

## 1. Normalize without a compact Cauchy problem

Use ρ=r−1, Lρ=grad ρ, g(Lρ,Lρ)=ρ fρ as in Proof.md. On the horizon
fρ>0 and Lρ⁰>0. Work modulo integer time translations. The horizon
is compact, so Lρ is complete there. Also ∇_{Lρ} Lρ=fρ Lρ/2.
The nonaffine vacuum Raychaudhuri equation is
Lρ θ=fρ θ/2−θ²/3−|shear|². At a negative minimum the left side vanishes
and the right side is strictly negative. Thus θ≥0. The field U=Lρ/Lρ⁰
carries time sections to time sections. Their common volume by stationarity
has derivative ∫θ/Lρ⁰=0 by first variation. Hence θ and shear vanish,
so the induced tensor q is preserved and the horizon is totally geodesic.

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

For stationary components integrate over a spatial annulus with density
√(−det g). Equivalently integrate on the time quotient. This removes
endpoint terms in time. The four-dimensional spacetime theorem of #1870
does not typecheck here. Reuse its multiplier and transport proof strategy
(`LocalKillingCarleman4`, wave divergence and transport steps), taking
the divergence on four **spatial** variables after dropping ∂t flux.
Compactly supported currents extend by zero to a containing box.
The Mathlib box divergence theorem takes n=3 in this reduction.
There is no degeneracy, torus, or frequency assumption on the input.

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

**Horizon.** Use R=s throughout this estimate. Thus L=grad s,
F=s f, H=Hess s, N=∂s. These are the affine-tube quantities, distinct
from Lρ,Fρ,Hρ,Nρ of Proof.md. Since ∂s g_vv=−2, f=2 at zero and
Lf=O(s) because L is tangent there. Set w=s^{−λ}, σ=λ/s, γ=f/2.
For X₀=L−FN the identity of Proof.md gives

    H(X₀,X₀)=−s f²/2+O(s²),    H(X₀,N)=f/2+O(s).

The second follows from 2H(L,·)=dF and H(N,N)=0. Choose a smooth
spacelike screen on levels by transporting ker ω. On this screen
g(N,Z)=0, and g(X₀,N)=1, g(X₀,X₀)=−F. Write
X=A X₀+B N+Z with B=Xs. Put x=f√s A, y=B/√s, z²=f g(Z,Z).
By total geodesy, H restricted to level tangents is O(s). Hence

    Q/σ = x²−2xy+4y²+z² + E,     |E| ≤ C√s (x²+y²+z²).

For example the X₀,Z term is O(s)|A||Z| and the N,Z term is
O(1)|B||Z|. Compactness on a closed subtube gives common bounds
on the smooth remainders, the frame and its inverse in finitely many
local frames, and the screen lower bound. Restrict to s≤1, f≥1,
4Lf≤f², then shrink so C√s≤1/4. By `singular_block_error` this
gives Q≥cλ|∂v|², since σ=λ/s and the frame is uniformly invertible.

Put p=3f/2−□s. The full potential simplifies to

    ψ=λp/s,    M=λ(λ+1/2) f/s,
    Q₀=λ²(λ+1/2)(f²−2Lf)/s² − λ□(p/s),
    R₀=s²□(p/s)=s□p−2Lp+(2f−□s)p.

The last expression is smooth on the closed subtube. Choose λ>0
with λ²≥4 sup |R₀|. The algebra in `scaled_potential` and
`singular_potential` gives Q₀≥λ³/(4s²). Together these terms also
control λ|w∂u|² by the product rule, uniformly as s decreases to zero.

**Regular shell.** Take R=r, w=exp(λ exp(−βr)). On the subspace
g(X,T)=XR=0 choose γ with −4H+2γg positive definite by the
strict quadratic separation lemma. For a direct proof restrict to the
Euclidean unit sphere there, take the convex hull of (g(X,X),−4H(X,X)).
Its lowest point above abscissa zero, if any, is realized by one vector.
Indeed, minimize the linear objective over positive semidefinite matrices of
trace one with g-trace zero. An extreme minimizer has rank one since
rank ≥2 admits a nonzero symmetric perturbation on its range preserving
both constraints. Strict positivity on null vectors now gives strict
separation from the nonpositive vertical ray. If the g-trace constraint
is infeasible, g is definite and a large signed multiple suffices.
Local constants patch by a spatial partition of unity by convexity.
On the compact shell increase β to make the added 4β(Xr)²
coercive on all stationary gradients and 4βF²−2γF−2LF positive.
The rest of Q₀ is O(σ²+σ) for this fixed β. Then take λ large.

**Closing the estimates.** For each transport component v=wbᵢ,
expand ‖Dv+σ(DR)v‖². Its potential is
σ²(DR)²−div(σ(DR)D), bounded below by cσ² for large λ since
DR is uniformly positive
and |σ′|/σ² tends uniformly to zero. At the horizon DR=1.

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

1. Use the all-spin witness in ReferenceWitness.lean and the determinant
   and inverse pairings of ReferenceRadial.lean. Implement the remaining
   Hamiltonian and uniform geometric estimates of Proof.md with
   Convexity.lean. Keep the coordinate bridge in VacuumBridge.lean.
2. Implement the smooth null geometry and jet recursion in Sections 1–2.
3. Implement the shared scalar divergence identity of §4, the uniform
   estimates and the integration for both weights. Combine these with
   the verified component bound of §3. Construct the two gauges and
   discharge both Goal definitions in Continuation.lean, including the
   `HorizonTube` output. Neither goal may enter the public assumptions.
4. Construct the lifted periodic germ, propagate by radial Killing jets,
   prove completeness and the exact kernel as in Proof.md. Use the Core
   KillingTransport CoordinateJet rate formulas after matching the
   coordinate conventions. Finish Solution.lean with the sole public
   theorem `smoothRigidity : Claim.smoothRigidity`. Audit all artifacts
   and repeat the prior-art check before proposing a merge.
