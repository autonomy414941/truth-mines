# Exterior construction and implementation plan

The two internal definitions `ExteriorGermGoal` and `ShellGoal` in
Continuation.lean remain proof obligations. This text gives the proposed
argument, not a completed Lean solution. HandoffGoals.lean records the
other exact internal interfaces. The public statement is unchanged. All analysis below uses g itself,
including in the second-order part of each estimate.

## 1. Normalize without a compact Cauchy problem

Write ρ=r−1, L=grad ρ, F=ρf. On the horizon f>0, L⁰>0. Work modulo
integer time translations. Compactness makes L complete and ∇_L L=fL/2.
The nonaffine vacuum Raychaudhuri equation is
Lθ=fθ/2−θ²/3−|shear|². At a negative minimum the left side vanishes
and the right side is strictly negative. Thus θ≥0. The field U=L/L⁰
carries time sections to time sections. Their common volume by stationarity
has derivative ∫θ/L⁰=0 by first variation. Hence θ and shear vanish,
so the induced tensor q is preserved and the horizon is totally geodesic.

On the lifted horizon U=T+Y with Y a time-independent Killing field
of the Riemannian metric on the sphere. This follows from the tangential
components of the Lie derivative of q and U⁰=1. On the quotient the U-flow
is an isometry of dt² plus this sphere metric. Put
k=f/(2L⁰)−U(log L⁰), so ∇_U U=kU. For its flow Φ define

    H(p) = ∫_{−∞}^0 exp(−∫_s^0 k(Φ_u p) du) ds.

The integral in the exponent before negation is ≥ c|s|−C because
f/(2L⁰) has positive minimum and the log term telescopes. Every covariant
derivative of k composed with Φ_u is uniformly bounded by isometry.
Differentiation of the exponential therefore costs only a polynomial
in |s| at each order. H is smooth, positive and stationary. Differentiating
along the flow gives UH+kH=1. Thus V=HU has gravity **one**.
This choice also avoids estimating high derivatives of the L-flow.

Write ∇_A V=ω(A)V on the horizon. Curvature gives
R(A,B)V=dω(A,B)V for tangent A,B. Trace in a null frame (V,N,eᵢ)
with g(V,N)=1. The screen terms g(R(eᵢ,A)V,eᵢ) vanish and
g(R(N,A)V,V)=0. Vacuum gives dω(V,A)=0, hence Lie_V ω=0 since
ω(V)=1. Thus V preserves q+ω². Take the unique null N with
g(N,V)=1, N orthogonal to ker ω. Then Nρ>0. Affine geodesics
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

At each finite Taylor induction step write π=s^m(h+s R) for m≥1,
with a smooth tensor remainder R (the integral Taylor remainder), h
tangential and independent of s in the product chart. The exact gauge
π_sμ=0 is retained for the whole tensor. This smooth remainder, not a
pointwise big-O bound, permits the differentiations below. Linearize Ricci in π, which is zero by naturality. For m≥2 the
coefficient at s^{m−2} in twice the si equation is m(m−1)h_vi.
Indeed only the twice normal differentiated term survives since π_s*=0
and g^{sj}=V^j at zero. This forces h_vi=0, already known for m=1. Prove it on the full
flow box, hence h(V,·)=0 as a tensor, before differentiating tangentially
or using the AB equation at the horizontal base point.

For reproducibility let C=δΓ. At a horizontal base point
g^{ss}=2s+O(s²), g^{sA}=O(s), g^{sv}=1+O(s).
In the s-component of C_AB the inverse variation contributes only
O(s^{m+1}) because h_vi=0. Hence

    C^s_AB = −s^m (∂v h_AB + 2m h_AB)/2 + O(s^{m+1}),
    C^v_AB = −m s^{m−1} h_AB/2 + O(s^m).

For ∂v of the latter choose the horizontal section along the generator,
possible since ω is invariant. The screen components C^D_AB and the
tangential trace C^j_Aj are O(s^m) throughout the chart. In the
connection products at order m−1, C^v_AB pairs with Γ^i_iv=0
(the volume density at zero is invariant) or Γ^D_vA=0, and C^D_sA
pairs with Γ^s_DB=0 by total geodesy. Equivalently expand
∂j C^j_AB−∂B C^j_Aj plus the four differentiated connection products.
Thus the coefficient at order m−1 is −m(∂v+m)h_AB. It follows that
(Lie_V+m)h=0 as a horizon tensor. Its pullback grows like exp(−mt)
in backward time unless zero, impossible for the compact isometric
flow of Section 1. Induction proves flatness. Only finite Taylor
remainders at each order are used.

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

Use the fixed Cartesian basis on the cylinder, which descends through
integer translations. With B, Bdot, P, W the actual IKFive fields, put
b=(B,Bdot,P,∇B,∇Bdot,∇P). On a precompact tube modulo time,

    |□W| + |D b| ≤ C (|W| + |∂W| + |b|).

Here □ acts componentwise. To implement this inequality, apply
`StationaryVacuum.toIK` on the ambient domain. Restrict its smoothness
and signature using the tube inclusion as in `Gauge.transverseIdentities`.
Use the following merged results from #1868. ContinuationIK.lean
connects the actual vacuum input and Gauge directly to the frame wave
identity, all six transport equations and propagation of flat initial
tensors. Its definitions and derivative-slot layout are those of #1868,
not a duplicate abstract tensor PDE.

* `IKModifiedCurvatureWave5.ionescu_klainerman_modified_curvature_wave_equation`
  in namespace IKFive (file prefix shown) has only B,∇B,P,∇P,W
  against smooth background coefficients on the right. Expand both
  covariant derivatives on the left to separate the scalar principal
  term, leaving bounded coefficients times W and ∂W.
* `ionescu_klainerman_transport_equations` gives Bdot and P transport.
  Transport of B is the definition of Bdot. Apply
  `IKTransportDerivatives5.ionescu_klainerman_first_deriv_transport_equations`
  with the identical gauge fields to the last three slots. It costs
  just ∇W. Bound finite contractions by Cauchy–Schwarz on the compact
  closure. There are 625 wave and 1050 transport components.
* Vanishing of B gives Killing by `Gauge.killing_of_B_zero`. On the
  null tube, once the jet argument and the auxiliary ODE give true
  ambient flatness, `Gauge.flatTensors` supplies flatness of B, Bdot,
  P and W; ambient differentiation then gives the derivative slots of b. On the regular tube they vanish on the
  known side. Do not feed nongeodesic Cartesian rays into these rules.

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
For the horizon estimate the spatial integration covers the whole
compact section. Cutoffs depend only on the signed affine coordinate
s; do not claim local angular uniqueness. The compactness of the
section is used for the bounded backward-growth argument, a uniform
normal tube and uniform coefficient constants.

Write R for the defining function (ρ or r), L=grad R, F=LR, H=Hess R.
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

**Horizon.** For the general germ target the derivative along grad ρ of
the original coefficient F/ρ need not be small. Use R=s on the null
tube for this entire estimate. Set w=s^{−λ}, σ=λ/s, γ=f/2 with
F=s f. The identity ∂s g_vv=−2 gives f=2 at zero,
Lf=O(s) because L is tangent there. This choice works also in the
perturbative case. In what follows write t=R>0 and N=∂s.
Decompose X=A(L−FN)+B N+Z with B=XR and Z in a smoothly transported
spacelike screen of the levels, horizontal at zero. Put x=f√t A,
y=B/√t, z²=f g(Z,Z). The rescaled identity in Proof.md and
2H(L,·)=dF give

    Q/σ = x²−2xy+4y²+z² + O(√t)(x²+y²+z²).

Indeed H on tangent pairs is O(t), H(L−FN,N)=f/2+O(t),
g(L−FN,N)=1, and g(L−FN,Z)=O(t). Apply `singular_block`
and shrink once. In Q₀ the cubic contribution is

    σ³ [4F²/t − f F − 2 LF] = σ³ t(f²−2Lf).

It is positive by `singular_potential`. For the actual lower-order
terms, write p=3f/2−□s. Then ψ=λp/s and M=λ(λ+1/2) f/s.
The genuine product/quotient rule gives

    s²□(p/s)=s□p−2Lp+(2f−□s)p.

Consequently

    Q₀ = λ²(λ+1/2)(f²−2Lf)/s² − λ□(p/s).

The scalar expansion is checked by `null_potential_expansion` in
ConvexityAudit.lean. The geometric quotient identity and actual
coefficient bounds are still to be formalized. With s=R and Lt=O(t),
□(a/t)=O(t⁻²) for smooth a by F=O(t), the indicated remainder is
bounded by C(λ²+λ)/t². Hence Q controls
λ|∂v|² and Q₀ controls λ³v²/t² for large λ. This also controls
λ|w∂u|² by the product rule.

**Regular shell.** Take R=r, w=exp(λ exp(−βr)). On the subspace
g(X,T)=XR=0 choose γ with −4H+2γg positive definite by the
strict quadratic separation lemma. For a direct proof restrict to the
Euclidean unit sphere there, take the convex hull of (g(X,X),−4H(X,X)).
Its lowest point above abscissa zero, if any, is realized by one vector:
minimize the linear objective over positive semidefinite matrices of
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
DR is uniformly positive. Sum the inequalities on fields cut off at
a fixed outer subband. At the horizon first cut off below t=ε,
then send ε to zero for each fixed λ by infinite-order flatness,
including the two cutoff derivatives.
An alternative to be checked is to take arbitrarily large integer λ
and extend each weighted flat field through the horizon by zero. That
would require a justified smooth weighted extension and the energy
argument on a cofinal parameter set; it is not part of the present
verified portion. In the regular case the fields
already vanish on the inner subband. With W-energy including first
derivatives and transport energy of order zero, `absorb` removes the
bounded coupling. Divide all energies by the maximum squared weight
on the outer cutoff support. The remaining error is bounded independently
of λ and the normalized energies dominate the unweighted energy on
each inner band. Apply `inner_energy_zero` with arbitrarily large λ. Smoothness gives pointwise vanishing.
This is the intended analytic closure of both targets, not a
formal certificate. For the regular target glue by
agreement on the known side. For the germ restrict the signed tube
to a uniform radial collar by compactness.

## 5. Handoff order

1. Prove the reference identities and geometric estimates in Proof.md,
   using Convexity.lean. Keep the coordinate bridge in VacuumBridge.lean.
2. Implement the smooth null geometry and jet recursion in Sections 1–2.
3. Prove the component bounds and integrated estimates in Sections 3–4,
   then discharge both Goal definitions in Continuation.lean. These are
   the largest remaining analysis tasks. No assumption of either goal
   may enter the statement.
4. Construct the lifted periodic germ, propagate by radial Killing jets,
   prove completeness and the exact kernel as in Proof.md. Use the Core
   KillingTransport CoordinateJet rate formulas after matching the
   coordinate conventions. Finish Solution.lean with the sole public
   theorem `smoothRigidity : Claim.smoothRigidity`. Audit all artifacts
   and repeat the prior-art check before proposing a merge.
