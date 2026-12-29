# Smooth rigidity near rotating five-dimensional Myers–Perry

## Scope and comparison

This is a proof blueprint for `Claim.smoothRigidity`. The claim remains open in Lean. The coordinate and vacuum bridge, selected scalar identities and the
actual five-dimensional IK equation instantiations are the verified
portion of the handoff. The remaining geometric/analytic targets are
listed in Continuation.lean and HandoffGoals.lean. See Analysis.md and
HANDOFF.md for the exact boundaries; there is no completed Solution.

Fix the scale by setting the outer radius to one. Work in any stationary
identification of a two-sided neighborhood of the horizon and the whole
exterior with the indicated cylinder, taking T to time translation. Pull the
action back through that identification. The result applies in particular
to asymptotically flat vacuum black holes admitting such a comparison.
It requires no definition of infinity or global causal characterization of
the null cylinder. It gives no classification or existence of nonsymmetric
perturbations. Smallness is relative to each fixed rotating subextremal
member, with no uniformity at extremality or zero spin.

[Hollands–Ishibashi–Wald](https://arxiv.org/abs/gr-qc/0605106) use analyticity
for higher-dimensional exterior rigidity. [Alexakis–Ionescu–Klainerman](https://arxiv.org/abs/0904.0982)
treat perturbations of four-dimensional Kerr. [Radu](https://arxiv.org/abs/2609.23872)
and [Alexakis](https://arxiv.org/abs/2612.32747) concern four dimensions.
[Petersen](https://arxiv.org/abs/1903.09135) gives the local horizon theorem.
Here we derive a sweep starting at an arbitrarily thin collar, including
the vanishing margin there. The torus is constructed before continuation,
so no control of derivatives at infinity or asymptotic mass is needed.

## 1. Reference and strict radial sign

Use the [Myers–Perry metric](https://doi.org/10.1016/0003-4916(86)90186-7).
Write u = r², A = u+a², B = u+b², μ = (1+a²)(1+b²),
Δ = AB−μu = (u−1)(u−a²b²), s = sin²θ, c = cos²θ,
Σ = u+a²c+b²s. Use n = (sinθ exp(iφ), cosθ exp(iψ)).
In the statement v = t+r and spin = as dφ+bc dψ.
The ingoing form follows from the Boyer–Lindquist form by adding
(AB,aB,bA) dr/Δ to its time and two angle differentials, respectively,
to obtain (dv,dφ,dψ). Its (v,φ,ψ,r) determinant is −u sc Σ.
The spatial part at dt = 0 is positive by completing the square in the
flat part dr²−2 dr spin + A|dn₁₂|²+B|dn₃₄|², since a²s/A+b²c/B < 1.
The mass term is positive semidefinite. These formulas, or the Cartesian
rank-one update of the flat form, give regular signature through the axes.
For a direct witness take U = {r > 0} and g = reference a b.
The map (t,x) ↦ (t,x₁−a n₂,x₂+a n₁,x₃−b n₄,x₄+b n₃) has
Jacobian determinant Σ/r² by the rank-one determinant lemma.
Its flat pullback is the mass-zero part by expansion, with the displayed
minus sign on dr spin. The mass covector pulls back from (1,n) and is null.
Hence det g = −Σ²/r⁴ in Cartesian coordinates. The restriction to dt=0
is positive by invertibility and the positive mass term. Smoothness,
symmetry, openness, coverage and both time invariances follow directly
since r,Σ>0. On 0<s<1 the round-coordinate metric used in
`checks/reference.py` follows by |dn₁₂|² = ds²/(4s)+s dφ² and its
counterpart for c. The check forms G/D and its inverse H/E, verifies
their product, the determinant, F = Δ/(uΣ) and g^{tr}=μ/Σ, then contracts
all 25 ordered Ricci entries after clearing denominators in ℤ[r,s,a,b].
All denominators are nonzero on this chart even at Δ=0. Smooth Cartesian
curvature and F extend the zero and radial identities across the axes by
density. Thus the null and vacuum fields hold, and the difference and its
derivatives vanish identically for every positive tolerance. This witnesses
all ten fields by argument and exact computation. The script is an audit
aid, outside the Lean trust boundary. In Lean target
`∀ a b, StationaryVacuum (reference a b) {x | 0 < r x}` internally,
using the witness's inverse and curvature computations in the reference
development. Preserve the one public claim.

The underlying separation is classical
[Frolov–Stojković, (3.11)–(3.19)](https://arxiv.org/abs/gr-qc/0301016).
For any null geodesic at a radial tangency with p(T)=0, use the exterior
diagonal radial gauge above. The angular covector on the unit round sphere
has squared norm K, with P,Q its evaluations on the two plane rotations.
Twice the geodesic Hamiltonian times Σ is

    Δ pᵣ²/u + K + N/Δ,
    N = (b²−a²)(B P²−A Q²) − μ(bP+aQ)².

This follows by rank-one inversion of the time-angle block. On the free
chart K = pθ² + P²/s + Q²/c. The round norm and both evaluations are
smooth everywhere, so the identity extends on the entire stationary
cotangent bundle by density *before* imposing tangency or nullity.
At tangency pᵣ = 0, K > 0 for nonzero data. Set W = ΔK+N. At fixed
angular data W is quadratic with leading coefficient K and

    W(1) = −(a(1+b²)P + b(1+a²)Q)²,
    (u−1) W'(u) = W(u) − W(1) + K(u−1)².

At W = 0 this gives W' > 0 even for zero horizon frequency.
Hamilton's equations give r'' = −W'/(r Σ²) there. This is the required
strict Hessian sign. The sign persists on each fixed compact shell away
from r = 1 by C¹ continuity and compactness of Euclidean unit test vectors
at t = 0. For r ≥ 2+μ the reference g₀₀ = −1+μ/Σ is uniformly negative
and the test set stays empty under the prescribed C⁰ control.

## 2. Produce the horizon and control the collapsing null cone

Put ρ = r−1, L = grad ρ, F = g(L,L). Reference F = Δ/(uΣ), so
∂ρF at zero is 2(1−a²b²)/Σ > 0. Nullness gives F = ρ f with
f = ∫₀¹ ∂ρF(t,τρ,n) dτ in product coordinates. On a fixed thin outer
shell f is uniformly positive and C¹-close to its reference by the C²
bound. On the inside positivity persists on a possibly much smaller
shell by smoothness and compactness modulo T.

Divide time by integer translations in a thin two-sided shell. This is
time orientable since dt is temporal and descends as a one-form. Orient
so ρ increases on future causal curves inside. Each inner slice is closed,
acausal and spacelike. A causal curve crossing it cannot return since
dρ has strict sign throughout the inside. Every inextendible causal
curve through an inner point crosses the chosen slice in one direction
by compactness of closed inner subslabs and the uniform bound on speed
when parametrized by ρ there. At ρ = 0 the complete flow of L on the
compact quotient stays on the cylinder and misses the slice. Thus this
cylinder is on the boundary of the development. For the missing
outer exclusion take X=L−FN with N=∂ρ. On each sufficiently small
positive level X is tangent and g(X,X)=−F(1−F g(N,N))<0. Its complete
flow on that compact level gives through each point an inextendible
timelike curve missing the slice (reverse orientation if needed).
A nonvanishing field on a compact level cannot have an endpoint of a
complete orbit, by the flow box theorem. Thus in the open two-sided
shell the development is exactly the inner part. The cylinder is its
future Cauchy horizon (also a one-way barrier by the
causal sign at zero, or the differential inequality ρ' ≥ −C|ρ| for
unit future causal vectors near zero). By Petersen Thm 1.2 it is totally
geodesic. In particular H = Hess ρ vanishes on pairs of tangent vectors
there. This is a consequence of vacuum and compactification.

For the direct one-sided route the total geodesy in the preceding
argument is instead obtained by the stationary Raychaudhuri and
first-variation argument of Analysis.md §1; the Cauchy-development
paragraphs are an alternative check, not a dependency of the direct
formalization. The scalar `outer_timelike` is retained for that check.

Take N = ∂ρ at fixed t,n and X = L−FN tangent to levels. For H use
2H(L,·) = dF. Exactly,

    H(X,X)/ρ = (L f − f²)/2 − ρ f Nf + ρ f² H(N,N).

At the reference horizon L is a combination of T and the two rotations,
so Lf = 0 there. Consequently H(X,X) ≤ −c₀ρ uniformly by shrinking the
shell and tolerance. In the tangent space let Y range over dt = 0.
There g is uniformly positive and X is transverse to this screen.
Since g(X,X) = −F+F²g(N,N) and g(X,Y) = −F g(N,Y), any nonzero
null tangent vector scales to X+Y with |Y| ≤ C√ρ. In product frames
the restriction of H to level tangents is O(ρ) by total geodesy and
uniform C² control. Hence

    H(X+Y,X+Y) ≤ −c₀ρ + Cρ^(3/2) < 0.

Here is a quantitative order for the choices.

1. Fix c₀ = ((1−a²b²)/(1+max(a²,b²)))². The reference limiting
   quotient is ≤ −2c₀. Fix an initial comparison ball ε₀ small enough
   that inverse matrices are uniformly bounded on [1,2] and dt=0 has
   a uniform positive lower bound. Use the Euclidean norm in estimates.
   An entrywise matrix error ε has operator norm at most 5ε. Radial
   differentiation at fixed n contracts with (0,n), and product-frame
   derivatives up to order two use bounded derivatives of r,n on this
   annulus. Equivalently project with P=I−(0,n)⊗(0,n), constant on rays.
   The C² inverse estimate follows by differentiating g⁻¹g=I twice.
   Consequently f and df have O(ε) errors by the integral formula,
   even though third derivatives have no uniform bound.
2. Shrink ε₀ and fix a reference width d≤1/2 by continuity so f≥√c₀,
   L⁰≥1/2, F g(N,N)<1/2 and H(X,X)/ρ≤−c₀ there. For the last
   condition use C⁰ comparison of the entire quotient formula with
   the reference, avoiding equicontinuity of second derivatives.
   Take C₁≥1 bounding the radial derivative of PHP in operator norm,
   and C₂≥1 in the screen estimate above from the spatial lower bound
   and bounded f,N,g. Fix M≥1 bounding |X| on this comparison ball
   and shell (X=L−FN). For 0≤ρ≤1, z=√ρ and y=|Y|≤C₂z,
   the mixed term is at most 2C₁ρMy and the screen term at most C₁ρy².
   Set C*=C₁(2MC₂+C₂²); the scalar estimate is
   `mixed_hessian_bound` in ConvexityAudit.lean.
3. Fix δ=min(d,(c₀/(2C*))²). The full Hessian is ≤−c₀ρ/2 on
   (0,δ]. Now select ε≤ε₀ for the compact complement [1+δ,2+μ],
   preserving both F>0 and the strict sign, and for the far end
   (ε<1/40 suffices for uniform time negativity and eventual speed
   control). Also keep the positive horizon value of g(T,T) at the
   reference maximizer by requiring ε<max(a²,b²)/2.
4. Only now take a metric, shrink its inner shell and construct its own
   Killing germ. The comparison constants are independent of both widths.
Ordinary upper semicontinuity at the horizon alone would give
no strict estimate. The calculation uses neither a prescribed collar
width nor symmetry of the perturbation beyond stationarity.

## 3. Produce a periodic germ

The following is an alternative literature cross-check, not a
kernel-checked construction. The direct route for the Lean implementation
is Sections 1–3 of Analysis.md. It uses no inner evolution and requires
only an exterior Killing germ. Smooth extension of the field to a signed
collar does not assert that it is Killing on the negative side.


On the compact horizon ∇_L L = (f/2)L. The complete L-flow has finite
affine length backwards since f has a positive lower bound. Apply
[Hounnonkpe–Minguzzi, Cor. 2](https://arxiv.org/abs/2506.20004) to get a
smooth constant-gravity generator. Its gravity cannot vanish by that
incompleteness. Normalize to +1, writing V = hL. The equation
Lh + fh/2 = 1 has at most one bounded solution by backward exponential
growth of differences, so V commutes with T. Petersen Thm 1.4 now
supplies a Killing extension on a neighborhood. Uniqueness of the germ
implies commutation with T there. Indeed a Killing field vanishing on a
hypersurface has skew derivative of rank at most one, hence zero, and
is determined by its first jet. Shrink to a T-invariant neighborhood.

Define ω on the horizon by ∇_Y V = ω(Y)V for tangent Y, using total
geodesy. Both flows preserve the Riemannian metric q + ω⊗ω, where q is
the induced degenerate metric and ω(V) = 1. Their connected closure in
the compact Riemannian isometry group is a torus of dimension at least
two since g(T,T) > 0 somewhere on the horizon by the rotating reference
and smallness. For the exterior-only route it suffices that this torus acts
isometrically on the exterior part of a common signed product collar. Indeed the unique null transverse vector pairing to 1 with V
and orthogonal to ker ω is preserved by the generating flows. Its
geodesic collar identifies both local flows with product flows, complete
on that collar by compactness of the horizon. The flows have the form
(s,p) ↦ (s,ψ(p)) for signed affine parameter s, since they
preserve the initial transverse vector and the connection. Thus the
whole closure acts by this same formula, smoothly by the compact
Riemannian isometry group theorem. Pass to limits in the pullback
identity in C¹ on the exterior part of this common tube. The sign of s
is preserved. The signed product is a common invariant neighborhood,
not necessarily a radial band. The internal `PeriodicCollar` and
`TorusLiftGoal` interfaces in HandoffGoals.lean record this distinction.

The time winding of evaluation of torus loops at a point is a homomorphism
from its integral lattice to ℤ, independent of point. The T loop has
winding one. Choose a nonzero primitive lattice vector in the kernel.
The lattice splits as ℤe_T ⊕ ker(w), hence a primitive kernel vector
is primitive in the full lattice. Lift its real flow starting at the
identity. At time one this is a deck translation with locally constant
integer displacement, constant on the connected tube and zero on the
horizon by winding. Conversely any time fixing the open exterior tube
fixes the horizon by continuity, hence is integral by primitivity and
faithfulness downstairs.
It commutes with T by the lifted Lie bracket. This avoids any rationality
assumption and any compactness assertion about Lorentzian isometry groups.

## 4. Continue and integrate

Extend the germ's Killing first jet along each fixed (t,n) radial line
by the linear Killing transport equation. This gives a single smooth
stationary candidate at every finite radius. If the supremum of radii
through which it is Killing is finite, the regular level there satisfies
strict T-null convexity from Sections 1–2, with known side r smaller.
Use ShellGoal, whose proof strategy (not yet kernel-verified) is in Analysis.md, the stationary full-shell
version of [Ionescu–Klainerman, Thm 2.4](https://arxiv.org/abs/1501.01587). Each extension equals the candidate by radial ODE
uniqueness from a smaller radius. Compactness modulo T gives a common
increment, a contradiction.

For the resulting field Z, g(Z,Z) and g(Z,T) are constant on each
integral curve. Far out, uniform C⁰ closeness to Minkowski bounds the
Euclidean speed there by these constants via the positive form
g − 2 T♭⊗T♭/g(T,T). Indeed choose the far radius so the reference
differs from Minkowski by <1/8 in operator norm. The perturbed
difference is then <1/4. Decompose a velocity as aT+Y with Y
g-orthogonal to T. Then |Y⁰|≤|Y|/4, g(Y,Y)≥5|Y|²/8 and
−g(T,T)≥3/4, giving a uniform lower bound for the reflected form. On bounded radial intervals down to the horizon,
stationarity and smooth collar extension bound speed. No trajectory
hits the horizon in finite time by tangency and uniqueness. Thus Z
is complete. The time-one isometry is the identity on a collar and
therefore everywhere by connectedness and geodesic uniqueness. No
smaller positive period works on the collar. This proves the claim.

## Implementation order and failure tests

Develop the radial Hamiltonian and rescaled Hessian estimates first.
The exterior jet construction, integrated estimates and dimension-five
continuation are substantial formalization obligations. Use the existing coordinate curvature and
Killing transport API. A four-dimensional Carleman theorem cannot be
instantiated at dimension five without generalization. Then prove the
torus lifting and radial continuation arguments and assemble one result.

The singly spinning fixed circle, equal spins and zero horizon frequency
are covered by the round norm identity. Extremality kills the positive
lower bound for f. At zero spin the independent horizon direction test
fails. With no null boundary F/ρ can diverge. A trapped zero-energy
orbit confined to a compact radial interval would contradict the strict
turning sign at a minimum on its normalized invariant closure. No such
sign is asserted for arbitrary rings or arbitrary smooth exteriors.
The one-sided local Kerr modifications in [Ionescu–Klainerman,
Theorem 2.22](https://arxiv.org/abs/1501.01587) prohibit replacing
the full-shell horizon argument by chartwise uniqueness with angular
cutoffs. Use a compact whole spatial section modulo time translation;
only the signed affine variable s is cut off.
