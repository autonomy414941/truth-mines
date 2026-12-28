# Smooth rigidity near rotating five-dimensional Myers–Perry

## Scope and comparison

This is a proof blueprint for `Claim.smoothRigidity`. Only the specification
has been elaborated. The analytic and geometric theorems cited below must
themselves be proved for kernel verification.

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
The known Ricci-flat solution on a thin two-sided shell and the exterior
witnesses the hypotheses for every ε. Its vacuum identity is not needed
as a lemma in the implication.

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
cylinder is its future Cauchy horizon (also a one-way barrier by the
causal sign at zero, or the differential inequality ρ' ≥ −C|ρ| for
unit future causal vectors near zero). By Petersen Thm 1.2 it is totally
geodesic. In particular H = Hess ρ vanishes on pairs of tangent vectors
there. This is a consequence of vacuum and compactification.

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

Choose this shell first, then use Section 1 on its compact complement
up to 2+μ. Ordinary upper semicontinuity at the horizon alone would give
no strict estimate. The calculation uses neither a prescribed collar
width nor symmetry of the perturbation beyond stationarity.

## 3. Produce a periodic germ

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
and smallness. This torus acts isometrically on a common spacetime
collar. Indeed the unique null transverse vector pairing to 1 with V
and orthogonal to ker ω is preserved by the generating flows. Its
geodesic collar identifies both local flows with product flows, complete
on that collar by compactness of the horizon. Take smooth limits there.

The time winding of evaluation of torus loops at a point is a homomorphism
from its integral lattice to ℤ, independent of point. The T loop has
winding one. Choose a nonzero primitive lattice vector in the kernel.
Its product action lifts from the time quotient to a period-one action
on the original collar, effective already on the horizon by primitivity.
It commutes with T by the lifted Lie bracket. This avoids any rationality
assumption and any compactness assertion about Lorentzian isometry groups.

## 4. Continue and integrate

Extend the germ's Killing first jet along each fixed (t,n) radial line
by the linear Killing transport equation. This gives a single smooth
stationary candidate at every finite radius. If the supremum of radii
through which it is Killing is finite, the regular level there satisfies
strict T-null convexity from Sections 1–2, with known side r smaller.
Apply [Ionescu–Klainerman, Thm 2.4](https://arxiv.org/abs/1501.01587)
in product boxes. Each extension equals the candidate by radial ODE
uniqueness from a smaller radius. Compactness modulo T gives a common
increment, a contradiction.

For the resulting field Z, g(Z,Z) and g(Z,T) are constant on each
integral curve. Far out, uniform C⁰ closeness to Minkowski bounds the
Euclidean speed there by these constants via the positive form
g − 2 T♭⊗T♭/g(T,T). On bounded radial intervals down to the horizon,
stationarity and smooth collar extension bound speed. No trajectory
hits the horizon in finite time by tangency and uniqueness. Thus Z
is complete. The time-one isometry is the identity on a collar and
therefore everywhere by connectedness and geodesic uniqueness. No
smaller positive period works on the collar. This proves the claim.

## Implementation order and failure tests

Develop the radial Hamiltonian and rescaled Hessian estimates first.
In parallel mathematical tracks the compact-horizon theorems and the
dimension-five wave–transport continuation theorem are substantial
formalization obligations. Use the existing coordinate curvature and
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
