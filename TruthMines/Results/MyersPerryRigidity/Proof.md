# Smooth rigidity near rotating five-dimensional Myers–Perry

## Scope and comparison

This is a proof blueprint for `Claim.smoothRigidity`. The public claim
is open in Lean. The all-spin reference witness, component estimates,
transfer of ambient flatness,
parts of the coercivity argument and consequences of the product action
are checked. See Analysis.md for the analytic details and remaining work.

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
[Petersen](https://arxiv.org/abs/1903.09135) treats extension at compact Cauchy
horizons. [Ionescu–Klainerman, Thm 2.4](https://arxiv.org/abs/1501.01587)
give smooth conditional continuation in general dimension. The proposed
advance is the strict zero-energy turning sign throughout the rotating
subextremal family, uniform persistence even as the tangent null cone
collapses, and the resulting **global effective circle**. The symmetry
is selected near the horizon before continuation. No asymptotic mass or
control of derivatives at infinity is used.

## 1. Reference and strict radial sign

Use the [Myers–Perry metric](https://doi.org/10.1016/0003-4916(86)90186-7).
Write u = r², A = u+a², B = u+b², μ = (1+a²)(1+b²),
Δ = AB−μu = (u−1)(u−a²b²), z = sin²θ, c = 1−z,
Σ = u+a²c+b²s. Use n = (sinθ exp(iφ), cosθ exp(iψ)).
In the statement v = t+r and spin = az dφ+bc dψ.
The ingoing form follows from the Boyer–Lindquist form by adding
(AB,aB,bA) dr/Δ to its time and two angle differentials, respectively,
to obtain (dv,dφ,dψ). Its (v,φ,ψ,r) determinant is −u zc Σ.
The spatial part at dt = 0 is positive by completing the square in the
flat part dr²−2 dr spin + A|dn₁₂|²+B|dn₃₄|², since a²z/A+b²c/B < 1.
The mass term is positive semidefinite. These formulas, or the Cartesian
rank-one update of the flat form, give regular signature through the axes.
The satisfiability witness is proved in ReferenceWitness.lean.
`reference_stationaryVacuum` gives all ten fields for
`reference a b` on {r>0} for every real a,b. `reference_witness` adds
the exact `Close` hypothesis for every positive tolerance. The proof
does not use subextremality. Here is the route through the modules.

* ReferenceData proves the Cartesian identities, including Dᵢr=nᵢ
  (zero for i=0), and completes squares separately in each plane.
  ReferenceChart maps (v,R,z,φ,ψ) to (v−R,Rn) for R>0 and 0<z<1.
  The Jacobian determinant is R³/2. Polar representation in each
  plane followed by continuity from 0<z<1 gives density at both axes.
* ReferenceMetric and ReferencePullback identify the actual Cartesian
  pullback with the ingoing metric. The angular terms use
  |dn₁₂|² = dz²/(4z)+z dφ² and its counterpart for c. The determinant
  is −uΣ²/4, including Δ=0. ReferenceRadial transfers determinant and
  inverse pairings back by the Jacobian and continuity. In Cartesian
  coordinates `Ref.det`, `Ref.radial` and `Ref.time_radial` give

      det g = −Σ²/r⁴,    Fρ = g⁻¹(dr,dr) = Δ/(uΣ),    g⁻¹(dt,dr) = μ/Σ.

  Use these lemmas directly in §2. Nullness at r=1 is `Ref.null`.
* ReferenceJet keeps each coefficient with proved Σ-scaled partials in
  R,z. For the curvature computation the mass m is independent of a,b.
  Use h=m/Σ² and d=4RzcΣ. ReferenceConnection and ReferenceLowered
  verify the table C=dΓ by lowering its first index. Its trace is
  d ∂log(RΣ). ReferenceRicci proves the vanishing of the polynomial
  contractions for the upper triangle and the interchange of indices.
  ReferenceVacuum identifies the contraction with d² Ric in the
  repository's index order. The merged
  `ricci5_eq_zero_of_dense_chart_pullback` transfers this to the axes.
  No inverse spin or inverse horizon polynomial enters the proof.

The separate exact check in `checks/reference.py` works in (t,r,z,φ,ψ),
calls z `s`, and checks all 25 ordered contractions over ℤ[r,z,a,b].
It is independent of the Lean proof.

The underlying separation is classical
[Frolov–Stojković, (3.11)–(3.19)](https://arxiv.org/abs/gr-qc/0301016).
For any null geodesic at a radial tangency with p(T)=0, use the exterior
diagonal radial gauge above. The angular covector on the unit round sphere
has squared norm K, with P,Q its evaluations on the two plane rotations.
Twice the geodesic Hamiltonian times Σ is

    Δ pᵣ²/u + K + N/Δ,
    N = (b²−a²)(B P²−A Q²) − μ(bP+aQ)².

This follows by rank-one inversion of the time-angle block. On the free
chart K = pθ² + P²/z + Q²/c. The round norm and both evaluations are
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
and the conditional test set stays empty under small C⁰ errors. One
also needs F>0 in `strictLevel`. The reference has a positive infimum
of F on this tail since F tends uniformly to one. Its inverse is bounded
by compactness and uniform convergence to Minkowski. Use inversion
continuity uniformly on the compact closure of this matrix family.

## 2. Control the collapsing null cone

Put ρ = r−1, Lρ = grad ρ, Fρ = g(Lρ,Lρ), Hρ = Hess ρ.
Use Nρ = ∂ρ at fixed time and angles (not the affine null field).
Reference Fρ = Δ/(uΣ), so ∂ρ Fρ at zero is 2(1−a²b²)/Σ > 0.
Nullness gives Fρ = ρ fρ with

    fρ(t,ρ,n) = ∫₀¹ (∂ρ Fρ)(t,τρ,n) dτ.

On a thin outer shell fρ is uniformly positive and C¹-close to its
reference by the C² bound. Since Lρ⁰>0 at zero, Analysis.md §1 gives
total geodesy, hence Hρ vanishes on pairs of level tangents at zero.
This uses only the horizon data and vacuum, before constructing a germ.

Take Xρ = Lρ−Fρ Nρ tangent to levels. By 2Hρ(Lρ,·) = dFρ,

    Hρ(Xρ,Xρ)/ρ = (Lρ fρ − fρ²)/2 − ρ fρ Nρ fρ + ρ fρ² Hρ(Nρ,Nρ).

At the reference horizon Lρ is a combination of T and the two rotations,
so Lρ fρ = 0 there. Consequently Hρ(Xρ,Xρ) ≤ −c₀ρ uniformly by
shrinking the shell and tolerance. For tangent Y with dt(Y)=0 the
metric is uniformly positive. Since Xρ⁰ = Lρ⁰ > 0 each nonzero null
tangent rescales to Xρ+Y. The identities

    g(Xρ,Xρ) = −Fρ + Fρ² g(Nρ,Nρ),     g(Xρ,Y) = −Fρ g(Nρ,Y)

give |Y| ≤ C₂√ρ by the spatial lower bound and Young's inequality.
All vector and operator norms here are Euclidean. Choose constants as
follows for the fixed spin pair.

1. Put c₀ = ((1−a²b²)/(1+max(a²,b²)))². The limiting reference
   quotient is ≤ −2c₀. Choose ε₀ giving uniform inverse bounds and
   a uniform spatial lower bound on [1,2]. An entrywise matrix error ε
   gives operator error ≤ 5ε. Radial differentiation contracts with
   (0,n). The first two derivatives of r,n are bounded on this annulus.
   Differentiate g⁻¹g=I twice and use the integral formula to get
   O(ε) errors in fρ and dfρ without uniform third derivatives.
2. Fix d≤1/2 positive and reduce ε₀ so on 0≤ρ≤d one has fρ≥√c₀,
   Lρ⁰≥1/2, Fρ g(Nρ,Nρ)<1/2 and Hρ(Xρ,Xρ)/ρ≤−c₀ (extended value at
   zero). Use C⁰ comparison of the entire quotient formula with the
   reference. For P=I−(0,n)⊗(0,n), constant on rays, fix C₁≥1 bounding
   ∂ρ(P Hρ P) in operator norm. This is a C² bound. Fix M≥1 bounding
   |Xρ| and C₂≥1 as above, uniformly over this comparison class.
   Total geodesy gives ‖P Hρ P‖≤C₁ρ. With C*=C₁(2M C₂+C₂²),
   `mixed_error` bounds 2Hρ(Xρ,Y)+Hρ(Y,Y) by C*ρ√ρ.
3. Fix δ=min(d,(c₀/(2C*))²). Now Hρ(Xρ+Y,Xρ+Y)≤−c₀ρ/2 on
   (0,δ]. Select ε≤ε₀ for the compact complement [1+δ,2+μ] and the
   tail of §1, preserving Fρ>0 and the strict conditional sign. Also
   require ε<1/40 for eventual speed control and ε<max(a²,b²)/2
   to keep g(T,T)>0 at a reference horizon maximizer.
4. Only now take the metric and construct its own germ. Compactness
   modulo T allows a two-sided neighborhood in U depending on that
   metric. No comparison on its inner half or prescribed germ width
   enters the estimates.

## 3. Produce a periodic germ

Use the exterior construction in Analysis.md §§1–4. Its internal
target `ExteriorGermGoal` keeps a smooth field V on a radial band
and a `HorizonTube` inside that band. Start with the signed geodesic
coordinates on a larger neighborhood. After proving Killing on the
positive side, take a uniform radial subband, then a narrower product
tube inside that band. It still contains a smaller radial band by
compactness modulo T. Neither radial band need be preserved by V.

Write s for signed affine parameter and N = ∂s. Time translation and
the V-flow act by (s,p) ↦ (s,ψ(p)), commute and are complete on the
common product tube. V is Killing for s>0. Integrate along these
trajectories and take limits to s=0 for the isometry of the full
tangent form. **No isometry for s<0 is needed or asserted.** On the
horizon g(N,·)=ω with ω(V)=1, and q is the induced degenerate form.
The `HorizonTube` lemmas prove preservation of N by differentiating the
product laws. They give invariance and positivity of `sectionForm`,
the restriction of g+g(N,·)². Indeed, subtract a multiple of V to
remove the time component and use spatial positivity. The added square
detects the remaining radical. Thus both flows act isometrically on the
compact Riemannian time quotient S¹×S³ of the horizon.

Their closure in this isometry group is a compact connected abelian
Lie group, hence a torus. Its dimension is at least two because V is
null and nonzero while g(T,T)>0 somewhere. The torus acts smoothly by
the same product formula on the quotient tube. The compact Riemannian
isometry group theorem gives smooth evaluation and convergence in C¹
on the horizon. Thus on every fixed closed subinterval of the tube the
pullback identity passes to the closure on s≥0. This step uses no
compactness theorem for Lorentzian isometry groups.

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
The lifted flow commutes with T since the bracket lifts, with no
rationality assumption on the original generators.

As an independent check, one may instead use the compact Cauchy
horizon approach of [Petersen, Thms 1.2 and 1.4](https://arxiv.org/abs/1903.09135)
and [Hounnonkpe–Minguzzi, Cor. 2](https://arxiv.org/abs/2506.20004).
In the small time quotient, inner levels are spacelike. Monotonicity of
ρ and bounded speed on each compact inner slab parametrized by ρ force
crossing of a fixed inner slice in one direction. No causal curve can
return across it. The horizon generators miss the slice. So do complete
orbits on each small **outer** level, where Xρ is tangent and timelike
by §2. These curves are inextendible since their vector fields have no
zeros on their compact levels. This explains the outer exclusion from
the development. The direct proof above uses no inner evolution.

## 4. Continue and integrate

Extend the germ's Killing first jet along each fixed (t,n) radial line
by the linear Killing transport equation. This gives a single smooth
stationary candidate at every finite radius. If the supremum of radii
through which it is Killing is finite, the regular level there satisfies
strict T-null convexity from Sections 1–2, with known side r smaller.
Use the argument for `ShellGoal` in Analysis.md, the stationary full-shell
version of [Ionescu–Klainerman, Thm 2.4](https://arxiv.org/abs/1501.01587). On the known side the transported pair
is the actual first jet, by uniqueness from the original band. Thus
the first jet of the shell extension agrees with the pair at a smaller
radius and stays equal by radial ODE uniqueness. This extends the
candidate past the supremum, a contradiction.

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
is complete. On a sufficiently small common product sub-tube lying
inside the initial radial band, the global flow agrees for all times
with the periodic germ by uniqueness and invariance of that sub-tube.
The time-one isometry is the identity there and
therefore everywhere by connectedness and geodesic uniqueness. No
smaller positive period works on the collar. This proves the claim.

## Implementation order and failure tests

See Analysis.md §5 for the order of formalization. In particular,
[Ionescu–Klainerman, Thm 2.22](https://arxiv.org/abs/1501.01587)
modify Kerr locally on one side of a horizon while retaining vacuum
and stationarity but losing extension of the commuting rotational
field. This four-dimensional example tests the scope of our argument.
A local angular cutoff at s=0 would introduce errors at arbitrarily
large weights. Use the entire compact section.

The singly spinning fixed circle, equal spins and zero horizon frequency
are covered by the round norm identity. Extremality kills the positive
lower bound for f. At zero spin the independent horizon direction test
fails. With no null boundary F/ρ can diverge. A trapped zero-energy
orbit confined to a compact radial interval would contradict the strict
turning sign at a minimum on its normalized invariant closure. No such
sign is asserted for arbitrary rings or arbitrary smooth exteriors.
