# Quantitative all-spin area-metric estimates for circular Einstein–de Sitter geometries

## External problem and exact claim

The motivating problem is Conjecture 1.3 in Allen Juntao Fang,
[*On the uniqueness of Kerr-de Sitter spacetimes*](https://arxiv.org/abs/2509.05789),
arXiv:2509.05789v1 (2025): stationary vacuum black-hole rigidity for a positive
cosmological constant. This package proves a priori estimates for its
axisymmetric circular reduction with precisely one connected event horizon and
one connected cosmological horizon, not the conjecture itself.
Fang's Theorem 2.4 establishes a second rotational Killing field under
two-sided assumptions; his Remark 2.5 explicitly identifies the absence
of a positive-Λ counterpart of the Carter–Robinson theorem as the
remaining obstruction even after this rotational symmetry is known.
The global meridian comparison below controls the compact orbit
geometry of that axisymmetric problem, and the twist/curvature
estimates supply a coercivity regime without imposing the
near-horizon compatibility or a prescribed background metric.

The sole headline is `Claim.areaMetricEstimates` in `Statement.lean`, proved
by `areaMetricEstimates` in `Solution.lean`. Let the orbit rectangle be
`[0,π] × [0,π]` with modulus μ>0, U the lapse, V the axial radius,
Y the twist, a the base conformal exponent, and ω the shift. The actual
circular metric is

```
g₄ = exp(2a)(μ² dx² + dy²) + V²(dφ−ω dt)² − U² dt² .
h₂ = exp(2a)(μ² dx² + dy²).
γ₂ = V² h₂.
ρ = U V.
G₃ = γ₂ + ρ² dθ².
```

The hypothesis includes the four scalar cosmological Routhian equations
(`Routhian.VacuumFields.Solves`) and the inverse twist relation
(`VacuumFields.IsShift`) from the already adopted area-and-tube package.
In addition, `CircularEinsteinPoint` requires an actual smooth torsion-free
metric-compatible covariant derivative on a four-dimensional manifold,
the actual Ricci tensor equation Ric(g₄)=Λg₄, and the corresponding circular
coordinate expression at a chart point over every interior point.
In particular, the trace-free Einstein constraints are *derived from*
this Ricci tensor, not given as extra Hessian equations.

The explicit boundary regularity is a positive smooth profile
U=sin(x)u, V=sin(y)v, with u,v,a even by reflection at all four walls;
Y and ω are smooth and even at the two horizon walls. Elementary flatness
requires v=exp(a) at the two open axes, where Y=−4J and +4J, respectively.
The profiles and reflections are given in the Lean hypotheses; they are
not asserted to have been derived from a general four-dimensional
stationary black hole satisfying only Fang's conditions.

Write A_b,A_c for the two genuine horizon area integrals
2π ∫ V exp(a) dy at x=0,π, and d₁₂ for the separation of the two
collapsed **axes** (y=0 and y=π) in the intrinsic area distance of γ₂.
The two horizon meridians join the same pair of collapsed axes. At an interior point write d for
the smaller area distance to either collapsed axis. In the area metric,
the hyperbolic-target energy is

```
E = (|d(2 log V)|²_γ + V⁻⁴ |dY|²_γ)/2 .
```

The claim simultaneously establishes:

* A_b,A_c>0 and d₁₂ = min(A_b,A_c)/(2π). Thus the smaller horizon
  meridian realizes the global axis-to-axis area distance.
* With H=min(A_b,A_c)/(4π), ΛH≤1 and
  `4 J² ≤ H²(1−ΛH)(1−ΛH/3)`. This is the sharp numerical
  positive-Λ area–angular-momentum bound on the smaller horizon,
  obtained without a separately assumed MOTS stability operator.
* d² E ≤ 24, 0.0296 √Λ d ≤ V, V² ≤ 2156 d, and
  V ≤ (2156/0.0296)/√Λ.
* |j|_h ≤ 1.3×10²² |J|/(Λ^(5/2) min(A_b,A_c)^4),
  where j=V⁻² dY.

These estimates hold at every interior orbit point and impose no smallness
condition on J or distance from a particular Kerr–de Sitter solution.
The same theorem also proves the following consequence of the explicit
angular momentum threshold

```
|J| ≤ 10⁻²³ Λ³ min(A_b,A_c)^4 .
```

There is a single normalization constant C such that, with σ=C−log ρ,
n=Λ/3+|dσ|²_h/4 and e the real Gauss-curvature defect Λ/3−K_h,

```
σ ≥ 0, n>0,
Λ σ/(3 n) ≤ 8.34,
|j|²_h/4 ≤ (507/40000)n,
e ≥ −(127/100)n
```

throughout the interior. The last expression for e in the formal claim
uses the vacuum Gauss equation, and its identification is proved in the
native curvature calculation. The cone supplies pointwise quantitative
bounds for a curvature-rigidity argument; it does not assert vanishing of
a curvature defect, Petrov type D, or the existence of a global isometry.

The constants yield a local Hermitian coercivity criterion in the
unboosted physical frame, verified below. In unboosted Wirtinger variables
let L=(∂_μ log(UV)),
S_z=∂_μ log(V/U), j_z=V⁻²∂_μY and N=e^(2a)n, with
∂_μ=(μ⁻¹∂_x−i∂_y)/2. The real curvature identity is
e=e^(−2a)(N−|S_z|²+|j_z|²). Thus the cone supplies
|L|²<N, |j_z|²≤(507/40000)N and |S_z|²≤(227/100)N+|j_z|².
These are inputs for the separate coercivity and flux argument,
not a claim that every solution belongs to the previously adopted
all-spin coefficient tube. In fact the rescaled rotation estimate
gives |j|_h≤0.13√Λ and hence |j_z|²≤0.012675N; the latter together with
e≥−1.27n implies |S_z|²≤2.282675N.
The theorem also establishes the unboosted Hermitian coefficients
directly in physical units. Write `l=e^(−a)L`, `s=e^(−a)S_z`,
`j₀=e^(−a)j_z`; these are built from the genuine first derivatives
and satisfy |l|²<n and |s|²≤(227/100)n+|j₀|². The exact diagonal
and cross entries are

```
K₁₁ = (3/2)n − |j₀|²/4 − |s+i j₀|²/16,
K₂₂ = (3/2)n − |j₀|²/4 − |conj(s)+i conj(j₀)|²/16,
K₁₂ = (1/2)l conj(s) − |j₀|²/4.
```

Both diagonal entries are at least 6n/5 and
K₁₁K₂₂−|K₁₂|²≥n²/4. This is a verified strict positive-definite
unboosted coefficient matrix, with actual physical derivatives,
rather than a postulated coercivity hypothesis. The proof uses only
the sharper geometric cone: |j₀|²≤507n/40000,
|s|²≤91307n/40000, elementary squares for both diagonals, and
|K₁₂|²≤|l|²|s|²/2+|j₀|⁴/8≤23n²/20.
Positive rescaling by exp(2a) gives the corresponding flat conformal
coefficients. The uniform bound is local in the actual geometry;
the global defect-vanishing integration is not asserted here.

The remaining rigidity steps include constructing the reflected,
axis-regular Coulomb gauge, proving the appropriate Bianchi/flux
identities for this geometry and applying them without extra
boundary-compatibility assumptions.

The slow-spin threshold is very small and is not a claim about the
entire physically small-rotation range. The all-J horizon inequality
established here gives min(A_b,A_c)≤4π/Λ, so the threshold here is at
most 10⁻²³(4π)^4/Λ, approximately 2.5×10⁻¹⁹/Λ. The small factor results
from the explicit area-distance, Hardy and Bernstein constants, in
particular the factors 2156² and 0.0296⁻⁵. No geometric closeness
hypothesis is used, but the bound on angular momentum is quantitative
and quite restrictive.

## Proof architecture

* `AreaDistance` gives the actual lengths of smooth arcs in the area
  metric and the infimum over chains. Compactness, reflection, minimizing
  geodesics, their regularity and control at the collapsed axes are proved
  using the metric itself. `OpticalMeridianSeparation` proves the
  separation lower bound by native wavefront transport and focusing;
  no distance bound is stipulated. The upper bound traverses the smaller
  horizon meridian and adjoins zero-length arcs along the collapsed axes.
* `HorizonGraphVariation` varies that very distance-minimizing
  meridian through all smooth positive transverse graphs, obtaining
  its full second variation (the reflected length is locally
  minimized on both sides). `NativeHorizonSharpSpin` combines the
  axial and conformal Einstein equations before passing to the
  closed horizon, cancelling the singular lapse term; smoothness and
  the genuine shift relation factor Y_y=V³H₁ through both poles.
  Substitution of the test ξ=f/(μ exp a), for arbitrary smooth positive
  f, turns the second variation into the scalar index form.
  `HorizonSharpSpinIndex` sets s=−1+∫₀ʸ V exp(a)/H and
  f=√(1+k²s²), with H=area/(4π). It evaluates the exact total
  derivative and nonnegative square in the original coordinate,
  including both poles. The resulting inequality
  0≤H−ΛH²−4kJ+k²(H−ΛH²/3) for every real k is optimized with the
  previously adopted `AxisymmetricHorizonBound.minimize`. No
  separately assumed positive supersolution, inverse area chart,
  or stability inequality is used in the headline.
* `EinsteinConstraints`, `ConformalBaseCurvature` and the subsequent
  warped-calculus modules identify curvature from the actual four-metric.
  The energy equations, nonnegative warped Ricci curvature, distance
  support, index forms and comparison bounds yield the
  Cheng–Yau/Hardy estimates in `NativeAreaMetricEstimates`.
* `NativeBernsteinEstimate` closes the global rotation bound using the
  twist equation, elementary flatness, the boundary trace and the energy
  bounds. The constant is a certified rational number, not numerical
  floating-point evidence.
* In the physical (not area) metric, `NativeWeylBarrier` derives the real
  Bochner identity for e−|j|²/2+4.1Mσ with M=Λ/100. Completing its Hessian
  squares in `RealBarrierAlgebra` gives the required real differential
  inequality. This uses the reduced field equations and the native
  horizontal Einstein equation, without a fourth-order Weyl/Bianchi
  hypothesis.
* `OrbitBarrierMinimum` uses the divergence of σ at the actual four
  boundary rods to attain an interior minimum and prove the negative
  curvature floor e≥−0.021Λ−2M−4.1Mσ. The minimizing geodesic for
  the smooth reflected physical metric, its boundary avoidance, and the
  weighted index inequality establish the orbit diameter estimate in
  `WeightedOrbitDiameter`.
* `NativeDensityGap` integrates the density Hessian along those genuine
  minimizing curves. Its ODE comparison and Wronskian bound produce
  Λ σ/(Λ+3|dσ|²/4) ≤ 8.34. `NativeSlowRotationCone` combines this
  inequality, the all-J Bernstein estimate, and the curvature floor.
  The decimal constants are exact rationals throughout.
* `UnboostedCoercivity` turns the sharper spin bound and real curvature
  identity into the explicit positive minors above, as a final part
  of the same closing `areaMetricEstimates` proof.

| Claim component | Closing verification declaration |
|---|---|
| Exact axis distance and positive horizon areas | `optical_meridian_separation`, `meridian_upper` (private), `meridian_integral_positive` |
| Energy and axial-radius estimates | `native_all_j_area_metric_estimates` |
| All-J twist bound | `native_all_j_rotation_bound` |
| Physical orbit diameter and normalized density bound | `native_orbit_diameter`, `native_density_gap` |
| Horizon graph index and sharp area–angular-momentum bound | `horizon_graph_second_minimum`, `horizon_index_sharp_spin`, `native_horizon_sharp_spin` |
| Negative real curvature floor and slow cone | `native_negative_weyl_floor`, `native_slow_rotation_cone` |
| Physical complex derivative and positive Hermitian minors | `physicalWirtinger_normSq`, `physicalWirtingerTwist_normSq`, `unboosted_positive` |
| All conclusions over the same manifold/fields | `areaMetricEstimates : Claim.areaMetricEstimates` |

## Nonvacuity and scope

A geometric example of the input assumptions is the nonrotating Nariai
interior at Λ=μ=1. On the open exterior rectangle and two local cyclic
coordinates, take U=sin x, V=sin y, a=0, Y=ω=0 and J=0. Then u=v=1,
all prescribed reflections and elementary-flatness conditions hold, and
the twist relation is the zero differential. The reduced equations reduce
to U_xx=−U, V_yy=−V and zero cross, conformal, and twist terms. The actual
four-dimensional metric is the local product of the two-dimensional
de Sitter metric dx²−sin²(x)dt² and unit round metric dy²+sin²(y)dφ²,
both of sectional curvature 1; the metric-compatible torsion-free
connection therefore has Ric=g₄. This is an explicit mathematical
satisfiability check of the geometric assumptions, not a separate claim
of global Nariai classification or a formally reconstructed four-manifold.
The theorem quantifies over the fields and actual connections,
rather than a predetermined solution family or independent jets.

### A rotating geometric test of all input conventions

Use Anninos–Hartman, [*Holography at the cosmological horizon*,
arXiv:0910.4587](https://arxiv.org/abs/0910.4587), equations (2.12),
(2.16), (2.18), in length units r_c=1. The following is a written
satisfiability check for the very same hypotheses, not a separate
machine-formalized model-realization theorem. Let χ be a spin-parameter
square with 0<χ<2√3−3 and define

```
λ=(1−χ)/(3+χ), Λ=3λ, B=(3−6χ−χ²)/(3+χ), Ξ=1+λχ.
z=cos θ, D=1+λχ z², H=1+χ z².
Γ=H/B, α=B/D, W=D(1+χ)²(1−z²)/(Ξ² H),
k=−2√χ Ξ/(B(1+χ)).
```

These are their rotating Nariai coefficients (the double-root relation
at r_c=1 gives the displayed λ). Their actual Einstein metric is

```
Γ[−(1−r²)dt²+dr²/(1−r²)+α dθ²]+W(dφ+k r dt)² .
```

Set r=cos x, s(θ)=∫₀^θ √α(η)dη, L=s(π), μ=π/L, y=μs.
Let θ(y) be the smooth increasing inverse. Take U=√Γ sin x,
V=√D (1+χ) sin θ/(Ξ√H), a=log(√Γ/μ), shift=−k cos x.
All polar functions on the right are evaluated at θ(y). The resulting
metric is exactly the circular metric in the claim. Its coordinate chart
on the open rectangle and two unwrapped cyclic coordinates is smooth
and nondegenerate. The genuine Levi-Civita connection satisfies
Ric=Λg, since this is the Einstein rotating Nariai near-horizon
metric of the cited equations.

The positive smooth coefficients √Γ and √D/√H are even at both polar
endpoints. The integral coordinate s has a positive, even derivative
there, so its inverse is smooth with odd reflected displacement at
each endpoint. Consequently V/sin y is positive and smooth on the
closed interval with a smooth reflected extension. Both √Γ and a
are even under these reflections, and the x-reflections of the lapse
profile and shift are immediate. At either pole,
|V_θ|=√((1+χ)/Ξ)=√(Γα); division by dy/dθ=μ√α gives
V/sin y=√Γ/μ=e^a. This checks both elementary-flatness conditions.

Define a globally smooth twist by
```
J=(k/(8 μ))∫₀^π V(y)^3/√Γ(y) dy,
Y(y)=−4J+(k/μ)∫₀^y V(η)^3/√Γ(η) dη.
```
Here the polar functions are extended by their smooth signed
reflections in y. Then Y is independent of x,
Y(0)=−4J, Y(π)=+4J, and J≠0. The derivatives
Y_y=kV³/(μ√Γ), Y_x=0 and shift_x=k sin x, shift_y=0
verify `dragForm` with precisely the sign and power in this package.
In this orientation J=+(1/8)∫ μ⁻¹(V³/U) shift_x dy.
In fact, the area and angular momentum have the expected exact magnitudes:
```
A_b=A_c=4π(1+χ)/Ξ,
J=−√χ(1+χ)(1−λ)/(2Ξ²).
```
The first follows from V√Γ√α=(1+χ)sin θ/Ξ. For the second,
changing the twist integral to z=cos θ gives
J=−√χ(1+χ)²/(4Ξ²) times
∫₋₁¹ D(1−z²)/H² dz. The exact identity
```
D(1−z²)/H² = λ (z(1−z²)/H)' + (1−λ)(z/H)'
```
evaluates this integral as 2(1−λ)/(1+χ).
Thus with m=(1+χ)(1−λ)/2, the chosen orientation gives
J=−m√χ/Ξ², the opposite sign of the conventional positive-spin
Kerr–de Sitter charge. Reversing the Komar orientation changes
both J and the twist by a sign. The estimates depend only on |J|
and the squared twist norm.

For an explicit independent check of all four reduced equations, use s
as variable, u=√Γ and V>0 on the interior. The equation for Y is
immediate since (U/V³)Y_y=(k/μ)sin x is independent of y.
Multiply the remaining residuals by μ², also divide the U equation
by sin x. They are
```
V_ss+(u_s/u)V_s+k² V³/(2u²)+Λu²V=0,
u_ss−u+u_s V_s/V−k²V²/(2u)+Λu³=0,
(log u)_ss−u_s V_s/(uV)−k²V²/(4u²)=0.
```
To check directly, dz/ds=−√P with P=(1−z²)D/B, so the second
s-derivative of f(z) is P f_zz+(P_z/2)f_z. For a positive squared
function Q, the second s-derivative of its square root divided by
that square root is
P (Q_z/Q)_z/2+P(Q_z/Q)²/4+P_z(Q_z/Q)/4.
Substitution of Q=Γ and Q=W in the three equations, dividing the
first by V and the second by u, reduces them to rational functions
of χ,z. Their numerators are identically zero (also checked by
exact symbolic rational cancellation). This simultaneously checks
the angular momentum, inverse twist, metric and Routhian conventions,
without imposing any of the claimed inequalities.
For an explicit nonzero test of the slow-spin condition take χ=10⁻⁴⁴.
Then Λ>3/4 and A_b=A_c>4π>12, whereas |J|≤√χ=10⁻²².
The threshold 10⁻²³Λ³min(A_b,A_c)^4 exceeds
10⁻²³(3/4)^3·12^4, which exceeds 10⁻²².
Thus the nonzero-spin conditional cone is not vacuous either.
The rotating Nariai example depends on a single angular coordinate
for its axial radius and twist; it therefore does not test a generic
nonzero two-dimensional curl or establish a gauge or Bianchi identity.

## Prior-art comparison

* [Fang, arXiv:2509.05789v1](https://arxiv.org/html/2509.05789v1),
  Conjecture 1.3 and Theorems 2.2, 2.6 (see also the introductory
  Theorems 1.7 and 1.8), uses two-sided unique continuation with
  compatibility of the bifurcate horizons or a smallness condition on
  the Mars–Simon tensor in a region. The current result concerns
  quantitative area and twist estimates from a circular reduction
  without assuming those rigidity or perturbation conclusions.
* [Baohua Tian, arXiv:2612.29932v1](https://arxiv.org/abs/2612.29932),
  classifies axisymmetric static triples on S²×I with two nondegenerate
  horizons, using conformal coordinates and a Weyl maximum principle.
  In particular, Proposition 3.3 proves the strictly stronger static
  sign e=Λ/3−K_h>0, while the self-dual eigenvalue argument in
  Propositions 3.6 and 3.8 yields static curvature rigidity. That
  argument does not cover a rotating Lorentzian twist. We do not
  port the static sign assertion to rotation: the real Bochner
  barrier here includes all twist terms and obtains a relative
  lower bound e≥−1.27n instead, sufficient for the unboosted
  two-current coefficient estimates.
* [Peter Hintz, arXiv:1702.05239v2](https://arxiv.org/abs/1702.05239),
  Ann. Henri Poincaré 19 (2018), 607–617, proves uniqueness under
  closeness to a nondegenerate Reissner–Nordström–de Sitter solution
  by nonlinear stability. The present a priori estimates make no
  such geometric closeness assumption; conversely they do not supply
  that global uniqueness theorem.
* [Peraza–Reiris, arXiv:2407.16960v1](https://arxiv.org/html/2407.16960v1),
  Estimate 1 (citing Proposition 9), bounds normalized axial and twist
  gradients and the determinant-radius gradient by inverse boundary
  distance in the zero-Λ conformal orbit metric. It uses a positive
  harmonic determinant radius. Here Λ>0 gives instead
  Δ_γ ρ=−2ΛV⁻²ρ and the additional positive potential
  2ΛV⁻² in the warped Ricci tensor. Our explicit bound concerns
  distance to the collapsed axes of γ₂=V²h₂, with reflected smooth
  horizons traversable in the comparison geometry. The proofs use
  that geometry to give the two-sided axial-radius comparison and a
  global twist bound linear in |J| with explicit horizon-area
  dependence. These are not consequences of the stated zero-Λ
  inverse-boundary-distance estimate.
* [Bing-Long Chen, arXiv:1606.00543](https://arxiv.org/abs/1606.00543),
  Theorem 1.3, bounds curvature locally in four-dimensional Einstein
  spacetimes with a timelike Killing field; the bound uses the
  Riemannian metric from that field and an unspecified universal
  constant. [Anderson, arXiv:gr-qc/0001091v3](https://arxiv.org/abs/gr-qc/0001091),
  gives an earlier stationary vacuum curvature estimate away from
  the boundary. In contrast the lapse in the present circular metric
  is not the norm of a globally timelike stationary Killing field
  (ergoregions are allowed), and the distance is in the axial area
  metric with two collapsed axes. Neither result as stated gives the
  explicit global combination here.
* [Gabach Clément–Reiris–Simon, arXiv:1501.07243v2](https://arxiv.org/abs/1501.07243),
  Theorem 1.1, gives a sharp area–angular-momentum inequality for
  stable axisymmetric MOTS under the dominant energy condition and
  Λ>0. The same numerical bound is not a new MOTS inequality: the
  distinction here is that it follows on the smaller horizon from
  the global circular-vacuum distance equality, by actual closed
  meridian variations rather than a supplied MOTS stability operator.
  The established repository package `AxisymmetricHorizonBound`
  proves the more general charge-bearing algebraic consequence for
  a positive area-gauge stability supersolution and either sign of Λ.
  Its algebraic optimization is reused here. We prove neither its
  general MOTS hypotheses nor a new saturation characterization.
  The all-interior axial/twist bounds and curvature cone are separate
  global estimates not furnished by the quoted horizon theorem.
* [Alexakis, arXiv:2612.32747v1](https://arxiv.org/html/2612.32747v1),
  Section 4, extends the rotational Killing field argument to arbitrary
  Λ and suitable wave-type matter. Its global uniqueness statement
  there remains for Λ=0; it does not provide the compact rotating
  positive-Λ orbit-distance and field estimates here.
* [Huang–Li–Li–Zhu, arXiv:2611.16853v1](https://arxiv.org/html/2611.16853v1),
  Section 4 and Proposition 4.1, compare null areas after Harrison
  transformation in an asymptotically flat vacuum setting. Their
  comparison uses enclosing spheres with positive outward expansion,
  not the intrinsic distance between collapsed axes in a circular
  positive-Λ model.
* [Carrasco–Mars, arXiv:0711.1299v2](https://arxiv.org/abs/0711.1299),
  obtains exclusion of marginally outer trapped surfaces from regions
  where a stationary or static Killing field is timelike, under
  barrier and energy assumptions. This addresses location of MOTS
  rather than the explicit positive-Λ comparison of two horizons.
* [Borghini–Mazzieri, arXiv:1711.07024v3](https://arxiv.org/abs/1711.07024),
  obtains horizon area bounds and rigidity of static positive-Λ
  metrics. The actual twist term and angular dependence in the
  present estimates are outside those static hypotheses.
* [McCormick, arXiv:2612.13691v1](https://arxiv.org/abs/2612.13691),
  constructs static positive-Λ geometries with multiple black-hole
  horizons inside a cosmological horizon. The rectangular model
  here specifically has one event horizon and one cosmological
  horizon. No uniqueness claim allowing disconnected event horizons,
  or implying exclusion of the many-horizon examples, is made.
* [Han–Khuri–Weinstein–Xiong, arXiv:2608.23325v2](https://arxiv.org/abs/2608.23325)
  prove an asymptotically flat stationary vacuum multi-horizon
  nonexistence theorem via singular harmonic maps and Weyl-factor
  inequalities. Their setting is Λ=0 and not the compact positive-Λ
  orbit rectangle treated here.
* [Padhi, Zenodo, November 2026](https://doi.org/10.5281/zenodo.24146364)
  is an unverified manuscript claiming full-range nonlinear stability
  under small initial-data perturbations. The record explicitly says that its
  proof has not been checked by a human expert. Direct author retrieval
  of the record was unavailable at the time of this update. Even the reported stronger conclusion concerns a
  different topology and does not state the present all-J bounds on
  nonlinear reduced fields.
* The adopted `KerrDeSitterAreaAndTubeRigidity` package (PR #1807)
  supplies the field equations, chart and horizon conventions, and
  an all-spin four-current coercivity estimate in a specified
  pointwise tube about the exact subextremal solutions. This work
  obtains global area, twist and curvature bounds from the native
  geometry without assuming membership in such a tube. It does not
  re-assert that adopted headline or claim that every geometry falls
  in the tube.

The exact mathematical delta is the simultaneous all-J global a priori
bounds, their smaller-horizon stability and area–angular-momentum
consequence, and their verified slow-spin curvature cone from the
stated geometric hypotheses. The comparison controls every meridian joining
the axes, including those passing near or along either horizon, by
the smaller horizon area. This is a global geometric minimality
statement in the compact area-distance geometry, beyond a local
curvature or distance-to-boundary estimate. It also supplies the
explicit quantitative inputs for the unboosted Hermitian rigidity
criterion described above without postulating the requisite bounds.
Neither the static classification nor a local Weyl estimate
provides this rotating geometric comparison and twist control.
The still-open steps of the encompassing program include deriving the
global circular rectangle description and its regularity from the full
four-dimensional hypotheses, and converting the cone into full
curvature rigidity and global identification. No such steps are claimed here.

Prior-art check updated 2026-12-28: primary versions of Fang, Tian, Hintz and Han–Khuri–Weinstein–Xiong; current recent/open repository PRs and the project solved-problem catalog; targeted public literature and Hexagon searches. No exhaustive check of unpublished work or inaccessible records is claimed.
