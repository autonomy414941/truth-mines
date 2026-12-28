# Quantitative all-spin area-metric estimates for circular Einstein–de Sitter geometries

## External problem and exact claim

The motivating problem is Conjecture 1.3 in Allen Juntao Fang,
[*On the uniqueness of Kerr-de Sitter spacetimes*](https://arxiv.org/abs/2509.05789),
arXiv:2509.05789v1 (2025): stationary vacuum black-hole rigidity for a positive
cosmological constant. This package proves a priori estimates for its
axisymmetric circular reduction, not the conjecture itself.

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
2π ∫ V exp(a) dy at x=0,π, and d₁₂ for their separation in the intrinsic area
distance of γ₂, with its axes collapsed. At an interior point write d for
the smaller area distance to either collapsed axis. In the area metric,
the hyperbolic-target energy is

```
E = (|d(2 log V)|²_γ + V⁻⁴ |dY|²_γ)/2 .
```

The claim simultaneously establishes:

* A_b,A_c>0 and d₁₂ ≥ min(A_b,A_c)/(2π).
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
|j|²_h/4 ≤ (121/400)n,
e ≥ −(127/100)n
```

throughout the interior. The last expression for e in the formal claim
uses the vacuum Gauss equation, and its identification is proved in the
native curvature calculation. The cone supplies pointwise quantitative
bounds for a curvature-rigidity argument; it does not assert vanishing of
a curvature defect, Petrov type D, or the existence of a global isometry.

## Proof architecture

* `AreaDistance` gives the actual lengths of smooth arcs in the area
  metric and the infimum over chains. Compactness, reflection, minimizing
  geodesics, their regularity and control at the collapsed axes are proved
  using the metric itself. `OpticalMeridianSeparation` proves the
  separation bound by native wavefront transport and focusing; no distance
  bound is stipulated.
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
Nonzero angular momentum is not restricted by the first group of
estimates. The theorem quantifies over the fields and actual connections,
rather than a predetermined solution family or independent jets.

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
  That static classification does not include arbitrary rotating
  Routhian fields. Here the twist enters the curvature, comparison and
  gradient inequalities, with a quantitative consequence for nonzero J.
* [Peter Hintz, arXiv:1702.05239v2](https://arxiv.org/abs/1702.05239),
  Ann. Henri Poincaré 19 (2018), 607–617, proves uniqueness under
  closeness to a nondegenerate Reissner–Nordström–de Sitter solution
  by nonlinear stability. The present a priori estimates make no
  such geometric closeness assumption; conversely they do not supply
  that global uniqueness theorem.
* [Han–Khuri–Weinstein–Xiong, arXiv:2608.23325v2](https://arxiv.org/abs/2608.23325)
  prove an asymptotically flat stationary vacuum multi-horizon
  nonexistence theorem via singular harmonic maps and Weyl-factor
  inequalities. Their setting is Λ=0 and not the compact positive-Λ
  orbit rectangle treated here.
* [Padhi, Zenodo, November 2026](https://doi.org/10.5281/zenodo.24146364)
  is an unverified manuscript previously identified in the review of
  PR #1807 as claiming full-range nonlinear stability under small
  initial-data perturbations. Its direct record could not be retrieved
  in this update. Even the reported stronger conclusion concerns a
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
bounds and their verified slow-spin curvature cone from the stated
geometric hypotheses, rather than a local estimate, a static
classification or a weakened restatement of general black-hole rigidity.
The still-open steps of the encompassing program include deriving the
global circular rectangle description and its regularity from the full
four-dimensional hypotheses, and converting the cone into full
curvature rigidity and global identification. No such steps are claimed here.

Prior-art check updated 2026-12-28: primary versions of Fang, Tian, Hintz and Han–Khuri–Weinstein–Xiong; current recent/open repository PRs and the project solved-problem catalog; targeted public literature and Hexagon searches. No exhaustive check of unpublished work or inaccessible records is claimed.
