# All-spin smaller-horizon meridian minimality and sharp area–spin bound

## Exact claim and scope

The parent problem is the positive-cosmological-constant rotating
Carter–Robinson step discussed in Fang, arXiv:2509.05789v1,
Conjecture 1.3 and Remark 2.5. We establish a geometric comparison
valid at every angular momentum, without a small-spin or near-background
assumption. We do not establish the entire stationary uniqueness
conjecture or curvature-defect vanishing. In particular no
unconnected slow-rotation cone or auxiliary Bochner estimate is included.

`Claim.horizonMeridianAreaSpin` is proved by
`horizonMeridianAreaSpin` in `Solution.lean` (the fully qualified theorem is
`TruthMines.Results.KerrDeSitterAreaMetricEstimates.horizonMeridianAreaSpin`).
In the closed circular orbit rectangle [0,π]², write

    g₄ = exp(2a)(μ² dx² + dy²) + V²(dφ−ω dt)² − U² dt²,
    h₂ = exp(2a)(μ² dx² + dy²),
    γ = V² h₂,     ρ = U V,     j=V⁻² dY.

The statement assumes μ,Λ>0, the smooth reflected positive profiles
U=sin(x)u and V=sin(y)v, smooth a, Y and ω, elementary-flat polar
axes and the genuine inverse twist relation with axial constants
Y(x,0)=−4J and Y(x,π)=4J. It includes the reduced cosmological
Routhian equations and the actual four-dimensional Einstein
equation Ric(g₄)=Λg₄, realized by an adapted chart of a smooth metric
with an actual smooth metric-compatible torsion-free covariant
derivative at every interior orbit point. These are compatible
hypotheses of the statement. It does not derive the general
four-dimensional-to-circular-rectangle description or every
reduced equation from the Ricci hypothesis. The trace-free
horizontal Einstein curvature identities used in the proof are
nevertheless derived from the actual Ricci tensor.

Let A_b,A_c denote the actual integrals 2π∫ V exp(a) dy on x=0,π.
Let d₁₂ be the length infimum in the actual γ metric between
the collapsed axes y=0,π, using the continuous length density
W=V exp(a) at the rods. The conclusions are

    A_b,A_c > 0,
    d₁₂ = min(A_b,A_c)/(2π),
    H = min(A_b,A_c)/(4π),
    Λ H ≤ 1,
    4 J² ≤ H²(1−Λ H)(1−Λ H/3).

For a regular meridian in the t=constant spatial metric h₂+V²dφ²,
its surface of revolution has area 2π times its γ-length. Hence
the smaller horizon has least area in the axisymmetric meridian
comparison class joining the two axes. The formal claim concerns
this intrinsic orbit-distance assertion, not every embedded
surface in a global homology class.

The numerical area–angular-momentum inequality is the known sharp
positive-Λ horizon bound. The advance is proving the relevant
global area minimality and closed meridian index inequality in the
rotating circular vacuum geometry, and deriving the sharp horizon
bound without separately assuming MOTS stability. We do not
establish a new general MOTS inequality or characterize equality.

## Proof

* `Optical.tensor_identity` in `OpticalCurvature.lean` derives the full optical tensor
  K_γ γ+Hess_γ(ρ)/ρ=2(*d log V)⊗(*d log V)+(*j)⊗(*j)/2.
  The rotating twist summand is retained and is nonnegative.
  This is a tensor identity from the native Ricci, reduced and
  twist equations, not a postulated sub-static inequality.
* The collapsed area metric has actual intrinsic length infima.
  The compactness, minimizing-geodesic, reflection and genuine
  axis endpoint regularity modules establish smooth meridians
  when an axis-to-axis distance would be shorter than both
  horizon meridians; a minimizing path is not stipulated.
  `optical_meridian_separation` in `OpticalMeridianSeparation.lean` uses
  native optical wavefront transport, focusing and length
  nonincrease along the actual deformed paths. On the compact
  minimal locus a rod-test maximum would lie in an interior band;
  the genuine optical flow would move it toward a larger
  rod-test value without increasing distance, a contradiction.
  The flow is regularized through the collapsed axis endpoints
  by the actual signed sine factors, not a prescribed endpoint
  variation or an unrelated Euclidean comparison distance.
  Conversely a horizon meridian and zero-length connecting
  arcs on the axes gives the upper bound.
* `horizon_graph_second_minimum` varies the distance-minimizing
  smaller horizon through all smooth positive transverse graphs.
  The paths stay in the closed rectangle for sufficiently small
  displacement; reflections make the length a two-sided local
  minimum even at a boundary horizon. Full differentiation
  gives the actual second variation
  ∫(W_xx ξ²+μ² W (ξ')²) dy≥0.
* `native_horizon_sharp_spin` adds the axial equation to V times
  the conformal equation *before* restricting to the horizon.
  Their singular lapse term cancels; multiplying the remaining
  equation by V³ gives a continuous equation across the closed
  rectangle. The x reflection kills the axial, conformal and
  twist x derivatives at the horizon. The inverse shift relation
  factors the actual twist derivative as Y_y=V³H₁ through both
  poles for a smooth H₁. It follows that
  W_xx=−μ² exp(a)(V_yy+V a_yy+V³H₁²/4+Λ exp(2a)V).
  Elementary flatness extends continuously to the corners,
  and exp(−a)V_y=+1,−1 at the two poles. Substituting
  ξ=f/(μ exp a) gives the full scalar index inequality for
  any smooth positive f.
* `horizon_index_sharp_spin` uses s(y)=−1+H⁻¹∫₀ʸ W and
  f=√(1+k²s²), so s=−1,+1 at the poles. With
  G=exp(−a)V_y f²−k²sV²/H+V exp(−a)a_y f²+ΛH(s+k²s³/3),
  the exact index integrand plus G_y equals
  −[k²V³ exp(a)/(H² f²)+V³H₁²exp(−a)f²/4].
  Subtracting (k/H)Y_y from the bracket leaves the nonnegative
  square V³exp(−a)/f²·(k exp(a)/H−H₁ f²/2)².
  Integration uses the exact pole traces, and gives
  0≤H−ΛH²−4kJ+k²(H−ΛH²/3) for every real k.
  The adopted `AxisymmetricHorizonBound.minimize` optimizes
  this quadratic. We use the original angular coordinate
  throughout, without dividing by V or differentiating an
  inverse cumulative area coordinate at a pole.
* The sole addition to `TruthMines/Core/Geometry/Lorentzian/Ernst/CircularRicci.lean`
  exposes `native_ricci_all_blocks`, retaining the full
  horizontal Ricci and trace-free information used by the
  optical tensor proof; pre-existing definitions and theorem
  meanings are unchanged. No new independent Core headline
  or unconnected helper proposition is asserted.

## Geometric tests

The nonrotating Nariai metric provides a simple test at Λ=μ=1:
U=sin x, V=sin y, a=Y=ω=0 and J=0. The actual metric is the local
product of dx²−sin²x dt² and dy²+sin²y dφ²; both two-dimensional
factors have sectional curvature one. The two horizon areas are
4π and the exact axis distance is 2. The reflected profiles
are u=v=1 and the inverse shift is zero.
These assertions are tested with actual Lean manifold data in
`NariaiMetric.lean`, `NariaiRicci.lean`, and `NariaiWitness.lean`.
The open subtype of the real four-dimensional chart carries the smooth
nondegenerate diagonal metric above. The intrinsic torsion-free compatible
connection exists by the native connection theorem; all Christoffel entries
and all sixteen Ricci entries are evaluated from this same metric, giving
Ric=g as an equality of bilinear tensors. `Nariai.nonvacuous` supplies actual
metric/connection data at every orbit point and verifies all four reduced
equations and the inverse twist relation. `Nariai.meridian_distance` applies
the exact headline theorem, with its reflected smooth profiles and both
axis traces, to obtain distance 2. This is a kernel-checked nonvacuity
test, not merely a comparison between stipulated scalar solutions.

### Unequal areas: subextremal rotating Kerr–de Sitter

There are also genuinely two-variable examples with different areas.
For instance, start with Λ=1, M=1/6, and choose a sufficiently small
nonzero rotation parameter b. At b=0 the two positive Schwarzschild–de
Sitter roots r_b<r_c of Δ_r are simple and the intervening lapse is
positive. Distinct roots and that positive interval persist for small b.
The standard Boyer–Lindquist functions, writing l=Λ/3 and z=cos θ, are

    Δ_r=(r²+b²)(1−l r²)−2Mr,
    Δ_θ=1+l b² z², Ξ=1+l b², Σ=r²+b² z²,
    D=(r²+b²)²Δ_θ−b² sin²θ Δ_r,
    V²=sin²θ D/(Ξ²Σ), U²=Σ Δ_r Δ_θ/D,
    ω=b Ξ[(r²+b²)Δ_θ−Δ_r]/D.

Let L_r=∫(r_b,r_c) dr/√Δ_r and L_θ=∫(0,π) dθ/√Δ_θ,
both finite and positive. Set x=(π/L_r)∫(r_b,r) dr/√Δ_r,
y=(π/L_θ)∫(0,θ) dθ/√Δ_θ and μ=L_r/L_θ. Then the exact base metric
Σ(dr²/Δ_r+dθ²/Δ_θ) is exp(2a)(μ² dx²+dy²) with
exp(a)=(L_θ/π)√Σ. No conformal modulus is prescribed.

The radial endpoint regularity can be seen by factoring the two
simple roots in Δ_r and introducing
r=r_b+(r_c−r_b)(1−cos η)/2. The remaining positive speed is a smooth
even function at both ends of η∈[0,π], so the radial clock and its
inverse reflect smoothly. Consequently r(x) is even through x=0,π
and √Δ_r/sin x is positive with smooth even extensions there.
The analogous angular clock has nonzero derivative through both
endpoints and odd local displacement, so sin θ(y)/sin y is smoothly
positive and even. All rational positive coefficients in U,V,a,ω
therefore give the prescribed reflected profiles. At θ=0,π,
D=(r²+b²)²Ξ, Σ=r²+b², and the angular derivative is
(L_θ/π)√Ξ in magnitude. Thus the axis limit of V/sin y is exactly
(L_θ/π)√(r²+b²)=exp(a), with no conical factor.

The background potential used in the adopted
`KerrDeSitterAreaAndTubeRigidity` realization is

    Y=2Mb(z³−3z)/Ξ²−2Mb³ z(1−z²)²/(Ξ²Σ).

It is smooth in the reflected coordinates and its two axial values
are −4Mb/Ξ² and +4Mb/Ξ², with J=Mb/Ξ². The actual inverse shift and
reduced Einstein equations follow from the exact Boyer–Lindquist
field identities in the existing package (the anisotropic chart
here is just constant rescaling of its two isothermal coordinates).
The metric is the genuine Kerr–de Sitter Einstein metric in the local
circular chart, not a manufactured system of independent fields.
The horizon area integral uses D=(r_i²+b²)²Δ_θ and hence gives
A_i=4π(r_i²+b²)/Ξ at either simple root. The strict inequality
r_b<r_c yields A_b<A_c, so the smaller-meridian choice in the theorem
is exercised by actual unequal-area exteriors. This is a
written geometric scope check using the adopted background formulas,
not an extra machine-checked constructive realization claim.

## Prior-art comparison

* [Rocha de Farias, arXiv:2611.32478v1](https://arxiv.org/html/2611.32478v1),
  Theorem C(iii), proves the stronger homological least-area property
  for unions carrying at most half the total horizon area in compact
  electrostatic systems, together with stability. This includes
  static vacuum and is the closest comparison to the smaller-horizon
  result here. It does not directly cover a rotating stationary
  vacuum with nonzero twist. We retain the actual rotating summand in
  the optical tensor and control the collapsed axes in the circular
  comparison; the rotational meridian class is narrower than the
  homological one and we do not extend its equality characterization.
* [Colombo–Freitas–Mari–Rigoli, arXiv:2412.05238v3](https://arxiv.org/html/2412.05238v3),
  Theorem B, obtains splitting of sub-static spaces around interior
  locally area-minimizing hypersurfaces (with completeness for an
  end). Here minimization is derived by optical flow in a rotating
  circular geometry with lapse and axial degeneration at distinct
  walls; no interior minimizer or sub-static splitting hypothesis
  is stipulated.
* [Dain–Reiris, arXiv:1102.5215v2](https://arxiv.org/abs/1102.5215)
  derives the Λ-independent area–momentum lower bound for stable
  axisymmetric minimal surfaces in maximal initial data.
  [Gabach Clément–Reiris–Simon, arXiv:1501.07243v2](https://arxiv.org/abs/1501.07243)
  Theorem 1.1 gives the same sharp numerical bound for stable
  axisymmetric MOTS with Λ>0 and dominant energy condition.
  [Bryden–Khuri, arXiv:1611.10287v1](https://arxiv.org/abs/1611.10287)
  proves the charged positive-Λ version. The adopted
  `AxisymmetricHorizonBound` proves the algebraic consequence with
  either sign of Λ and a positive area-gauge stability supersolution;
  its minimization theorem is reused. Our closed-coordinate
  derivation uses the actual global distance comparison instead of
  supplying the general stability hypothesis; the known numerical
  bound itself is not the mathematical novelty.
* [Fang, arXiv:2509.05789v1](https://arxiv.org/html/2509.05789v1),
  Conjecture 1.3 and Theorems 2.2, 2.4, 2.6, identify the
  positive-Λ Carter–Robinson obstruction and give rigidity under
  additional horizon/continuation conditions. We obtain an
  unconditional global rotating comparison in the stated circular
  model, but do not claim full rigidity.
* [Baohua Tian, arXiv:2612.29932v1](https://arxiv.org/abs/2612.29932)
  classifies static axisymmetric positive-Λ two-horizon triples,
  with stronger rigidity in that static class; the nonzero twist
  contribution in the present optical comparison is not included.
* [Alexakis, arXiv:2612.32747v1](https://arxiv.org/html/2612.32747v1),
  Sections 1.6 and 4, extend rotational symmetry to specified
  systems with general Λ. The Carter–Robinson identification
  in the paper's uniqueness argument is at Λ=0, not this compact
  positive-Λ comparison.
* [Carrasco–Mars, arXiv:0711.1299v2](https://arxiv.org/abs/0711.1299)
  exclude MOTS from the relevant timelike stationary/static
  regions under null energy and untrapped-barrier hypotheses.
  The result is not a two-horizon axis-to-axis distance equality.
* [Huang–Li–Li–Zhu, arXiv:2611.16853v1](https://arxiv.org/html/2611.16853v1),
  Section 4, uses null area comparison and an area-charge bound
  for a Harrison-transformed family in the asymptotically flat
  uniqueness problem, not the intrinsic positive-Λ circular
  distance considered here.
* [Borghini–Mazzieri, arXiv:1711.07024v3](https://arxiv.org/abs/1711.07024)
  proves sharp static positive-Λ horizon area bounds and
  Schwarzschild–de Sitter rigidity; the rotating case is outside
  its static hypotheses.
* [Hintz, arXiv:1702.05239v2](https://arxiv.org/abs/1702.05239)
  obtains spacetime uniqueness near a nondegenerate Reissner–Nordström–
  de Sitter solution by nonlinear stability. The present geometric
  comparison is independent of closeness, but is not that
  global uniqueness theorem.
* The adopted `KerrDeSitterAreaAndTubeRigidity` package (#1807)
  gives actual circular field formulas and coefficient coercivity
  in a specified tube; #1809 establishes a signed two-horizon
  density comparison on a common rectangle. Neither theorem
  prescribes the actual intrinsic distance between the collapsed
  axes proved here. No four-current or Coulomb-gauge rigidity
  theorem is claimed in this package.
* [McCormick, arXiv:2612.13691v1](https://arxiv.org/abs/2612.13691)
  constructs static geometries with more than one black-hole
  horizon inside a cosmological horizon. Their multiple-horizon
  topology is outside the two-horizon scope of this statement.

The exact mathematical delta is the rotating global distance
comparison and its genuine sharp smaller-horizon index consequence.
The theorem neither assumes closeness to any background nor claims
all of the full Carter–Robinson rigidity argument. Unpublished or
inaccessible results are not excluded. Prior-art checked December
28, 2026: the cited primary literature, targeted public literature
and registry searches, and relevant open/recent repository PRs and
solved-problem inventory. No exhaustive search is claimed.
