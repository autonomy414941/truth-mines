# Ordinary differential equations

## Continuous linear Volterra transport

[`VolterraResolvent.lean`](VolterraResolvent.lean) contains the Banach-space
inhomogeneous linear transport construction extracted from the accepted
Subextremal Kerr horizon gluing proof (PRs #1822 and #1833).

The path space is the bounded continuous functions on Mathlib's unit interval.
For a continuous path of continuous linear maps `A` on a real Banach space
and continuous forcing path `F`, `Volterra.source A F y` is the unique
continuous solution of

\[
u(t)=y+\int_0^t(A(s)u(s)+F(s))\,ds.
\]

* `Volterra.iterate_norm`: the operator norm of the n-th iterate of the
  Volterra operator is at most `‖A‖^n / n!`.
* `Volterra.volterra_unit`: the resolvent exists on the full interval for
  every coefficient path, without a contraction-smallness assumption.
* `Volterra.source_spec` and `Volterra.eq_source_of_equation`: existence
  and uniqueness for the actual integral equation.
* `Volterra.source_smooth`: joint smooth dependence on coefficient, forcing,
  and initial value.

Pointwise application of the coefficient path uses the existing
`Analysis.ODE.nemytskiiApplyCLM` through Mathlib's compact-domain linear
isometric equivalence between continuous and bounded continuous maps.

The bounded-continuous-function convention on [0,1] matches the
normalized ray and angular transport in the Subextremal Kerr gluing
package. The existing `Analysis.ODE.volterraCLM` is a primitive on
continuous maps on [-1,1], used for the local smooth-flow construction;
it does not provide the global affine resolvent here. The existing
`OperatorTheory/ManyBody/LiebRobinson/Volterra.lean` provides factorial
convergence and homogeneous evolution in a complete normed algebra
on a general interval. The construction here instead acts on
arbitrary real Banach spaces with continuous operator coefficients,
independent forcing, uniqueness, and joint smoothness.

[Mathlib PR #46918](https://github.com/leanprover-community/mathlib4/pull/46918)
proposes the factorial resolvent for general continuous triangular kernels;
it is not present at the pinned Mathlib revision. The existing extracted
construction additionally gives joint smooth dependence on the coefficient,
forcing, and initial value. No new open-problem result is claimed.

## Uniform and complete autonomous flows

[`InvariantFlow.lean`](InvariantFlow.lean) extends the existing
`LocalFlow` and `SmoothFlow` constructions using the established
compact-domain results from the accepted rotating degenerate horizon
rigidity package (#999).

* `exists_contDiffOn_ode_flow_on_compact`: one smooth autonomous local
  flow on an open neighborhood of a compact set, a uniform positive
  time interval, trajectories in the vector-field domain, the initial
  value and derivative equations, and the local group law.
* `exists_global_contDiffOn_ode_flow_on_open_invariant`: if an open
  invariant subset lies in a compact subset of the smooth vector-field
  domain, the local flow extends to all real times, with joint smoothness,
  invariance, derivative equation and exact group law.

The compact-neighborhood theorem works on the complete real normed
spaces already used in the accepted five-dimensional reslicing flow;
it includes the empty compact set and the local group law. The complete
global construction retains its original finite-dimensional
real inner-product hypotheses. Local existence and smoothness use
`exists_autonomous_smooth_flow`; autonomous curve uniqueness
specializes `eqOn_of_hasDerivAt_Ioo` on a real normed space.

The manifold maximal-flow and compact-escape theorems in
`Geometry/Lorentzian/ManifoldFlow/` address evolution on manifolds.
The direct normed-space results here use the existing analytic local
flow layer without importing the geometry tree. The specialized
global cutoff and bounded-derivative flows in the geometry packages
have different premises and remain in their existing homes.
