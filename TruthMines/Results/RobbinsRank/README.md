# Analytic Bounds for Robbins' Expected-Rank Problem

Formalizes the positive-part comparison inequalities, crossing-interval quadrature
bounds, policy-drift comparison, and large-time exponential tail bounds used in
Robbins' expected-rank problem.

## Formalized Claims

All claim specifications live in [Statement.lean](Statement.lean) and are proved in
[Solution.lean](Solution.lean):

- `Claim.joint_loss` and `Claim.omitted`: subadditivity of downward hinge losses and
  omitted-mass upper bounds (via [Hinges.lean](Hinges.lean)).
- `Claim.inside_panel`: expected-margin chord inequality across crossing points inside
  a quadrature interval (via [Interpolation.lean](Interpolation.lean)).
- `Claim.policy_comparison`, `Claim.time_chord`, and `Claim.weighted_chord`: single-sided
  policy-drift comparison and quadratic/weighted chord bounds.
- `Claim.guard_constants`, `Claim.late_left`, `Claim.late_right`, and `Claim.combined_tails`:
  guard constants, log-MGF bounds on both sides of the reference threshold, and the
  combined tail estimate outside the integration grid.

These Lean inequalities support the deterministic lower-bound certificate verified in
[certificates/robbins-rank-lower/](../../../certificates/robbins-rank-lower/).
