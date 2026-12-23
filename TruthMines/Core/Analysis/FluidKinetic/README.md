# Kinetic theory: the Boltzmann collision operator

Classical kinetic theory for the `fluid-kinetic-pde` track, on a finite-dimensional real inner product
space `E` with Lebesgue measure, and on the unit sphere with Mathlib's surface measure
`volume.toSphere`.

A collision with apse direction `ω` sends `(v, w)` to `v' = v - ⟨v - w, ω⟩ ω`, `w' = w + ⟨v - w, ω⟩ ω`. The
kernel is any nonnegative measurable function `B` of the relative speed `‖v - w‖` and of `|⟨v - w, ω⟩|`.

| Module | Main results |
| --- | --- |
| [CollisionMap.lean](CollisionMap.lean) | The collision map: conservation of momentum, energy and relative speed; it is an involution and preserves Lebesgue measure (`measurePreserving_collide`, `measurePreserving_scatter`) |
| [CollisionInvariant.lean](CollisionInvariant.lean) | Boltzmann–Gronwall theorem: for `dim E ≥ 2` the continuous collision invariants are exactly `a + ⟨b, v⟩ + c‖v‖²` (`isCollisionInvariant_iff`) |
| [Maxwellian.lean](Maxwellian.lean) | Maxwellian densities; an integrable nonnegative density of positive mass with `f(v')f(w') = f(v)f(w)` almost everywhere is a Maxwellian (`exists_ae_eq_maxwellian`) |
| [HydrodynamicFields.lean](HydrodynamicFields.lean) | Mass, mean velocity and temperature, and their values on Maxwellians; detailed balance holds if and only if `f` is the Maxwellian with its own fields (`ae_detailedBalance_iff`) |
| [CollisionOperator.lean](CollisionOperator.lean) | The collision operator `Q(f)`, its symmetrized weak form (`integral_collisionOperator_mul_eq_quarter`), and conservation of mass, momentum and energy (`collisionOperator_conservation`) |
| [CollisionSymmetry.lean](CollisionSymmetry.lean) | Galilean invariance and isotropy of `Q`; `Q` maps isotropic densities to isotropic functions, by transitivity of the Core `O(d)` action on spheres (`collisionOperator_isotropic`) |
| [HTheorem.lean](HTheorem.lean) | The entropy dissipation `D(f) ∈ [0, ∞]`; `D(f) = 0` if and only if `f` is a Maxwellian (`entropyDissipation_eq_zero_iff`); Boltzmann's H-theorem `∫ Q(f) log f = -D(f)` (`h_theorem`) and the equilibria of `Q` (`equilibrium_tfae`) |

## Hypotheses

- The characterization of Maxwellians, and the equality case for `D`, assume only that `f` is integrable and
  nonnegative with positive mass. Continuity, positivity and further moments are not assumed.
- Conservation laws need three moments of `f` and a kernel with `B ≤ C (1 + ‖v - w‖)`. This covers hard
  spheres, and hard potentials and Maxwell molecules with a bounded angular cutoff.
- The H-theorem also needs `f > 0` and `|log f| ≤ A (1 + ‖v‖)²`. Every measurable density between two centred
  Gaussians qualifies (`isAdmissible_of_gaussian_bounds`).

These are statements about the operator at a fixed time. Not covered here: solutions of the Boltzmann
equation, soft potentials, kernels without angular cutoff, and quantitative entropy dissipation bounds.
