# Kinetic theory: the Boltzmann collision operator

Classical kinetic theory for the `fluid-kinetic-pde` track, on a finite-dimensional real inner product
space `E` with Lebesgue measure, and on the unit sphere with Mathlib's surface measure
`volume.toSphere`.

A collision with apse direction `ω` sends `(v, w)` to `v' = v - ⟨v - w, ω⟩ ω`, `w' = w + ⟨v - w, ω⟩ ω`. The
kernel is a nonnegative measurable function `B` of the relative speed `‖v - w‖` and of `|⟨v - w, ω⟩|`. The
operator integrates over the full sphere of directions `ω`, which is twice the integral over a hemisphere used
in some texts. The results that single out Maxwellians need more: see the hypotheses below the table.

| Module | Main results |
| --- | --- |
| [CollisionMap.lean](CollisionMap.lean) | The collision map: conservation of momentum, energy and relative speed; it is an involution and preserves Lebesgue measure (`measurePreserving_collide`, `measurePreserving_scatter`) |
| [CollisionInvariant.lean](CollisionInvariant.lean) | Boltzmann–Gronwall theorem: for `dim E ≥ 2` the continuous collision invariants are exactly `a + ⟨b, v⟩ + c‖v‖²` (`isCollisionInvariant_iff`) |
| [Maxwellian.lean](Maxwellian.lean) | Maxwellian densities; for `dim E ≥ 2`, an integrable nonnegative density of positive mass with `f(v')f(w') = f(v)f(w)` almost everywhere is a Maxwellian (`exists_ae_eq_maxwellian`) |
| [HydrodynamicFields.lean](HydrodynamicFields.lean) | Mass, mean velocity and temperature, and their values on Maxwellians; for `dim E ≥ 2`, detailed balance holds if and only if `f` is the Maxwellian with its own fields (`ae_detailedBalance_iff`) |
| [CollisionOperator.lean](CollisionOperator.lean) | The collision operator `Q(f)`, its symmetrized weak form (`integral_collisionOperator_mul_eq_quarter`), and conservation of mass, momentum and energy (`collisionOperator_conservation`) |
| [CollisionSymmetry.lean](CollisionSymmetry.lean) | Galilean invariance and isotropy of `Q`; `Q` maps isotropic densities to isotropic functions, by transitivity of the Core `O(d)` action on spheres (`collisionOperator_isotropic`) |
| [HTheorem.lean](HTheorem.lean) | The entropy dissipation `D(f) ∈ [0, ∞]`; Boltzmann's H-theorem `∫ Q(f) log f = -D(f)` (`h_theorem`), under the growth conditions below; for `dim E ≥ 2` and a kernel positive away from grazing collisions, `D(f) = 0` if and only if `f` is a Maxwellian (`entropyDissipation_eq_zero_iff`), and under all of these conditions `Q(f) = 0` if and only if `f` is a Maxwellian (`equilibrium_tfae`) |

## Hypotheses

- The characterization of Maxwellians by detailed balance needs `dim E ≥ 2`, and `f` integrable and nonnegative
  with positive mass. Continuity, positivity and further moments of `f` are not assumed.
- The equality case `D(f) = 0` needs the same, and a kernel that is positive away from grazing collisions
  (`B > 0` when `⟨v - w, ω⟩ ≠ 0`; `CollisionKernel.IsPositive`).
- Neither condition can be dropped. In dimension one a collision only exchanges the velocities, so every density
  satisfies detailed balance, and `Q(f) = 0` and `D(f) = 0` for every `f`. The kernel `B = 0` also gives
  `Q(f) = 0` and `D(f) = 0` for every `f`.
- Conservation laws hold in every dimension. They need three moments of `f` and a kernel with
  `B ≤ C (1 + ‖v - w‖)`. This covers hard spheres, and hard potentials and Maxwell molecules with a bounded
  angular cutoff.
- The identity `∫ Q(f) log f = -D(f)` also needs `f > 0` and `|log f| ≤ A (1 + ‖v‖)²`, again in every dimension.
  Every measurable density between two centred Gaussians qualifies (`isAdmissible_of_gaussian_bounds`).
- The description of the equilibria of `Q` needs all of the above: `dim E ≥ 2`, a positive kernel of at most
  linear growth, and `f` as in the previous item.

These are statements about the operator at a fixed time. Not covered here: solutions of the Boltzmann
equation, soft potentials, kernels without angular cutoff, and quantitative entropy dissipation bounds.
