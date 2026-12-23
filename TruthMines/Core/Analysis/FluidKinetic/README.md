# Kinetic theory: the Boltzmann collision operator and velocity averaging

Classical kinetic theory for the `fluid-kinetic-pde` track, on a finite-dimensional real inner product
space `E` with Lebesgue measure, and on the unit sphere with Mathlib's surface measure
`volume.toSphere`.

The first part studies the collision operator at a fixed time. The second part proves the velocity averaging
lemma for the transport equation, and applies it to solutions of the Boltzmann equation.

A collision with apse direction `ω` sends `(v, w)` to `v' = v - ⟨v - w, ω⟩ ω`, `w' = w + ⟨v - w, ω⟩ ω`. The
kernel is a nonnegative measurable function `B` of the relative speed `‖v - w‖` and of `|⟨v - w, ω⟩|`. The
operator integrates over the full sphere of directions `ω`, which is twice the integral over a hemisphere used
in some texts. The results that single out Maxwellians need more: see the hypotheses below the table.

## The collision operator

| Module | Main results |
| --- | --- |
| [CollisionMap.lean](CollisionMap.lean) | The collision map: conservation of momentum, energy and relative speed; it is an involution and preserves Lebesgue measure (`measurePreserving_collide`, `measurePreserving_scatter`) |
| [CollisionInvariant.lean](CollisionInvariant.lean) | Boltzmann–Gronwall theorem: for `dim E ≥ 2` the continuous collision invariants are exactly `a + ⟨b, v⟩ + c‖v‖²` (`isCollisionInvariant_iff`) |
| [Maxwellian.lean](Maxwellian.lean) | Maxwellian densities; for `dim E ≥ 2`, an integrable nonnegative density of positive mass with `f(v')f(w') = f(v)f(w)` almost everywhere is a Maxwellian (`exists_ae_eq_maxwellian`) |
| [HydrodynamicFields.lean](HydrodynamicFields.lean) | Mass, mean velocity and temperature, and their values on Maxwellians; for `dim E ≥ 2`, detailed balance holds if and only if `f` is the Maxwellian with its own fields (`ae_detailedBalance_iff`) |
| [CollisionOperator.lean](CollisionOperator.lean) | The collision operator `Q(f)`, its symmetrized weak form (`integral_collisionOperator_mul_eq_quarter`), and conservation of mass, momentum and energy (`collisionOperator_conservation`) |
| [CollisionSymmetry.lean](CollisionSymmetry.lean) | Galilean invariance and isotropy of `Q`; `Q` maps isotropic densities to isotropic functions, by transitivity of the Core `O(d)` action on spheres (`collisionOperator_isotropic`) |
| [HTheorem.lean](HTheorem.lean) | The entropy dissipation `D(f) ∈ [0, ∞]`; Boltzmann's H-theorem `∫ Q(f) log f = -D(f)` (`h_theorem`), under the growth conditions below; for `dim E ≥ 2` and a kernel positive away from grazing collisions, `D(f) = 0` if and only if `f` is a Maxwellian (`entropyDissipation_eq_zero_iff`), and under all of these conditions `Q(f) = 0` if and only if `f` is a Maxwellian (`equilibrium_tfae`) |

### Hypotheses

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

These are statements about the operator at a fixed time.

## Velocity averaging

Let `X` be a finite-dimensional real inner product space (position, or time and position), `V` a
finite-dimensional real normed space with a locally finite measure `μ`, and `a : V → X` continuous. Suppose that
`a(v) · ∇ₓ f = g` in the sense of distributions with `f, g ∈ L²`. Then `f` itself need not be regular in `x`. But
if the weight `ψ ∈ L²(μ)` is nondegenerate for `a` with an exponent `0 < α < 2`, then the average
`∫ f(x, v) ψ(v) dμ(v)` is in `H^(α/2)` (Golse–Lions–Perthame–Sentis, J. Funct. Anal. 76 (1988)). All the averaging and
compactness results below use this nondegeneracy condition, or weights for which it is proved.

| Module | Main results |
| --- | --- |
| [TransportEquation.lean](TransportEquation.lean) | Weak solutions on `Ω × V`, with `f` and `g` locally integrable by definition (`IsWeakTransportOn`, `IsWeakTransport`); `C¹` functions are weak solutions with their classical derivative; for `f, g ∈ L²` the equation holds on `X` at almost every velocity (`IsWeakTransport.ae_slice`) |
| [WeightedDuality.lean](WeightedDuality.lean) | Bounds for `∫ ‖ξ‖^α ‖r‖²` by duality with Schwartz functions (`lintegral_rpow_mul_le_of_dual`) |
| [TransportResolvent.lean](TransportResolvent.lean) | The resolvent symbol `(δ + 2πi ξ · a)⁻¹` of a directional derivative and the resolvent identity in Fourier variables |
| [VelocityNondegeneracy.lean](VelocityNondegeneracy.lean) | The nondegeneracy condition `∫_{‖e · a(v)‖ ≤ ε} ‖ψ‖² dμ ≤ C ε^α` (`IsNondegenerate`); it holds with `α = 1` for `v · ∇ₓ` and `∂ₜ + v · ∇ₓ` and bounded weights that vanish outside a ball |
| [VelocityAverage.lean](VelocityAverage.lean) | Velocity averages (`velocityAverage`), their `L²` bound, and the dual estimate for weak solutions |
| [VelocityAveraging.lean](VelocityAveraging.lean) | **Velocity averaging lemma**: for a nondegenerate weight with exponent `0 < α < 2`, `∫ ‖ξ‖^α ‖ρ̂‖² ≤ C' ‖f‖^(2-α) ‖g‖^α` with an explicit `C'`, and `ρ ∈ H^(α/2)(X)` in the sense of Mathlib's `TemperedDistribution.MemSobolev` (`memSobolev_velocityAverage`) |
| [LocalAveraging.lean](LocalAveraging.lean) | The averaging lemma, for nondegenerate weights that vanish outside a ball, for solutions on `Ω × V` such that `f` and `g` are square integrable on compact subsets (`IsWeakTransportOn.memSobolev_velocityAverage`) |
| [KineticAveraging.lean](KineticAveraging.lean) | `H^(1/2)` regularity for `v · ∇ₓ f = g`, for `∂ₜ f + v · ∇ₓ f = g`, and locally for weak solutions of the Boltzmann equation with `F, Q(F) ∈ L²_loc` (`IsWeakBoltzmannSolutionOn.memSobolev_half`) |
| [LocalCompactness.lean](LocalCompactness.lean) | Rellich–Kondrachov theorem for `H^(α/2)(X)`, `α > 0`: bounded sequences have subsequences converging in `L²(K)` for every `K` of finite measure |
| [VelocityCompactness.lean](VelocityCompactness.lean) | For a nondegenerate weight with exponent `0 < α < 2`, averages of bounded sequences of solutions are compact in `L²(K)` for every `K` of finite measure (`exists_subseq_tendsto_velocityAverage`) |

### Hypotheses

- The nondegeneracy condition cannot be dropped: if `a` is constant, the averages are only as regular in the
  directions orthogonal to `a` as `f` is.
- The weight `ψ` is in `L²(μ)`. The statements for kinetic equations take `ψ` bounded, measurable and zero
  outside a ball.
- The Boltzmann statement assumes that `F` and `Q(F)` are square integrable on compact subsets of `Ω × E`. It
  does not construct such solutions, and it does not apply to renormalized solutions, for which `Q(F)` need not
  be locally integrable.

Not covered here: existence of solutions of the Boltzmann equation, averaging in `L^p` for `p ≠ 2` or with
velocity derivatives on the right-hand side, soft potentials, kernels without angular cutoff, and quantitative
entropy dissipation bounds.
