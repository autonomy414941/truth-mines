# Classical Gases with Pair Potentials at Small Activity

## Scope and track alignment

This directory covers continuous pair potentials in Target 2 (*DLR Gibbs measures & cluster
expansions*) of the approved `lattice-statmech-critical` foundation track in
[`FOUNDATIONS.md`](../../../FOUNDATIONS.md), under the namespace
`TruthMines.Core.Probability.StatMech.ContinuousGas`: the theorem of Penrose and Ruelle on the
convergence of Mayer's expansion for classical gases with a stable and regular pair potential, with
the pressure and the correlation functions in infinite volume, and its application to potentials of
Lennard-Jones type.

## Setting

`E` is a finite-dimensional real normed space with a Haar measure `μ`, for example `ℝ³` with the
Lebesgue measure. A `PairPotential` is an even measurable function `Φ : E → (-∞, ∞]`. The energy of
particles at `v₁, …, vₙ` is the sum of `Φ (vᵢ - vⱼ)` over the pairs `i < j`.

- `Φ` is stable (`IsStable B`) if the energy of `n` particles is always at least `-n B`.
- `Φ` is regular (`IsRegular μ β`) at the inverse temperature `β` if the integral `C(β)` of
  `|exp (-β Φ) - 1|` is finite.

For a volume `Λ` and an activity `z`, the partition function `grandPartition μ β Λ z` is the sum
over `n` of `z ^ n / n!` times the integral of `exp (-β energy)` over `Λ ^ n`. The correlation
functions `correlation μ β Λ z v` are defined by the usual series with some of the particles fixed
at `v`.

## Results

Suppose that `Φ` is stable and regular, and that `β > 0`. Results 1–4 hold for all complex `z` with
`exp (2 β B + 1) C(β) |z| ≤ 1`, and analyticity holds in the interior of this disc.

1. **Finite volume.** The partition function has no zeros (`grandPartition_ne_zero`), and it is the
   exponential of the Mayer series (`exp_mayerSeries`, `differentiableOn_mayerSeries`).
2. **The pressure.** Along every van Hove family of volumes, the logarithm of the partition function
   divided by the volume converges to the pressure multiplied by `β`, uniformly in `z`
   (`tendstoUniformlyOn_mayerSeries_div`, `tendsto_log_norm_grandPartition_div`). For example, the
   volumes can be balls with radii tending to infinity (`isVanHove_closedBall`). The limit `p` (the
   function `pressure`) is analytic, and `z p'(z)` is the density (`hasDerivAt_pressure`). The
   coefficient of `z ^ n` in `p` is at most
   `n ^ (n - 2) / n! · C(β) ^ (n - 1) · exp (2 β B (n - 2))` for `n ≥ 2` (`abs_mayerCoeff_le`).
3. **The correlation functions.** They converge along every sequence of measurable volumes of finite
   measure which eventually contain each point, for example along increasing volumes with union `E`
   (`tendstoUniformlyOn_correlation`). The limits are analytic in `z`
   (`differentiableOn_infiniteCorrelation`), invariant under translations
   (`infiniteCorrelation_add_right`), and at most `(exp (2 β B + 1) |z|) ^ n` for `n` particles
   (`norm_infiniteCorrelation_le`), as in every finite volume (`norm_correlation_le`). They satisfy
   the Kirkwood–Salsburg equations (`hasSum_infiniteCorrelation_cons`).
4. **Decay of correlations.** If `Φ` tends to zero at infinity, the correlation function of two
   groups of particles converges to the product of the two correlation functions when the groups are
   moved apart (`tendsto_infiniteCorrelation_append`).
5. **Potentials of Lennard-Jones type** are stable, and regular at all temperatures
   (`IsLennardJonesType.exists_isStable`, `IsLennardJonesType.isRegular`). In dimension `d`, a
   potential `Φ` is of this type if `Φ 0 = ∞` and there are constants `s > d`, `a > 0`, `A ≥ 0` and
   `0 < c ≤ c'` with `Φ x ≥ a / ‖x‖ ^ s` for `0 < ‖x‖ ≤ c`, `Φ x ≥ -A / ‖x‖ ^ s` for `‖x‖ > c`, and
   `Φ x ≤ A / ‖x‖ ^ s` for `‖x‖ > c'`. So at every temperature the results above hold in a disc of
   positive radius (`IsLennardJonesType.exists_pressure`, `IsLennardJonesType.exists_correlation`).
   The Lennard-Jones potential `4 ε ((σ / ‖x‖) ^ 12 - (σ / ‖x‖) ^ 6)` with `ε > 0` and `σ > 0` is of
   this type in dimensions `d ≤ 5` (`isLennardJonesType_lennardJones`).
6. **Hard spheres.** The hard-sphere potential is stable with `B = 0`, and `C(β)` is the volume of
   the ball whose radius is the diameter of the spheres (`isStable_hardSphere`,
   `isRegular_hardSphere`).
7. **Polymer systems.** The polymer systems of [`ClusterExpansion/`](../ClusterExpansion/README.md)
   on a countable type whose weights have the form `z m(x)`, with `m(x) ≥ 0` and one complex number
   `z`, are gases on a discrete space with the activity `z` and a hard-core interaction of
   incompatible polymers. In a finite set of polymers the partition function of the gas is
   `polymerPartition` for the weights `z m(x)`, for every complex `z`
   (`fixedPartition_hardCoreFactor`). The coefficient of `z ^ n` in its Mayer series is the sum of
   the weights of the clusters of `n` polymers for the weights `m(x)` (`logCoeff_hardCoreFactor`).
   General weights `w : P → ℂ` are not covered, so `ClusterExpansion/` is not a special case. For
   the counting measure on the vertices of a graph this is the hard-core lattice gas
   (`fixedPartition_hardCoreFactor_count`).

## Modules

- [`ClusterCoefficients.lean`](ClusterCoefficients.lean): the coefficients of the correlation
  functions, defined by the Kirkwood–Salsburg recursion, and their meaning in a finite volume.
- [`Bounds.lean`](Bounds.lean): the bounds for the coefficients.
- [`InfiniteVolume.lean`](InfiniteVolume.lean): convergence of the coefficients in the thermodynamic
  limit, and their factorization for distant groups of particles.
- [`Activity.lean`](Activity.lean): the power series in the activity, and Mayer's expansion in a
  finite volume.
- [`KirkwoodSalsburg.lean`](KirkwoodSalsburg.lean): the Kirkwood–Salsburg equations.
- [`Pressure.lean`](Pressure.lean): van Hove families and the pressure.
- [`PairPotential.lean`](PairPotential.lean): the results for pair potentials.
- [`LennardJones.lean`](LennardJones.lean): potentials of Lennard-Jones type, and hard spheres.
- [`PolymerSystems.lean`](PolymerSystems.lean): polymer systems with the weights `z m(x)` as
  gases on a discrete space.

The first six modules treat the Boltzmann factors `g x y` of a pair interaction on a measure space,
which is a normed space with an interaction invariant under translations in `Pressure.lean`. In
`PairPotential.lean`, `g x y = exp (-β Φ (x - y))`.

## Proof

In a finite volume, the Taylor coefficients in `z` of the correlation functions satisfy a recursion,
which is the expansion of the Kirkwood–Salsburg equations. The recursion expresses the coefficient
of order `k` for `n` particles by a finite sum over those of order `k - m` for `n - 1 + m`
particles. It makes sense in infinite volume, where it is the definition of the coefficients. So
there is no fixed point problem in a Banach space.

The recursion singles out one particle. By stability, some particle has interactions with the others
of total energy at least `-2 B`. In a finite volume the coefficients are symmetric, so one may
single out this particle. This gives bounds with the numbers `n (n + k) ^ (k - 1) / k!`, by an
identity of Abel type. The bounds do not depend on the volume.

By dominated convergence the coefficients converge order by order, and with the uniform bounds the
power series converge. The same induction gives the factorization for distant groups of particles.
The coefficients of `log Ξ` are integrals over `Λ` of the coefficients for one particle, which gives
the pressure.

For potentials of Lennard-Jones type, it is enough for stability that in every configuration there
is a particle whose interaction with the others is bounded below. One of the two particles with the
smallest distance has this property.

## Not treated here

Gibbs measures for point processes in the continuum (the correlation functions are not shown to be
those of a point process), uniqueness of the solution of the Kirkwood–Salsburg equations, rates for
the decay of correlations, the expansion in powers of the density, the canonical ensemble,
interactions of more than two particles, and larger discs of convergence.

## Related formalizations

[`vltanh/lean4-cluster-expansion`](https://github.com/vltanh/lean4-cluster-expansion) (Lean 4,
Apache-2.0) treats Mayer's cluster and virial expansions for particles in continuous space with a
repulsive pair interaction, for real activities. The description follows the README of that project,
and no code is taken from it. The potentials here may be attractive, as for the Lennard-Jones
potential.

## References

- O. Penrose, *Convergence of fugacity expansions for fluids and lattice gases*, J. Math. Phys. 4
  (1963) 1312–1320.
- D. Ruelle, *Correlation functions of classical gases*, Ann. Phys. 25 (1963) 109–120.
- D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969, Chapters 3 and 4.
