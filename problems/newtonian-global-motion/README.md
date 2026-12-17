# Almost-everywhere global existence for Newtonian gravitation

Status: open

**Target.** For every N≥5 and all positive masses in three dimensions, prove or disprove that collision-free initial data giving a maximal finite forward time form a Lebesgue null subset of phase space. See [AIM 131](https://github.com/MColbrook/AIM/blob/main/problems/131-almost-sure-global-newtonian-motion.md) and [Xue, Conjecture 1.1](https://doi.org/10.4310/CDM.2020.v2020.n1.a4).

**Source checks.** [Quaschner, Theorem 1](https://arxiv.org/abs/2609.00876) treats final decompositions where every unbounded subsystem has four particles and no two such limiting axes coincide, using Poincaré sections of shrinking volume. The main gap already concerns a single unbounded five-particle system. Collisions alone are known null.

**Plan (argument to test).** Look for volume contraction of the set of repeated large energy exchanges using the constraints that successive high-velocity scattering trajectories must meet again. Estimate the volume of matched free flights in a cluster history, including transverse targeting and energy scales, without assuming the final four-body shape.

**Change of approach (argument under audit).** Focus first on the full five-body problem, with no shape or mass restrictions. Stop at the first tiny triple of diameter A/v² or the first pair with energy −v². For the latter, correct the binding energy by subtracting the monopole from its external potential. Changes are then integrably weighted by v^(-5) d^(-4) after division by v², for third-particle distance d. Estimate strongly isolated triples by their residence in an incoming slab of unit size. Small angular momentum there gives only a marginal volume estimate, but backwards free flight to an earlier encounter saves the missing power. The near-parabolic case is handled separately by the torque estimate on an isolated triple. A complete derivation is being written and checked. No machine-checked claim yet.
