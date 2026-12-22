# Straight Wilson holonomy blocking and action stability

These modules use the existing finite four-torus, `SUN`, plaquette
holonomy, Wilson action, translations and actual Gibbs measures.

- [`Holonomy.lean`](Holonomy.lean) gives the classical discrete non-Abelian
  Stokes factorization `rectangleHolonomy_eq_ordered_surface_product`.
  The rectangular boundary word is exactly the ordered product of its
  elementary curvature words transported to one base site. The factorization
  records every elementary occurrence, even when the rectangle wraps a
  short period. The existing Core Hilbert–Schmidt list-product theorem gives
  `rectangleHolonomy_WilsonDefect_le`: the normalized rectangular defect
  is at most the rectangle area times the sum of the elementary defects.
- [`FourAxis.lean`](FourAxis.lean) uses the actual ordered fine-link
  holonomies as coarse links. The map is continuous and locally gauge
  covariant. `wilsonAction_straightBlockConfig_average_le` proves
  nonincrease of total coefficient-one Wilson action after averaging the
  fine offset. For block factor `b`, the rectangular factor is `b²`,
  and averaging visits `b²` elementary faces per coarse plaquette.
  These exactly cancel the four-dimensional site-volume ratio `b⁴`.
  In particular some offset has no larger action for each deterministic
  configuration.
- [`BlockedLaw.lean`](BlockedLaw.lean) gives a fixed-origin bound for
  every translation-invariant finite law. Its exact pushforward is
  translation invariant again. In particular
  `wilsonExpectation_straightBlockTower_action_le` starts with the genuine
  finite Wilson law at any real probability coupling and proves action
  nonincrease at every blocking depth, without replacing or
  re-equilibrating the intermediate laws.

The classical link product is the coarse restriction described in
[Ilya Chevyrev, *Yang–Mills Measure on the Two-Dimensional Torus as a Random Distribution*, §2.1 and Def. 4.1](https://link.springer.com/article/10.1007/s00220-019-03567-5).
For the corresponding lattice non-Abelian Stokes construction, see
[Rudolf Golubich, *Improvement of vortex detection in SU(2)-QCD*, §3.1, Fig. 3.2](https://repositum.tuwien.at/bitstream/20.500.12708/20421/1/Golubich%20Rudolf%20Christopher%20Franz%20-%202022%20-%20Improvement%20of%20vortex%20detection%20in...pdf#page=51).
The present formalization uses the four-dimensional critical counting
identity to bound the retained Wilson action of the actual decimated fields.
Its straight restriction differs from the existing
[`BalancedTubeBlockSpin.lean`](../BalancedTubeBlockSpin.lean)
midpoint-based exact one-axis coarse/detail decomposition.

This is stability of the *measured coarse action*. It is not the
constructed effective action or free-energy control of
[Bałaban, *Large field renormalization II*, Theorem 1](https://doi.org/10.1007/BF01238433).
There is no assertion that the blocked law remains a nearest-neighbor
Wilson law, and no continuum-limit or mass-gap claim.
