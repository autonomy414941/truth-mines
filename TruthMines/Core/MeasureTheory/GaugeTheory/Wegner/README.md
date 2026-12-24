# Wegner duality on the periodic four-dimensional Z2 Wilson lattice

For the actual `CenterFlux.centerPartition` from the Ginibre comparison,
[`Duality.lean`](Duality.lean) proves the finite-volume identity

$$
 Z_\beta(t_a)=\frac{\sinh(2\beta)^{3V}}{8}
   \sum_{r\in\mathbb F_2^6}(-1)^{\langle a,r\rangle_\perp}
                 Z_{\beta^*}(t_r),
 \qquad e^{-2\beta^*}=\tanh\beta .
$$

Here $V$ is the number of sites, $t_a$ is the magnetic seam twist on
the physical plaquettes, and the six-bit pairing exchanges each coordinate
plane with its complementary plane. Both partition functions use counting
Haar. Every positive integral period is allowed, including period one.
At $a=0$ the right side is a sum of **all** dual sectors; it is not a
one-sector periodic self-duality assertion.

The proof follows the generalized Ising-model duality of F. J. Wegner,
[J. Math. Phys. 12 (1971), 2259–2272](https://doi.org/10.1063/1.1665530)
and [Duality in generalized Ising models](https://arxiv.org/abs/1411.5815).
The appearance of topological sectors on the dual block complex is also
explained in M. Rakowski, [Topological Modes in Dual Lattice Models](https://arxiv.org/abs/hep-th/9410137),
Eqs. (14)–(18). The exact cubical torus normalization and every flux sector here are derived from
the cellular complex rather than asserted as imported duality axioms.

The proof and its directly usable interfaces:

- `closed_period_split`: an explicit cubical cochain contraction, followed
  by evaluation on coordinate subtori, gives the unique seam representative.
  The Boolean differential on links is exactly `CenterFlux.boundarySign`.
- `card_flatLink`, `card_fluxLabel`, `sum_fluxMap`: the link-to-face map
  has exactly $2^{V+3}$ preimages of every configuration in its image;
  closed dual face fields fall into 64 disjoint sectors, each represented
  by one twist plus a link coboundary.
- `cellPair_delta`, `dualFace_closed_iff`, and `cellPair_twist_closed`:
  exact complementary-cell translation, discrete integration by parts,
  character annihilator, and the complementary-plane intersection pairing.
- `centerPartition_highTemperature`: finite character expansion and
  orthogonality on the existing partition, not a substitute model.
- `centerPartition_wegner_duality`: the complete sector Fourier identity,
  including its scalar factor from the actual $4V$ links and $6V$
  plaquettes. The scalar-free ratio `centerPartition_wegner_ratio` and
  `weightedVortex_wegner_bound` directly plug this identity into the
  adopted SU(2) center-vortex comparison.
- [`StackDuality.lean`](StackDuality.lean): every closed Z2 twist is
  invariant under genuine link coboundaries, the existing translated
  stack is identified with its seam label by the adopted
  `Vortex.stack_coboundary`, and `centerVortex_wegner_domination`
  gives the original physical vortex bound in terms of the dual sum.
  The relation admits a positive dual coupling for every positive coupling.

The theorem supplies exact dual sector data for the existing
[SU(2)–Z2 comparison](../Ginibre/README.md). It does **not** assert that
the non-Abelian SU(2) theory is self-dual, that the weak-coupling
continuum limit exists, or that a positive physical mass gap follows.
