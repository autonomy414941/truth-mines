# Straight Wilson blocking and projective gauge laws

This package implements the straight holonomy restriction on the native
four-dimensional periodic `SU(N)` Wilson lattice. It uses the same
`GaugeConfig`, Wilson action, finite Gibbs probabilities, local gauge
changes, and product Haar measures as the surrounding modules.

- [`Holonomy.lean`](Holonomy.lean) proves the discrete non-Abelian Stokes
  formula `rectangleHolonomy_eq_ordered_surface_product`: the boundary
  word is the ordered product of every elementary plaquette, conjugated
  by the explicit horizontal-then-vertical path from the base to the
  cell. The columns run right to left, the rows bottom to top, and
  wrapped rectangles count each elementary occurrence.
- [`FourAxis.lean`](FourAxis.lean) takes the actual ordered fine-link
  holonomies as coarse links. The map is continuous and locally gauge
  covariant. Exact transport of product Haar uses a lift of coarse left
  translations to the first fine links.
- [`BlockedLaw.lean`](BlockedLaw.lean) composes the continuous aligned
  projections across successive refinements for the results below.
- [`ProjectiveLaw.lean`](ProjectiveLaw.lean) proves the classical
  Ashtekar–Lewandowski projective probability theorem on these genuine
  periodic holonomy projections. A compatible family of Borel
  probabilities extends uniquely to a law on exactly compatible gauge
  fields. The actual zero-coupling Wilson laws form a compatible family
  (exact Haar). At arbitrary couplings, one common proper refinement
  filter yields weak limits at all coarse levels, and the resulting
  probability is invariant under all compatible local gauge changes.
  The positivity and compactness are in the topology of cylinder
  holonomies, which does not impose smoothness on the limiting fields.
- [`Chessboard.lean`](Chessboard.lean) transfers the existing
  [Biskup/Osterwalder–Seiler rectangular chessboard theorem](../WilsonRectBlockChessboard.lean)
  to the exact straight blocked Wilson law at every depth.
  Closed coarse link paths stay inside the fine closed block, and odd
  longitudinal reflections reverse their ordered slots and invert the
  link product. This lets us pull every coarse Borel event back to the
  original fine Wilson law. The block count and contour exponents remain
  unchanged as the fine widths grow. The inequality is uniform in depth,
  but does not estimate the fully disseminated event probability itself.
  [`ChessboardPushforward.lean`](ChessboardPushforward.lean) is the
  common Borel transfer using the native closed-block presentation.

- [`HaarRefresh.lean`](HaarRefresh.lean) proves the independent Haar
  regeneration estimate, and
  [`ConditionalRefresh.lean`](ConditionalRefresh.lean) applies it to
  the **exact** native Wilson density on any plaquette-independent
  finite link set. Every conditional single-link density dominates
  a fraction $\delta_\beta=\exp(-24|\beta|)$ of Haar. An observable
  Haar-centered at each of $k$ such links contracts by
  $(1-\delta_\beta)^k$, uniformly over all remaining links and volume.
- [`Perimeter.lean`](Perimeter.lean) proves the
  [Simon–Yaffe exponential perimeter upper bound](https://doi.org/10.1016/0370-2693(82)90815-2)
  in the fundamental representation of every $SU(N)$, $N\ge2$:
  `wilson_perimeter_upper_bound` gives the bound
  $(1-\delta_\beta)^{\lfloor |C|/19\rfloor}$ in modulus
  for the normalized trace of the native free-group holonomy of
  every edge-simple signed word $C$, in particular closed contours.
  Simon–Yaffe (1982), Eq. (14), establishes exponential perimeter
  decay for rectangles via the transfer matrix; see also
  [Simon, *The Statistical Mechanics of Lattice Gases*, vol. I (1993), Section I.2(v), p. 28](https://api.pageplace.de/preview/DT0400.9781400863433_A23705325/preview-9781400863433_A23705325.pdf#page=40).
  The finite-volume proof here uses conditional independent Haar regeneration.
- [`SlotGeometry.lean`](SlotGeometry.lean) proves that the $b$
  elementary fine links of a straight coarse edge are distinct,
  mutually plaquette-independent, and disjoint from other coarse
  paths. [`BlockMixing.lean`](BlockMixing.lean) uses their actual
  ordered holonomies and proves
  `norm_straightBlock_expectation_sub_haar`:
  every continuous observable $F$ with coarse support $S$ satisfies
  $$
  |\langle F\rangle_{\mathrm{blocked}}-\langle F\rangle_{\mathrm{Haar}}|
  \le 2\|F\|_\infty |S|(1-\delta_\beta)^b.
  $$
  This applies for every finite real coupling, every $b\ge1$ and all
  positive rectangular periods. The fixed-coupling, fixed-coarse-torus
  limit of the pushed-forward Wilson probabilities is the genuine
  independent Haar law (`tendsto_straightBlockLaw_haar`). This shows
  loss of information in unrenormalized straight holonomies under
  arbitrarily long blocking at fixed bare coupling, not a bound for a
  renormalized continuum field at asymptotic-freedom scaling.

The ordered-link restriction is described in
[Ilya Chevyrev, *Yang–Mills Measure on the Two-Dimensional Torus as a Random Distribution*, §2.3 immediately after Eq. (2.1)](https://arxiv.org/pdf/1808.09196v3#page=8),
where the discrete setup is written in dimension `d`. For the lattice
Stokes construction see [Rudolf Golubich, §3.1, Fig. 3.2](https://repositum.tuwien.at/bitstream/20.500.12708/20421/1/Golubich%20Rudolf%20Christopher%20Franz%20-%202022%20-%20Improvement%20of%20vortex%20detection%20in...pdf#page=51).
For existence/uniqueness of the projective law and consistency of the
Haar cylinder family see [Ashtekar–Lewandowski, Theorem 2(a)–(b) and §3.3](https://arxiv.org/pdf/gr-qc/9411046v1#page=14).

The existing [balanced tube](../BalancedTubeBlockSpin.lean) resolves the
one-axis midpoint coarse/detail disintegration. The open-box strip and
path products in [TileMaxwellComparison](../../../../YangMills4DPlaquetteCorrelationLength/TileMaxwellComparison.lean)
use a fixed tree gauge. Neither supplies the periodic, gauge-free
rectangular boundary factorization or the projective family used here.

This is a compact **holonomy** law, not a continuum Yang–Mills/OS
construction, nor [Bałaban's interacting effective action](https://doi.org/10.1007/BF01238433).
The cutoff-dependent coarse law is not assumed to be nearest-neighbor
Wilson. No physical UV regularity or nontriviality at asymptotic-freedom scaling is proved.
