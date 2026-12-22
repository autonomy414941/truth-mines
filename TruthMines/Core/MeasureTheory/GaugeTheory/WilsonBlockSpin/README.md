# Straight Wilson blocking and projective gauge laws

This package implements the straight holonomy restriction on the native
four-dimensional periodic `SU(N)` Wilson lattice. It uses the same
`GaugeConfig`, Wilson action, finite Gibbs probabilities, local gauge
changes, and product Haar measures as the surrounding modules.

- [`Holonomy.lean`](Holonomy.lean) proves the discrete non-Abelian Stokes
  formula `rectangleHolonomy_eq_ordered_surface_product`: the boundary
  word is the ordered product of every elementary plaquette, conjugated
  by the explicit horizontal-then-vertical path from the base to the
  cell. The columns run right to left and the rows bottom to top.
  Wrapped rectangles count each elementary occurrence. The existing
  Core Hilbert–Schmidt list-product theorem gives the accompanying
  area-times-sum Wilson-defect estimate.
- [`FourAxis.lean`](FourAxis.lean) takes the actual ordered fine-link
  holonomies as coarse links. The map is continuous and locally gauge
  covariant. Exact transport of product Haar uses a lift of coarse left
  translations to the first fine links. The total coefficient-one
  Wilson action also cannot increase after averaging over **all**
  fine-torus translations: the area factor `b²` and `b²` cells per
  coarse plaquette match the count ratio `b⁴` of fine and coarse sites.
- [`BlockedLaw.lean`](BlockedLaw.lean) gives the same action inequality at
  a fixed origin for any translation-invariant finite law, and exact
  pushforward preserves stationarity. Repeated blocking of the genuine
  finite Wilson law does not increase the expected coefficient-one
  action, with the probability coupling independent of the observable.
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

The ordered-link restriction is described in
[Ilya Chevyrev, *Yang–Mills Measure on the Two-Dimensional Torus as a Random Distribution*, §2.3 immediately after Eq. (2.1)](https://arxiv.org/pdf/1808.09196v3#page=8),
where the discrete setup is written in dimension `d`. For the lattice
Stokes construction see [Rudolf Golubich, §3.1, Fig. 3.2](https://repositum.tuwien.at/bitstream/20.500.12708/20421/1/Golubich%20Rudolf%20Christopher%20Franz%20-%202022%20-%20Improvement%20of%20vortex%20detection%20in...pdf#page=51).
For existence/uniqueness of the projective law and consistency of the
Haar cylinder family see [Ashtekar–Lewandowski, Theorem 2(a)–(b) and §3.3](https://arxiv.org/pdf/gr-qc/9411046v1#page=14).
The exact four-axis action inequality is an auxiliary consequence of the
Stokes estimate and the counting identity, not attributed to these works.

The existing [balanced tube](../BalancedTubeBlockSpin.lean) resolves the
one-axis midpoint coarse/detail disintegration. The open-box strip and
path products in [TileMaxwellComparison](../../../../YangMills4DPlaquetteCorrelationLength/TileMaxwellComparison.lean)
use a fixed tree gauge. Neither supplies the periodic, gauge-free
rectangular boundary factorization or the projective family used here.

This is a compact **holonomy** law, not a continuum Yang–Mills/OS
construction, nor [Bałaban's interacting effective action](https://doi.org/10.1007/BF01238433).
The cutoff-dependent coarse law is not assumed to be nearest-neighbor
Wilson. At a fixed coarse torus and depth `n`, the action inequality is
stronger than the trivial `12 |Λ_coarse|` bound only when the mean fine
defect is below `2 b^(-4n)`. It does not establish small-loop physical
UV regularity or nontriviality at asymptotic-freedom scaling.
