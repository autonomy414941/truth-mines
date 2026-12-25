# Geometric Hilbert 90

[Stacks Project, Theorem 59.24.1](https://stacks.math.columbia.edu/tag/03P7)
identifies the Picard group of any scheme with the first cohomology
of the multiplicative group in several topologies. Here
`PicardDescent.picardAddEquivEtaleH1`, in
[EtalePicardH1](EtalePicardH1.lean), is the small étale identification,
for an arbitrary scheme (including non-quasi-compact, non-separated
and non-reduced schemes). Both sides are the existing mathematical
objects: actual locally free rank-one scheme modules up to isomorphism,
with their tensor product, and native sheaf cohomology on Mathlib's
small étale site with the actual structure-ring units as coefficients.

## Proof structure

* [AffineRankOneDescent](AffineRankOneDescent.lean) uses finite generation,
  flatness and the rank function to descend local rank one through a
  faithfully flat ring map. Its conclusion gives an actual basic-open
  trivialization of the descended sheaf.
* [SchemeUnitDescent](SchemeUnitDescent.lean) compares sections of the
  actual structure sheaf under scheme pullback, including scalar
  automorphisms and composition.
* [EtaleTorsorOverlap](EtaleTorsorOverlap.lean) and
  [EtaleTorsorDescent](EtaleTorsorDescent.lean) use the differences
  of local sections of a genuine multiplicative torsor to construct
  native module descent data on an affine étale trivializing cover.
  The underlying faithfully flat descent is the existing affine
  quasi-coherent descent theorem. A comparison of the native descent
  data under base change, and a matching-family argument for the
  actual torsor, are in [EtaleTorsorRebase](EtaleTorsorRebase.lean) and
  [EtaleTorsorTriviality](EtaleTorsorTriviality.lean).
* [EtaleHilbert90](EtaleHilbert90.lean) proves
  `torsorZariskiLocallyInhabited`: every point has an ordinary
  open neighborhood carrying a section of every small étale
  multiplicative torsor. Openness of an étale morphism allows
  shrinking the base to a single surjective affine étale cover.
  The actual descended module becomes trivial on a further basic
  open, and its comparison gives a matching section of the torsor.
* [EtaleZariskiTorsors](EtaleZariskiTorsors.lean) identifies the units
  on an open subscheme with the Zariski coefficient sheaf and
  restricts an étale torsor to the ordinary Zariski site whenever
  it has Zariski-local sections.
* [EtaleCocycleExtension](EtaleCocycleExtension.lean) extends
  Zariski choices to étale objects by pullback along their
  factorizations through the chosen opens. The étale class is
  the class of the resulting actual unit cocycle; it respects
  sums and refinements. [EtaleCocycleRestriction](EtaleCocycleRestriction.lean)
  proves reflection of zero by restricting a coboundary, and
  proves that extension of the cocycle of a restricted étale
  torsor recovers its original class.

The canonical map sends a line module to its frame cocycle
(`picardAddEquivEtaleH1_mk`). Compatibility with the tensor product
is proved using the existing product of frames. Injectivity follows
by restricting a coboundary to the Zariski site; surjectivity follows
by classifying a genuine étale torsor, applying geometric Hilbert 90,
and taking the actual associated Zariski line module.

No fppf or syntomic comparison, Kummer sequence, or statement about
higher-degree étale cohomology is claimed here.
