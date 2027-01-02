# Circular two-horizon Kerr–de Sitter uniqueness

The formal result is
`TruthMines.Results.KerrDeSitterUniqueness.stationaryAxisymmetricTwoHorizonKerrDeSitterUniqueness`
in [Solution.lean](Solution.lean), of type
`Claim.stationaryAxisymmetricTwoHorizonKerrDeSitterUniqueness` in
[Statement.lean](Statement.lean).

## Scope and conclusion

This is a global classification **within the specified circular conformal
orbit-rectangle chart**. The input consists of four smooth reflected
profiles, positive regular lapse and axial-radius quotients, a positive
cosmological constant and conformal modulus, two regular nondegenerate
Killing horizons, strut-free polar axes, and the coordinate four-dimensional
vacuum Einstein equations. The global circular chart and its axial
symmetry are hypotheses, not conclusions of this theorem.

The output includes conserved signed Komar angular momentum, the strict
sub-ultracold spin inequality, exclusive global equivariant isometry and
unique model parameters for unequal-area Kerr–de Sitter and equal-area
Kerr–Nariai (including zero spin), and actual realizations of every
admitted parameter in both families. The result does not require
analyticity, a small-spin restriction, closeness to a comparison
solution, or a pre-assumed reduced Einstein system. It does not classify
arbitrary stationary domains of outer communications, multiple-horizon
exteriors, or local germs at degenerate horizons.

## Proof architecture

* The native four-dimensional Einstein equations give the actual reduced
  circular equations, global twist, and invariant charge and horizon
  data. The model locus and its fixed-spin area continuation are analyzed
  in the same chart.
* Uniform estimates of the actual profiles in physical coordinates,
  including the degenerate axes and corners, give smooth compactness for
  recentered limits of an unbounded conformal modulus.
* The actual translated-cylinder family has an attained polar area
  distance minimum. Its minimal meridian admits a genuine smooth
  optical normal family. The substatic equations force rigidity of the
  minimizing flow. Bounded spatial-product-time windows admit actual
  native phase endpoints and restart on the same normal map, yielding
  a complete longitudinal spatial coordinate, a positive entire
  separated lapse, and a nonsingular immersed product on the principal
  strip. Global injectivity or surjectivity of this spatial
  parametrization is not asserted or needed here.
* The actual transverse area coordinate has smooth pole profiles with
  the correct slopes and signed twist jump. The covariant scalar and
  substatic equations of the same limit imply the split ordinary
  differential equations, the strict transverse area range and the
  cold-branch identity. Hence the attained area is the cold area.
  [NativeActualColdAreaEndgame.lean](NativeActualColdAreaEndgame.lean)
  proves this actual conclusion. It discharges the geometric premise of
  the modulus-ceiling and model-existence argument in
  [NativeConditionalColdAreaEndgame.lean](NativeConditionalColdAreaEndgame.lean).
* [B1GlobalEndgame.lean](B1GlobalEndgame.lean) converts actual model
  existence into the exact exclusive classification, parameter
  uniqueness, conserved charge, strict spin bound and constructive
  realizations of the formal claim. The zero-spin case is included.

## Current literature comparison

The source versions below were checked on 2027-01-02, with the scope of
the comparison limited to the stated circular-chart class. The updated
bibliographic details here clarify the opening literature comment in the
unchanged formal specification.

* [Fang, *On the uniqueness of Kerr-de Sitter spacetimes*, arXiv:2509.05789v1](https://arxiv.org/html/2509.05789v1)
  (2025-09-06), Conjecture 1.3 and Theorems 2.2, 2.4, 2.6: the conjecture
  concerns stationary domains more generally. The uniqueness theorems
  retain the stated Mars–Simon and ergoregion hypotheses; Theorem 2.4
  gives axial symmetry, and Remark 2.5 explicitly identifies the missing
  positive-Λ Carter–Robinson analogue. The present result gives the
  classification after assuming the global circular rectangle, without
  the Fang `E1/E2/C1/C2` assumptions. It is not the whole Conjecture 1.3.
* [Tian, *Uniqueness of Axisymmetric Static Triples on S² × I*, arXiv:2612.29932v1](https://arxiv.org/html/2612.29932v1)
  (2026-12-18), Theorem A and Proposition 2.3: static axisymmetric triples
  of the given topology are Schwarzschild–de Sitter or Nariai, and the
  static orbit chart is constructed there. The rotating classification
  here is for a given circular conformal rectangle.
* [Hintz, *Uniqueness of Kerr–Newman–de Sitter black holes with small angular momenta*, arXiv:1702.05239v2](https://arxiv.org/html/1702.05239v2)
  (2020-05-27), Theorem 1.1: perturbative stationary uniqueness near a
  prescribed nondegenerate Reissner–Nordström–de Sitter background, with
  an analogous slowly rotating vacuum case. This is the title and scope
  of the cited paper, not a general all-spin uniqueness theorem.
* [Alexakis, arXiv:2612.32747v1](https://arxiv.org/html/2612.32747v1)
  (2026-12-20), Theorem 1.1, Corollary 1.1 and Remark 4.1: the uniqueness
  corollary uses the asymptotically flat Λ = 0 theory; for positive
  cosmological constant the extension discussion has an additional
  separating timelike cylinder and null-expansion conditions. It does
  not supply the general positive-Λ global uniqueness result.
* [Zhou, *Finite Determination of Einstein Metrics near Degenerate Killing Horizons*, arXiv:2611.11495v2](https://arxiv.org/html/2611.11495v2)
  (2026-12-13), Theorems 1.1 and 5.1: the latest version treats local
  degenerate-horizon germs for the full regular cosmological extremal
  branch under its graph hypothesis. It does not assume ambient axial
  symmetry but is a different local problem. Its earlier small-spin
  formulation is not the current comparison.
* [Gabach Clément–Reiris–Simon, arXiv:1501.07243v2](https://arxiv.org/html/1501.07243v2)
  (2015-02-02), Theorem 1.1: the sharp **non-strict** numerical spin
  ceiling is prior art for stable axisymmetric MOTS under the dominant
  energy condition. The contribution here is the strict conclusion in
  the specified vacuum two-horizon class without an entry stability
  hypothesis, not discovery of a new numerical optimum.
* [Mars–Senovilla, arXiv:1307.5018v3](https://arxiv.org/html/1307.5018v3)
  and [Katona–Lucietti, arXiv:2309.04238v2](https://arxiv.org/html/2309.04238v2)
  concern aligned local type-D geometry and analytic static degenerate
  horizons, respectively. [Borghini–Chruściel–Mazzieri, arXiv:1909.05941v1](https://arxiv.org/html/1909.05941v1)
  treats static triples with additional virtual-mass and separating
  stratum assumptions.
* Multi-horizon examples are distinct: [LeFloch–Rozoy,
  arXiv:2610.34555v1](https://arxiv.org/abs/2610.34555v1) has three
  horizons; [arXiv:2611.31019v1](https://arxiv.org/abs/2611.31019v1) adds
  two horizons to Schwarzschild–de Sitter. [McCormick,
  arXiv:2612.13691v1](https://arxiv.org/html/2612.13691v1), Theorem A,
  glues small holes into de Sitter (not Nariai), with N+1 boundary
  spheres; Theorem B starts from subextremal Schwarzschild–de Sitter
  and has N+2. The numerical static and rotating binary results
  [arXiv:2303.07361v2](https://arxiv.org/abs/2303.07361v2) and
  [arXiv:2406.10333v1](https://arxiv.org/abs/2406.10333v1) likewise do not
  fall within the single-hole two-horizon scope.
* Recent asymptotically flat uniqueness results and submissions
  [arXiv:2612.44998v1](https://arxiv.org/html/2612.44998v1),
  [arXiv:2611.16853v1](https://arxiv.org/html/2611.16853v1) and
  [arXiv:2608.23325v2](https://arxiv.org/html/2608.23325v2) treat
  Λ = 0 rather than the positive-cosmological-constant problem.
  [Hexagon 2612.10302v1](https://hexagonmath.org/pdf/2612.10302v1) gives a
  conditional positive-Λ saturated-null subset result, not this
  general circular-chart classification; the [local extension
  2612.07325v1](https://hexagonmath.org/pdf/2612.07325v1) and [distorted
  extremal 2612.05933v1](https://hexagonmath.org/pdf/2612.05933v1)
  submissions treat Λ = 0.

Targeted searches of arXiv, alphaXiv, Hexagon Math, Zenodo and relevant
author/journal repositories on the date above did not locate an identical
unconditional smooth all-spin positive-Λ circular-rectangle classification.
This is not an exhaustive priority assertion. Preprint statements are
distinguished from independent verification; the cited outside proofs
were not independently reverified in full. Some mirrored alphaXiv pages
were not retrievable, and the full primary contents of Hexagon
2612.08139v1, 2612.08140v1 and 2612.08005v2 were not completely accessible
for this check.

The theorem was proved in Lean, rather than importing an external
classification hypothesis. The formal Statement remains the precise
authority for every hypothesis and conclusion.
