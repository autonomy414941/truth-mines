# One-ended pure-vacuum Cauchy-horizon construction with compact initial past

The exact statement is **Claim.unconditional_af_pure_vacuum_compact_past_cauchy_horizon**
in [Statement.lean](Statement.lean); [Solution.lean](Solution.lean) proves it.
This is an existence and fixed-core persistence result relevant to strong
cosmic censorship, not a resolution (or refutation) of its generic
inextendibility assertion.

The construction supplies a single connected, smooth, one-ended asymptotically
flat three-manifold with complete vacuum data and a compact protected core.
For every compact set containing that core, there is a continuum of pairwise
globally non-isometric Riemannian metrics in the corresponding fixed-core
vacuum data fiber. Every datum in that fiber has a maximal globally
hyperbolic vacuum development, and every such development has the two smooth
vacuum extensions specified in the formal statement. The extensions have no
common Hausdorff C1 open-embedding continuation; their specified future
boundary neighborhoods have initial causal pasts in the protected core and
contain closed future timelike curves. The resulting future extendibility
is also in the stated C0 and locally W1,2 sense. Compact initial past here does
not mean that the whole Cauchy horizon is compactly generated.

## Construction

* [S1S2BridgeODE.lean](S1S2BridgeODE.lean) constructs the punctured bridge from two
  smooth solid-torus pieces. It solves a linear radius equation with a
  shooting parameter, proves the actual coordinate vacuum constraints in
  diagonal flat and polar charts, and verifies the Misner and flat-Kasner
  collar matches, the single point puncture, and compactness away from it.
* [ExteriorBounceCertificate.lean](ExteriorBounceCertificate.lean) proves an
  exact interval enclosure for the smooth entrance of the nonlinear vacuum
  ODE, using outward-rounded integers and Lean-kernel evaluation.
  [ExteriorPolynomialODE.lean](ExteriorPolynomialODE.lean) then constructs
  the global controlled continuation, exact vacuum constraint matching,
  arbitrary-compact protection, and strict scalar-curvature power exponents.
  The family is expressed in the common base areal-radius end chart rather
  than with separate asymptotic coordinate gauges. Derivative bounds hold at
  all orders, and [AutomaticCompleteness.lean](AutomaticCompleteness.lean)
  gives the resulting Riemannian geodesic completeness.
* [NonIsometricFamily.lean](NonIsometricFamily.lean) converts distinct positive
  scalar-curvature decay powers into global non-isometry.
  [MGHDBridge.lean](MGHDBridge.lean), [CompactPastAttachment.lean](CompactPastAttachment.lean)
  and [MisnerCore.lean](MisnerCore.lean) implement maximal development and the
  causal extension argument. [ODEInterface.lean](ODEInterface.lean) connects
  these verified components without an assumed elliptic gluing theorem.

## Literature comparison

The parent question is the vacuum strong-cosmic-censorship conjecture in the
regularity discussed by Christodoulou ([arXiv:0805.3880](https://arxiv.org/abs/0805.3880))
and Dafermos–Luk ([arXiv:1710.01722](https://arxiv.org/abs/1710.01722)).
Dafermos–Luk's dynamical Kerr interior result concerns a continuous extension
from appropriate black-hole interior data; it does not give the fixed-core,
one-ended complete vacuum families asserted here.

Ori's [2007 model](https://arxiv.org/abs/gr-qc/0701024) has a vacuum toroidal core
and an asymptotically flat vacuum exterior separated by a non-vacuum dust
envelope. Xavier's [2026 preprint](https://arxiv.org/html/2607.00788v1#S2)
gives a local vacuum core and explicitly leaves the exterior matching and
source outside the core untreated in Section II. The present construction
instead matches actual pure-vacuum constraints everywhere, and supplies
arbitrarily protected, pairwise non-isometric complete asymptotic ends.

The closest December 2026 unrefereed gluing manuscripts discussed in the
frozen statement are [Zenodo 25630230](https://doi.org/10.5281/zenodo.25630230)
and [Zenodo 25561119](https://doi.org/10.5281/zenodo.25561119). Their direct
records were unavailable during the repeat check on December 27; the
statement records the earlier comparison, including their use of quoted
elliptic gluing results and their different initial data and quantified
conclusions. The construction here does not rely on those gluing
assumptions. In particular, the conditional and local statements reported
in that comparison do not supply the verified arbitrary-core asymptotic
family. The exact result and this independent ODE proof should be judged
on their own, without asserting an exhaustive literature search or
generic-instability conclusion.

Other relevant gluing theory includes Chruściel–Delay
([arXiv:gr-qc/0301073](https://arxiv.org/abs/gr-qc/0301073))
and Chruściel–Isenberg–Pollack
([arXiv:gr-qc/0409047](https://arxiv.org/abs/gr-qc/0409047)).
These provide substantial localized vacuum gluing under appropriate
hypotheses, but the proof here uses the explicit one-dimensional constraints
instead of an unformalized invocation of those results.
