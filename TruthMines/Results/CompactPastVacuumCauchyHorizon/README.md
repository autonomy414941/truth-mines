# One-ended pure-vacuum Cauchy-horizon construction with compact initial past

The exact frozen statement is
**Claim.unconditional_af_pure_vacuum_compact_past_cauchy_horizon**
in [Statement.lean](Statement.lean); [Solution.lean](Solution.lean) proves it.

**Research disposition (27 December 2026):** this complete independently
verified construction is preserved on its research branch, not submitted as
a new-result pull request. The external overlap audit below establishes that
the mathematical claim follows from two unrefereed December 2026 manuscripts,
if their relevant assertions are valid, together with a classical spherical
end variation. The proof here makes no use of those manuscripts or their
elliptic gluing arguments. Independent construction and Lean verification are
valuable, but are not asserted as new mathematical novelty. The formal claim
and its protected implementation files remain unchanged, including their
earlier specification comments.

## Exact scope

There is one smooth connected one-ended asymptotically flat three-manifold
with complete vacuum data and a compact protected core. For every compact
set containing the core, the corresponding fixed-core vacuum data fiber
contains a family indexed by the real unit interval with pairwise globally
non-isometric spatial Riemannian metrics. Every datum in that fiber has a
maximal globally hyperbolic vacuum development, and every such development
has the two proper smooth vacuum extensions specified in the claim, with
no common Hausdorff C1 open-embedding continuation. Each extension has a
future timelike boundary neighborhood whose initial causal past lies in
the core and a periodic smooth future timelike curve. The specific witnesses
place the curves inside the attached collars; the formal statement quantifies
them separately. Future C0 and locally W1,2 extendibility follows.

This is not a resolution or refutation of generic strong cosmic censorship.
Compact initial past does not mean that the entire horizon is compactly
generated. The construction has a flat-Misner solid torus and a nonzero
second form there; the formal claim does not require a particular topology or
nonzero second form. Non-isometry is of the initial spatial metrics, not of
the maximal vacuum spacetimes.

## Construction and verification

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
  The family is expressed in the common base areal-radius end chart.
  Derivative bounds hold at all orders, and
  [AutomaticCompleteness.lean](AutomaticCompleteness.lean) gives the
  resulting geodesic completeness.
* [NonIsometricFamily.lean](NonIsometricFamily.lean) converts distinct positive
  scalar-curvature decay powers into global non-isometry.
  [MGHDBridge.lean](MGHDBridge.lean),
  [CompactPastAttachment.lean](CompactPastAttachment.lean) and
  [MisnerCore.lean](MisnerCore.lean) implement maximal development and the
  causal extension argument. [ODEInterface.lean](ODEInterface.lean) connects
  these verified components without an assumed elliptic gluing theorem.

At a9ee8db9678cf8ef4c8500274e78db6236a5f178, all 11 changed Lean modules
(4195 build jobs) and all 11 required compiled audits passed. The final
theorem uses only propext, Classical.choice, and Quot.sound. Static checks
reported zero errors and warnings. This documentation update leaves the
verified Lean source blobs untouched.

## External overlap audit

The parent conjecture is vacuum strong cosmic censorship in the regularity
discussed by [Christodoulou](https://arxiv.org/abs/0805.3880) and
[Dafermos–Luk](https://arxiv.org/abs/1710.01722). Ori's
[2005](https://arxiv.org/abs/gr-qc/0503077) and
[2007](https://arxiv.org/abs/gr-qc/0701024) models use matter outside their
vacuum cores. [Xavier, 2026, Section II](https://arxiv.org/html/2607.00788v1#S2)
leaves exterior matching untreated. The localized gluing of
[Chruściel–Delay](https://arxiv.org/abs/gr-qc/0301073) and
[Chruściel–Isenberg–Pollack](https://arxiv.org/abs/gr-qc/0403066)
has substantive hypotheses; it is not invoked in the proof here.

Both relevant primary manuscripts were retrieved and examined on 27 December
2026: [Zenodo 25630230, v1](https://doi.org/10.5281/zenodo.25630230) and
[Zenodo 25561119, v2](https://doi.org/10.5281/zenodo.25561119), by
Iarochkin–Mamleev–Solganik–Yurov. They are unrefereed. We checked the
implication from their precise assertions, not every proof or external input.

* Record 25630230, Lemma 3.1(a,b), p. 9, directly gives a scalar-flat metric
  on R3 with exact mass-one Schwarzschild end and a bounded Taub footprint,
  using other gluing results. This is smooth complete one-ended vacuum
  data with zero second form. Corollary 1.4 and its unarchived companion
  are not needed. Choose a slightly smaller footprint with compact closure
  as the common core.
* Record 25561119, Lemmas 2.1(a), 2.2, 4.2(b), and Section 9 (p. 17),
  place the smaller Taub band inside the actual domain of dependence of
  the preserved initial footprint. Every datum in any protected fiber
  contains the same footprint. Record 25630230, Proposition 7.1 (pp. 19–20),
  constructs both sign collars, their incompatible Hausdorff C1 extensions,
  and timelike fibres. The collar intersected with the original MGHD lies
  in that localized domain; thus its initial causal past is in the common
  core. Timelike transverse crossing of the smooth horizon and smooth
  regularity give the remaining boundary conditions.
* The pairwise non-isometric initial-metric family follows by an elementary
  classical spherical-end construction. In the fixed areal chart, outside
  any prescribed compact set, put s = 3 + α for α in [0,1], and
  k = χ(r) r^(-s), with a smooth cutoff zero on an inner collar and one far
  out. Set F = 1 − 2/r + r²k² and g = dr²/F + r²dΩ², with orthonormal
  second-form eigenvalues k+rk' radially and k tangentially. The momentum
  relation holds, and the scalar curvature
  R = 2(1−F−rF')/r² = −6k²−4rkk'
  gives the Hamiltonian constraint; see
  [Ó Murchadha–Roszkowski, equations (5)–(7)](https://arxiv.org/abs/gr-qc/0307050).
  F remains positive outside a sufficiently large radius, the original data
  match exactly on the inner collar, and all-order AF decay and completeness
  follow. Eventually R = (4s−6)r^(-2s)>0. Intrinsic distance is comparable to
  r on a one-ended AF space, so isometries preserve this decay exponent.
  Distinct α therefore give globally non-isometric initial metrics, all
  protecting the same arbitrary compact set.

Thus, conditional on the validity of the specific unrefereed results used,
all conjuncts of the frozen claim follow. The present independently
verified construction does not rely on those results, proves genuine
one-dimensional pure-vacuum matching and explicit geometric witnesses, and
remains available for reuse, but the frozen claim is not presented as a new
external result.
