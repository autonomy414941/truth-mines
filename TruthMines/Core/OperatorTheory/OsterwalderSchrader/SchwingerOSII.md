# Corrected scalar Osterwalder–Schrader time-tube reconstruction

Foundation track `yang-mills-gauge-qft`, item 2. The target of this draft is
Theorems 4.1–4.3 of [Osterwalder and Schrader (1975), sections IV–VI](https://doi.org/10.1007/BF01608978):
derive an analytic time-tube representative of the actual ordered scalar
Schwinger distributions and the all-order growth estimate (4.6). This is
established mathematics, not a novelty claim or a Wilson continuum-limit
construction.

**The full conclusion is not yet proved in Lean.** It is spelled out as
`Schwinger.corrected_OSII_tempered_time_tube_statement : Prop`, not as a theorem,
axiom, or assumption used by a proof. `CorrectedScalarOSAxioms` imposes the
linear-order estimate and Euclidean covariance on the original collision-flat
tests, represented by an ambient tempered family. The existing
`ScalarOsterwalderSchrader` supplies these conditions. The opening cut theorem
currently uses the existing `ScalarOSTimeData`; constructing a covariant
representative of the original collision-flat input and proving agreement
independently of the representative are still part of the full proof.

## What the draft proves

* `SchwingerCutFourier` reuses Mathlib's multidimensional torus and Fourier
  transforms. It proves convergence in every Schwartz seminorm of a compact
  masked Fourier expansion and uniformly controls the polynomially weighted
  absolute sum. This handles simultaneous nonseparated dependence on both
  physical blocks.
* `SchwingerIntrinsicWick` continues the **existing** intrinsic Schwinger
  semigroup using the existing Wick functional calculus. For nonnegative real
  gap, matrix coefficients equal the original Schwartz distribution with the
  right block shifted, not a product approximation to a different covariance.
* `Cut.compact_physical_gap_uniform` provides one compact
  physical chart at any ordered cut, a single finite Schwartz bound for all
  tests in that chart, and the holomorphic central gap agreeing with the
  original real cut. Its input does **not** assume a Fourier expansion,
  a Hilbert-mode estimate, joint analyticity, or any growth in the other gaps.

## Plan to close the stated theorem

1. Use the compact-chart bound and Cauchy estimates in four independent
   physically rotated directions at each successive gap. From the resulting
   finite-order pure-direction estimates, obtain the real analytic
   distribution representative; the Fourier cutoff estimates must retain
   the correct support and local radius.
2. Establish the real-point growth bound by Gevrey compact radial smoothing.
   Estimate the actual reflected Gram on collision-flat tests. The partial
   convolution with transverse variables frozen has scaling
   `radius^(-12)`, whereas the full convolution on complex four-space has
   scaling `radius^(-8)`; using the former still gives linear-order growth.
3. Continue jointly through the reflected charts: construct the genuine
   Hilbert states using a real-centered doubled Taylor polydisc, identify
   overlaps, and propagate the true contraction bound through the convex
   log-tube stages. The weighted diagonal comparisons produce (6.28);
   the angular cutoff and common regulator can then be eliminated without
   increasing the time exponent beyond `(2 B + t) k`.
4. In the subsequent relativistic completion, take tempered boundary
   values, identify the forward-cone spectrum and proper-orthochronous
   covariance, prove positivity and locality, and construct the Wightman
   field and vacuum representation. No statement in this draft claims
   that completion, reflection positivity alone implying (4.6), or a
   nontrivial Yang–Mills continuum model.

## Prior formalizations

[FormalQFT/OSreconstruction](https://github.com/FormalQFT/OSreconstruction)
has related tube, Wightman, and OS reconstruction infrastructure. The public
[OpenAI-YM gauge theory formalization](https://github.com/yang-mills-group/OpenAI-YM-20261028)
also contains relativistic reconstruction in its gauge scaling-limit program.
This draft builds on Truth Mines' accepted scalar Schwinger form and time
semigroup; it does not claim to be a first formalization or reuse the
implementations of those projects. The literature/registry check is attached
to the draft pull request.
