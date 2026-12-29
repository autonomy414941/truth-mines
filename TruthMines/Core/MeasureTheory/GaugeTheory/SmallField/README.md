# Small-field Wilson normal form for general SU(N)

This development proves a single normal-form theorem for the small-field Wilson
action on the existing periodic four-torus. It does not introduce
another lattice, colour space, unitary group, Haar measure, or Wilson
action. The development is under [Core/README.md](../../../README.md) (formerly Track 5, item 3).

## Main statement and current scope

[WilsonNormalForm.lean](WilsonNormalForm.lean) proves the compound
theorem `wilson_small_field_normal_form` for every N ≥ 2: for each actual oriented plaquette, the
principal logarithm of its holonomy in exponential link coordinates
has an explicit quadratic Baker–Campbell–Hausdorff expansion and a
dimension-free cubic error. The same statement bounds the difference
between the full Wilson action and the quadratic lattice curvature
action, in the normalization used by `Lattice4DWilson.wilsonAction`.
Only the logarithmic conclusion uses the half-unit smallness condition.
The summed action error is global in the real scaling parameter.

The determinant-one exponential is supplied by the existing
SUN API, consolidated independently in
[#1106](https://github.com/tomato414941/truth-mines/pull/1106).
The present change does not migrate any existing caller.
[UnitaryLog.lean](UnitaryLog.lean) uses Mathlib's canonical principal
functional calculus and scalar complex logarithm bound.
[OrderedExponentials.lean](OrderedExponentials.lean) controls the
ordered quadratic product. [FourFactorBCH.lean](FourFactorBCH.lean)
combines these ingredients on the half unit ball: if `s` is the sum
of the four generator norms, the BCH log remainder is at most `3s^3`.

## Why the logarithm and action estimates fit together

The actual `plaquetteHolonomy` is a left-ordered product of the four
native group exponentials, with negative time for the two inverse
links. Around the identity the first term is the oriented lattice
coboundary, and the second Lie term is the half sum of ordered
commutators. A sum of commutators has zero trace, so the quadratic real
trace of the exponential product is one half of the trace of the square
of the linear curvature. Operator-norm error bounds control the
normalized trace uniformly in the group rank.

A principal logarithm of an arbitrary special-unitary matrix in a
rank-independent operator-norm ball need not be traceless. For the
plaquette product, keep all four link fields on the straight
exponential path. The path never reaches the branch cut under the
smallness hypothesis. The trace of the logarithm is continuous and,
by the determinant relation, always an integer multiple of $2\pi i$.
It is zero at the identity.

[Examples.lean](Examples.lean) checks the actual one-site torus with
noncommuting Pauli links: the linear term vanishes, but the ordered
logarithm has a nonzero second-order coefficient.

## Prior art and use

The action comparison is the finite weak-field estimate of
[Chatterjee, *The leading term of the Yang–Mills free energy*,
Lemma 16.2 and Theorem 16.3](https://arxiv.org/pdf/1602.01222#page=39).
That version uses U(N) on a box and an unnormalized real trace with
dimension-dependent constants. Here the native model is SU(N) on the
periodic four-torus, with the factor beta/N and an explicit local
operator-norm error. This box-to-torus statement is not
[Bałaban's multiscale theorem](https://doi.org/10.1007/BF01215223).
The first-order plaquette estimate, colour coordinates, Haar chart,
and Maxwell comparison in this repository are already present in
[#978](https://github.com/tomato414941/truth-mines/pull/978).
The development leaves those definitions and callers untouched. It adds a
quantitative second-order principal-log normal form, rather than
repeating the first-order estimate. The [local group geometry of the
external Lean Yang–Mills development](https://mgubi.org/yang-mills-informalization/outline/units/I-1.html)
already supplies a local analytic logarithm on its own gauge-group
model; the present interface uses the native Wilson model and
explicit operator-norm radius and error instead. No first
formalization or continuum/mass-gap claim is made.

The periodic quadratic form can have zero modes. A normalized Gaussian
on the entire field space therefore cannot be inferred: one can keep a
finite cutoff in the zero modes or pass to a complementary sector.
The normal-form theorem alone asserts no Gaussian integral. The follow-on
[periodic Haar and Gaussian comparison](../../../../Results/YangMills4DPlaquetteCorrelationLength/PeriodicSmallField.md)
uses the shared [product-chart identities](ProductChart.lean) and
[Gaussian mode normalization](GaussianModes.lean), keeping flat
coordinates in the cutoff rather than giving them a probability law.

Build the theorem and its Pauli regression with:
```sh
lake build TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.Examples
```
