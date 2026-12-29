# Periodic SU(N) small-field Gaussian comparison

For the native periodic Wilson theory in four dimensions and every `N ≥ 2`,
[`exists_periodic_wilson_mixed_gaussian_comparison`](PeriodicSmallFieldReference.lean)
is the downstream entry point. It compares the actual cutoff Wilson integral
against one reference integral, with no unspecified measure, action, or precision.
This is a [Core/README.md](../../Core/README.md) (formerly Track 5, item 3) finite-lattice
small-field integration tool for constructive gauge theory.

Take a measurable coordinate window `D` inside the product of chart balls of radius
`ρ < r_N`, and any nonnegative measurable gauge observable `F`. Pull the window
back through the existing inverse chart and intersect with the actual link-chart
domain. The witnesses retain both chart round trips; the theorem identifies the
resulting gauge event with the image of `D` under the actual exponential chart.
It compares the resulting integral of `F exp(-S_W)` against
exactly the same window and observable in the Maxwell coordinates. The factors
are `c_N^|E| exp(±δ)`, where
`δ = 2 C_N |E| ρ² + 64 |β| |P| ρ³`. The one-link chart already proves the actual
normalized Haar change of variables, with `c_N > 0` and
`|J(x) - 1| ≤ C_N ‖x‖²`. The product bound follows from
`|log J| ≤ 2 |J - 1|` on `J ≥ 1/2`, adding over canonical links. The action
error uses the established small-field normal form and
`‖A_e‖op ≤ ‖A_e‖HS ≤ ρ`.

On the reference side the oriented periodic coboundary is diagonalized by
an orthogonal change of variables preserving Lebesgue volume. The returned
`PeriodicMaxwellModes` contains the orthonormal basis, the nonnegative
eigenvalues, and the eigenvector equation for the actual coboundary adjoint
square. Its chart is exactly evaluation in that basis followed by the
fixed link-coordinate identification. For a positive precision coefficient `a_i = β λ_i / (2N)`, the exact factor is
`sqrt(π / a_i)` and the normalized measure is the Mathlib centered Gaussian
with variance `1 / (2 a_i)`. At `a_i = 0` the coordinate is Lebesgue and
the prefactor is one. Constant direction fields are explicitly proved to
be zero modes. Thus the theorem does not normalize the uncut periodic form,
discard flat modes, assume a gauge slice is injective, or claim a
continuum limit. In particular the result remains valid on period-one tori.
For the constant observable one and a window of positive Lebesgue measure,
the same theorem proves that its mixed reference integral is positive and finite.

## Existing work and references

* The group's exponential, Haar measure, and rank conventions are reused
  from #1106 and [the verified SU(N) chart](SUNLieChartAndHaar.lean).
* The ordered plaquette logarithm and cubic action remainder come from
  [the small-field normal form](../../Core/MeasureTheory/GaugeTheory/SmallField/README.md).
  This package does not move or reimplement either API.
* The classical positive-mode normalization is
  [Chalker and Lukas, *M.Phys Option in Theoretical Physics: C6*, §1.1, equations (1.25) and
  (1.28)–(1.31)](https://www-thphys.physics.ox.ac.uk/people/JohnChalker/theory/lecture-notes.pdf#page=7),
  or [Chatterjee, equations (12.3)–(12.5)](https://arxiv.org/pdf/1602.01222#page=28).
  On a zero axis the density is identically one, so the same exact product
  argument uses Lebesgue on that axis rather than pretending the above
  positive-definite normalization applies there.
* [Chatterjee, *The leading term of the Yang–Mills free energy*,
  Theorem 11.1, the proof of Lemma 17.2, and equation (17.7)](https://arxiv.org/abs/1602.01222) develops the weak-coupling
  Wilson-to-Gaussian comparison on gauge-fixed open boxes with U(N). Our
  module treats the cutoff comparison and physical flat directions on
  the finite SU(N) torus, not that paper's free-energy limit.
* [Yang–Mills informalization, III.4](https://mgubi.org/yang-mills-informalization/outline/units/III-4.html)
  formalizes related sector Gaussian changes in a different Lean
  development; its frozen/active reduction is not re-created here.
  Existing [tile comparisons](TileEntropyAndGaussianCoupling.lean) address
  gauge-fixed open boxes, not the present all-link torus cutoff.

The generic finite-product chart calculation and positive/flat mode
measure identity use Mathlib directly, in the Core modules
[`ProductChart`](../../Core/MeasureTheory/GaugeTheory/SmallField/ProductChart.lean)
and [`GaussianModes`](../../Core/MeasureTheory/GaugeTheory/SmallField/GaussianModes.lean).


## Verification

`PeriodicSmallFieldExamples.lean` verifies that the all-link reference on
the one-site torus is exactly Lebesgue on every measurable window. A single
color impulse on a two-site anisotropic torus gives strictly positive
quadratic energy, so the verified coboundary is not the zero map.

```sh
lake build TruthMines.Results.YangMills4DPlaquetteCorrelationLength.PeriodicSmallFieldExamples
```
