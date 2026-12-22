# From genuine Wilson boundary fields to positive-time Schwinger data

This foundation package uses the original `IsEvenTimePeriodicLimit` Wilson
probabilities and the existing `TimeZero.algebra (SUN N)` and
`futureObservables (SUN N)`. It constructs, rather than assumes, the cutoff
Schwinger distributions and the finite-time-window sample observables required
by `WilsonReflectedApproximation`. In particular the law at each mesh is an
actual infinite-volume periodic Wilson limit, not a finite box whose physical
diameter might shrink.

For a boundary field, use its real part, spatial cells, and linear interpolation
between adjacent integer times. The interpolation obeys integer lattice
translation and site reflection exactly, including at time grid points. A
positive-time Schwartz word cut only in time belongs to the original future
observable domain. Multiplication across the two blocks and changes of variables
give the exact reflected uncut integral. Removing the cutoff is justified by
Schwartz L¹ tails, uniformly in the configuration, so the existing site reflection
positivity theorem applies through the reflected Schwinger approximation.

One proper filter refining the scale filter captures a common pointwise limit of
all the genuine Schwartz tests, without a countability assumption on the labels.
For uniformly bounded boundary fields, normalization, continuous simultaneous
translations, simultaneous label-and-slot permutations, Hermiticity and
reflection positivity all follow. At arity n the test bound uses
`osGrowthNorm (6*n)`: the product of the four-dimensional integrable weights
`(1 + ‖x‖²)^(-3)` gives an exponential constant in n, absorbed in the allowed
factorial envelope. The result directly supplies `ScalarOSTimeData`.
The normalized spatial plaquette trace instantiates the hypotheses for every
positive rank using the project's existing thermodynamic Wilson laws.

The moving-test argument is the translation part of Fernández–Fröhlich–Sokal,
[§15.1.2, Proposition 15.1](https://webspace.science.uu.nl/~ferna107/papers/root.pdf#page=394),
adapted from smeared lattice spin moments to interpolated Wilson boundary
observables. The site positivity input is the classical Wilson property of
[Menotti–Pelissetto, §2](https://doi.org/10.1007/BF01221251), complementing
[Osterwalder–Seiler](https://doi.org/10.1016/0003-4916(78)90039-8); the existing
Lean positivity theorem is reused. The extraction is the seminorm
Alaoglu–Bourbaki argument in the pointwise tempered dual, not probability
tightness in a space of random distributions.

A directly related formal comparison is
[`canonicalMagneticSchwinger_space_shift_tendsto`](https://github.com/umpolungfish/yang-mills-lean4/blob/main/Imscribing/YangMills/SpaceShiftLimit.lean),
which recovers three-dimensional spatial translations for a given convergent
sequence of finite magnetic lattice sums under physical-box and
renormalization-rate conditions. Here the cutoff laws are already
thermodynamic limits, the interpolation uses bounded boundary fields, and
the common Schwartz limit and positive-time reflected sampling are built.
Neither result subsumes the other's cutoff method and estimates.

No SO(4) restoration, clustering, non-vacuum continuum state, positive physical
gap, or full OS reconstruction is inferred. The unconditional plaquette witness
is unrenormalized and can have a degenerate limit. Likewise the compactness
statement does not claim subsequence extraction for arbitrary labels. Physically
renormalized unbounded families require further moment estimates.
