# Euclidean Fourier discrepancy and separated carrier laws

The existing Fourier distance of real order and its spherical mean-square
bound use Mathlib's characteristic functions and the shared SlicedTransport
Euclidean space and orthogonal Haar measure.

* [Basic](Basic.lean): pointwise discrepancy `error`, scaled `residual`,
  `Uniform`, `Angular`, and `fourierDistance`.
* [Order](Order.lean): supremum comparison, spherical mean-square bound,
  dilation, and uniqueness at zero discrepancy.
* [Means](Means.lean): second-moment Fourier expansion and the
  common-barycentre criterion.
* [Decay](Decay.lean), [Radial](Radial.lean): Schwartz radial majorants
  and weighted energy via the actual Haar average.
* [Blocks](Blocks.lean), [Boxes](Boxes.lean): probability laws with a
  measurable full carrier, concatenation by translated equal mixtures,
  and geometric separation.
* [Differences](Differences.lean), [Flatten](Flatten.lean), [Mesh](Mesh.lean):
  finite differences and flattening, yielding separated pairs at
  arbitrary spatial resolution.
* [Obstruction](Obstruction.lean), [CarrierCost](CarrierCost.lean):
  prescribed uniform Fourier accuracy and a true lower bound on
  the positive coupling moments of a separated pair.

The Fourier transport inequality and its sharp headline theorems remain in
Results. These are the already used analytic and constructive ingredients,
shared by the Fourier transport, critical Fourier, angular moment,
weighted Fourier, radial projection and Zolotarev packages. No new result
is asserted by the extraction.
