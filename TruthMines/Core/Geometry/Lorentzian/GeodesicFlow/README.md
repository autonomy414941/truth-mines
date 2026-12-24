# Maximal affine geodesics, the full exponential domain and completeness

Foundation track: lorentzian-einstein-pde, items 1 and 5. Classical
sources are A. Burtscher, [*Introduction to Riemannian Geometry* (2024/25),
Corollary 4.7, Theorem 4.12, Lemma 4.19, Proposition 4.21 and Theorem 4.22](https://www.math.ru.nl/~burtscher/lecturenotes/2425RGnotes.pdf#page=62);
E. Meinrenken, [*Riemannian Geometry*, Theorem 16.5](https://www.math.utoronto.ca/mein/teaching/LectureNotes/rieall.pdf#page=44);
and C. Bär, [*Lorentzian Geometry*, Lemma 2.51](https://www.math.uni-potsdam.de/fileadmin/user_upload/Prof-Geometrie/Dokumente/Lehre/Veranstaltungen/WS0405-SS08/LorentzianGeometryEnglish13Jan2020.pdf#page=61).
The general maximal-flow escape lemma is Lee, *Introduction to Smooth
Manifolds* (2nd ed.), Lemma 9.19. These are classical formalizations;
no new mathematical result or global singularity theorem is claimed.

## Main interfaces

- [Maximal.lean](Maximal.lean), `exists_unique_maximal_geodesic`: every
  initial tangent vector of any smooth affine connection on a real
  finite-dimensional smooth Hausdorff manifold without boundary
  determines one true maximal geodesic. Its maximal interval is open,
  order-connected and contains zero. Every other actual geodesic
  with identical initial point and velocity is its restriction.
  `maximalGeodesicFlow` is a jointly smooth maximal partial flow
  on the actual tangent bundle; its phase orbit is exactly the
  tangent lift of the base geodesic. Its generator is uniquely
  characterized by these lifts (`nativeSpray_unique`).
- [Rescaling.lean](Rescaling.lean), `rescale_domain` and
  `maximalGeodesic_rescale`: the full scaling identity includes
  maximal time-domain equivalence, negative slopes, and zero
  slope. Zero tangent vectors are complete stationary phases.
- [Exponential.lean](Exponential.lean), `exponentialDomain_iff`,
  `exponential_smooth`, `exponential_radial`,
  `exponential_local_normal` and `exponential_zero_and_derivative`:
  the one partial exponential is defined on exactly the tangent
  vectors admitting a whole affine unit segment. The domain is
  open, contains the zero section, is star-shaped in each fiber
  and gives all maximal geodesics by the radial identity. The map
  is smooth jointly in point and velocity; the existing local
  normal exponential is its restriction with identity fiber
  differential at zero. Geodesic completeness is exactly the
  equality of this maximal domain with the entire tangent bundle.
- [Endpoint.lean](Endpoint.lean), `geodesic_endpoint_mem` and
  `geodesic_phase_escape`: at any finite closure time of the
  maximal interval, a continuous limit event of the base geodesic
  implies that time belongs to the maximal domain. The statement
  has no bound on the tangent velocities. At a missing finite
  time, the phase trajectory eventually escapes every compact
  subset of the genuine tangent bundle.
- [CausalCharacter.lean](CausalCharacter.lean), for the genuine
  compatible Lorentzian connection, the actual nonzero velocity,
  squared metric norm, and future causal component persist along
  the full maximal geodesic. Any ordered pair along a nonzero
  future causal geodesic is related by the established native
  causal relation.
- [CausalEscape.lean](CausalEscape.lean) and
  [Completeness.lean](Completeness.lean),
  `geodesic_causal_base_escape`,
  `futureNullComplete_iff_exponential`,
  `futureTimelikeComplete_iff_exponential`,
  `futureNull_incomplete_escapes`,
  `futureTimelike_incomplete_escapes`: in a strongly causal
  spacetime, any incomplete finite affine end of a nonzero causal
  maximal geodesic escapes every compact subset of the actual
  underlying spacetime. Future null and timelike geodesic
  completeness are expressed using the true maximal affine
  domains and the original causal-cone predicates. Their failure
  yields a finite positive least upper bound, not belonging to
  the maximal interval, with the compact escape property.

## Construction and existing interfaces

[Initial.lean](Initial.lean) uses the already established local
normal exponential ball and the common
[affine parameter theorem](../GeodesicExponential/AffineParameter.lean)
to realize an arbitrary native initial tangent vector by a
local affine geodesic. The affine parameter theorem is extracted
from the previous proper-time reparameterization module with its
normed-model hypotheses generalized; existing users import
the single statement. No duplicate affine parameter law is
introduced.

[TangentCharts.lean](TangentCharts.lean) uses Mathlib's actual
tangent bundle charts, tangent map and actual fiber projection.
The real product self-model is identified with the tangent model
with corners by Mathlib's equality; the charted structure is
the existing charted structure on the product type tag, not a
second atlas. Hausdorffness is proved from that native projection
and a common tangent chart over each base event. The chart
derivative of an actual geodesic tangent lift is precisely the
existing connection spray.

[NativeSpray.lean](NativeSpray.lean) defines the canonical vector
field by the inverse preferred tangent-chart differential.
The derivative of the lift of an existing local geodesic with
the specified initial vector identifies the same vector in
all overlapping preferred tangent charts. Local pullback of
the smooth actual connection spray proves smoothness of the
genuine double-tangent-bundle section.
[Projection.lean](Projection.lean) obtains the actual base
velocity from the first component of the phase equation and
the covariant affine geodesic equation from the second, with the
previous actual chart transition law transferring to every
maximal-atlas base chart. The already adopted
[manifold flow theorem](../ManifoldFlow/FundamentalTheorem.lean)
therefore applies without another ODE existence or uniqueness
assumption. Rescaling follows from this actual maximality.

For finite endpoint extension, the adopted
[Whitehead convex normal neighborhood](../GeodesicExponential/Whitehead.lean)
gives a joint smooth endpoint inverse with uniqueness among
all confined affine geodesic segments. For the normalized
affine segment from parameter s to t, the initial displacement
given by that inverse equals (t-s) times the original chart
velocity at s: the two genuine smooth curves agree on the
closed unit segment, hence have the same one-sided differential
at zero. At a finite limiting parameter, continuity of the
endpoint inverse proves the same formula for the limiting
endpoint. Rescaling the genuine interpolating geodesic gives an
extension with the exact original initial state at s; the full
maximal-flow composition law reaches the proposed missing time.
This treats both finite ends and arbitrary affine connections
in the established Euclidean-model normal-neighborhood scope.
No metric signature or causal hypothesis enters that extension
proof.

The general [compact escape lemma](../ManifoldFlow/CompactEscape.lean)
uses openness near time zero and the exact partial-flow law
to exclude phase cluster points at missing finite times.
For causal geodesics the established constant affine energy
identity, nonzero velocity, and continuity of the original time
orientation keep the curve in the future cone. The native
strong-causality capture lemma forces any base cluster point at
a finite missing endpoint to be a genuine limit event.
The preceding extension theorem excludes that event. A compact
base set therefore cannot be revisited arbitrarily late at the
finite end. This joins the actual differential-geometric and
causality interfaces rather than postulating continuous
inextendibility of a geodesic as an additional hypothesis.
No automatic completeness, conjugate-point theorem, or
Penrose/Hawking singularity conclusion is asserted.
