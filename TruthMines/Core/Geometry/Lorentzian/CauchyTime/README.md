# Continuous Cauchy time and Cauchy hypersurfaces

Classical target: [Minguzzi and Sánchez, *The causal hierarchy of
spacetimes* (2008), Theorem 3.75(i) and Lemma 3.76](https://arxiv.org/abs/gr-qc/0609119),
the forward Cauchy-time existence assertion of Geroch's theorem.

The main theorem [`globallyHyperbolic_exists_cauchy_time`](CauchyTime.lean)
constructs an actual continuous surjective real-valued function on every
nonempty second-countable smooth time-oriented Lorentzian manifold
satisfying traditional global hyperbolicity (strong causality and
compactness of all native causal diamonds). It is strictly increasing
on distinct causally related events. Every continuous strictly
future-causal parameter curve in the established causal relation with
neither a past nor a future endpoint has time limits minus and plus
infinity, respectively, and crosses every level exactly once. Every
level is a closed acausal set, satisfies the existing native
`TimeOrientation.IsCauchyOn` condition for smooth timelike curves,
and has genuine local Lipschitz hypersurface charts. The stronger
continuous-curve crossing assertion includes native null curves.

## Construction

* [DistanceOrder](DistanceOrder.lean): concatenating actual causal
  pieces proves monotonicity of the established proper-time supremum
  under causal extension. The Avez--Seifert affine maximizer and the
  conserved metric energy show that positive finite real time separation
  is equivalent to chronology, with no coordinate proxy.
* [DistanceSum](DistanceSum.lean): geometric weights multiply the
  nonnegative distances truncated at one. Mathlib's uniformly summable
  series and dominated-convergence theorems establish continuity
  and the vanishing limit when each individual distance eventually
  vanishes. A zero-to-positive distance change gives strict increase.
* [DistanceTime](DistanceTime.lean): choose countably many dense events.
  The past and future masses are weighted sums of their actual
  Lorentzian distances to and from each event. Chronological
  neighborhoods give positivity; closed causality gives a separating
  dense past event for any distinct causally related pair, even a null
  pair. The logarithm of the ratio of the two masses is continuous
  and strictly increasing on causal pairs. A lower positive bound for
  the past mass and a vanishing future mass imply divergence to
  positive infinity, with the dual argument towards the past.
* [NonImprisonment](NonImprisonment.lean): a cluster point of an
  ordered causal tail must be its endpoint, because every
  neighborhood of the cluster point contains a smaller strong-causality
  capturing neighborhood visited arbitrarily late or early. Joining
  actual chains between the three ordered events captures the intervening
  point, not a limiting differentiable curve. Compact diamonds then
  force an endpoint-free family eventually to leave each fixed causal
  past or future.
* [EndpointLimits](EndpointLimits.lean): these escape facts give
  termwise eventual zeros, hence the two infinite time limits.
  Continuity, interval connectedness and strict causality give exactly
  one crossing parameter at every level.
* [Surjectivity](Surjectivity.lean): even without prescribing an
  inextendible curve, successive chronological events can escape the
  causal pasts or futures of the enumerated dense sequence, by push-up
  and causality. The same mass limits yield arbitrarily large/small times
  in each event's actual causal future/past. Intermediate values on
  native causal chains show the time is onto.
* [CauchyTime](CauchyTime.lean): choose a Mathlib countable dense
  sequence, instantiate the construction and translate curve crossing
  to the native `IsCauchyOn` definition. Each level equals the
  frontier of the open future set where the time is larger than the
  level. The existing achronal-boundary theorem supplies the whole
  locally Lipschitz hypersurface in genuine manifold charts.

The construction uses proper-time sums instead of Geroch's volume
functions. No supplied finite probability measure, differentiability
of the time function, smooth temporal splitting, equivalence with an
absolutely continuous curve relation, or converse global-hyperbolicity
definition is assumed or claimed.
