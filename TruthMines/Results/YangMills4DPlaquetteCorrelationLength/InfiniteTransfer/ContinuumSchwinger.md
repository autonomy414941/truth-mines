# Intrinsic scalar OS and the physical gap from Wilson scaling data

The classical entry point is `Schwinger.intrinsic_time_semigroup_quantization`
in `SchwingerTimeSemigroup.lean`. From `ScalarOSTimeData` it constructs the
standard OS Hilbert space and its strongly continuous, positive,
self-adjoint contraction semigroup, with normalized fixed vacuum
`Schwinger.intrinsicVacuum`. Translation covariance makes advance symmetric;
the genuine weighted Schwartz bounds give polynomial orbit growth. Every
geometrically damped orbit is bounded, so the existing `BoundedOrbit` lemma
gives contraction, letting the damping tend to one. This is the growth
argument of OS I §4.1, (4.7)–(4.9), and does not require any clustering.
Actual Schwartz translation is continuous by the weighted derivative
estimate, giving strong continuity on the full completion. The OS I
adjoint conjugates and time-reflects the first test block and reverses
both its spacetime slots and its labels. This reversal is built into E2
and the physical kernel, even for inputs without permutation symmetry.

The positive ordered test space is the classical flat-boundary one:
a test and **all** its derivatives vanish outside the open ordered
positive-time chamber. Its closed support may meet the chamber boundary;
there is no compact-support or uniform positive margin assumption.
The family is represented on the full Schwartz spaces. This is a
stronger **extension requirement** than requiring distributions only
on the off-coincidence test subspace, and does not establish such an
extension for a singular Wilson field. The clustering field of the full
scalar OS data is E4 of OS I §3: factorization of the reflected pairing of
positive ordered tests along each fixed nonzero spatial ray. It does not
require a temporal cluster estimate or a joint limit over all directions.

## Fixed-cutoff inputs and scaling obligations

| Input | What already exists | What a model caller still verifies |
| --- | --- | --- |
| Even-periodic Wilson limits | `exists_evenTimePeriodicLimit` supplies genuine infinite-volume limits at fixed coupling; `futureObservables`, `forwardObservable`, `vacuumObservable` are the actual gauge-invariant time-window algebra. | Coupling/mesh trajectory and gauge-invariant scalar sampler, including its degree-zero normalization. |
| Whole scale-limit family | Mathlib Schwartz tests and pointwise tempered dual, exact proper Euclidean test actions. | Every labelled cutoff order and its tempered limit; pointwise translation and **all proper rotation** defects; labelled permutation, the weighted linear-order/factorial bound, and a spatial E4 envelope for each reflected positive test pair and fixed spatial ray. A hypercubic symmetry group cannot replace the proper rotation hypothesis. |
| Reflected compatibility | `localQ_inner` gives the unshifted reflected integral in the actual cutoff OS space. | `WilsonReflectedApproximation`: vanishing defects for the same scalar samples in their original order. The proved first-block permutation identifies this order with the classical adjoint using the cutoff's labelled permutation symmetry. This does not determine contact terms or connect all nonreflected cutoff moments to Wilson fields. |
| Moving moments | `localQ_temporal_inner` and `transfer_pow_localQ` are the actual mixed coefficient and integer translation. | `WilsonAdvancingMomentLimits`: the mixed original/advanced integral at the rounded lag and the original-pair integral at **twice the same integer lag** tend to the limiting advanced test's reflected norm square. The unshifted advanced norm comes from reflected compatibility. These three actual reflected integrals express and imply the OS-norm transport. |
| Decay | `connectedCorrelation` and the fixed-cutoff spectral criterion are already actual Wilson definitions/theorems. | A single cutoff-uniform positive rate `m` in the units `exp(-m a n)`, with an eventual cutoff-independent prefactor for each fixed test polynomial. |

Eventual cutoff quantifiers can depend on each fixed test or separation.
Fixed-test convergence itself does not justify interchanging moving
tests or limits. The sampled observables may use arbitrarily many
spatial links: their time window is the finiteness restriction.

## Intrinsic Wilson comparison

`wilson_lattice_scaling_to_OS_and_same_physical_gap` needs no limiting
classical probability measure, geometric Koopman action, measured
state map, or assumed dense realization. It constructs the scalar
Schwinger Hilbert space and time semigroup first, then gives convergence
of the actual mixed connected coefficients and centered physical norms
of the same test polynomials. The vacuum-complement transfer spectrum
at every physical time `t ≥ 0` is contained in `[0, exp(-m t)]`;
the lower bound is `gap ≥ m`, not an assertion of equality. On the strong
right-derivative domain, the energy form is bounded below by
`m ‖x‖²`. The strongly continuous transfer has no zero eigenvalue;
its spectrum may still accumulate at zero.

The result is for a chosen gauge-invariant **scalar** family whose labels
do not transform under proper rotation of the spacetime arguments.
It is not a complete continuum construction of the gauge field,
a non-scalar multiplet, a gauge potential, or every physical sector.
Tightness, restoration of the full symmetries, renormalized all-order
model identification, nontriviality and the full spacetime Wightman
reconstruction remain model/application work.

[OS I, §§2–4](https://doi.org/10.1007/BF01645738) identifies the flat test
space (p. 86), reversed adjoint (p. 87), positivity (p. 88), physical form
(p. 91) and Euclidean time semigroup (pp. 91–92), and
[OS II, §§II and IV.1](https://doi.org/10.1007/BF01608978) specifies the
weighted coordinate derivative norm and linear growth condition used here.
The fixed-grid Stieltjes/Hankel data in #504 and the fixed-mesh
coefficients in #1091/#1093 do not supply the model-dependent UV inputs.
