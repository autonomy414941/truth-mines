# Osterwalder–Schrader quantization

This module formalizes classical operator quantization, not the construction of a Yang–Mills continuum limit or its mass gap. It belongs to the approved `yang-mills-gauge-qft` foundation track.

* `Completion` equips a type copy of a complex module with the seminorm given by a Mathlib positive semidefinite Hermitian form, then completes it. The canonical linear map is dense and its kernel consists exactly of null vectors.
* `BoundedOrbit` proves that a symmetric operator on a possibly nonseparated pre-Hilbert space whose forward orbits are individually bounded is contractive, with no continuity or operator bound assumed.
* `Reflection` gives a reflection-positive space, its physical Hilbert completion, a forward-invariant reflection-compatible ambient unitary, and the exact completed transfer target `ForwardUnitary.Quantization`.
* `Transfer` proves existence and uniqueness of the completed self-adjoint contraction, bounding physical orbits by the original ambient norm.
* `Semigroup` derives a strongly continuous semigroup of positive self-adjoint contractions for a reflection-positive one-parameter unitary group. Positivity follows by splitting each time in half; strong continuity passes from the dense observable vectors using the uniform contraction bound.
* `EuclideanMeasure` builds actual Koopman pullbacks on Mathlib `L²(μ)` and identifies every shifted correlation `∫ conjugate(F(θx)) G(τ_t x) dμ` with a matrix coefficient of the completed transfer. Here measure preservation, the original integral site positivity, invariance of the positive-time subspace forward, and strong continuity on ambient `L²` are inputs; none of the conclusions about the physical semigroup is assumed.
* The downstream `YangMills4DPlaquetteCorrelationLength.SitePhysicalHilbert` constructs the completed Hilbert space of the actual SU(N) Wilson site reflection for all even temporal extents and real couplings, including a unit vacuum. It makes no translation-invariance claim for the positive half of a finite circle.

### Minimal Euclidean dilation of the physical transfer

[Existence](EuclideanDilation/Existence.lean) and
[uniqueness](EuclideanDilation/Uniqueness.lean) prove the converse to
semigroup quantization in
[Neeb–Ólafsson, Proposition 4.1](https://arxiv.org/pdf/1312.6161#page=20)
([published version](https://doi.org/10.1007/s11785-014-0402-2)).
Given a strongly continuous Hermitian contraction semigroup $C$ on a
complex Hilbert space $H$, they construct a complete Euclidean Hilbert
space $E$, a strongly continuous unitary translation group $U$ and a
reflection-positive future $E_+$. The embedded slice $JH$ is the entire
reflection-fixed part of $E_+$. Translations of $JH$ span a dense subspace
of $E$. On the genuine OS completion, $qJ$ is a unitary from $H$ and
intertwines $C$ with the physical transfer at every nonnegative time.

The characterization of the slice makes the unitary between two such
realizations unique once it must send $Jx$ to $J'x$ for every $x$.
It intertwines the ambient groups and reflections and identifies the
closed futures. This is a dilation in Euclidean time. The unitary group
of real-time Hamiltonian evolution acts on the physical space itself.

The proof uses the following identity.

$$
 \langle U_s Jx, U_t Jy\rangle_E=\langle x,C_{|s-t|}y\rangle_H.
$$

* [Kernel positivity](EuclideanDilation/Kernel.lean) follows by removing
  the earliest time in a finite sum and completing a square. Mathlib's
  vector-valued reproducing kernel space then gives $E$. Strong continuity
  passes from individual kernel vectors to their closed span by isometry.
* For $f\in E_+$ one has $f(-t)=C_t f(0)$ when $t\ge0$. The
  [reflected form](EuclideanDilation/Future.lean) is exactly the inner
  product of the values at zero. This proves the
  [quotient identification](EuclideanDilation/Quantization.lean).
* In any such realization a future vector orthogonal to all future
  translates of the slice has zero physical image, so is also orthogonal
  to all past translates. Cyclicity forces it to vanish. This
  [minimality argument](EuclideanDilation/Minimal.lean) and the orbit
  identity give uniqueness.

The [measure version](EuclideanDilation/Measure.lean) recovers all
reflected integrals of the original time action. The
[Schwinger version](EuclideanDilation/Schwinger.lean) realizes every
shifted polynomial pair of the existing intrinsic transfer and keeps the
normalized vacuum fixed. In particular this applies to the scalar OS
time data obtained from
[bounded Wilson slice fields](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/BoundarySchwingerScaling.lean).
It does not recover an original Euclidean field measure, rotation
covariance, a non-vacuum excitation or a mass gap.

### Time-zero multiplication and ordered fields

[TimeZeroSharp](TimeZeroSharp.lean) constructs the unique unital star
representation of the continuous boundary algebra on the reflected Hilbert
space. Its operator norm is the essential supremum for the original measure;
the norm on the unreflected ambient space alone would not prove this.
The [Wilson application](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/TimeZeroReconstruction.md)
recovers the original spatial-slice product integrals at every finite list of
ordered lattice times, including ties, without assuming the Markov property.

### Cyclic spectral reconstruction

For a positive discrete-time transfer, `CyclicMeasure` evaluates the real continuous
functional calculus in a vector and represents it by a finite positive measure on [0,1].
`TimeMomentUniqueness` uses density of real polynomials to distinguish all finite measures
by their complete time moments. The representation target in `CyclicModel` is an isometric
linear equivalence from complex L² onto the closed span of all time translates of that
vector. It intertwines the original transfer and the pointwise coordinate multiplier.
This is the cyclic formulation of the spectral theorem, not a pure-point expansion; the zero
observable needs no special normalization. The observable's diagonal integer-time
correlations identify this cyclic sector only.

See [Teschl, *Mathematical Methods in Quantum Mechanics*, §3.1,
(3.33)–(3.34)](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=105)
and the actual positive Wilson transfer constructed in
[#1034](https://github.com/tomato414941/truth-mines/pull/1034).
This application makes no claim about a continuum limit or a nonzero mass gap.

References: [Neeb and Ólafsson, *Reflection positive one-parameter groups and dilations*](https://arxiv.org/abs/1312.6161), Definition 2.1, Lemma 2.2, Example 2.3, Definition 3.1 and Proposition 3.2; [Osterwalder and Seiler, *Gauge field theories on a lattice*, Ann. Phys. 110 (1978), 440–471](https://doi.org/10.1016/0003-4916(78)90039-8).

The finite-channel Hankel quotient in [PR #504](https://github.com/tomato414941/truth-mines/pull/504) is algebraic and prior to metric completion. We do not redeclare that Gram construction. The [shared Haar consolidation](https://github.com/tomato414941/truth-mines/pull/1026) preserves the existing Wilson site-reflection interface from [#978](https://github.com/tomato414941/truth-mines/pull/978); none of its Haar, gauge configuration, measure, or reflection definitions is rebuilt here.

The finite positive half of a time circle need not be shift-invariant. [The actual infinite-volume Wilson transfer](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/README.md) uses genuine forward-invariant time windows and the separate mid-link positivity of the once-translated observable to give a positive discrete step, without taking half a lattice step.

## Joint time and spatial momentum

[`SpacetimeCalculus`](SpacetimeCalculus.lean) represents a positive contraction and a commuting unitary action of ℤ³ by one continuous calculus on [0,1] × (S¹)³. [`SpacetimeCyclic`](SpacetimeCyclic.lean) specializes the common Gram extension to give the full multiplication model of each closed joint orbit. For the [actual Wilson theorem and its time marginal](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/SpacetimeSpectrum.md), the mixed moments are the original reflected integrals at every signed spatial displacement, not a pure-point spectral ansatz.

[The Borel projection theorem](BorelProjectionTheorem.lean) passes from vector-wise cyclic models to one operator on the entire original Hilbert space for each Borel event. For every representation of C(K) on a complex Hilbert space, with K an arbitrary compact metric space, it constructs a unique normalized resolution by orthogonal projections, with strong countable additivity. The [Wilson theorem](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/JointProjections.md) identifies its diagonal event weights with the actual joint time and spatial momentum measures, including the zero-transfer slice.

## Vacuum spectrum and exponential temporal clustering

Let T be the positive one-step transfer for any [actual even-periodic infinite-volume Wilson law](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/Theorem.lean), Ω its unit constant vacuum, and r > 0. The [Wilson specialization](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/SpectralGap.lean) identifies three equivalent statements:

* the **real operator spectrum** of T restricted to Ω-perp is contained in [0,r];
* for every continuous gauge-invariant observable F of a bounded future time window there is C_F with |C(F,F;n)| ≤ C_F rⁿ for every n ≥ 0;
* for every two such F,G there is C_F,G with |C(F,G;n)| ≤ C_F,G rⁿ for every n ≥ 0.

Here C(F,G;n) is the reflected, shifted integral under the given Wilson measure minus the conjugate of the mean of F times the mean of G. The rate r is common but the prefactors may vary. For r < 1 the spectral interval is a genuine gap above the chosen vacuum. The theorem does **not** show that any r < 1 exists, promote one empirical channel to all states, or take a continuum limit. A rate is proved at [strong coupling](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/StrongCoupling.md).

**Why these are the right test vectors.** The [actual observables](../../MeasureTheory/GaugeTheory/FutureObservables.lean) form a complex submodule: the sum of two time windows has the larger width, and scalar multiplication preserves a window. The existing [`denseRange_localQ`](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/Physical.lean) proves density of the **image itself**, not just its span. Projection onto Ω-perp is continuous and onto, so the centered images are dense there. `vacuumRestriction_apply_coe` shows that compression agrees with the true restricted dynamics. `localQ_connectedCoefficient` identifies the vacuum subtraction with the actual integrals, also at n = 0.

**Classical basis.** [Lüscher, *Selected Topics in Lattice Field Theory*, §2.1, pp. 460–461](https://luscher.web.cern.ch/luscher/lectures/LesHouches88.pdf#page=11) gives the transfer-matrix interpretation and finite-spatial-volume spectral expansion. For the non-discrete case use [Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., §3.1, Theorems 3.7–3.8](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=108). If an observable vector x has spectral weight above r+ε, its even moment is at least (r+ε)^(2n) times that weight. A bound C_x r^(2n) therefore forces the projection on [r+ε,∞) to annihilate x. A bounded projection annihilating a dense set is zero. This gives the converse for continuous as well as discrete spectra; no isolated eigenvalue is postulated. See [Osterwalder–Seiler, *Gauge field theories on a lattice*, DOI `10.1016/0003-4916(78)90039-8`](https://doi.org/10.1016/0003-4916%2878%2990039-8) for the gauge-theory framework.

**Kernel-checked route.** `SpectralGap` identifies even moments with squared orbit norms; after rescaling by 1/r, the pointwise bounded-orbit argument gives ‖Tx‖ ≤ r‖x‖. `DenseSpectrum` passes to every vector by closedness and applies Mathlib's C*-norm/spectrum theorem. `VacuumSpectrum` projects to the actual vacuum complement. The Wilson specialization uses the single previously constructed Hilbert space, T, Ω, and exact measure correlations. No second Haar law, state space, transfer or approximation is introduced. The [finite-channel algebraic construction in #504](https://github.com/tomato414941/truth-mines/pull/504) is not used as a surrogate for this dense infinite-volume space.

## Periodic traces and the zero-temperature limit

[Thermal](Thermal/Data.lean) uses a positive operator with a Hilbert
eigenbasis and nonzero, finite power traces. For period $p$, denote the
power trace by $Z(p)$. A width-$w$ bounded insertion $A$ has mean
$\mu=\operatorname{Tr}(T^{p-w}A)/Z(p)$. Put $B=A-\mu T^w$. Then

$$C(n)=\operatorname{Tr}(T^{p-2w-n}B^*T^n B)/Z(p)$$

[equals](Thermal/Connected.lean) the uncentered reflected pair minus
$|\mu|^2$ when $2w+n<p$. [Lehmann](Thermal/Lehmann.lean)
establishes the unconditional double sum over transfer eigenstates,
with terms $\lambda_i^{p-2w-n}\lambda_j^n |B_{ji}|^2/Z(p)$. Each term
is monotone in one of the two directions as $n$ changes. This controls
the rounding error between twice a discrete delay and the discrete
delay for twice the physical time.

[Vacuum](Thermal/Vacuum.lean) gives
$|\mu-\langle e_i,Ae_i\rangle/\lambda_i^w|^2
\le (Z(p)/\lambda_i^p-1) C(0)$ for $2w<p$ and $\lambda_i>0$.
[Zero](Thermal/Zero.lean) proves the zero-temperature projection formula
at a simple maximal eigenvalue. Compare [Bulava et al., Eqs. (6)–(12)](https://arxiv.org/pdf/0708.2072#page=4)
for the thermal trace, vacuum projection and spectral representation.
The quantitative comparison is the operator estimate in
[Bhattacharjee et al., version 1, §7.7, Lemma 14 and Proposition 4](https://doi.org/10.20944/preprints202611.1282.v1).
Here $C(0)$ is real and nonnegative.

[Covariance](Thermal/Covariance.lean) controls the approach to vacuum
decay even when the operators vary with the mesh. Write
$D=\operatorname{Tr}(T^{p-4w}(B^*B)^2)/Z(p)$ and
$\eta=Z(p)^2/Z(2p)-1$. If $4w<p$, $2w+2n<p$, $b\ge0$ and
$\eta\le b^p$, the estimate is

$$|C(n)|\le (\eta+b^n)|C(0)|+\sqrt{\sqrt{\eta D}\,|C(2n)|}.$$

[Spectrum](Thermal/Spectrum.lean) passes it to a given physical
semigroup using $b=\exp(-ma)$, $m>0$, mesh $a\to0$, $ap\to\infty$,
bounded physical widths and $\eta D\to0$ for each test. Convergence at
$\lfloor t/a\rfloor$ for each fixed physical time on a dense family
then gives the spectral interval $[0,\exp(-mt)]$ on the vacuum
complement. The [periodic Wilson instance](../../MeasureTheory/GaugeTheory/README.md#finite-volume-vacuum-and-thermal-correlations)
supplies the actual finite-volume transfer, vacuum and integrals.

## The logarithmic Hamiltonian and real time

[`nonnegative_selfAdjoint_stone`](StoneHamiltonian.lean) constructs the unique strongly continuous real-time unitary group for any nonnegative self-adjoint partial Hilbert operator. Its strong derivative exists exactly on the original maximal domain, and the group preserves the full graph. [`StoneLogarithm`](StoneLogarithm.lean) applies this to the logarithm of any positive contractive transfer on the orthogonal complement of its kernel. The [Wilson application and derivation](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/StoneDynamics.md) use the actual lattice Hilbert space; no eigenbasis, continuum limit, or positive mass gap is assumed.

### Identifying the Wick boundary with this Hamiltonian

[WickStoneIdentification](WickStoneIdentification.lean) identifies the boundary of *every* supported holomorphic interpolation of the positive integer transfer powers with the unique Stone group of the original logarithm. For arbitrary x, the boundary at it is U(t)P x on the original Hilbert space, where P projects orthogonally onto the transfer support. [WickHamiltonianPhase](WickHamiltonianPhase.lean) proves the resolvent-weighted operator identity used to pass from continuous spectral calculus to this entire group. The [measured Wilson multipoint statement](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/WickHamiltonianBoundary.md) retains the projections between all inserted fields and fixes every continuous imaginary-axis trace of the actual Euclidean data.

### Temporal spectral condition of all ordered fields

[WickEnergySpectrum](WickEnergySpectrum.lean) constructs the unique tempered distribution of arbitrary bounded ordered field coefficients of the positive transfer and proves that its inverse Fourier support is contained in the closed positive orthant. The [Wilson specialization](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/TemporalSpectralCondition.md) starts from the original periodic-limit measurements and removes the absolute vacuum time before treating all remaining time differences jointly. This states time-energy positivity only, not a relativistic momentum cone or a mass gap.

### Compact positive operator eigenbases

[CompactPositiveEigenbasis](CompactPositiveEigenbasis.lean) constructs an orthonormal `HilbertBasis` of eigenvectors with real nonnegative eigenvalues for any compact positive continuous linear operator on a complex Hilbert space by choosing orthonormal bases on all eigenspaces and applying `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot` (Reed–Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, 1980, Theorem VI.16). It is used in [WilsonPeriodicTransferSpectrum](../../MeasureTheory/GaugeTheory/WilsonPeriodicTransferSpectrum.lean) for the nonnegative eigenvalue trace expansion of the finite-volume physical Wilson transfer operator.

### Poisson inversion of measured real-time values

[WickPoissonTransfer](WickPoissonTransfer.lean) recovers the actual supported complex-time action on every vector by integrating the real-time boundary against Mathlib’s Cauchy probability; [WickPoissonWords](WickPoissonWords.lean) proves the joint formula for ordered noncommuting fields and uniform contraction of the inverse averaging step. The [Wilson application](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/PoissonReconstruction.md) recovers the original lattice measurements and their observable unitary equivalence from all real-time correlations.

### Observation on only part of real time

[WickTwoConstants](WickTwoConstants.lean) proves the two-constants estimate with the actual product Cauchy harmonic measure: if the real-time error is bounded by ε on a measurable patch of mass p and by M off it, the error inside the tube is at most εᵖM¹⁻ᵖ. The [Wilson application](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/PartialTimeReconstruction.md) identifies all original positive-gap measurements and the unique unitary matching the vacuum, transfer and every compressed field from almost-everywhere agreement on any set of positive Lebesgue measure for each ordered field word.


## Scalar Wightman reconstruction (relativistic distributions to fields)

[Wightman/Reconstruction.lean](Wightman/Reconstruction.lean) proves the
classical neutral scalar reconstruction theorem of A. S. Wightman,
[Quantum Field Theory in Terms of Vacuum Expectation Values,
Phys. Rev. 101 (1956), 860–866](https://doi.org/10.1103/PhysRev.101.860).
The standard spacelike cluster axiom supplies the uniqueness of the vacuum.
The inputs are the actual tempered distributions on Mathlib Schwartz spaces
over the full (4n)-dimensional spacetime coordinate spaces; normalization,
Hermiticity, simultaneous Poincaré covariance, Wightman positivity,
adjacent spacelike locality, the full
suffix-translation momentum cone condition and spacelike clustering are
stated on these distributions.

The proof reuses the existing full Schwinger test operations,
[Completion](Completion.lean) and [CyclicGram](CyclicGram.lean).
It constructs the radical-invariant common dense domain, with no boundedness
assumption on the fields. Separated Schwartz test products determine all
tempered distributions by compact convolution and smooth cutoff limits
([TensorDensity](Wightman/TensorDensity.lean)); consequently the vacuum is
cyclic for the ordinary single-argument smeared fields. The test maps are
complex-linear, and jointly smeared word vectors are continuous in the full
Schwartz topology. [SchwartzIntegration](SchwartzIntegration/) supplies the
finite weighted-jet Bochner interchange, cutoff and separability arguments
needed here. The Poincaré action on the completed Hilbert space is strongly
continuous, and locality holds on the actual invariant domain.
[The spectrum theorem](Wightman/Spectrum.lean) tests actual Hilbert translations
against the four-dimensional Fourier transform of every Schwartz function
supported outside the closed Minkowski forward cone. This is the
partial-momentum test convention (suffix momenta). The finite Schwartz
seminorm growth estimates prove integrability of every full distribution
spectral pairing, not just elementary products. The normalization of
the Fourier transform by $2\pi$ and its spatial sign convention leave
the forward cone unchanged. The assertion is not merely positivity of
the time generator. Spacelike clustering implies
the unique translation-invariant vacuum ray, and matching Gram matrices
and dense polynomial ranges give the unique cyclic unitary identification.

This is the distribution-to-field part of the relativistic reconstruction
chain. It neither assumes nor proves the separate corrected OS II
analytic continuation and boundary-value theorem from Euclidean Schwinger
distributions, nor existence of a nontrivial Wilson scaling limit or a
physical Yang–Mills mass gap.


## Joint time-tube tempered Fourier--Laplace boundary (OS II)

[Wightman/TimeTube/BoundaryTheorem.lean](Wightman/TimeTube/BoundaryTheorem.lean)
proves `TimeTube.tempered_time_tube_boundary`, the multitime distributional
boundary step of
[Osterwalder--Schrader, Axioms for Euclidean Green's Functions II (1975),
Section IV.2, (4.6)--(4.7)](https://doi.org/10.1007/BF01608978), using the
classical Fourier--Laplace boundary theorem of Vladimirov (see also
[Kravchuk--Qiao--Rychkov, Theorem 4.1 and Section 9.2.4](https://arxiv.org/abs/2104.02090)). The input
is a jointly holomorphic time tube with actual real spatial gaps and
the polynomial inverse-distance estimate of linear arity order. In the
notation of the implemented input, the estimate is
$A\exp(Bk^2)[(1+\lVert x\rVert)(1+\sum_i|z_i|)
(1+\sum_i(\operatorname{Re}z_i)^{-1})]^{mk}$. This is the
post-continuation tube estimate, not the original factorial growth
condition on the Euclidean distributions. A constant tube family
(evaluation $1$, $m=B=0$, $A=1$) already satisfies the analytic input.

There is a unique actual absolute tempered distribution family, with
the normalized zero-point entry and the full simultaneous limit as
all positive time gaps' real cutoffs tend to zero independently. The
common-ray Taylor bound and Cauchy--Riemann derivative transfer give
uniform control of the **entire** small positive cutoff cube, and the
radial Haar estimate gives the original `osGrowthNorm` linear-in-arity
order with an exponential-in-arity-square coefficient. This works on
the full absolute Schwartz test, not only separated products or
one-gap marginals.

The joint temporal-momentum distribution is paired against the
Euclidean Fourier transform (including its actual factor $2\pi$)
of every Schwartz test of all successive physical time shifts. Compact
exponential packet transport gives the exact Fourier--Laplace pairing
for real positive cutoffs and compactly supported frequency tests,
and the distribution vanishes on every test supported outside the
closed nonnegative time-momentum orthant. Both regulated and boundary
pairings are true integrals. The original spacetime family and the
frequency pairing use the same signed absolute gap chart.

The input is the analytic tube data, not the primitive corrected
Euclidean axioms. The construction does not assert the preceding
Euclidean-to-holomorphic continuation or the subsequent full
relativistic forward-cone, covariance, positivity, locality and cluster
axioms required for the adopted scalar Wightman reconstruction. It
does not establish a Wilson continuum limit, nontriviality or a
physical Yang--Mills mass gap.

## Relativistic covariance and full suffix spectrum of the time-tube boundary

[Wightman/RelativisticSpectrum.lean](Wightman/RelativisticSpectrum.lean)
proves `TimeTube.relativistic_time_tube_boundary`: the relativistic
boundary step of
[Osterwalder--Schrader, Axioms for Euclidean Green's Functions I (1973),
Section 4.2](https://doi.org/10.1007/BF01645738), retained in the corrected
[OS II (1975), Section IV.2](https://doi.org/10.1007/BF01608978).
In addition to the actual jointly holomorphic time tube and the proved
Vladimirov boundary estimate above, the input `EuclideanTrace` requires
the genuine Euclidean rotations on compact collision-free Schwartz tests
and the real chronological integral representation of the same tube.
Neither Lorentz covariance nor any spectral assumption is part of this
input. The constant nonzero density gives a compatible example.

* [EuclideanWard](Wightman/EuclideanWard.lean),
  [WickLine](Wightman/WickLine.lean), and
  [WickWard](Wightman/WickWard.lean) derive the rotation Ward identity
  in the actual absolute Schwartz variables, continue its affine
  real chronological chart through a connected vertical strip, and
  remove the cutoff-linear term in the genuine joint boundary limit.
* [RelativisticCovariance](Wightman/RelativisticCovariance.lean)
  integrates the boost equation on all Schwartz tests, continues
  spatial rotations, and uses gap-translation invariance and the
  actual proper orthochronous Lorentz decomposition. The conclusion
  is precisely the covariance field of `Wightman.Axioms`.
* [SuffixRegulator](Wightman/SuffixRegulator.lean)
  freezes the other positive time cutoffs at an arbitrary real
  chronological cut and proves exclusion of every compact strictly
  negative time-momentum packet in the full four-dimensional suffix
  translation. Uniform growth passes the exclusion to the full
  joint limit. Exact volume-preserving Fourier reparametrization in
  symmetric Lorentz frames and the common finite linear-halfspace
  localization theorem then yield the literal
  `Wightman.DistributionSpectrum` on **every** suffix and every
  Schwartz test outside the closed Minkowski forward cone.

The theorem identifies a unique genuine joint tempered boundary
with both properties; the zero-point normalization is already part
of its Fourier--Laplace boundary. It does not construct the
analytic tube from primitive Euclidean axioms, establish the remaining
positivity, locality, or cluster axioms, or assert a continuum
construction or mass gap.

## Native corrected Euclidean cut continuation

[SchwingerCutCauchy](SchwingerCutCauchy.lean) proves
`Schwinger.Cut.primitive_OS_compact_cut`, the native positive-time
central-gap analytic continuation of
[Osterwalder--Schrader I (1973), section 4.1, (4.10)--(4.11)](https://doi.org/10.1007/BF01645738),
on the corrected collision-flat test domain of
[OS II (1975), sections II, IV.1 (4.1), and IV.2](https://doi.org/10.1007/BF01608978).
For every pair of block lengths, including empty blocks, and every
compact subset of the genuine reflected ordered chart, the advanced
Euclidean distribution extends to a unique tested holomorphic family
on the right half-plane, continuous on the closed half-plane.
The family is continuous linear on the **full** jointly supported
Schwartz subspace, not only on separated products. One fixed continuous
Schwartz cost bounds all its half-plane values and hence all Cauchy
derivatives at positive real gap centers.

* [SchwingerOSII](SchwingerOSII.lean) uses the actual collision-flat
  Schwartz subspace and primitive normalized scalar Euclidean data,
  including the corrected factorial growth, true Euclidean covariance,
  and reflection positivity. The all-degree growth and rotations are
  retained for the later joint continuation (the compact-gap construction
  uses each individual tempered order and reflected-pair translations).
  Hahn--Banach supplies ambient tempered
  representatives, with no assumption on their contact-term values.
  The vacuum family witnesses that the primitive axioms are inhabited.
* [SchwingerTimeSemigroup](SchwingerTimeSemigroup.lean) derives the native
  positive self-adjoint contraction semigroup with translation covariance
  only on the actual reflected tests; the original full-test API and
  its operators are retained. [SchwingerIntrinsicWick](SchwingerIntrinsicWick.lean)
  identifies the positive-real samples of its complex continuation with
  the native matrix coefficients.
* [SchwingerCutFourier](SchwingerCutFourier.lean) and
  [SchwingerPhysicalCut](SchwingerPhysicalCut.lean) give an absolutely
  convergent Fourier-box expansion in the actual reflected Schwartz
  pairs, with the weighted seminorm control needed for arbitrary
  nonseparated compact joint tests. The existing OS Hilbert norm
  and Wick-semigroup bound are applied before summing.
* The final continuation has an exact real trace on the primitive
  collision-flat domain. Real advances preserve strict chronology and
  opposite time sides, so all choices of ambient representative yield
  the same trace and holomorphic extension. The identity theorem
  proves uniqueness and the classical Cauchy inequality gives the
  quantitative derivative bounds.

This is the compact central-gap stage, not yet the analytic density on
the entire chronological chamber or the joint multitime global growth
theorem needed to construct the input to
`TimeTube.relativistic_time_tube_boundary`. It does not assert a
relativistic field construction from the primitive Euclidean axioms
alone, a Wilson continuum limit, or a mass gap.

## Corrected chronological analytic density

[EuclideanAnalytic/ChronologicalDensity](Wightman/EuclideanAnalytic/ChronologicalDensity.lean)
proves `Wightman.EuclideanAnalytic.primitive_OS_A0` and
`primitive_OS_A0_unique`, the scalar chronological analytic-density
stage of [Osterwalder--Schrader II (1975), Theorem 4.1 (A0),
section V.1](https://doi.org/10.1007/BF01608978).
The input is the same primitive collision-flat Schwinger family as
the compact-cut continuation, without an assumed analytic family,
ambient extension, or Euclidean density. In every degree, the
chronological function is jointly real analytic in the **actual**
adjacent spacetime differences and extends holomorphically to an
open complex neighborhood of the full strict real chronological
domain. Every compact jointly supported chronological Schwartz test
recovers the original primitive functional by the actual absolute
tuple Lebesgue integral. The real relative density is unique on
that domain and the holomorphic germ is unique along its real slice.

* [Cutoffs](Wightman/EuclideanAnalytic/Cutoffs.lean) constructs
  finite-order Ehrenpreis cutoffs by repeated bounded-interval
  averaging, with one fixed fundamental-cell plateau. The derivative
  envelope uses Mathlib's finite-product derivative theorem and
  multinomial identity. The actual Schwartz directional derivatives
  are compared to the Fréchet derivatives using Mathlib's
  iterated-line-derivative theorem and finite tuple append.
* [FourierSeed](Wightman/EuclideanAnalytic/FourierSeed.lean) converts
  the fixed-support Cauchy bounds into summable Fourier moments and
  actual analytic representatives. The inverse-polynomial estimate
  reuses the shared integer Fourier weights and the same lattice
  denominator bound as the original cut Fourier proof.
* [TestedTranslations](Wightman/EuclideanAnalytic/TestedTranslations.lean),
  [RotatedCharts](Wightman/EuclideanAnalytic/RotatedCharts.lean), and
  [AbsoluteDensity](Wightman/EuclideanAnalytic/AbsoluteDensity.lean)
  obtain simultaneous translation and all proper-rotated suffix
  derivative bounds from the actual positive-time cut. The
  independent physical directions from a common rotated chart
  yield an analytic density in every spacetime direction, not
  merely one positive time variable.
* [DistributionGluing](Wightman/EuclideanAnalytic/DistributionGluing.lean)
  identifies the actual product Lebesgue measure with canonical
  Euclidean coordinates, glues local representations to every
  compact Schwartz test by a finite smooth partition of unity,
  and uses distribution-test uniqueness on the open chamber.
  [RelativeCoordinates](Wightman/EuclideanAnalytic/RelativeCoordinates.lean)
  accumulates actual positive gaps using the native partial sums,
  with a different sign from the spectral momentum convention.
* [ComplexGerms](Wightman/EuclideanAnalytic/ComplexGerms.lean)
  extends the convergent real multilinear Taylor coefficients to
  complex coordinates with explicit positive-radius control.
  Overlapping real-centered polydiscs agree by successive
  one-variable identity theorems; neither separately analytic
  one-gap restrictions nor a several-variable accumulation-point
  identity is assumed.

This A0 result supplies one joint analytic chronological representative
and the compact-test form of (4.4). Its qualitative analytic proof uses
degree-wise temperedness, not the corrected linear-growth bound E0';
the latter is used by the following TE0 theorem.

## Corrected real chronological temperedness (TE0)

[EuclideanAnalytic/RealGrowth](Wightman/EuclideanAnalytic/RealGrowth.lean)
proves `Wightman.EuclideanAnalytic.AbsoluteNormalization.primitive_OS_TE0`,
the uniform real-slice estimate in
[Osterwalder--Schrader II (1975), Theorem 4.1 (TE0), equation (4.5),
p. 288 and section VI.1](https://doi.org/10.1007/BF01608978).
For the original primitive collision-flat scalar Schwinger distributions,
there are positive constants $A,C$, a positive integer $M$ and an
integer $B\geq 0$, all independent of arity, such that any continuous
A0 density representing the same compact joint chronological tests
satisfies
$$
 |S_k(t,x)|\le A C^k(k!)^B
 \left[(1+\|x\|)\left(1+\sum_i t_i\right)
 \left(1+\sum_i t_i^{-1}\right)\right]^{Mk}
$$
for every number of successive spacetime gaps $k$, every $t_i>0$ and
arbitrary spatial gaps $x_i\in\mathbb R^3$. The finite tuple norm is the
maximum norm over the Euclidean spatial slots. This is the genuine
factorial growth and degree-linear physical exponent, including
the zero-gap constant, not merely a bound by an arbitrary
arity-dependent seminorm or a bound on separated test tensors.
The original relative coordinate lift and canonical Haar-volume
identification are unchanged. A0 uniqueness is now derived from
equality of compact test integrals alone, without needing any OS axiom
or ambient extension.

* [GrowthModes](Wightman/EuclideanAnalytic/GrowthModes.lean) bounds the
  reflected Hilbert word norm directly by the corrected E0' factorial
  constant and the actual coordinate-weighted test norm.
  The existing [SchwingerPhysicalCut](SchwingerPhysicalCut.lean)
  proof is factored into its explicit prescribed-mask version and
  its original qualitative compact-chart corollary, so both use
  the same actual Fourier and semigroup expansion. Collision-flat and
  quantitative tests reuse the same reflected/forward continuous linear
  projections, and the radial support estimate is the zero-centered case.
* [CalibratedMasks](Wightman/EuclideanAnalytic/CalibratedMasks.lean)
  and [CalibratedCuts](Wightman/EuclideanAnalytic/CalibratedCuts.lean)
  choose genuine compact positive-time masks with explicit separation,
  radius and jet bounds, giving a quantitative Cauchy estimate in each
  proper-rotated suffix direction.
* [GrowthNormBudget](Wightman/EuclideanAnalytic/GrowthNormBudget.lean),
  [NormalizedCutCost](Wightman/EuclideanAnalytic/NormalizedCutCost.lean),
  and [QuantitativeAtlas](Wightman/EuclideanAnalytic/QuantitativeAtlas.lean)
  turn these into one common source chart with a controlled inverse norm
  and an explicit Fourier-cost bound. The absolute Fubini formula uses
  Core's existing finite product sum and the same open unit cube as
  the Radó lattice-counting foundation; the Jacobian uses Mathlib's
  determinant bound.
* [QuantitativeDensity](Wightman/EuclideanAnalytic/QuantitativeDensity.lean)
  retains the pointwise estimate from the already adopted analytic
  Fourier seed and transforms with the exact affine determinant.
  [RelativeGrowthGeometry](Wightman/EuclideanAnalytic/RelativeGrowthGeometry.lean)
  uses the same positive-gap lift and a harmonic inverse-gap scale.
  [FactorialGrowthBudget](Wightman/EuclideanAnalytic/FactorialGrowthBudget.lean)
  absorbs the explicit degree-polynomial and enlarged factorial factors
  into one factorial-growth coefficient sequence. No hidden dependence
  of the physical exponent on the degree or configuration remains.

The compact-test form of (4.4) is now accompanied by the full TE0
pointwise estimate, used by the following full noncompact real
representation. The native point-state theorem uses the canonical
real density and local analytic germs instead.

## Full real chronological trace and native real packets (A0/P0)

[RealTrace](Wightman/EuclideanAnalytic/RealTrace.lean) proves
`Wightman.EuclideanAnalytic.AbsoluteNormalization.primitive_OS_real_slice`,
the complete real chronological Schwartz testing formula (4.4), in the native absolute-coordinate representation, of
[OS II (1975), Theorem 4.1, p. 288](https://doi.org/10.1007/BF01608978),
together with absolute integrability and the all-arity TE0 bound from
the original primitive collision-flat data. The real function is fixed
by the unique A0 density (with zero extension outside the strict
chronological chamber), not reselected for different tests.
The tests are arbitrary joint Schwartz tests whose value and all jets
vanish outside the strict ordered chamber, including unbounded supports
and flat collision boundaries.

* [RealDensity](Wightman/EuclideanAnalytic/RealDensity.lean) fixes that
  density and its exact translation-invariant relative function, real
  analytic on the whole positive-time chamber and zero outside it.
* [ChronologicalRamp](Wightman/EuclideanAnalytic/ChronologicalRamp.lean)
  shifts every adjacent time gap by the same positive amount using the
  original signed-gap lift. [ChronologicalFlatTaylor](Wightman/EuclideanAnalytic/ChronologicalFlatTaylor.lean)
  gives weighted Taylor flatness at chronological faces, using
  Mathlib's Schwartz seminorms. Together they make the TE0 reciprocal
  gap factors integrable and allow recovery of the original,
  untranslated Schwartz functional by dominated convergence and the
  shared compact cutoff exhaustion, now also used by the existing
  separability, halfspace testing and tensor-density proofs.
* [NativePointGram](Wightman/EuclideanAnalytic/NativePointGram.lean)
  realizes sharp-configurational vectors in the same original
  reflection-positive Hilbert space by two independently shrinking,
  normalized compact Schwartz masks. Every such mask family has the
  same norm limit, using Mathlib’s localized peak-integral theorem.
  [NativeRelativeGram](Wightman/EuclideanAnalytic/NativeRelativeGram.lean)
  identifies the entire crossed kernel: the left time gaps reverse,
  its spatial gaps reverse and change sign, the central time gap is
  $a+b$ and the central spatial displacement is $q-p$.
  No arbitrary point evaluation of a distribution or auxiliary
  Hilbert space is assumed.
* [NativeRealPackets](Wightman/EuclideanAnalytic/NativeRealPackets.lean)
  proves `corrected_OS_native_real_packets`, the real-configuration
  base of the Hilbert-valued continuation (P0, OS II Section V.2,
  p. 294 and Eq. (5.17)). It includes true Euclidean time advance,
  the one-sided vacuum coefficient, and joint strong continuity in
  the positive anchor time, all successive positive time gaps and all
  spatial packet data. `primitive_OS_native_real_stage` constructs the
  canonical trace (including uniqueness) and all these packet data
  from one primitive family, with the same Schwinger kernel throughout.
  The positive real chamber uses the existing `TimeTube.positiveRealCutoffs`.
  The normalized complex bump and
  cut-volume isometry are shared with the existing distribution
  tensor-testing and canonical Fourier-cut machinery.

## Actual first angular continuation (OS II V.1–V.2)

[BochnerTube/](Wightman/EuclideanAnalytic/BochnerTube) constructs the
first positive angular continuation of the original collision-flat
scalar Schwinger data from OS II's real-stage assumptions (E0-prime,
E1 and E2). It realizes the Malgrange–Zerner degenerate tube construction
(V.1, p. 292, including (5.8)) in the first positive angular
coordinates, with the actual quantitative regulator from reflected Gram data.

* [FourierShift](Wightman/EuclideanAnalytic/BochnerTube/FourierShift.lean)
  proves the Gaussian-regulated multidimensional contour shift by
  orthogonal Fubini and the exponential Fourier margin. The generic
  contour rectangle and shifted Gaussian inputs are shared directly
  with the existing smoothed Perron and Maxwellian integrations.
* [ConvexExtension](Wightman/EuclideanAnalytic/BochnerTube/ConvexExtension.lean)
  constructs the bounded canonical Fourier–Laplace lift over the
  interior of the convex hull of the union of angular bases, preserving
  the exact original real trace, the uniform bound and joint external
  parameter continuity. Its joint Laplace power series uses the same
  local exponential-margin theorem as the existing entire Whittaker
  transform. The sharp bound is proved by extending the
  reciprocal of the seed minus a putative out-of-range value and using
  the identity theorem; it is not assumed on the hull.
* [AngularEnvelope](Wightman/EuclideanAnalytic/BochnerTube/AngularEnvelope.lean)
  proves the exact degenerate coordinate-strip envelope in
  principal-log coordinates. For every
  positive arity the initial physical angle domain is precisely
  `Re zᵢ > 0, ∑ᵢ |arg zᵢ| < π/2`, not merely a neighborhood of zero.
* [Regulator](Wightman/EuclideanAnalytic/BochnerTube/Regulator.lean) removes
  the common positive real time shift by exact identity on overlapping
  physical domains; it does not take an unproved limiting continuation.
  [StageBounds](Wightman/EuclideanAnalytic/BochnerTube/StageBounds.lean)
  proves the reflected-cut weighted arithmetic/geometric mean estimate
  with its correct regulator and arity factors, starting from the
  canonical real TE0 estimate.
* [ActualCenter](Wightman/EuclideanAnalytic/BochnerTube/ActualCenter.lean)
  proves `primitive_OS_first_angular_stage` from the original data:
  the actual reflected Hilbert packet contraction gives a holomorphic
  center coefficient, the common positive cutoff bounds all center
  directions, and the degenerate tube continuation gives a jointly
  continuous holomorphic function agreeing with the true positive
  real density and every actual single-complex-gap Hilbert coefficient.
  It preserves the original chronological Schwartz trace
  and native packet data, and gives a uniform all-positive-arity
  polynomial bound for every positive regulator. The analytic
  representative is unique on this entire first angular domain.

This finishes the first positive angular scalar stage, not the global
angle exhaustion. The next native Hilbert stage is described below.

## Actual first complex Hilbert packets (OS II P1)

[BochnerTube/NativePackets/](Wightman/EuclideanAnalytic/BochnerTube/NativePackets)
realizes the **same** native real OS packets as holomorphic vectors on
the precise first reflected diagonal domain. This is assertion P1 in
[Osterwalder–Schrader II (1975), V.2, pp. 294–295, equations
(5.16)–(5.17) and (5.20)–(5.21)](https://doi.org/10.1007/BF01608978).
A packet's internal gaps satisfy `Re zᵢ > 0` and
`∑ᵢ |arg zᵢ| < π/4`, since its doubled reflected diagonal lies in the
already established A1 domain of radius π/2. There is no restriction on
the positive real anchor or the spatial packet parameters.

* [StrongJets](Wightman/EuclideanAnalytic/BochnerTube/NativePackets/StrongJets.lean)
  obtains strong real Hilbert derivatives from independently vanishing
  finite differences, using the actual mixed Gram. Iteration identifies
  their scalar products with the genuine mixed real kernel derivatives.
* [ScalarJets](Wightman/EuclideanAnalytic/BochnerTube/NativePackets/ScalarJets.lean)
  gives the actual multicoordinate Cauchy estimates on the closed doubled
  polydisc and the exact scalar Taylor expansion in its open interior; [HilbertTaylor](Wightman/EuclideanAnalytic/BochnerTube/NativePackets/HilbertTaylor.lean)
  proves norm convergence of the corresponding strong Hilbert Taylor
  series and recovers the original vector on the real slice by the
  exact double Gram and norm-square argument. No auxiliary Hilbert
  space or extra positive kernel is assumed.
* [PacketCharts](Wightman/EuclideanAnalytic/BochnerTube/NativePackets/PacketCharts.lean)
  covers and glues the entire physical reflected angular domain using
  real-centred, independently sized polydiscs and the existing
  physical-vertical identity theorem. [ReflectedGram](Wightman/EuclideanAnalytic/BochnerTube/NativePackets/ReflectedGram.lean)
  proves joint complex holomorphy of the mixed scalar product with
  conjugated left internal time variables and the exact identity from
  genuine real packets.
* [FirstNative](Wightman/EuclideanAnalytic/BochnerTube/NativePackets/FirstNative.lean)
  proves `primitive_OS_first_native_packets` from the primitive
  collision-flat family. It preserves the original A1 scalar family,
  growth estimates and native real data. Its `FirstNativePacketsData`
  gives the jointly complex Fréchet-holomorphic vector family (not merely
  separately holomorphic), exact real trace, mixed Gram
  identity for every pair of packets of possibly different lengths and
  independently positive real anchors, one-sided original vacuum
  coefficients in positive gap arities, the same Euclidean semigroup
  advance, joint strong continuity including the anchor and spatial
  variables, and uniqueness of the holomorphic vector from its real
  trace. A packet of zero internal gap count retains its original
  real value; the intrinsic vacuum is not replaced by such a packet.
  The mixed-Gram continuity argument is shared directly with the
  native real packet theorem.

The subsequent angular induction is completed below.

## Full joint time tube and its relativistic tempered boundary (OS II)

[BochnerTube/](Wightman/EuclideanAnalytic/BochnerTube) now establishes the
joint continuation and all-arity polynomial bound of the corrected
[Osterwalder–Schrader II (1975), Theorem 4.3, (4.6), and V.2–VI](https://doi.org/10.1007/BF01608978)
from the same primitive collision-flat Schwinger data. It uses the actual
native Hilbert vectors at every step, not a family of unrelated
one-variable Laplace transforms.

* [AngularStages](Wightman/EuclideanAnalytic/BochnerTube/AngularStages.lean)
  constructs the recursively convexified open solid angular bases and
  their genuine reflected diagonal and mixed cuts. All coordinates stay
  strictly inside the right-half-plane angles.
  [AngularExhaustion](Wightman/EuclideanAnalytic/BochnerTube/AngularExhaustion.lean)
  proves quantitative coverage of the entire joint positive-real-part
  tube using a common positive cutoff and the strict reflected cut
  recurrence. The estimate controls the stage number in terms of the
  arity and the product of the norm and inverse-real-time sums.
* [CutEnvelope](Wightman/EuclideanAnalytic/BochnerTube/CutEnvelope.lean)
  transports the actual common-cutoff analytic coefficients to the open
  convex hull of all cut angle domains by the existing bounded
  Malgrange–Zerner continuation in logarithmic coordinates.
* [NativeStages](Wightman/EuclideanAnalytic/BochnerTube/NativeStages.lean)
  reconstructs the same real Hilbert vectors at every angular stage,
  sharing the actual P1 Taylor construction, mixed Gram, vertical
  identity and semigroup advance. Continuity only requires the actual
  mixed-cut neighborhoods of the diagonal.
  [NativeCut](Wightman/EuclideanAnalytic/BochnerTube/NativeCut.lean) uses
  jointly holomorphic coefficients in both internal time blocks and the
  true complex central semigroup, with conjugation compensated by the
  Hilbert inner product.
  [NativeCutBounds](Wightman/EuclideanAnalytic/BochnerTube/NativeCutBounds.lean)
  obtains the new scalar stage bound from the two genuine shifted
  diagonal Hilbert norms and the existing reflected-cut weighted
  arithmetic/geometric mean estimate.
* [StageInduction](Wightman/EuclideanAnalytic/BochnerTube/StageInduction.lean)
  proves the simultaneous scalar and Hilbert induction over all
  positive arities. [TubeGrowth](Wightman/EuclideanAnalytic/BochnerTube/TubeGrowth.lean)
  combines the exponential stage-number estimate with the regulator
  growth, giving the precise required polynomial order linear in arity
  and an exponential coefficient quadratic in arity.
* [FullTube](Wightman/EuclideanAnalytic/BochnerTube/FullTube.lean)
  proves `primitive_OS_full_time_tube`: glue all actual stages by their
  common real trace, construct the existing `TimeTubeFamily` with the
  genuine joint holomorphy (including the strong `AnalyticOnNhd` interface
  needed for subsequent native-packet positivity) and uniform growth, and prove its
  `EuclideanTrace` for the original tempered Schwinger extension.
  The existing relativistic boundary theorem then gives the unique
  joint tempered Fourier–Laplace distribution family, Poincaré covariance
  and the full suffix four-momentum spectral condition.

* [FullNativePackets](Wightman/EuclideanAnalytic/BochnerTube/FullNativePackets.lean)
  uses the actual native real packets and the constructed full time tube
  to obtain joint complex-time OS vectors at all positive anchor
  heights. The mixed two-block Gram allows arbitrary independent
  spatial anchors and a complex central gap, by the same anchored
  semigroup and its analytic identity; no common spatial origin is
  imposed on the two words.
* [RegulatedMinkowskiPoints](Wightman/EuclideanAnalytic/BochnerTube/RegulatedMinkowskiPoints.lean)
  gives the original Hilbert vectors at the Minkowski time arguments
  and positive cutoff, with the exact reversed-left absolute slot
  order. Its mixed regulator has left gaps $e$, right gaps $d$, and the
  central gap $(e+d)/2$. [RegulatedPointGrowth](Wightman/EuclideanAnalytic/BochnerTube/RegulatedPointGrowth.lean)
  supplies joint strong continuity and polynomial bounds. Then
  [RegulatedSchwartzGram](Wightman/EuclideanAnalytic/BochnerTube/RegulatedSchwartzGram.lean)
  Bochner-integrates full joint Schwartz tests (not just separated
  products) and proves the exact mixed Gram by the measure-preserving
  reversal and joining of the absolute variables.
* [AdjointTimeTube](Wightman/EuclideanAnalytic/BochnerTube/AdjointTimeTube.lean)
  proves genuine conjugate reversal by swapping the two native Hilbert
  halves; the one-insertion coefficient is real directly by primitive
  Euclidean Hermiticity and a normalized positive mask.
  [RegulatedSchwartzAdjoint](Wightman/EuclideanAnalytic/BochnerTube/RegulatedSchwartzAdjoint.lean)
  therefore supplies both actual vacuum coefficients, including the
  reverse order with a reflected-adjoint full Schwartz test.
* [SchwartzBoundaryGram](Wightman/EuclideanAnalytic/BochnerTube/SchwartzBoundaryGram.lean)
  proves `primitive_OS_wightman_positive`: the full joint
  Fourier--Laplace boundary of the original primitive Euclidean input
  has Wightman positivity. Every full Schwartz word, including the
  empty word, is a strong limit in the **original** OS Hilbert space,
  and the actual two-height Gram limit is the Wightman kernel.
  Extension over arbitrary finite polynomial families gives its
  standard normalized positive form. This is the positivity stage of
  Osterwalder and Schrader, *Axioms for Euclidean Green's Functions II*,
  Commun. Math. Phys. **42** (1975), 281--305, Section 4.

* [SchwingerSpatialTranslation](SchwingerSpatialTranslation.lean) constructs
  the genuine unitary action of a spatial displacement on the original
  reflected OS Hilbert space: translation preserves the positive-word
  chamber and its reflected Gram, and the existing dense Gram extension
  gives a surjective isometry. This action commutes with the actual
  time semigroup, including its complex and imaginary boundary.
  [SchwingerSpatialCluster](SchwingerSpatialCluster.lean) states E4 on
  the primitive collision-flat reflected tests, identifies it with the
  true Euclidean Gram coefficients and extends the cluster limit to
  weak mixing on **all** original Hilbert vectors by uniform isometry.
* [NativeSpatialPackets](Wightman/EuclideanAnalytic/BochnerTube/NativeSpatialPackets.lean)
  transports the same spatial action through normalized positive masks,
  actual real packets, their Hilbert-valued holomorphic continuation,
  regulated Minkowski points and full Schwartz Bochner integrals.
  [ClusterBoundary](Wightman/EuclideanAnalytic/BochnerTube/ClusterBoundary.lean)
  proves `primitive_OS_wightman_cluster`: corrected Euclidean E4
  implies the genuine distributional cluster condition at all spacelike
  displacements, for arbitrary full Schwartz tests. Strong word limits
  identify the actual translated vectors before taking the large-distance
  limit; no interchange of a Wick cutoff and the large translation is
  asserted. Proper Lorentz covariance and the actual spacelike-to-spatial
  boost extend the resulting spatial identity to every spacelike
  direction. This is the cluster step of the classical
  Osterwalder–Schrader reconstruction (OS I E4 and OS II).

* [RelativisticTube/Reconstruction](Wightman/RelativisticTube/Reconstruction.lean)
  proves `primitive_OS_full_relativistic_tube`: the original native
  joint time tube extends to the entire product of physical open
  forward Lorentz cones in the consecutive complex four-vectors.
  In the actual **absolute** Fourier variables, translation invariance
  forces zero total momentum and the full spectrum condition constrains
  each internal suffix momentum. Smooth angular cutoffs retain an
  exponential reserve in every direction; their choice is removed
  by these exact distributional support constraints. Full Schwartz
  Taylor estimates prove joint complex Fréchet holomorphy.
  Compact frequency tests and their approximate point limits identify
  the extension with every native independent time height and arbitrary
  real spatial/temporal gaps. The genuine dual Lorentz action proves
  covariance on the entire complex tube. A complex affine line from a
  native unit-height slice proves uniqueness. This is the forward-cone
  Fourier--Laplace analyticity step of the classical spectral argument:
  see Osterwalder--Schrader, *Axioms for Euclidean Green's Functions II*,
  Section 4, and V. S. Vladimirov, [*Holomorphic Functions with
  Nonnegative Imaginary Part in a Tubular Domain over a Cone*](https://www.mathnet.ru/eng/sm3582),
  Math. USSR Sbornik **8** (1969), Section 2, for the distributional
  Fourier--Laplace mechanism. We assert the holomorphic continuation,
  its exact native time boundary and real Lorentz covariance, not the
  full general cone-space isomorphism or a boundary limit along
  arbitrary imaginary approaches.

* [RelativisticLocality/Reconstruction](Wightman/RelativisticLocality/Reconstruction.lean)
  proves locality of the original full Schwartz boundary from primitive
  collision-flat Euclidean permutation symmetry (E3). The actual complex
  Lorentz boost group sends the real Wick slice to the proper Euclidean
  plane rotations. Adjacent permutation and genuine Euclidean density
  covariance give equality in a common nonempty convex forward-tube
  overlap; one-variable analytic uniqueness extends it throughout that
  overlap. On compact directed spacelike supports, opposite imaginary
  boosts preserve each native regulated value and keep the common seam
  strictly in the forward tube as the adjacent height vanishes.
  Dominated convergence and a diagonal choice of every positive height
  recover the original two tested distributions, with exact
  measure-preserving absolute argument transposition. A smooth
  partition of unity and compact Schwartz exhaustion give the full
  Wightman distributional locality condition. The combined theorem
  `primitive_OS_wightman_reconstruction` gives the corrected scalar OS
  reconstruction from primitive E0', E1, E2, E3 and E4, including genuine
  full Wightman axioms, the unique tempered boundary of the constructed
  native time tube, actual forward-tube continuation and the standard
  cyclic Hilbert-space field reconstruction. See Osterwalder--Schrader
  I (1973), §4.5, and corrected II (1975), §IV.2.

This is the classical reconstruction stage; it does not construct
Yang–Mills continuum data or prove a physical mass gap.
