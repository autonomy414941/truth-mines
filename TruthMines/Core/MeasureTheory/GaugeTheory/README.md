# Shared lattice gauge foundations

[`SUNHaar.lean`](SUNHaar.lean) is the existing compact `SU(N)` group and
normalized bi-invariant probability Haar construction from the 4D
plaquette-correlation formalization. It uses Mathlib's
`Matrix.specialUnitaryGroup`, `entry_norm_bound_of_unitary`, and
`Measure.haarMeasure` normalized on the whole group. The standard Mathlib
Borel instances supply measurability of multiplication and inversion.
Mathlib's left-invariance instances for right-translation and inversion
pushforwards, together with uniqueness at total mass one, give the remaining
invariances without repeating their pushforward proofs.

Both the periodic 4D plaquette-correlation and the `SU(3)` Griffiths
packages use this same implementation. The latter takes
`sunHaar 3`; the previous specialized construction was definitionally
equal to that specialization.

## Finite-graph spin networks

[`CompactGraphHaar.lean`](CompactGraphHaar.lean) identifies the original
vertex Haar average with the orthogonal projection in link-field L².
[`CompactGraphSpinNetworks.lean`](CompactGraphSpinNetworks.lean) proves
the tensor-word form of the finite-graph spanning result of
[Baez, Section 2, Lemma 3](https://arxiv.org/pdf/gr-qc/9411007#page=5).
For a continuous faithful finite-dimensional unitary representation of
a compact matrix group, link matrix entries and their conjugates separate
configurations. The corresponding words are uniformly dense after linear
combination, and their vertex projections have dense **linear span** in
the Gauss-fixed Haar-L² space. Each projection is exactly the contraction
of the individual vertex Haar tensors, with outgoing representation
legs and incoming dual legs, including both legs of a loop. The public
`vertexTensorEntry_apply` formula gives both products in matrix entries.
The Wilson convention takes `U(e) = A(e)⁻¹` in Baez's target-first
configuration action; `edgeAction_inv_swap` checks this orientation
change. Direct pullback on functions reverses composition.

[`WilsonSpinNetworks.lean`](WilsonSpinNetworks.lean) identifies this
space and projection with the existing special-unitary Wilson ones.
The Wilson Gauss projection itself now specializes the shared graph
projection identity, with the identification exposed as
`graphProjection_eq_WilsonGaussProjection`. The result is a dense span on
any finite oriented graph. It does not assert a choice of irreducible orthonormal basis, a continuum limit,
or a volume-uniform gap.

## Irreducible finite-graph spin-network basis

[`IrreducibleSpinNetworkBasis.lean`](IrreducibleSpinNetworkBasis.lean)
constructs the Hilbert basis of Baez, Section 2, Lemma 3, on a finite
oriented graph over a compact matrix group. It chooses an irreducible
unitary label for each edge and an orthonormal invariant tensor at each
vertex. The vertex space is Mathlib's `Representation.invariants` for
the tensor representation. The Fourier coordinates satisfy Schur orthogonality. The actual
Haar averages act on the individual vertex tensors, and the previously
established tensor-word dense span gives completeness after expanding
unitary coefficients into irreducibles.

The irreducible vertex tensors put the conjugate label at the source and
the original label at the target. Under the inverse-link change
`U = A⁻¹` checked by `edgeAction_inv_swap`, the matrix coefficients of
`ρ(U)` are the transposed coefficients of the contragredient on `A`.
Thus the Wilson edge label `ρ` corresponds to Baez's dual edge label.
This is the finite-graph orthonormal basis after fixing vertex frames,
not a basis on a continuum space of connections. The local orthonormal
basis is chosen, not canonical. For a single loop, both slots occur at
one vertex: the invariant endomorphism is scalar by Schur's lemma, and
the norm of the identity is `√dim ρ`. Its normalization cancels the
`√dim ρ` edge factor, so the spin network is the character up to the
unit phase of the chosen basis vector.

[`WilsonIrreducibleSpinBasis.lean`](WilsonIrreducibleSpinBasis.lean)
transports the basis to the original `SUN N` spatial Gauss-fixed space.
This is transport along `graphGaugeFixed_eq_WilsonGaugeFixed`.
The generic theorem `irreducibleSpinNetworkHilbertBasis_apply`
identifies the individual basis vectors with their spin tensor observables. Neither
a continuum reconstruction nor a mass-gap conclusion is claimed.

## Compact-group Fourier convolution

[`CompactHaarFourierBasis.lean`](CompactHaarFourierBasis.lean) groups the
existing orthonormal irreducible Haar coefficients by row in Mathlib's
Hilbert sum. [`CompactHaarConvolution.lean`](CompactHaarConvolution.lean)
integrates the strongly continuous right regular action on actual Haar
L² vectors. For `R(g)u(x) = u(xg)` the symbol is
`Aρ(f) = ∫ f(g)ρ(g) dg`, using the representation, not its adjoint.
Inversion relates this convention to the left regular action.

[`CompactGroupVonNeumann.lean`](CompactGroupVonNeumann.lean) identifies the
bicommutant of the actual right translations on Haar L² for every compact
Hausdorff group. Its image consists of all bounded irreducible block
families, with the same block on each multiplicity row, not just the c₀
families giving the reduced group C*-algebra. The headline
`compactHausdorffGroupRightVonNeumann` identifies the Mathlib concrete
von Neumann algebra, with the very same Fourier representation and its
operator-norm isometry.

[`CompactGroupConvolutionCompleteness.lean`](CompactGroupConvolutionCompleteness.lean)
proves that for every compact Hausdorff group, the norm closure of
these convolution operators is exactly the image of the c₀ direct sum
of irreducible matrix blocks under the concrete isometric *-representation.
The headline `compactHausdorffGroupConvolutionC0` also specifies the
symbol intertwining and norm-nullness. It does not assume a faithful
finite-dimensional representation: the
[point-separation theorem](CompactGroupPointSeparation.lean) proves that
finite-dimensional continuous unitary representations separate points.
The general theorem takes a weakly regular, bi-invariant Borel
probability Haar measure explicitly. Its Peter–Weyl row decomposition
is also available directly as
`isHilbertSum_haarFourier_of_dense μ (dense_irrepCoefficientSpan_compactHausdorff μ)`.
The earlier matrix-group API `compactGroupConvolutionC0` remains available.
`rightConvolution_eq_fourierBlocksRepresentation` identifies the action
of every continuous kernel. For arbitrary compact Hausdorff groups, the
general theorem's c₀ membership and `mem_c0Blocks_iff` say that only
finitely many symbol blocks have norm at least any given positive
threshold. The earlier `compactGroupFourierVanishing` lemma is the
matrix-group version of this finite-threshold statement. For the matrix unit in row `i`,
column `j`, the kernel is `dim ρ · conj(ρᵢⱼ)`: the action takes the
basis vector `j` to `i`, without a transpose. This is the reduced
C*-algebra conclusion of
[Raum, Theorem 8.3.11](https://sven.raum-brothers.eu/data/teaching/2016-17/AHA/aha-lecture-notes-2017-05-18.pdf#page=53)
for compact Hausdorff groups, independent of Wilson transfer operators.
In the usual reduced group C*-algebra, continuous kernels give the same
norm closure as L¹ kernels because they are dense in L¹ and the
integrated regular representation is L¹-contractive.

[`CompactGroupBochner.lean`](CompactGroupBochner.lean) proves the
compact-group Bochner theorem
([Hewitt–Ross, *Abstract Harmonic Analysis II*, Theorems 34.10 and 34.12](https://link.springer.com/chapter/10.1007/978-3-662-26755-4_3))
for arbitrary compact Hausdorff groups (no matrix realization or
second countability). The headline
`compactHausdorffGroupBochner` takes normalized left-invariant Borel Haar
measure; right invariance follows from Mathlib's uniqueness theorem and
weak regularity is inferred from compactness and finite left Haar measure
before introducing right invariance. For a continuous complex function,
positivity of all finite Gram matrices is equivalent to positivity of its
actual Haar Fourier blocks (Theorem 34.12 in the continuous case). For a positive-type function, the dimension-weighted
trace series is absolutely summable as a series of continuous maps in
the uniform norm, recovers the function, and gives the trace sum at the
identity (Theorem 34.10). Each positive block's trace term attains its sup norm at the
identity. Its norm is the real dimension-weighted trace, which also
equals the dimension-weighted trace norm because the block is positive.
The repository's block of `f` is the reference's transform of
`g ↦ f(g⁻¹)`; equivalently, the right-regular reconstruction uses the
adjoint matrix. The proof includes both directions of finite Gram
positivity versus the Haar product integral. The proof uses the genuine
product sigma field: finite separated sums approximate any continuous
kernel uniformly, hence this kernel is measurable even when no equality
with the Borel sigma field of the product is available. The previous
matrix-group theorem `compactGroupBochner` remains available with its
original interface.

[`CompactGroupFourierAlgebra.lean`](CompactGroupFourierAlgebra.lean) identifies
the compact Fourier algebra by summable dimension-weighted trace norms of
the actual Haar Fourier blocks, for any normalized left Haar probability.
Equivalently a function is one coefficient of the right regular representation
on Haar L². The weighted sum is the minimum product of the two vector norms;
balanced factors attain it. The Fourier series converges absolutely in the
uniform norm. The same trace coefficients pair with the actual bounded Fourier
multipliers identified in `CompactGroupVonNeumann.lean`. Our blocks are
$\int f(g)\rho(g)\,d\mu(g)$ and the coefficient at $g$ uses $R(g^{-1})$
with the inner product linear in the second argument. In the convention with
$\rho(g)^*$ in the transform this is the transform of
$\widetilde f(g)=f(g^{-1})$. Pairing against the translation blocks
$\rho(g)$ gives $f(g^{-1})$, proved on the actual Haar regular action.
The finite rank-one factorization uses Mathlib singular values
(`CompactFourierTraceNorm.lean`); the derived right invariance is shared with
Bochner's theorem (`CompactHaarProbability.lean`).

[`CompactCentralFourierAlgebra.lean`](CompactCentralFourierAlgebra.lean)
identifies the central Fourier algebra with absolute sums of normalized
irreducible characters. In our Fourier convention the basis function is the
character at the inverse group element, divided by its dimension d.
The scalar Haar block z·I contributes mass d²z to the coefficient sequence,
not a density for the dimension-squared weight. The ℓ¹ norm of these unique
masses is the dimension-weighted trace norm of the original class function.
[`CompactCentralFourierFusion.lean`](CompactCentralFourierFusion.lean) uses
actual tensor-product intertwiner dimensions for the character-product
weights. The explicit `dualFusionConvolution`, or its bounded bilinear map
`dualFusionConvolutionCLM`, realizes pointwise multiplication of class
functions. Ordinary Mathlib ℓ¹ multiplication is not used for fusion.
The fixed-space trace calculation in
[`CompactHaarRepresentationTrace.lean`](CompactHaarRepresentationTrace.lean)
also supplies the existing finite-graph vertex projection.

[`CompactGroupHausdorffYoung.lean`](CompactGroupHausdorffYoung.lean)
proves the compact-group Hausdorff–Young inequality for every normalized
left Haar probability on a compact Hausdorff group. The output is the
dimension-weighted sum of the q-th powers of the actual block singular
values, with q = p/(p−1) for 1 < p ≤ 2. The p = 1 bound is the operator-norm
estimate for the same Fourier blocks in
[`CompactGroupConvolutionSymbol.lean`](CompactGroupConvolutionSymbol.lean).
[`CompactHaarFourierLp.lean`](CompactHaarFourierLp.lean) handles genuinely
measurable Haar Lᵖ classes and the Peter–Weyl square norm bound; the finite
scalar interpolation step uses Mathlib's complex three-lines theorem.

The block convention is ∫ f(g)ρ(g) dμ(g), matching Core's right regular
action. Under normalized compact Haar measure this is the adjoint-convention
transform of g ↦ f(g⁻¹), which has the same Lᵖ norm. The scalar inequality
and usual normalization are stated in [García-Cuerva–Parcet, Lemma 5.1
(part 1)](https://arxiv.org/abs/math/0312241) and the original general
result is due to [Kunze](https://doi.org/10.1090/S0002-9947-1958-0100235-1).
The original continuous-map block API is a wrapper of the same integral
used for arbitrary integrable kernels.


[`CompactHomogeneousPeterWeyl.lean`](CompactHomogeneousPeterWeyl.lean)
proves Peter–Weyl on the actual compact left-coset space `G ⧸ H` for
any closed subgroup, with every irreducible appearing exactly
`finrank ℂ (subgroupFixed H a)` times. The rows intertwine the left
regular action and the same Core irreducibles as on the ambient group.
[`CompactHomogeneousHaar.lean`](CompactHomogeneousHaar.lean) supplies the
pushforward Haar probability and its isometric L² pullback;
[`CompactHomogeneousCoefficients.lean`](CompactHomogeneousCoefficients.lean)
uses Mathlib's invariant submodules and computes the subgroup average
of each ambient matrix coefficient.


The inverse-coset pushforward equals the ordinary quotient Haar
pushforward, as proved by homogeneousMeasure_eq_quotient_pushforward.
For a unit vector u from the chosen orthonormal basis of the subgroup-fixed
space, the isometric row evaluated at xH sends v to the normalized
coefficient √(dim ρ) · ⟪u, ρ(x⁻¹)v⟫. Mathlib's inner product is linear in
v here; it equals √(dim ρ) · ⟪ρ(x)u, v⟫ by unitarity. This uses the
conjugate coefficient convention relative to [Farashahi, Eq. (4.7)
and Cor. 4.1](https://etamaths.com/ijaa/article/13-1-p22/ijaa-13-2017-22-31.pdf).
The subgroup vector average uses the shared Haar representation projector.

For a downstream use, install the quotient's Borel structure explicitly.
With canonical Haar probability, no separate right-invariance or
regularity assumption is required:

```lean
import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHomogeneousPeterWeyl

noncomputable section
open MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic.Homogeneous

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (H : Subgroup G) [IsClosed (H : Set G)]

local instance : MeasurableSpace (G ⧸ H) := borel _
local instance : BorelSpace (G ⧸ H) := ⟨rfl⟩

private abbrev sampleHaar : Measure G := Measure.haarMeasure
  (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts G)

local instance : IsProbabilityMeasure (sampleHaar (G := G)) := ⟨Measure.haarMeasure_self⟩

example : IsHilbertSum ℂ (fun r : HomogeneousRow H => IrrepCarrier r.1)
    (homogeneousFourierEmbed H (sampleHaar (G := G))) :=
  compactHomogeneousPeterWeyl H (sampleHaar (G := G))

example (r : HomogeneousRow H) (g : G) (v : IrrepCarrier r.1) :
    homogeneousHaarLeftRegular H (sampleHaar (G := G)) g (homogeneousFourierEmbed H (sampleHaar (G := G)) r v) =
      homogeneousFourierEmbed H (sampleHaar (G := G)) r (irrepActionCLM r.1 g v) :=
  homogeneousFourierEmbed_leftRegular H (sampleHaar (G := G)) r g v
```

## Periodic Wilson lattice

[`Lattice4DWilson.lean`](Lattice4DWilson.lean) contains the existing finite
periodic geometry, Wilson action, and real and complex expectations.
[`FiniteVolumeWilsonMeasure.lean`](FiniteVolumeWilsonMeasure.lean) contains
the existing normalized density, probability measure, and real and complex
integral comparisons, using the same Bochner argument. The SU(3) Griffiths model uses the constant-side-length
specialization. The periodic infinite-volume lift stays with the original
plaquette package. Neither consolidation claims a new mass-gap or
continuum result.

[`WilsonPlaquetteAction.lean`](WilsonPlaquetteAction.lean) shares the existing
normalized fundamental plaquette defect, occupied-link and source-face
supports, and edge-agreement theorem under their original declaration names
between the polymer and heat-bath developments.

[`WilsonBlockHeatBath.lean`](WilsonBlockHeatBath.lean) and its
[`Kernel`](WilsonBlockHeatBath/Kernel.lean) module construct the exact
finite-periodic SU(N) block heat-bath expectation on `wilsonMeasure`.
[`ProbabilityKernel`](WilsonBlockHeatBath/ProbabilityKernel.lean) gives the
native Markov kernel, the complete existing `IsSpecification` and
`IsGibbsMeasure` laws for all Borel events, and the corresponding conditional
probability given the exterior links. It identifies the original full-Haar
formula exactly with the general product-reference specification
[`Gibbs/ProductWeights.lean`](../../Probability/StatMech/Gibbs/ProductWeights.lean),
whose genuinely measure-valued nested consistency proof works for arbitrary
site and measurable spin spaces with sigma-finite reference measures. The
full-volume kernel and nested consistency give Wilson stationarity, from
which the mean preservation and L² nonexpansiveness follow. Separated
resampling factors exactly, and gauge covariance is an actual
measure-pushforward identity.

[`FiniteMixing`](WilsonBlockHeatBath/FiniteMixing.lean) is an application
of the general Markov-kernel Doeblin theorem
([`Doeblin.lean`](../../Probability/Doeblin.lean), Meyn–Tweedie,
*Markov Chains and Stochastic Stability*, Theorem 16.2.4, one-step case)
and the centered square-integrable-observable estimate
([`DoeblinL2.lean`](../../Probability/DoeblinL2.lean), Ferré–Hervé–Ledoux,
§2.2, condition (UE) with minorizing measure a multiple of the invariant
probability). For every disjoint two-block cover and real coupling it proves
genuine all-Borel-event minorization of the composed Wilson heat baths,
then invokes these general theorems for uniform ergodicity and strict
L² contraction and stationary chain covariance. The constant is explicit:
with A = 2 |beta| times the number of plaquettes, the minorization mass is
delta = (exp(-A)/exp(A))^3, the uniform eventwise error is at most
(1-delta)^n, and the stationary chain centered covariance factor is at most
sqrt((1-delta)^n). The constant deteriorates with total volume and coupling.
This is mixing in Markov-chain sweep count, **not** spatial clustering of
the Gibbs field. No thermodynamic-limit rate, physical spectral gap, or
continuum limit is asserted.

This is the general classical density specification (Georgii, *Gibbs Measures
and Phase Transitions*, 2nd ed., Definition 1.23, Definition 1.31 and
Remark 1.32 (the premodification normalization criterion)). The Wilson instance
is the finite periodic analogue of the infinite-lattice conditional
specification of Chatterjee, *A probabilistic mechanism for quark confinement*,
arXiv:2006.16229v5, Section 2.1, equation (2.1) and the paragraph immediately
following it. For positive rank, the normalized trace uses Chatterjee coupling
beta/N and a cancelling additive action constant. The block collar and
separated composition laws describe the spatial Markov and locality properties
of the actual conditional kernel.

[`WilsonPolymer/`](WilsonPolymer/README.md) proves the genuine
four-dimensional SU(N) strong-coupling analytic thermodynamic pressure.
It connects the exact product link Haar measure to the existing
abstract Kotecký--Preiss expansion, with a common nonzero complex disk,
an explicit surface estimate for arbitrary positive anisotropic periods,
and the exact real-log and unshifted-action normalization. Its marked
Haar polymer expansion and Vitali–Porter theorem also yield the genuine
analytic thermodynamic limit for every continuous finite-link observable,
via the existing real Wilson weak convergence.

[`TimeReflectionAction.lean`](TimeReflectionAction.lean) gives the existing
site-plane time reflection, Wilson action invariance, and even-time half-torus
split. Both reflection proofs use its single pair of dependent-product
coordinate evaluations for the Mathlib measurable splitting equivalence.
[`TimeShift.lean`](TimeShift.lean) contains the finite periodic Euclidean
time translations and their measure and action invariance. The existing
site-reflection positivity and semidefinite pairing are in
[`OSReflectionPositivity.lean`](OSReflectionPositivity.lean), and are used by
the plaquette package's physical Hilbert space and periodic Wilson limit.
The site statement applies to closed positive-half observables; its Wilson
coupling need not be nonnegative. The correlator-specific zero-slice and
infinite-volume arguments remain in their original package.

[`LinkReflectionGeometry.lean`](LinkReflectionGeometry.lean) contains the
existing link-plane reflection, crossing links, paired configurations,
and Haar changes of variables. [`LinkReflectionAction.lean`](LinkReflectionAction.lean)
splits the Wilson action, expresses the time-like crossing contribution
in matrix entries, and provides the shared four-dimensional `S₄`
coordinate-permutation transport (`spacetimePermDim`, `pullSpacetimePerm`,
`partitionFunction_spacetimePerm`, `wilsonExpectation_pullSpacetimePerm`).
[`LinkReflectionPositivity.lean`](LinkReflectionPositivity.lean)
gives the original finite link-reflection positivity at even time extent
`2*M` with `2 ≤ M` and nonnegative coupling, for continuous gauge-invariant
observables supported on the link-positive half. It is a case of
`wilsonExpectationC_linkReflect_sum_pos`, where the half observables may be
matrix entries of open lines and only the paired observable is gauge invariant,
and where the couplings of crossing plaquettes may be lowered separately to any
nonnegative values. The finite shifted-Hankel corollaries and the actual
infinite Wilson limit remain downstream.

[`WilsonLoopReflection.lean`](WilsonLoopReflection.lean) applies both reflections
to rectangular Wilson loops on the torus. In every coordinate plane the mean of
`Re tr U` is nonnegative and log-convex in each side of even torus length, for
loops short compared with the torus. The mean of a plaquette remains nonnegative
when its own coupling is switched off. The infinite-volume static potential and
string tension are downstream.

[`WilsonTransferKernel.lean`](WilsonTransferKernel.lean) proves compactness
and positivity of the actual Wilson link kernel on finite product Haar L².
[`WilsonPhysicalTransfer.lean`](WilsonPhysicalTransfer.lean) compresses it
to the gauge-invariant Hilbert subspace on a finite spatial torus. The
continuous transfer kernel integrates the original temporal vertex links
against normalized Haar, and the operator is strictly positive at positive
coupling for `N ≥ 1`. Public pointwise equations expose the actual spatial
and temporal actions, the Haar-L² pullback, and the Gauss projection.
A gauge-invariant continuous function represents a physical vector.

[`LocalWilson/StrictTransfer.lean`](LocalWilson/StrictTransfer.lean) uses
the one-link specialization of the same kernel to prove injectivity on
completed spaces of gauge-invariant windows satisfying local Wilson
resampling. The [infinite-volume application](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/Injectivity.md)
derives the resampling identity from the original periodic laws.

[`FiniteKernelTrace.lean`](FiniteKernelTrace.lean) turns the absolutely
summable Wilson rank-one expansion into a closed-path Hilbert trace.
[`WilsonPeriodicPartition.lean`](WilsonPeriodicPartition.lean) identifies
that closed path with the existing four-dimensional periodic partition
function. For nonnegative coupling and positive temporal and spatial
extents, the summable diagonal of the temporal power of the physical
transfer, in every physical Hilbert basis, sums to the original partition
function. The temporal links are Haar-integrated even for time extent one.
This is the finite periodic partition trace in
[Lüscher, p. 459, Eq. (2.13)](https://luscher.web.cern.ch/luscher/lectures/LesHouches88.pdf#page=9),
not a spatial-volume-uniform or continuum mass-gap statement.

Lüscher's temporal field in Eq. (2.12) is the inverse of the temporal
link used here. Invert each temporal vertex link under normalized Haar
and then cyclically permute the matrix trace to obtain the plaquette
orientation used in the formalization. The source uses the unnormalized
real trace of the plaquette defect; ours divides it by `N`. Thus its
double-layer action (Eq. (2.11)) agrees with ours at `β = 2N/g₀²`.
The proof uses arbitrary positive spatial extents rather than requiring
the source's three spatial lengths to be equal.

[`WilsonSliceObservables.lean`](WilsonSliceObservables.lean) restricts
Haar-L² multiplication by a continuous gauge-invariant spatial observable
to the physical space. With one observable at each slice (the unit on
unused slices), the normalized Hilbert trace of the ordered physical
multipliers and transfers agrees with the original complex Wilson Gibbs
correlation in [`WilsonPeriodicPartition.lean`](WilsonPeriodicPartition.lean).
This is the spatial-slice case of
[Lüscher, Les Houches, Eqs. (2.14)–(2.15)](https://luscher.web.cern.ch/luscher/lectures/LesHouches88.pdf#page=10),
including any number of insertions and a time extent of one. An observable
that involves temporal links is not a spatial multiplication operator.

The kernel-oriented product places the observed factor at the output of
each transfer. For three distinct insertions it gives
`M₀ T^a M₁ T^b M₂ T^c` in increasing time index, with the rightmost
factor acting first. Lüscher's source-oriented convention is the reversed
word `T^c M₂ T^b M₁ T^a M₀`. These need not be cyclic rotations.
Self-adjointness of the projected transfer and the adjoint rule
`M(F)* = M(conj F)` turn the reversed word into the adjoint of the
kernel-oriented word with conjugated insertions. The real Wilson density
cancels that conjugation in the expectation. The separate
`wilsonExpectationC_hasSum_sourceOrderedTransfer` theorem verifies this
identity for arbitrary complex families, not just the displayed example.
It uses the shared [continuous L² multiplier](../../OperatorTheory/OsterwalderSchrader/ContinuousL2Multiplication.lean)
also used by the joint spectral construction. The normalized formula
includes circumference one, where the product has a single step.

[`ContinuousSlabIntegralKernel.lean`](ContinuousSlabIntegralKernel.lean) and
[`WilsonSlabKernel.lean`](WilsonSlabKernel.lean) extend the transfer-matrix
representation to observables occupying an entire temporal slab. Independently
Haar-averaging both gauge endpoints agrees with integrating the original
temporal vertex links for every simultaneous-gauge-invariant slab weight, and
paired-feature closing insertions support even a one-slice torus.
[`WilsonTemporalPlaquette.lean`](WilsonTemporalPlaquette.lean) proves this
separation for the genuine timelike plaquette, and
[`WilsonPeriodicPartition.lean`](WilsonPeriodicPartition.lean) identifies the
normalized ordered transfer trace with the original Wilson Gibbs correlation
for continuous simultaneous-gauge-invariant slab insertions whose closing slab
`Q (-1)` satisfies `IsSeparatedSlabObservable (Q (-1))` (a finite sum of
separated products `f(U) g(V)`), including genuine timelike plaquettes and
period `T = 1` (`wilsonExpectationC_hasSum_orderedWilsonSlabTransfer`,
`wilsonExpectationC_hasSum_orderedTimelikePlaquettes`,
`timelikePlaquetteOnOriginalField_matchesHolonomy`), completing the timelike
case of the transfer-matrix trace identity (Osterwalder and Seiler, *Ann. Phys.*
110 (1978), Section 2; Seiler, *Lecture Notes in Physics* 159 (1982), Ch. 2;
Lüscher, Les Houches 1988, pp. 460–461, Eqs. (2.14)–(2.15)).

### Fixed-spatial-volume vacuum and marked Wilson cylinder limit

Building on the simple top mode and Hopf spectral interval of
[`WilsonThermal/FixedBox.lean`](WilsonThermal/FixedBox.lean) below,
[`WilsonFiniteSpatialVacuum.lean`](WilsonFiniteSpatialVacuum.lean) constructs
the unique normalized vacuum of the finite-spatial-volume physical Wilson
transfer together with its strictly positive continuous representative
`r : C(SliceSpace S N, ℝ)` (`exists_unique_positive_Wilson_ground`), links
`vacuumKernel` to `WilsonThermal.kernel`, and proves geometric operator-norm
convergence of the normalized transfer powers to the rank-one vacuum projection
at the explicit Hopf rate `tanh(β |E_spatial|)`
(`opNorm_normalizedTransfer_sub_groundProjection_le`,
`exists_Wilson_positive_ground_operatorNorm_limit`).
[`WilsonFiniteSpatialVacuumLimit.lean`](WilsonFiniteSpatialVacuumLimit.lean)
combines the slab trace identity (whose closing slab is the unit observable, so
no separation hypothesis is needed on the inserted slabs) with
`ThermalTransfer.hasSum_mean_ordered` and `ThermalTransfer.mean_tendsto_vacuum`
to prove that, as the unobserved periodic time tail grows at fixed spatial
extents and nonnegative coupling, the original periodic Wilson expectation of
any finite list of continuous simultaneous-gauge-invariant slab insertions
converges to its vacuum matrix coefficient
(`wilsonExpectationC_tendsto_fixedSpatialVacuum`; Lüscher, Les Houches 1988,
p. 461, Eq. (2.17)).

[`WilsonSlabMarkov.lean`](WilsonSlabMarkov.lean) keeps the original temporal
vertex field as the transition mark and defines the vacuum-normalized one-slab
Markov kernel `vacuumSlabKernel` (with explicit density `vacuumSlabKernel_apply`)
and the reversible one-edge joint law `vacuumWilsonEdgeLaw` (with stationary
spatial density `r²` and detailed balance inverting the temporal field under
reversal).
[`WilsonMarkedBlockLaw.lean`](WilsonMarkedBlockLaw.lean) identifies the
finite-block stationary marked laws, proves that extending a `k`-block by
`vacuumSlabKernel` from its last spatial slice yields the `(k + 1)`-block law
(`stationaryMarkedBlock_compProd_vacuumSlabKernel`), and identifies the
one-step block with `vacuumWilsonEdgeLaw`
(`stationaryMarkedBlock_one_map_eq_edgeLaw`).
[`WilsonClosingTailKernel.lean`](WilsonClosingTailKernel.lean) integrates out
the unobserved periodic tail fields, identifies the closing kernel with powers
of the physical transfer, and proves uniform convergence of the normalized
closing kernel in both spatial endpoints.
[`WilsonFiniteTemporalBlocks.lean`](WilsonFiniteTemporalBlocks.lean) computes
the exact Borel pushforward density of the finite-period Wilson measure onto
every consecutive `k`-step marked block whenever at least two unobserved slabs
remain (`T = k + n + 2`).
[`WilsonMarkedTimeSymmetry.lean`](WilsonMarkedTimeSymmetry.lean) transports
finite periodic time translations and site reflections (including the one-step
offset of reflected temporal links) to integer-time marked paths.
[`WilsonMarkedCylinderLimit.lean`](WilsonMarkedCylinderLimit.lean) combines
these ingredients (`periodicMarkedWilsonSequence_eq`,
`exists_fixedSpatialWilson_marked_time_limit`) to prove that the periodic
marked Wilson laws at circumferences `n + 2` converge weakly on integer-time
path space `ℤ → SliceSpace S N × SliceGaugeGroup`—and in total variation on
every finite marked block—to a stationary, time-reversible Markov probability
measure `η` whose finite-block marginals extend by `vacuumSlabKernel` and
match `vacuumWilsonEdgeLaw` on one step (applying the transfer-to-Markov
normalization of Jansen et al., *Arch. Ration. Mech. Anal.* 238 (2020),
Section 6.2, Eq. (6.6), to the finite-spatial-volume Wilson weights and Haar
measures). Only the temporal extent tends to infinity; the spatial torus and
coupling remain fixed.

## Finite-volume vacuum and thermal correlations

[WilsonThermal/FixedBox](WilsonThermal/FixedBox.lean) proves vacuum
selection on the physical Wilson space for each fixed finite spatial
torus and each nonnegative coupling. Write $L$ for the number of spatial
links and $b=\tanh(\beta L)$. There is a unit vector $\Omega$ of
positive transfer eigenvalue $v$, and the spectrum on $\Omega^\perp$
lies in $[0,bv]$. Thus the top eigenspace is one-dimensional. For every
fixed spatial test $X$ of width $w$, the original periodic expectation
converges as the time extent tends to infinity to
$\langle\Omega,X\Omega\rangle/v^w$.

This is a Wilson application of the classical
[Hopf eigenvalue inequality](https://doi.org/10.1137/0608058) and
[positive-kernel spectral separation](https://ow3.math.rutgers.edu/~nussbaum/Pubs/evesonnuss1995.pdf#page=12)
(Eveson and Nussbaum, Theorem 2.3). The proof uses the actual Gauss-fixed
space. If $W$ is the half-action multiplier, the temporal Boltzmann
factor is between $r=\exp(-2\beta L)$ and 1. Integration against vertex
Haar preserves these bounds. Subtracting $(1-b)W(U)W(V)$ from the
resulting kernel $K$ leaves absolute value at most $b K$. The subtraction
vanishes on the hyperplane $\int Wf=0$. The modulus of a gauge-invariant
Haar-$L^2$ vector remains gauge-invariant and has the same norm.
Thus $\|Tf\|\le b\|T|f|\|$ on that hyperplane. Every plane spanned by
two transfer eigenvectors meets the hyperplane nontrivially.

At fixed spatial extents put $\eta_p=Z(p)^2/Z(2p)-1$, where both terms
use the same bare coupling. For $p\ge1$ and $n\ge0$,
`torusDefect_decay` gives
$\eta_{p+n}\le(2+\eta_p)b^n\eta_p$.
This estimate deteriorates as the spatial volume increases.

[WilsonThermal/Trace](WilsonThermal/Trace.lean) and
[WilsonThermal/Test](WilsonThermal/Test.lean) identify the
[thermal transfer formulas](../../OperatorTheory/OsterwalderSchrader/README.md#periodic-traces-and-the-zero-temperature-limit)
with finite sums of `wilsonExpectationC` integrals. Each word contains
$w+1$ gauge-invariant continuous spatial multipliers and $w$ transfers.
Concatenation multiplies functions on a shared slice. In particular a
word of width zero is a single multiplier and its reflected product at
zero delay inserts the squared modulus on that same slice. For width one
the reflected pair at zero delay has three multipliers and two transfers.

[WilsonThermal/Gap](WilsonThermal/Gap.lean) treats a joint limit of the
mesh, temporal period and spatial dimensions. It requires a physical
purity rate along the chosen family, a weighted four-point bound and
convergence of connected Wilson moments to those of a dense family
of physical states. This last hypothesis includes the identification
of the limiting states. No density assertion for spatial words or
uniform weak-coupling estimate follows from the fixed-box theorem.

## Dobrushin uniqueness and finite-range observables

[`DobrushinComparison.lean`](DobrushinComparison.lean) proves a finite-range form
of Dobrushin's comparison theorem, for two laws with the same single-site
specification on a countable product of compact metrizable spaces, with finitely
many neighbours per site. If a change
of one neighbour moves the log-density by at most `2 b` and there are `k`
neighbours with multiplicity, then `k tanh b < 1` gives uniqueness of the Gibbs
law and decay of covariances at the rate `k tanh b` per step
(Dobrushin, *Theory Probab. Appl.* 15 (1970) 458–486; Georgii, *Gibbs Measures
and Phase Transitions*, Theorems 8.7 and 8.20). No gauge structure is used, so
other lattice models can use the same file. The underlying estimate
`FiniteRangeInteraction.exists_resampling` holds for Banach-valued functions and
for averages inside a set of sites, uniformly in the coordinates outside it. The
[strong-coupling area law](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/AreaLaw.md)
applies it to one layer of parallel links at a time, with the rectangular loops on
`ℤ⁴` of [`InfiniteWilsonLoop.lean`](InfiniteWilsonLoop.lean).

[`LocalObservables.lean`](LocalObservables.lean) proves that continuous
gauge-invariant observables of finitely many links are uniformly dense among
those of a bounded time window, for any compact metrizable gauge group. The
[strong-coupling Wilson gap](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/StrongCoupling.md)
combines the two.

## Ranked-forest gauge fixing and periodic one-axis coarsening

[`TreeGaugeFixing.lean`](TreeGaugeFixing.lean) reduces Banach-valued product-Haar
integrals, the Wilson partition function, and real and complex Gibbs expectations
of gauge-invariant observables on the periodic four-dimensional torus to the
chord variables outside any ranked acyclic forest of links. It provides two
concrete ranked forests: an explicit coordinate-ordered maximal axial spanning
comb tree of cardinality `|Λ| - 1` (classical finite-lattice maximal-tree gauge
fixing) and a periodic even-slice intra-pair matching forest along any
even-length axis. The finite-tile forest gauge in the four-dimensional
plaquette-correlation package specializes this shared reduction.

[`BalancedTubeBlockSpin.lean`](BalancedTubeBlockSpin.lean) combines the
even-slice matching forest with a product-Haar skew-product change of variables
(`MeasurePreserving.skew_product`) to express the periodic partition function as
a coarse product-Haar integral of a strictly positive one-axis coarse weight on
the halved torus, invariant under coarse local `SU(N)` gauge transformations
whenever the balancing map is conjugation-equivariant. General continuous
gauge-invariant observables reduce to iterated coarse-plus-detail Haar integrals,
and two-step longitudinal holonomy observables factor out against the coarse
weight. For `SU(2)`, the closed-form matrix square root
`(2 + Re Tr Ξ)^{-1/2} (I₂ + Ξ)` (`I₂` at `-I₂`) supplies a Borel-measurable
conjugation-equivariant balancing map. These are exact finite-volume
change-of-variables identities rather than multiscale renormalization or
UV-stability bounds.

## Signed coordinate-permutation axial gauge and finite Wilson disintegration

[`BlockAxialGauge.lean`](BlockAxialGauge.lean) implements real SU(N) averaging
over all orders of the nonzero signed coordinate runs from a block center to
its site. A negative run uses inverse links in reverse order. Swapping adjacent
runs gives a transported rectangle, so at most six interchanges give a
common trace-zero chart on the all-plaquette small-curvature set. There are
site-dependent weights, including the uniform weights on exactly the active
axes. `BlockContourData.ofCenters` uses the actual shortest signed periodic
displacements (with the native tie choice) and `maximalCombContourData`
provides the existing maximal axial comb as a concrete rooted instance.
These convenience constructors use the global half-period bound. For fixed
blocks, `BlockContourData.rectangle_area` allows a volume-independent
threshold using the actual within-block run lengths.
This is the real contour family and its mean in [Bałaban, CMP 109 (1987),
pp. 252–254, (0.10)–(0.11)](https://projecteuclid.org/euclid.cmp/1104116842),
not the complex analytic continuation or the regularized gauge-fixing
kernel of (0.14)–(0.16).

`permutationAxialGaugeHomeomorph` gives exact coordinates on the actual
restricted Wilson space, with inverse `(g,v) ↦ g⁻¹ • v`.
`forestSlice_law_eq_map_chordWilsonLaw` identifies the ordinary pinned-forest
law as the pushforward of the normalized Wilson Boltzmann density on chord
Haar, restricted to the same curvature condition, via the existing
`forestChordEmbed`. The theorem `basedForestCoordinate_eq_one_iff` identifies
the forest identity slice with literal unit holonomies on every forest edge.
The forest and averaged slices are homeomorphic and
their induced Wilson laws are transported exactly.
`measurePreserving_permutationAxialGaugeHomeomorph` gives independent Haar on
the non-root site factors times the explicit averaged image of that chord law.
`measurePreserving_smallChordWilsonReconstruction` and
`integral_smallFieldMeasure_permutationAxial` recover the restricted source
law and its Banach-valued integrals, even for gauge-dependent observables.
The restriction is not normalized a second time. These are finite-volume
measure identities, not effective-action or continuum estimates.

## Periodic chessboard inequalities and multi-slab large-field bounds

[`WilsonChessboard.lean`](WilsonChessboard.lean) proves the real-valued periodic
dihedral reflection chessboard inequality on `ZMod (2 * M)` for arbitrary `1 ≤ M`
(Fröhlich–Lieb, Section II.B, Theorem 2.2(1); Fröhlich–Israel–Lieb–Simon,
Section 4, Theorem 4.1, Eq. (4.3); Biskup, Section 5.3, Theorem 5.8) without
restricting the circumference `2 * M` to powers of two or asserting the
additional multilinear seminorm statement of Fröhlich–Israel–Lieb–Simon
Theorem 4.1, and instantiates it with both reflection-positivity planes on the
periodic four-dimensional Wilson lattice. Across site hyperplanes (`1 ≤ M`,
arbitrary real `β`), continuous temporal-slab observables satisfy the
`2 * M`-power chessboard bound against their alternating slab-reflected tilings,
reducing to homogeneous slab tilings for slab-reflection-symmetric observables.
Across link hyperplanes (`2 ≤ M`, `0 ≤ β`), continuous gauge-invariant
spatial-slice observables satisfy the homogeneous `2 * M`-power chessboard bound
directly. Applying the symmetric temporal-slab chessboard bound to
`exp (β * temporalSlabDefect t U)` for `1 ≤ N` and `0 ≤ β` gives multi-slab
Peierls exponential-moment and `wilsonMeasure` large-field tail bounds in terms
of `(partitionFunction N L β)⁻¹` and `exp (-β * δ)`. These are finite-volume
periodic correlation and large-field inequalities rather than continuum or
infinite-volume cluster bounds.

[WilsonRectBlockChessboard.lean](WilsonRectBlockChessboard.lean) proves the
classical site-reflection chessboard inequalities on closed rectangular
blocks of the existing periodic Wilson torus. In axis i, the width is
k_i > 0 and the lattice period is 2 M_i k_i; neighboring blocks share their
boundary sites. The theorem permits signed continuous functions of the
internal links and uses alternating reflected placements. It also bounds
the simultaneous occurrence of Borel events measurable in the internal
links of any prescribed set of blocks by the fully disseminated event.
Both open and closed continuous thresholds are included. These are the
continuous-function case of Eq. (5.34) and the measurable event estimate
(5.35) in [Biskup, Theorem 5.8](https://arxiv.org/abs/math-ph/0610025) on
native Wilson configurations.
The proof uses the existing dihedral theorem and Osterwalder–Seiler site
reflection. The earlier width-one site-slab entry point uses the same
width-general proof and the microscopic plaquette theorem uses the shared
four-axis product argument; the link-reflection and microscopic plaquette callers
remain available. At width one the closed site blocks still share their
transverse faces, so the distinct microscopic slice labels instead use the
link-reflection route. No pressure asymptotic or continuum limit is needed.

[`FourAxisPlaquetteChessboard.lean`](FourAxisPlaquetteChessboard.lean) iterates
those one-axis site-hyperplane and link-hyperplane chessboard bounds across all
four Euclidean axes via the shared `S₄` coordinate-permutation transport in
[`LinkReflectionAction.lean`](LinkReflectionAction.lean) (using
`re_trace_sun_inv` on reversed plaquettes). For `1 ≤ N`, `0 ≤ β`, and a fixed
plaquette plane `(μ, ν)` (`μ < ν`) on a periodic torus `L` whose side lengths are
all even (`∀ α, Even (L α)`) with length at least `4` on the two axes
perpendicular to `(μ, ν)` (`∀ ρ, ρ ≠ μ → ρ ≠ ν → 4 ≤ L ρ`), two perpendicular
spatial-slice reflections and two in-plane temporal-slab reflections yield the
full `|Site4D L|`-power oriented plaquette exponential-moment and `wilsonMeasure`
large-field tail bounds. Under the stronger hypothesis that all four side lengths
are even and at least `4` (`∀ α, Even (L α)` and `∀ α, 4 ≤ L α`), partitioning an
arbitrary multi-orientation plaquette contour `P` across all six coordinate
planes by pigeonhole (`6 * k ≤ P.card + 5`) gives the `|Site4D L|`-power contour
bound with exponent `k`. Combining these `|Site4D L|`-power bounds with
`su2_partitionFunction_ge_of_defectBall` from
[`SU2GeodesicMidpointMeasure.lean`](SU2GeodesicMidpointMeasure.lean) cancels the
`|Site4D L|` power algebraically (`3 |Site4D L| + 1 ≤ 4 |Site4D L|` and
`(16 / (3 π)) √(1 - r²) r³ ≤ 1`) to derive volume-independent quantitative
finite-volume `SU(2)` Peierls tail bounds for `0 ≤ β` and `0 < r < 1`: for
fixed-orientation plaquette sets and single plaquettes under the perpendicular
extent condition `4 ≤ L ρ` (`ρ ≠ μ, ν`), and for arbitrary multi-orientation
plaquette contours `P` under `∀ α, 4 ≤ L α`. No multiscale renormalization,
cluster expansion, or continuum-limit bound is claimed.

## Euclidean unit-ball SU(2) Haar integration and quantitative Wilson bounds

[`SU2GeodesicMidpointMeasure.lean`](SU2GeodesicMidpointMeasure.lean) parametrizes
the non-antipodal bulk of `SU(2)` over the open Euclidean unit three-ball
`Metric.ball 0 1` via `su2OfUnitBall u = √(1 - ‖u‖²) I₂ + i (u · σ)` so that the
closed-form balancing map `su2GeodesicMidpoint` from
[`BalancedTubeBlockSpin.lean`](BalancedTubeBlockSpin.lean) satisfies
`su2GeodesicMidpoint ((su2OfUnitBall u) ^ 2) = su2OfUnitBall u` and
`1 - Re Tr ((su2OfUnitBall u) ^ 2) / 2 = 2 ‖u‖²`. Pushing forward the weighted
Lebesgue probability measure `su2UnitBallMeasure` (`(4 / π²) √(1 - ‖u‖²) du` on
`Metric.ball 0 1`) under `u ↦ (su2OfUnitBall u) ^ 2` recovers `sunHaar 2`
(reducing single-variable Banach-valued `SU(2)` Haar integrals to `Metric.ball 0 1`;
Weyl, *The Classical Groups*, Ch. VII; Simon, *Representations of Finite and
Compact Groups*, §IX.1; Creutz, *Quarks, Gluons and Lattices*, Ch. 8,
Eqs. (8.26)–(8.27)), and pushing forward its finite product measure across
`TransverseCoarseLink L μ₀ M` recovers `transverseDetailHaar 2 L μ₀ M`, expressing
`periodicAxisCoarseWeight su2GeodesicMidpoint μ₀ M β V` directly as a product
unit-three-ball integral over `reconstructPeriodicAxisUnitBallCfg μ₀ M V u`.
Integrating over concentric Euclidean balls yields explicit two-sided
geodesic-ball `SU(2)` Haar volume bounds (asymptotically sharp as `r → 0`)
`(16 / (3 π)) √(1 - r²) r³ ≤ (sunHaar 2).real {Ξ | 1 - Re Tr Ξ / 2 ≤ 2 r²} ≤ (16 / (3 π)) r³`
for `0 ≤ r ≤ 1`. Combining the lower bound with maximal-tree gauge fixing from
[`TreeGaugeFixing.lean`](TreeGaugeFixing.lean) (`3 |Λ| + 1` independent chord
links) and four-link unitary Frobenius telescoping from
[`Unitary.lean`](../../LinearAlgebra/Unitary.lean) yields an explicit
nonnegative lower bound on `partitionFunction 2 L β` for `0 ≤ β` and
`0 ≤ r ≤ 1` (strictly positive for `0 < r < 1`), discharging
`(partitionFunction 2 L β)⁻¹` for `0 < r < 1` in the multi-slab chessboard
Peierls tail bound of [`WilsonChessboard.lean`](WilsonChessboard.lean). These
are finite-volume `SU(2)` measure, partition-function, and large-field estimates
rather than multiscale renormalization or continuum-limit bounds.

## Fundamental `SU(N)` Schur–Weingarten moments and periodic transfer spectrum

[`SUNSchurWeingarten.lean`](SUNSchurWeingarten.lean) consolidates the
determinant-one `𝔰𝔲(N)` exponential map `sunExp` from the four-dimensional
plaquette-correlation package, connects the canonical `SU(N)` fundamental
representation `CompactGraph.sunUnitaryInclusion N` (shared in
[`SUNHaar.lean`](SUNHaar.lean) with [`WilsonSpinNetworks.lean`](WilsonSpinNetworks.lean)
and [`WilsonIrreducibleSpinBasis.lean`](WilsonIrreducibleSpinBasis.lean)) to
[`CompactGraphFourier.lean`](CompactGraphFourier.lean) via algebraic
irreducibility (`instIsIrreducibleSUNFundamental`) and the bundled
`sunFundamentalIrrepModel : CompactGraph.IrrepModel (SUN N)`, and generalizes
the `SU(3)` cyclic center embedding (`ZMod.stdAddChar k • 1`) and fundamental
Haar moment identities of the `SU(3)` Griffiths package to arbitrary `N`. From
`CompactGraph.averagedMatrix_eq_trace_smul` and `CompactGraph.schurCoefficients_self`
it derives traceless adjoint Haar annihilation and entrywise fundamental
orthogonality `∫ g_{ij} conj(g_{kl}) dμ = δ_{ik} δ_{jl} / N` (Creutz,
*J. Math. Phys.* 19, 1978, Eqs. (22)–(23), p. 2045), together with complex
linear trace and entry vanishing for `N ≥ 2` via `ZMod.stdAddChar`, single-link
trace pairing, sewing, and splitting derived by trace contraction from
Eqs. (22)–(23), and unit `L²` norm of right translates of the fundamental
character.

[`WilsonPeriodicTransferSpectrum.lean`](WilsonPeriodicTransferSpectrum.lean)
combines [`WilsonPeriodicPartition.lean`](WilsonPeriodicPartition.lean) and the
`S₄` axis-permutation transport `partitionFunction_spacetimePerm` in
[`LinkReflectionAction.lean`](LinkReflectionAction.lean) with the compact
positive operator eigenbasis theorem in
[`CompactPositiveEigenbasis.lean`](../../OperatorTheory/OsterwalderSchrader/CompactPositiveEigenbasis.lean)
to expand `Z_N(Fin.cons T S; β)` (`T ≥ 1`, `β ≥ 0`) as a convergent series
`∑' j, (λ j) ^ T` of real nonnegative eigenvalues of
`spatialPhysicalWilsonTransfer β` on `gaugeFixed` (Lüscher, Les Houches 1988,
Section 2.1, p. 459, Eq. (2.13)). From this nonnegative spectral series it
derives periodic axis-doubling submultiplicativity
`Z_N(L[μ := 2 b]; β) ≤ Z_N(L[μ := b]; β)^2` and finite-volume pressure
monotonicity under doubling any periodic axis via `∑ c_j² ≤ (∑ c_j)²`
(`Finset.sum_sq_le_sq_sum_of_nonneg`). No volume-uniform or continuum
spectral-gap statement is claimed.

## Rational intervals for the SU(2) Wilson character expansion

Import [`SU2WilsonBessel.lean`](SU2WilsonBessel.lean) for the theorem
`SU2WilsonBessel.wilsonNormalizedCoeff_mem_rationalInterval`. It encloses the
actual normalized Haar coefficient when the coupling is any real number in a
nonnegative rational interval. Use `wilsonNormalizedCoeff_mem_checkedInterval`
to widen the computed endpoints to convenient rationals using exact arithmetic.

For spin `m/2` the character is `Uₘ(Re Tr(g)/2)`, with the second-kind
Chebyshev polynomial `Uₘ`. The class-integration formula reuses `sunHaar 2`
and its unit-ball pushforward. The kernel is the one-plaquette factor
`exp(-β (1 - Re Tr(g)/2))`; its product is the existing `boltzmannWeight`.
After dividing the Haar pairing by `m+1` and the trivial pairing, the coefficient
is `I_{m+1}(β)/I₁(β)` for `β > 0`. It is positive, strictly decreasing in
`m`, and strictly increasing in positive `β` for `m > 0`; spin zero is
identically 1. At `β = 0`, the actual normalized Haar coefficient is 1 for
spin zero and 0 otherwise; no use is made of the quotient `0/0`.
The character-angle identity and the conventions `χ₀ = 1` and
`χ₁ = Re Tr` are public. This coefficient-only import proves the Haar
pairing formulas; use [`CharacterExpansion.lean`](SU2WilsonBessel/CharacterExpansion.lean)
for convergence of the full series. Neither import identifies the Weyl
polynomials with abstract representation traces.

The brackets start at `[0,1]` for each adjacent ratio `I_{n+1}/I_n`.
One substitution `t ↦ x/(2(n+1)+xt)` exchanges the endpoints;
the new upper endpoint may be clamped at one. Each substitution multiplies
the error bound by `(x/(2(n+1)))²` at that order. Product enclosure
errors add because every factor is in `[0,1]`. At depth ten and
`0 ≤ x ≤ 4`, the spin-`m/2` bracket width at a point is at most
`m · 16/24312605625`, with no floating-point error assumption.
For an uncertain coupling in `[x,y] ⊆ [0,4]`, the total interval width
is at most `m · ((y-x)/4 + 32/24312605625)`; the variation term is
different from, and in addition to, the two endpoint evaluation errors.
The [exact arithmetic examples](SU2WilsonBessel/Examples.lean) give,
at `β = 2.4`, the bounds `[0.4935127840,0.4935127841]`,
`[0.1774786932,0.1774786933]`, and `[0.0114251897,0.0114251898]`
for spins `1/2, 1, 2` respectively. Other regressions cover an input range
including zero, uncertain input `[2.399,2.401]`, and spin six at depth eighteen
with a width of `10^-22` at `β = 2.4`. The closed rational comparisons
are checked by kernel reduction.

References: Billò–Caselle–D’Adda–Panzeri,
[Eqs. (12), (14), (19)](https://arxiv.org/abs/hep-lat/9601020);
the DLMF [cosine integral](https://dlmf.nist.gov/10.32.E3),
[recurrence](https://dlmf.nist.gov/10.29.E1), and
[adjacent continued fraction](https://dlmf.nist.gov/10.33.E1); J. Segura,
[Bounds for ratios of modified Bessel functions and associated Turán-type inequalities](https://www.sciencedirect.com/science/article/pii/S0022247X10007742),
*J. Math. Anal. Appl.* **374** (2011), 516–528.
This supplies finite Wilson coefficient estimates, not a mass gap or a
continuum-limit argument.

## Certified SU(2) Wilson character synthesis and spin cutoff

[`SU2WilsonBessel/CharacterExpansion.lean`](SU2WilsonBessel/CharacterExpansion.lean)
proves the normalized form of the full Wilson plaquette character expansion
in [Billò–Caselle–D’Adda–Panzeri, Eq. (19)](https://arxiv.org/abs/hep-lat/9601020)
for `0 ≤ β`: `m = 2j` and the common Wilson scalar has been canceled. The public theorem
`hasSum_wilsonNormalizedCharacterExpansion_uniform` gives convergence in the
continuous-function norm on the actual group, so bounded linear functionals
can be applied term by term. The existing normalized Haar class law gives exact character orthogonality.
The Chebyshev recurrence spans all real polynomials, and Weierstrass approximation
then shows that the Haar pairings determine the continuous kernel on the
actual group. For `0 ≤ β`, the factorial coefficient estimate and
`|χₘ| ≤ m+1` give the summable majorant `(m+1)(β/2)^m/m!` for each
normalized expansion term. For `0 ≤ β` and `2β ≤ N+1`, the error from
retaining the sectors `m < N` is at most
`2(N+1)(β/2)^N/N!`, uniformly in the holonomy.

Import [`SU2WilsonBessel/Truncation.lean`](SU2WilsonBessel/Truncation.lean)
and call `wilsonRationalCharacterTruncation_error` for a finite approximation
with rational coefficients and an exact rational error budget. For
`0 ≤ x ≤ β ≤ y` with rational input endpoints `x,y`, choose the cutoff
`N` so that `2y ≤ N+1`. The error budget sums the spin tail and the
weighted half-widths of the retained coefficient brackets. The latter
include variation of the coupling across that interval. The budget does not
account for uncertainty in the holonomy or floating-point rounding. At
`β = 2.4`, using the first sixteen spin sectors and depth twelve, the actual
normalized Wilson factor is uniformly within `31/10^12` of this
approximation, as proved by `wilsonRationalCharacterTruncation_twoPointFour`.
When only `β ∈ [2.399,2.401]` is known, the corresponding interval certificate
uses twelve sectors and depth ten with uniform error at most `3/1000`
(`wilsonRationalCharacterTruncation_uncertainCoupling`). The closed budget
comparisons are checked by kernel reduction.

This is the one-plaquette character series, not the separate physical
transfer-eigenvalue series or a continuum mass-gap assertion. It uses the
canonical SU(2) Haar/Wilson data and the Weyl character polynomials.
[UnitaryDual](SU2WilsonBessel/UnitaryDual.lean) identifies those polynomials
with the characters of all genuine continuous irreducible unitary classes,
without repetition: spin `m/2` has dimension `m+1`. The relative coefficient
of each actual representation is the modified Bessel ratio above.
[SurfaceAmplitude](SU2WilsonBessel/SurfaceAmplitude.lean) applies this
identification to a one-face Wilson lattice surface: for any genus and fixed
boundary holonomy, the normalized amplitude is the sum of the Bessel-weighted
spin characters with one inverse dimension squared per handle. This uses
the full product Haar measure on the handle variables; it does not identify
a continuum heat-kernel measure.

### Exact spin-foam partition on the four-dimensional torus

Import [WilsonPartition](WilsonSpinFoam/WilsonPartition.lean) and use
`WilsonSpinFoam.wilson_spin_foam_duality` for the unnormalized native
`partitionFunction 2 L β`, at any positive coupling and any nonzero side
lengths. Its absolutely convergent series runs over all actual SU(2) spin
labels on the plaquettes. Each summand is a product of explicit modified
Bessel weights and a finite contraction of orthogonal link projectors.
These project onto the invariants of the oriented incident tensors;
coincident links on a thin torus remain separate tensor factors. No
plaquette-independence assumption, continuum limit or mass-gap claim is made.
The underlying [contraction](WilsonSpinFoam/PlaquetteContraction.lean)
works on arbitrary finite quadrangle data for second-countable compact groups with normalized
two-sided Haar measure. The classical source is
[Oeckl–Pfeiffer, equation (3.8) in the proof of Theorem 3.1](https://arxiv.org/abs/hep-th/0008095).
For the final site-factorized Theorem 3.1, equation (3.12), import
[SiteLocal](WilsonSpinFoam/SiteLocal.lean) and use
`WilsonSpinFoam.SiteLocal.wilson_site_duality`. Each link now carries one
orthonormal intertwiner label. Each site factor contains only a finite sum
over corners at that site. With the native action the unnormalized character
coefficient has an extra factor exp(−β) per plaquette compared to a Wilson
action without the additive constant.

For the normalized expectation of an **arbitrary spin network**, import
[NetworkDuality](WilsonSpinFoam/NetworkDuality.lean).
`WilsonSpinFoam.Network.wilson_network_site_duality` implements
[Oeckl–Pfeiffer, Theorem 3.3, equations (3.17)–(3.19)](https://arxiv.org/abs/hep-th/0008095).
The inserted link representation is tensored into the incidence representation
*before* taking its invariant subspace. Each external site intertwiner is
contracted with only the magnetic indices at that site. The outer series
converges absolutely after the finite intertwiner contractions. The native
orthonormal spin network differs from the source's unscaled observable by
the product of square roots of its link-representation dimensions; see
`Network.spinTensorObservable_eq`.

### Wilson boundary Schwinger sampling

[`BoundarySchwingerSample.lean`](BoundarySchwingerSample.lean) and
[`BoundarySchwingerFamily.lean`](BoundarySchwingerFamily.lean) sample the existing
time-zero field algebra with genuine Schwartz tests. They give an exact
reflected integral and finite positive-time-window approximation; the
[Wilson comparison](../../../Results/YangMills4DPlaquetteCorrelationLength/InfiniteTransfer/BoundarySchwingerScaling.md)
uses the original thermodynamic Wilson law.

### Wilson gradient flow

[`WilsonGradient/`](WilsonGradient/README.md) constructs the genuine finite
Wilson gradient of the existing action, its complete gauge-covariant link
flow, and the weighted site-reflecting half flow on the even torus. The
same Wilson expectation supplies reflection positivity of the resulting
positive-half observables. The volume-independent weighted plaquette
energy bound gives a Gaussian buffered transport estimate for this flow.

### Straight Wilson blocking and projective gauge laws

[`WilsonBlockSpin/`](WilsonBlockSpin/README.md) gives the explicit lattice
Stokes formula, exact Haar transport, and the
Ashtekar–Lewandowski projective probability theorem for the straight
holonomy maps. Actual periodic Wilson laws at any sequence of couplings
have gauge-invariant cluster laws on compatible lattice holonomies.
The full Borel rectangular chessboard/contour inequality is preserved
under straight blocking at every depth by exact aligned reflection and
closed fine-block support.

### Small-field logarithmic means and Wilson contours

[`SmallField/LogMean/`](SmallField/LogMean/README.md) gives the
intrinsic local Federbush mean on the actual SU(N) group, with an explicit
trace-zero chart, cubic log-linear error, chart independence, and
two-sided equivariance. The native Wilson rectangular Stokes word gives
the small-curvature condition for its averaged contours and proves
covariance under the existing site gauge transformation.

### Oriented surface holonomy

[`SurfaceHolonomy.lean`](SurfaceHolonomy.lean) gives the compact-group Frobenius
surface-word formula for every genus. The holonomy is the ordered product
of commutators of independent pairs of Haar edges. For an irreducible unitary
representation of dimension `d`, averaging its matrix at the holonomy times
a fixed boundary element multiplies its boundary matrix by `d^(-2g)`.
`SurfaceHolonomy.frobenius_surface_integral` integrates any absolutely
summable normalized-character expansion directly over all Haar handles.
This is an exact group integration identity, not a claim about a continuum limit.

## Twisted partition functions and static fundamental charges

[CenterFlux](CenterFlux/README.md) relates the odd electric-flux sector of the
periodic SU(2) Wilson measure to two winding Polyakov lines, using genuine
center twists and reflection positivity. The finite-volume criterion does not
estimate the vortex free energy or imply an unconditional continuum mass gap.

### Static charges and contractible Wilson loops

[The static-charge comparison](StaticCharge/README.md) relates the actual two winding traces of the electric-sector criterion to single rectangular Wilson traces at every temporal size up to half the winding period.

### Strong-coupling center electric flux

[The vortex condensation package](Vortex/README.md) bounds the actual
four-dimensional periodic SU(2) Wilson odd electric sector exponentially in
normal area, with an explicit strong-coupling strip and transverse prefactor.
It also gives a macroscopic area bound for single contractible rectangles
using the static-charge comparison. No weak-coupling result is assumed or claimed.

### Ginibre center-vortex domination

[The all-coupling comparison package](Ginibre/README.md) uses the finite
two-replica signed-coupling inequality and the actual SU(2) center-link
changes of variables to bound the physical vortex free energy by its
ferromagnetic Z2 gauge counterpart. It includes arbitrary real adjoint
coupling and directly uses the existing center-vortex observables.
The same finite comparison also dominates all normalized Wilson link-word
expectations by their Z2 counterparts.

### Exact Z2 Wegner duality

[The all-sector Wegner package](Wegner/README.md) proves the exact finite-volume
Fourier relation for all 64 magnetic flux sectors of the existing Z2
center-comparison model on the periodic four-dimensional lattice. The proof
uses the physical link-to-plaquette incidence, exact cubical cohomology,
complementary-cell translation, and finite character orthogonality. It
includes the full scalar normalization and all positive periods, including
period one. It is not a non-Abelian SU(2) duality or continuum mass-gap claim.

## Wilson single-link conditional heat bath

[SU2WilsonHeatBath/](SU2WilsonHeatBath/README.md) proves the genuine
general-rank matrix-staple conditional probability, with the explicit
measurable SU(2) Creutz polar decomposition, actual axial-coordinate
measure, Bessel normalization, and full independent uniform-sphere
and axial sampling law. It uses the existing Wilson and block
heat-bath probability measures.
