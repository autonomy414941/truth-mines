# TruthMines Core Foundations

Shared Mathlib+ mathematical and pure-kernel verification layer for Truth Mines. Import from `TruthMines/Core/` before re-proving reusable theorems or writing new certificate checkers.

This file is a compact domain and depth-2 index. Detailed symbol tables for multi-file subtrees live in each subtree's `README.md` (notably [NumberTheory/README.md](NumberTheory/README.md)). Foundation PR criteria live in [AGENTS.md](../../AGENTS.md) and [REVIEW.md](../../REVIEW.md); long-term structure goals live in [ARCHITECTURE.md](../../ARCHITECTURE.md).

## Conventions

* **Subject layout**: Place shared modules in one of the approved subject directories enforced in `tools/check_submission.py` (the 24 Mathlib mathematical top-level domains plus 6 Truth Mines extensions: `Automata`, `Complexity`, `Distributed`, `GameTheory`, `OperatorTheory`, `Verification`).
* **Existing home wins**: When a concept already has a `TruthMines/Core/` subtree, extend it in place rather than starting a parallel copy in another subject directory; relocate only via a Consolidation PR moving the whole subtree.
* **No root-level modules**: Do not add `.lean` files directly under `TruthMines/Core/`.
* **Lean 4.35 `module` isolation**: Begin with `module`, use narrow `public import`s (never `import Mathlib`), and export via `@[expose] public section`.
* **Dependency direction**: Never import problem-specific packages outside `TruthMines/Core/`.
* **No compatibility shims**: Migrate callers directly instead of keeping re-export shims. The existing frozen hypercube headline vocabulary and KroneckerSDP claim wrappers are documented in [Hypercube/README.md](Combinatorics/Hypercube/README.md); proof consumers use Core directly.
* **Licensing**: MIT unless marked `Apache-2.0` or `mixed`; see [LICENSE](../../LICENSE), [NOTICE](NOTICE), and [LICENSE-APACHE](LICENSE-APACHE).

---

## Domain Index

### Algebra

* **Tensor / polynomial rank & strength**: [SliceRank](Algebra/SliceRank.lean), [PartitionRank](Algebra/PartitionRank.lean), [TensorStrength](Algebra/TensorStrength.lean), [PolynomialStrength](Algebra/PolynomialStrength.lean)
* **Power sums & finite differences**: [IdealPte](Algebra/IdealPte.lean) (Vieta–Newton), [MixedDifferences](Algebra/MixedDifferences.lean)
* **Commutative / formal algebra**: [ArtinianMinorEngine](Algebra/ArtinianMinorEngine/README.md) (Fröberg series, graded Hilbert spaces, Macaulay/Koszul maps and projected minors), [Polynomial/](Algebra/Polynomial) *(mixed)* (matroid circuits, [univariate Wronskians](Algebra/Polynomial/Wronskian.lean), determinant jets), [PowerSeries/](Algebra/PowerSeries) *(Apache-2.0)* (matrix ODE IVPs)

### Analysis

* [FluidKinetic/](Analysis/FluidKinetic/README.md) — Boltzmann collision operator, Maxwellians, $H$-theorem, velocity averaging
* [Grothendieck/](Analysis/Grothendieck/README.md) — real Grothendieck inequality, Sheppard's hyperplane correlation law, Krivine's upper bound $\pi/(2\log(1+\sqrt{2}))$
* [HyperbolicPDE/](Analysis/HyperbolicPDE/README.md) — scalar wave energy, finite propagation, variational/rough Cauchy well-posedness, quasilinear waves
* **Special functions & radial kernels**: [BesselKernels](Analysis/BesselKernels.lean) ($J_n, \Omega_4$), [BesselEnvelopes](Analysis/BesselEnvelopes.lean) (WKB / Pohlke decay), [HarmonicTensors](Analysis/HarmonicTensors.lean) (Gegenbauer PSD features), [BetaIntegral](Analysis/BetaIntegral.lean), [RadialDecay](Analysis/RadialDecay.lean), [CompactTests](Analysis/CompactTests.lean) (directional IBP)
* [FiniteDimensionalIsometry/](Analysis/FiniteDimensionalIsometry/README.md) — dimension-controlled invariant forms, Euclidean models, isometry averaging, and rank bounds
* [MatrixSmoothness/](Analysis/MatrixSmoothness/README.md) — componentwise determinants and nonsingular inverse entries, in normed and manifold charts
* **Local vanishing and Taylor estimates**: [VanishingOrder](Analysis/VanishingOrder.lean) (native Big-O powers, radial and Euler bounds), [FlatTaylor](Analysis/FlatTaylor.lean) (zero jets and quantitative Taylor estimates)
* **Optimal transport & inequalities**: [TransportDual](Analysis/TransportDual.lean), [TransportGauge](Analysis/TransportGauge.lean), [TransportPlans](Analysis/TransportPlans.lean), [ReverseMinkowski](Analysis/ReverseMinkowski.lean), [WeightedVariance](Analysis/WeightedVariance.lean), [ExponentialGap](Analysis/ExponentialGap.lean) *(Apache-2.0)*

### Automata

* **Synchronizing DFAs & reset bounds**: [Basic](Automata/Basic.lean), [PermutationWords/](Automata/PermutationWords/README.md) (permutation subalphabets, subset orbits, and inverse words), [Compression](Automata/Compression.lean) (Pin–Frankl, Szykuła), [LetterCycles/](Automata/LetterCycles/README.md) (closed sets, cycles, rotation, flow), [SubsetReset/](Automata/SubsetReset/README.md) (subset merging time, fiber caps and avoidance), [Pushforward](Automata/Pushforward.lean) (finite semiring-linear pushforward), [MassBalance/](Automata/MassBalance/README.md) (shared slow-set mass balance and reset bound), [Krylov](Automata/Krylov.lean) (variation filtration), [MergeGraph](Automata/MergeGraph.lean) (Hong degree transport), [ReachablePairs/](Automata/ReachablePairs/README.md) (reachable merge-pair counts, closure and packing upper bounds)

### Combinatorics

* **Graphs & coloring**: [BipartiteListColoring](Combinatorics/BipartiteListColoring.lean) (König, Gale–Shapley, Galvin), [GraphDegeneracy](Combinatorics/GraphDegeneracy.lean), [WellCoveredGraphs](Combinatorics/WellCoveredGraphs.lean), [StrongProductCapacity](Combinatorics/StrongProductCapacity.lean) (Shannon capacity)
* **Hypercubes**: [Hypercube/](Combinatorics/Hypercube/) (native graphs and oriented subcubes, graph masks and automorphisms, exact incidence and Gram averaging).
* **Five-cycle kernels**: [Pentagon](Combinatorics/Pentagon.lean) (native five-cycle coordinates), [PentagonKernel](Combinatorics/PentagonKernel.lean) (positive and signed matrix bounds).
* **Extremal, hypergraphs & complexes**: [AhlswedeKatona](Combinatorics/AhlswedeKatona.lean), [ChvatalHanson](Combinatorics/ChvatalHanson.lean), [OrderStatisticTuran](Combinatorics/OrderStatisticTuran.lean), [SimplicialComplex](Combinatorics/SimplicialComplex.lean) (Frohmader constructibility), [StanleyDecomposition](Combinatorics/StanleyDecomposition.lean)
* **Set families**: [CancellativeFamily](Combinatorics/CancellativeFamily.lean) (one-sided cancellation and coordinate slices), [ExtremalSetFamily](Combinatorics/ExtremalSetFamily.lean) (extremal sections, coordinate extensions and directional VC-dimension decrement).
* **Concentration, shattering & binomials**: [LovaszLocalLemma](Combinatorics/LovaszLocalLemma.lean), [Talagrand](Combinatorics/Talagrand.lean), [AntipodalShattering](Combinatorics/AntipodalShattering.lean) (Cover VC bound), [BinomialMode](Combinatorics/BinomialMode.lean), [CentralBinomialBound](Combinatorics/CentralBinomialBound.lean)
* **Words, Ramsey & packing**: [Words/](Combinatorics/Words) (Rauzy markings, subword complexity), [VanDerWaerden/](Combinatorics/VanDerWaerden) (cyclic bit-windows, Hales–Jewett), [DifferencePacking](Combinatorics/DifferencePacking.lean) (DTS / OOC bitmask verifier), [FiniteRelationPacking](Combinatorics/FiniteRelationPacking.lean) (cross-packing bound and representative covers)

### Complexity

* [ACC/](Complexity/ACC/README.md) — $\mathrm{AC}^0[m]$ circuits and Razborov–Smolensky lower bound for majority
* [ArithmeticCircuit/](Complexity/ArithmeticCircuit/README.md) — arithmetic DAGs, Brent / Ladner–Fischer parallel evaluation, Wallace multiplication
* [FiniteStackTM2/](Complexity/FiniteStackTM2/README.md) — composable polynomial-time `FinTM2` simulation on Mathlib's `TM2`
* [Sparsification/](Complexity/Sparsification/README.md) — Impagliazzo–Paturi–Zane finite-family and CNF sparsification
* [SwitchingLemma/](Complexity/SwitchingLemma/README.md) — Håstad's switching lemma and $\mathrm{PARITY} \notin \mathrm{AC}^0$

### Distributed

* **Consensus & wait-free protocols**: [LinearizableObjects](Distributed/LinearizableObjects.lean) (`DLSA`), [SharedMemory](Distributed/SharedMemory.lean), [WaitFreeSystems](Distributed/WaitFreeSystems.lean) (Kőnig depth bounds, split configs)

### FieldTheory

* [RealClosed/](FieldTheory/RealClosed/README.md) — Artin–Schreier finite algebraic closure characterization, Brauer group $\operatorname{Br}(K) \cong \mathbb{Z}/2\mathbb{Z}$, real closure existence for arbitrary ordered fields, algebraic IVT/Rolle/MVT, and Cohen–Hörmander / Tarski–Seidenberg quantifier elimination
* **Extensions**: [InseparableGeneration](FieldTheory/InseparableGeneration.lean) (Kummer $p$-th root towers), [LinearDisjointOver](FieldTheory/LinearDisjointOver.lean) *(Apache-2.0)*

### GameTheory

* [AdditiveEFX/](GameTheory/AdditiveEFX/README.md) — additive fair division, strong $\mathrm{EFX}_0$ / `IsEFXPos`, base-3 non-degenerate perturbation, `remVal` calculus, and complete 3-agent $\mathrm{EFX}_0$ existence over $\mathbb{R}$ and $\mathbb{Z}$
* [ShapleyNetworkDesign](GameTheory/ShapleyNetworkDesign.lean) — Rosenthal potential and $H_n$ price of stability

### Geometry

* [EtaleMotives/](Geometry/EtaleMotives/README.md) — Kummer exactness and field étale cohomology, finite étale Galois equivalence over arbitrary fields, native étale sites and jointly surjective covers, the full abelian Galois-module stalk equivalence and degree-zero invariants, functorial pro-étale adic cohomology and geometric Galois actions, native discrete/adic coefficient sheaf comparisons and localization, genuine geometric Tate sheaves and cyclotomic cohomology comparison, integral pro-étale Kummer exactness and geometric Galois-invariant connecting classes, actual first Chern classes additive for the existing sheaf tensor, integral Chow localization over fields, codimension grading on pure-dimensional schemes, integral Chow exterior products with scheme-theoretic multiplicities, and [flat pullback and affine-bundle surjectivity](Geometry/EtaleMotives/README.md#flat-pullback-and-affine-bundles)
* [Hodge/](Geometry/Hodge/README.md) — polarized complex tori, Riemann period relations, Poincaré reducibility, de Rham, Chern–Weil, [geometric first principal parts](Geometry/Hodge/PrincipalParts.lean), the [normalized geometric Atiyah powers under HKR](Geometry/Hodge/HKR/AtiyahPowerProjection.lean), the [scheme Hochschild character of a bundle](Geometry/Hodge/HKR/SchemeAtiyahCharacter.lean), and the [full geometric HKR–Atiyah exponential for unbounded coefficients](Geometry/Hodge/HKR/DerivedAtiyahExponential.lean)
* [Lorentzian/](Geometry/Lorentzian/README.md) — Lorentzian metrics, Levi-Civita, Riemann/Ricci/Bianchi, Killing, Bel–Robinson, Ernst reduction
* **Spherical harmonic & periodic geometry**: [SphericalRotationalAverage](Geometry/SphericalRotationalAverage.lean) (`sphericalOmega`), [SphericalBesselProfiles](Geometry/SphericalBesselProfiles.lean), [TorusSpectralDual](Geometry/TorusSpectralDual.lean) (Parseval, planar hypermetric cuts), [EuclideanPeriodization](Geometry/EuclideanPeriodization.lean)
* [UnitCircleDistance](Geometry/UnitCircleDistance.lean) — native unit additive-circle norm in real coordinates, nearest-integer and fractional-part normal forms, interval separation and half-period identities
* **Convex / discrete geometry & rotations**: [Jung](Geometry/Jung.lean), [RadoBallCovering](Geometry/RadoBallCovering.lean), [TolerantPartition](Geometry/TolerantPartition.lean) (Tverberg), [QuaternionRotation](Geometry/QuaternionRotation.lean) ($\mathrm{SO}(3)$, $B^4$ cap)
* *Cross-domain*: normed-space packing / $\varepsilon$-nets live in [NumberTheory/Transcendence/Packing.lean](NumberTheory/Transcendence/Packing.lean) *(Apache-2.0)*.

### GroupTheory

* **Finite abelian groups, characters & group rings**: [AbelianCharacterFourier](GroupTheory/AbelianCharacterFourier.lean) (circulant dets, Dedekind–Frobenius), [FiniteAbelianTwoTorsion](GroupTheory/FiniteAbelianTwoTorsion.lean), [GroupRingFrobenius](GroupTheory/GroupRingFrobenius.lean)

### InformationTheory

* [Quantum/](InformationTheory/Quantum/README.md) — density operators, partial trace, Choi–Kraus–Stinespring CPTP, Lieb concavity, SSA, Holevo, and PPT separability / positive-map decomposability (`Separability/`: Peres–Horodecki–Størmer $2 \otimes 2$, Woronowicz $2 \otimes 3$ / $3 \otimes 2$, Yang–Leung–Tang $3 \otimes 3$)
* **Entropy & channels**: [FiniteEntropy](InformationTheory/FiniteEntropy.lean), [FiniteConditional](InformationTheory/FiniteConditional.lean) (posterior, conditional expectations, conditional bit entropy), [BinaryEntropy](InformationTheory/BinaryEntropy.lean) (Pinsker), [SubsetEntropy](InformationTheory/SubsetEntropy.lean), [BinaryAdder](InformationTheory/BinaryAdder.lean), [BinaryMultiplyingChannel](InformationTheory/BinaryMultiplyingChannel.lean), [exact and promised exchanges](InformationTheory/BinaryMultiplyingChannel/Exact.lean), [DyadicLog](InformationTheory/DyadicLog.lean) (pure-kernel $\exp/\log$)
* **Packing, subset sums & averages**: [ExponentialPacking](InformationTheory/ExponentialPacking.lean), [SubsetSumFourier](InformationTheory/SubsetSumFourier.lean), [SubsetSumPacking](InformationTheory/SubsetSumPacking.lean), [UniformExpectation](InformationTheory/UniformExpectation.lean) (Mathlib `Finset.expect`; the existing real `avg` spelling is scoped notation, with `Fintype.expect_eq_sum_div_card` providing the explicit sum/division formula), [UniformAverage](InformationTheory/UniformAverage.lean) (Chernoff typicality)

### LinearAlgebra

* [OptimalDesign](LinearAlgebra/OptimalDesign.lean) — finite weighted test design with a cost budget.
* [TensorPower](LinearAlgebra/Matrix/TensorPower.lean) — finite repeated-factor matrix tensor powers in product coordinates. This MIT module independently generalizes the repeated-product, scalar, and identity proofs originally in `Results/FractionalSpectrum/{Matrices,Regular}.lean` at `bf0ac8054`; the marked Transcendence tensor module retains its attribution and uses the shared construction via definitional equality.
* [PSDProducts](LinearAlgebra/Matrix/PSDProducts.lean) — two-sided Schur-product bounds, repeated Kronecker factors, weighted quadratic-form comparisons and constant-row-sum bounds.
* **Matrix groups & determinants** *(Apache-2.0)*: [GeneralLinear/](LinearAlgebra/GeneralLinear) ($\mathrm{GL}_n$, Bruhat, unipotent), [Unitriangular/](LinearAlgebra/Unitriangular), [Determinant/](LinearAlgebra/Determinant) (cyclic, Jacobi), [Matrix/](LinearAlgebra/Matrix) (2D Cayley–Hamilton), [CoordinateEchelon](LinearAlgebra/CoordinateEchelon.lean), [GreedyBasis](LinearAlgebra/GreedyBasis.lean)
* **Cyclic polynomial modules & rational conjugacy**: [CyclicModules](LinearAlgebra/Matrix/CyclicModules.lean) (ordered monic cyclic factors from the native PID structure theorem, with uniqueness via polynomial-action ranks), [CyclicMatrixForm](LinearAlgebra/Matrix/CyclicMatrixForm.lean) (actual power-basis matrices, field extension reflects conjugacy, fixed conjugacy classes descend, grouped primary-power decomposition), [CentralizerEnd](LinearAlgebra/Matrix/CentralizerEnd.lean) and [PrimaryModules](LinearAlgebra/Matrix/PrimaryModules.lean) (actual commutant and primary residue matrix algebras), [RegularCentralizer](LinearAlgebra/Matrix/RegularCentralizer.lean) (commutativity of the actual regular semisimple centralizer).
* [MonodromyWeightFiltration/](LinearAlgebra/MonodromyWeightFiltration/README.md) — Deligne's monodromy weight filtration theorem (*Weil II*, Prop. 1.6.1 & §§1.6.2–1.6.9): existence/uniqueness, explicit formulas, Lefschetz primitive decomposition, duality and polarized Lefschetz bilinear forms, Jacobson–Morozov and `𝔰𝔩₂` characterization over arbitrary `CharZero` fields, tensor/internal `Hom` compatibility, and sharp characteristic-`2` counterexamples.
* **Operators, permanents & arcs**: [PauliOperators](LinearAlgebra/PauliOperators.lean), [Unitary](LinearAlgebra/Unitary.lean) (Hilbert–Schmidt, holonomy), [Permanent](LinearAlgebra/Permanent.lean), [RegularMatrixDecomposition](LinearAlgebra/RegularMatrixDecomposition.lean), [ArcMatrix](LinearAlgebra/ArcMatrix.lean) (projective Vandermonde)

### MeasureTheory

* [GaugeTheory/](MeasureTheory/GaugeTheory/README.md) — $\mathrm{SU}(N)$ Haar, compact-group harmonic analysis, 4D Wilson LGT, block and explicit single-link heat-bath, spin dual, Wilson flow, Dobrushin
* **Integration**: [CompactKernelDerivative](MeasureTheory/CompactKernelDerivative.lean) *(Apache-2.0; extracted from existing sphere-moment library)* — compact parameter differentiation with integrable signed weights.
* **Haar quotients, densities & weak limits**: [FactorizationHaar](MeasureTheory/FactorizationHaar.lean), [HaarAverage](MeasureTheory/HaarAverage.lean), [HaarAutomorphism](MeasureTheory/HaarAutomorphism.lean) (involutive group automorphisms preserve Haar), [InverseCoset](MeasureTheory/InverseCoset.lean), [DiscreteQuotient](MeasureTheory/DiscreteQuotient.lean) (exact Borel domains and counting-fiber Weil formula), [OrthogonalHaar](MeasureTheory/OrthogonalHaar.lean), [WeilIntegration](MeasureTheory/WeilIntegration.lean), [GeneralWeilIntegration](MeasureTheory/GeneralWeilIntegration.lean) (closed unimodular-subgroup Weil quotients), [WeilDoubleCoset](MeasureTheory/WeilDoubleCoset.lean) (supported compact-open double-coset masses), [WeilTransport](MeasureTheory/WeilTransport.lean) (exact conjugation and Haar transport), [WithDensityMap](MeasureTheory/WithDensityMap.lean), [WeakLimit](MeasureTheory/WeakLimit.lean) *(Apache-2.0)*

### NumberTheory

**Full entry-point maps and per-file tables live in [NumberTheory/README.md](NumberTheory/README.md).**

* [Analytic/](NumberTheory/Analytic/README.md) — large sieve, Brun–Titchmarsh, prime exponential sums, Siegel–Walfisz / Bombieri–Vinogradov / Goldbach
* [Automorphic/](NumberTheory/Automorphic/README.md) — $\mathrm{GL}_n$ Iwasawa/Cartan, Satake parameters and actual twist/contragredient actions, Hecke induction & base change, Whittaker / Rankin–Selberg / Shintani, and [ArchimedeanWeil/](NumberTheory/Automorphic/ArchimedeanWeil/README.md) (archimedean Weil groups, representation classification, local factors, and Tate zeta integrals)
* [EuclideanNumberFields/](NumberTheory/EuclideanNumberFields/README.md) — Motzkin–Samuel filtration, finite-unit classification, multidimensional torus / Wilson large sieve, Harper's criterion, and Weinberger–Lenstra classification (via ERH)
* [EllipticArithmetic/](NumberTheory/EllipticArithmetic/README.md) — Galois descent, Kummer sequence, Mordell–Weil over number fields, formal-group Banach divisibility, local completion Kummer/Sha fidelity, modular curves & Manin symbols
  Includes [number-field BSD comparison](NumberTheory/EllipticArithmetic/BSD/README.md): model invariance, quadratic Sha splitting, and degree-two isogeny height/regulator comparisons.
* [PadicHodge/](NumberTheory/PadicHodge/README.md) — Fontaine's $\theta$, period rings $B_{\mathrm{dR}}^+$ / $B_{\mathrm{dR}}$, cyclotomic action on $t = \log[\varepsilon]$, Ax–Sen–Tate, Galois invariants of $\mathbb{C}_p(n)$ and $B_{\mathrm{dR}}$, $A_{\mathrm{cris}}$ and $B_{\mathrm{cris}}$ with their Frobenius, crystalline fundamental exact sequences, admissible, Hodge–Tate, de Rham, crystalline and semistable representations (including the actual $B_{\mathrm{st}}$ with Frobenius and monodromy and the crystalline zero-monodromy criterion), continuous Galois Hilbert 90, torsion, integral and rational adic Kummer theory, all-degree localization of continuous cohomology for finite free adic lattices, and the native all-degree Milnor exact sequence and Mittag–Leffler comparison
* [Sieve/BetaSieve/](NumberTheory/Sieve/BetaSieve/README.md) (MIT) — Rosser–Iwaniec upper/lower fundamental lemma, native weighted and linear-forms sieves
* **Root modules**: [AdelicPlaceCharges](NumberTheory/AdelicPlaceCharges.lean), [DedekindIdealAndDiscriminantBounds](NumberTheory/DedekindIdealAndDiscriminantBounds.lean), [MinkowskiFractionalIdealAndCovering](NumberTheory/MinkowskiFractionalIdealAndCovering.lean), [ModPow](NumberTheory/ModPow.lean) *(CI smoke)*, [NumberFieldHeightsAndSUnits](NumberTheory/NumberFieldHeightsAndSUnits.lean)
* **Problem-extracted subtrees**: [AbcCounting/](NumberTheory/AbcCounting) *(mixed)*, [Campana/](NumberTheory/Campana), [ContinuedFractions/](NumberTheory/ContinuedFractions/README.md), [MahlerMeasure/](NumberTheory/MahlerMeasure), [PowerFree/](NumberTheory/PowerFree), [SurfaceSieve/](NumberTheory/SurfaceSieve), [TotallyPadic/](NumberTheory/TotallyPadic)
* **Adapted upstream libraries** *(Apache-2.0, see [NumberTheory/README.md](NumberTheory/README.md) & [NOTICE](NOTICE))*: [ABC/](NumberTheory/ABC), [Approximation/](NumberTheory/Approximation), [Arith/](NumberTheory/Arith) *(mixed)*, [ExplicitPrimeBounds/](NumberTheory/ExplicitPrimeBounds), [ExtendedRiemannHypothesis/](NumberTheory/ExtendedRiemannHypothesis), [Sieve/](NumberTheory/Sieve) *(mixed)*, [SingleFold/](NumberTheory/SingleFold), [Transcendence/](NumberTheory/Transcendence) *(mixed)*, [Vojta/](NumberTheory/Vojta)

### OperatorTheory

* [ManyBody/](OperatorTheory/ManyBody/README.md) — Detectability Lemma, Gosset–Mozgunov gap, Kitaev & Kempe–Regev Hamiltonians, Lieb–Robinson
* [OperatorAlgebras/](OperatorTheory/OperatorAlgebras/README.md) — von Neumann bicommutant theorem and discrete group von Neumann algebras $L(\Gamma)$
* [OsterwalderSchrader/](OperatorTheory/OsterwalderSchrader/README.md) — OS Hilbert completion, reflection-positive semigroups, spectral reconstruction, gap/clustering
* **Spectral & shift operators**: [Resolvent](OperatorTheory/Resolvent.lean), [Kreiss](OperatorTheory/Kreiss.lean), [CoupledBlocks/](OperatorTheory/CoupledBlocks) *(Apache-2.0)*

### Probability

* **Gaussian observations**: [GaussianProjection](Probability/GaussianProjection.lean) (linear projection laws, orthogonal independence, and bounded-test regression).

* **Directional statistics**: [von Mises–Fisher](Probability/README.md) (actual uniform sphere, exact Bessel density, vector mean and covariance in every dimension). Shared [SphereMeasure](MeasureTheory/SphereMeasure.lean), [ModifiedBessel](Analysis/ModifiedBessel.lean), and actual [SU(2) Wilson specialization](MeasureTheory/GaugeTheory/SU2WilsonHeatBath/README.md).

* **Markov chains**: [Doeblin](Probability/Doeblin.lean) (global minorization and uniform ergodicity), [DoeblinL2](Probability/DoeblinL2.lean) (stationary minorization, centered L² contraction and covariance)

* [StatMech/](Probability/StatMech/README.md) — percolation (sharpness, Harris–Kesten, RSW, Burton–Keane), random-cluster/Potts on $\mathbb{Z}^2$, DLR Gibbs, [ClusterExpansion/](Probability/StatMech/ClusterExpansion/README.md), [ContinuousGas/](Probability/StatMech/ContinuousGas/README.md) (Penrose–Ruelle theorem for classical gases with pair potentials), [Ising/](Probability/StatMech/Ising/README.md) (Lee–Yang theorem, uniqueness in a magnetic field), [Loewner/](Probability/StatMech/Loewner/README.md) (chordal $\mathrm{SLE}_\kappa$, Schramm's theorem, Wiener measure), [RandomCurves/](Probability/StatMech/RandomCurves/README.md) (Aizenman–Burchard tightness), [TriangularLattice/](Probability/StatMech/TriangularLattice/README.md) (Cardy's formula, tightness of the exploration path), [SelfAvoidingWalk/](Probability/StatMech/SelfAvoidingWalk/README.md) (connective constant $\sqrt{2+\sqrt 2}$ of the honeycomb lattice)
* **Testing, mixtures & polynomial approximation**: [NeymanPearson](Probability/NeymanPearson.lean), [ProbabilityMixtures](Probability/ProbabilityMixtures.lean), [ProbabilisticPolynomials](Probability/ProbabilisticPolynomials.lean) (Hoeffding, majority amplification)
* *Cross-domain*: Dobrushin comparison for compact-spin systems lives in [MeasureTheory/GaugeTheory/DobrushinComparison.lean](MeasureTheory/GaugeTheory/DobrushinComparison.lean).

### RingTheory

* [AdditivePolynomial](RingTheory/AdditivePolynomial.lean) *(Apache-2.0)* — additive polynomials in positive characteristic

### Verification

* **Moment certificates**: [SparseAffineForm](Verification/SparseAffineForm.lean), [exact denominator clearing](Verification/SparseAffineFormScaling.lean), and [strict kernel arithmetic and accumulation](Verification/MomentCertificateKernel.lean). The 29- and 63-moment systems use the same indexed affine forms and exact scaling/forcing proofs, retaining their own fixed-layout integer accumulators. Denominator clearing multiplies the evaluated form by the chosen integer scale; scale positivity is checked by the concrete certificates. The cached `PreRat` integer pairs inherit correctness from `toPreRat` applied to actual rationals, not from arbitrary pairs.
* **Zero-Mathlib stream & interval engines (+ soundness)**: [PureKernelStreamEngine](Verification/PureKernelStreamEngine.lean) / [Soundness](Verification/PureKernelStreamSoundness.lean), [SignedKernelEngine](Verification/SignedKernelEngine.lean) / [Soundness](Verification/SignedKernelSoundness.lean), [IntervalChainEngine](Verification/IntervalChainEngine.lean) / [Soundness](Verification/IntervalChainSoundness.lean), [IntervalBnB](Verification/IntervalBnB.lean)
* **Fixed-point trig / Bessel & radial dual LP checkers (+ soundness)**: [KernelFixedPoint](Verification/KernelFixedPoint.lean) / [TrigHornerSoundness](Verification/TrigHornerSoundness.lean), [BesselFixedPoint](Verification/BesselFixedPoint.lean) / [BesselIntervalSoundness](Verification/BesselIntervalSoundness.lean), [SphericalBesselChecker](Verification/SphericalBesselChecker.lean) / [Horner](Verification/SphericalBesselHorner.lean) / [DualLP](Verification/SphericalDualLP.lean)
* **Macaulay minor certificates**: [IndexedBinaryTree](Verification/IndexedBinaryTree.lean), [ColumnMinorChecker](Verification/ColumnMinorChecker.lean) / [Soundness](Verification/ColumnMinorSoundness.lean), [ExponentTuple](Verification/ExponentTuple.lean) / [Soundness](Verification/ExponentTupleSoundness.lean)
* **Graph certificates**: [PureKernelGraphCert](Verification/PureKernelGraphCert.lean), [DegreeDiameterCertificate](Verification/DegreeDiameterCertificate.lean)
* **Hypercube and Gram certificates**: [HypercubeMask](Verification/HypercubeMask.lean), [HypercubeAutomorphismTables](Verification/HypercubeAutomorphismTables.lean), [HypercubeFlagChecks](Verification/HypercubeFlagChecks.lean) / [MaskSoundness](Verification/HypercubeMaskSoundness.lean), [KroneckerPacking](Verification/KroneckerPacking.lean) / [KroneckerPackingSoundness](Verification/KroneckerPackingSoundness.lean).

### Topology

* [PointwiseMetric](Topology/PointwiseMetric.lean) — common-radius finite-coordinate neighbourhoods in products of pseudo-metric spaces.
* [BrouwerFixedPoint](Topology/BrouwerFixedPoint.lean) — arbitrary finite-dimensional cube and box fixed points via the cubical Kuhn triangulation and Sperner parity.

### Newly opened Mathlib-aligned domains (empty containers)

`AlgebraicGeometry`, `AlgebraicTopology`, `CategoryTheory`, `Computability`, `Condensed`, `Dynamics`, `Logic`, `ModelTheory`, `Order`, `RepresentationTheory`, `SetTheory` — currently initialized with `.gitkeep` for incremental migration and new Foundation PRs (note that `Hodge/` and `EtaleMotives/` still live under `Geometry/` until relocated in a Consolidation PR).
