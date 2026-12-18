# TruthMines Core Foundations

`TruthMines/Core/` is the shared Mathlib+ mathematical and pure-kernel verification foundation layer of Truth Mines. Import from here before re-proving reusable theorems or writing new pure-kernel certificate checkers.

## Conventions

* **Subject-aligned layout**: Place every shared module in its matching subject directory (`Algebra/`, `Analysis/`, `Automata/`, `Combinatorics/`, `Distributed/`, `FieldTheory/`, `GameTheory/`, `Geometry/`, `InformationTheory/`, `LinearAlgebra/`, `MeasureTheory/`, `NumberTheory/`, `OperatorTheory/`, `Probability/`, `RingTheory/`, or `Verification/`).
* **No root-level Core modules**: All modules under `TruthMines/Core/` live in subject subdirectories (while `TruthMines/KroneckerSDP/` remains alongside `Core/`). Do not add root-level `.lean` files under `TruthMines/Core/`.
* **Lean 4.35 `module` isolation**: New modules must start with `module` (placed below any SPDX/copyright header), use explicit narrow `public import` statements (never broad `import Mathlib`), and wrap exported declarations in `@[expose] public section`.
* **No upward inversions**: Modules under `TruthMines/Core/` must never import problem-specific packages outside `TruthMines/Core/`.
* **No legacy re-export shims**: Migrate callers directly when refactoring instead of leaving compatibility shims behind.
* **Licensing and provenance**: Most files are MIT-licensed (see repository [LICENSE](../../LICENSE)). External libraries adapted under `TruthMines/Core/` carry per-file SPDX headers and full provenance in [NOTICE](NOTICE) (with Apache-2.0 text in [LICENSE-APACHE](LICENSE-APACHE)).

---

## Domain Catalog

### Algebra

| Module | License | Summary |
| --- | --- | --- |
| [Algebra/AbelianCharacterFourier.lean](Algebra/AbelianCharacterFourier.lean) | MIT | `Matrix.circulant` row sums, `AddEquiv` determinant invariance, rank-1 shift determinants, cyclotomic root identities, orthogonal character pairings, and fraction-free Dedekind–Frobenius determinant diagonalization |
| [Algebra/ArtinianMinorEngine.lean](Algebra/ArtinianMinorEngine.lean) | MIT | Shared balanced indexed binary tree (`BTree`), Fröberg Hilbert-series coefficients, exponent enumeration, Koszul pairs, and rank/determinant helpers for Artinian minor certificates |
| [Algebra/FiniteAbelianTwoTorsion.lean](Algebra/FiniteAbelianTwoTorsion.lean) | MIT | Involutions, cyclic 2-primary quotients, and the sum of all elements in finite abelian groups |
| [Algebra/GroupRingFrobenius.lean](Algebra/GroupRingFrobenius.lean) | MIT | Group-ring Frobenius powers, difference-set correlation coefficients, finite-group convolution, and integral $p$-adic Witt linearization on `AddMonoidAlgebra` |
| [Algebra/IdealPte.lean](Algebra/IdealPte.lean) | MIT | Division-free Vieta–Newton power-sum identities for split monic polynomials (Prouhet–Tarry–Escott systems) |
| [Algebra/MixedDifferences.lean](Algebra/MixedDifferences.lean) | MIT | Mixed differences and divisibility of integer linear functionals |
| [Algebra/PartitionRank.lean](Algebra/PartitionRank.lean) | MIT | Coordinate higher-order tensor partition rank (`Tensor`, `Cut`, `Piece`, `rank`, `contract`), division-free ordered pivot elimination and cut avoidance (`solve`, `avoid`, `lower`), Lagrange extension-tower copies (`Copies`, `tower`, `block`), slotwise Leibniz derivatives, and partition extraction (`diff`, `recover`, `extract`, `multilinear`) |
| [Algebra/PolynomialStrength.lean](Algebra/PolynomialStrength.lean) | MIT | Homogeneous monomial single-variable peeling and linear-form evaluation (`peel`, `eval_one`), split hyperbolic symmetric bilinear pairings and orthogonal dimension bounds (`Hyper`, `pair`, `pair_symm`, `nondegenerate`, `dimension`, `orthogonal_bound`), and quartic `(1, 3) + (2, 2)` polynomial strength and coefficientwise Zariski-closure border strength (`Quartic.Splits`, `Quartic.strength`, `Quartic.BorderAtMost`, `Quartic.quadrics`) |
| [Algebra/Polynomial/Circuit.lean](Algebra/Polynomial/Circuit.lean) | Apache-2.0 | Algebraic matroid circuit equation for multivariate polynomials |
| [Algebra/Polynomial/WronskianOrders.lean](Algebra/Polynomial/WronskianOrders.lean) | Apache-2.0 | Determinants with prescribed leading Wronskian coefficients |
| [Algebra/PowerSeries/LinearSystem.lean](Algebra/PowerSeries/LinearSystem.lean) | Apache-2.0 | Initial-value problem for formal power-series matrix differential equations |
| [Algebra/SliceRank.lean](Algebra/SliceRank.lean) | MIT | Higher-order multilinear subspace-box slice rank (`form`, `change`, `Box`, `cost`, `Vanishes`, `HasCover`, `sliceRank`, `sliceRank_le`, `optimal`) and slotwise coordinate splitting / partial linear functionals (`Rest`, `plug`, `functional`, `functional_apply`) |
| [Algebra/TensorStrength.lean](Algebra/TensorStrength.lean) | MIT | Adiprasito–Kazhdan–Ziegler trilinear slice rank (`Table`, `sliceRank`, `descend`), `PowerBasis` degree-$\lceil D / 3 \rceil$ tower descent (`Blocks`, `ev`, `lift_space`, `top_term`, `bounded_generators`), base-$p$ digit tail bounds ($(27/32)^m$ gap), and $p$-nilpotent degree filtrations with tensor-product root shifting |

### Analysis

| Module | License | Summary |
| --- | --- | --- |
| [Analysis/BetaIntegral.lean](Analysis/BetaIntegral.lean) | MIT | Real beta integrals and the fundamental theorem of calculus on open intervals |
| [Analysis/ExponentialGap.lean](Analysis/ExponentialGap.lean) | Apache-2.0 | Relative exponential decay estimates |
| [Analysis/HarmonicTensors.lean](Analysis/HarmonicTensors.lean) | MIT | Integration-free symmetric traceless tensor feature maps reproducing spherical Gegenbauer PSD kernels of degrees $1$–$5$ in every dimension $d \ge 1$ |
| [Analysis/ReverseMinkowski.lean](Analysis/ReverseMinkowski.lean) | MIT | Nonnegative $\ell^a$ functional (`lp`, `lp_nonneg`, `lp_power`, `lp_scale`) and finite reverse Minkowski inequality for $0 < a < 1$ allowing zero rows (`reverse_minkowski`) |
| [Analysis/WeightedVariance.lean](Analysis/WeightedVariance.lean) | MIT | Weighted Cauchy–Schwarz inequality and weighted-mean equality characterization on finite sets |
| [Analysis/BesselKernels.lean](Analysis/BesselKernels.lean) | MIT | Integer-order Bessel functions $J_n$ via Hansen–Bessel's integral, 4D radial kernel $\Omega_4$, derivative and three-term recurrences, Bessel ODE, and quadratic interpolation bounds |
| [Analysis/BesselEnvelopes.lean](Analysis/BesselEnvelopes.lean) | MIT | Lagrange Taylor remainders, Wallis alternating Bessel series remainders ($J_0, \Omega_4$), Pohlke $[4, \infty)$ ODE energy decay bounds, and $M = 3$ Hankel WKB enclosures on $[16, \infty)$ |
| [Analysis/TransportDual.lean](Analysis/TransportDual.lean) | MIT | Kantorovich dual transport costs on compact spaces of diameter at most two |
| [Analysis/TransportGauge.lean](Analysis/TransportGauge.lean) | MIT | Increasing transport cost gauges between power laws |
| [Analysis/TransportPlans.lean](Analysis/TransportPlans.lean) | MIT | Simultaneous moment constraints on compact transport plans |
| [Analysis/RadialDecay.lean](Analysis/RadialDecay.lean) | MIT | Polynomial radial decay and its integrability threshold |

### Automata

| Module | License | Summary |
| --- | --- | --- |
| [Automata/Basic.lean](Automata/Basic.lean) | MIT | Complete deterministic finite automata, word evaluation, subset image/preimage, shortest exit and steering paths (`exit_path`, `steer`), reset words and reset threshold, unique sink strongly connected component, and corank sequences |
| [Automata/Compression.lean](Automata/Compression.lean) | MIT | Frankl's two-uniform skew set-pairs inequality (`frankl_two_uniform_skew_bound`), Pin–Frankl subset compression (`exists_compression_le_choose`, `exists_compression_le_sq`), classical cubic reset bound (`six_mul_resetThreshold_le_cube_sub`), and Szykuła's avoiding-or-compressing word lemma (`exists_avoiding_or_compressing_word`) |
| [Automata/Krylov.lean](Automata/Krylov.lean) | MIT | Rational pushforward operators `Automaton.pushMap`, Krylov difference-variation filtration `Automaton.variations`, dimension growth, and subspace stabilization obstructions |
| [Automata/MergeGraph.lean](Automata/MergeGraph.lean) | MIT | Calm-step pigeonhole selection (`exists_calm_step`), length-bounded merge graphs (`AreMergedWithin`, `mergeNeighbors`, `mergeDeg`, `minMergeDeg`, `maxMergeDeg`), merge-graph independent sets and image shifting (`IsMergeIndependent`, `isMergeIndependent_image_shift`), and Hong's degree transport inequality (`maxMergeDeg_le_shortCorank_add_minMergeDeg`) |

### Combinatorics

| Module | License | Summary |
| --- | --- | --- |
| [Combinatorics/AhlswedeKatona.lean](Combinatorics/AhlswedeKatona.lean) | MIT | Ahlswede–Katona cherry and degree-square envelope theorem |
| [Combinatorics/AntipodalShattering.lean](Combinatorics/AntipodalShattering.lean) | MIT | Counting antipodal sign families via VC-shattering (Cover's bound $2 V(n - 1, d)$) and Hamming-ball avoidance |
| [Combinatorics/BinomialMode.lean](Combinatorics/BinomialMode.lean) | MIT | Largest term of an integer binomial expansion |
| [Combinatorics/BipartiteListColoring.lean](Combinatorics/BipartiteListColoring.lean) | MIT | König's edge-coloring theorem, Gale–Shapley stable matching on parallel-edge contracts, and Galvin's bipartite multigraph list-chromatic index theorem |
| [Combinatorics/ChvatalHanson.lean](Combinatorics/ChvatalHanson.lean) | MIT | Chvátal–Hanson maximum edge bound under bounded maximum degree and matching number |
| [Combinatorics/DifferencePacking.lean](Combinatorics/DifferencePacking.lean) | MIT | Bit-packed $O(n k)$ mirror-shift `Nat` bitmask verifier and soundness for Difference Triangle Sets, OOCs, and cyclic difference families |
| [Combinatorics/GraphDegeneracy.lean](Combinatorics/GraphDegeneracy.lean) | MIT | Strict time-ordered predecessor layers (`OrderData`), `SimpleGraph` $d$-degeneracy (`Degenerate`), edge-strict bounded-backward-degree vertex rankings, and greedy coloring constructions |
| [Combinatorics/LovaszLocalLemma.lean](Combinatorics/LovaszLocalLemma.lean) | MIT | Finite uniform product spaces and the symmetric Lovász Local Lemma |
| [Combinatorics/OrderStatisticTuran.lean](Combinatorics/OrderStatisticTuran.lean) | MIT | Hypergraph Turán $(n, s, r)$-systems, Katona–Nemetz–Simonovits monotonicity, order-statistic segment surgery, and calibrated bipartite double-counting |
| [Combinatorics/SimplicialComplex.lean](Combinatorics/SimplicialComplex.lean) | MIT | Augmented finite simplicial complexes (including the empty face), Frohmader constructibility, Boolean interval partitions, and product-finset row fibers |
| [Combinatorics/StanleyDecomposition.lean](Combinatorics/StanleyDecomposition.lean) | MIT | Fine-multigraded Stanley spaces (`Space`), finite decompositions (`Decomposes`), squarefree support interval lifting (Herzog–Vlădoiu–Zheng), and monomial-ideal ordinary powers |
| [Combinatorics/Talagrand.lean](Combinatorics/Talagrand.lean) | MIT | Talagrand's convex-distance inequality and upward $(s, c)$-certificate concentration |
| [Combinatorics/VanDerWaerden/BitWindows.lean](Combinatorics/VanDerWaerden/BitWindows.lean) | MIT | Pure-kernel (`Init`-only) packed bit-word stride gathering, cyclic window coverage verification (`check_sound`), and compile-time coset bitmask builders |
| [Combinatorics/VanDerWaerden/Palette.lean](Combinatorics/VanDerWaerden/Palette.lean) | MIT | Interval palette inflation (`Avoids`, `Forces`, `Polychromatic`), Hales–Jewett forcing thresholds `W`, Lucas-primality generator dilation, and finite-field character blocks |
| [Combinatorics/WellCoveredGraphs.lean](Combinatorics/WellCoveredGraphs.lean) | MIT | Induced-region and global well-covered simple graphs, two-leaf swap certificates, isolatable vertices, and graph distance powers |
| [Combinatorics/Words/RauzyMarking.lean](Combinatorics/Words/RauzyMarking.lean) | MIT | Short-transition overlap links (`Links`), Rauzy branching markings (`Marking`), gap bounds, and forced-gap compression lookup tables |
| [Combinatorics/Words/SubwordComplexity.lean](Combinatorics/Words/SubwordComplexity.lean) | MIT | Infinite-word subword complexity, radix-$b$ fractional digit blocks, free ultrafilter scale sampling (`Sampling`), and finite $q$-kernel automatic sequences |

### Distributed Computing

| Module | License | Summary |
| --- | --- | --- |
| [Distributed/LinearizableObjects.lean](Distributed/LinearizableObjects.lean) | MIT | Sequential histories and deterministic linearizable $k$-set agreement specifications (`History`, `Table`, `answers`, `DLSA`, `DLSA.first`), single-instance shared-object kits (`sharedObject`, `singleObjectKit`), and disjoint-port predicates (`UsesPort`, `DisjointPorts`) |
| [Distributed/SharedMemory.lean](Distributed/SharedMemory.lean) | MIT | Deterministic shared objects, kits, registers, and proper-subset helper logs (`Object`, `Kit`, `Memory`, `Call`, `OrdinaryCall`, `Call.classify`), well-founded local decision trees (`Tree`, `Short`, `Limit`, `Ordinary`, `Uses`), critical split configurations (`Config`, `Both`, `Split`, `Split.location`, `common`), and execution tapes (`Tape`, `Did`, `Part`, `Protocol`) |
| [Distributed/WaitFreeSystems.lean](Distributed/WaitFreeSystems.lean) | MIT | Unrestricted shared-memory transition systems (`Instruction`, `System`, `World`), infinite-schedule wait-freedom and ranking-measure termination (`WaitFree`, `waitFree_of_measure`), single-location register reads (`Narrow`), and finite-actor `[Fintype P]` Kőnig active-depth bounds (`Depth`, `WaitFree.depth`), existential quota-free consensus split configurations (`Consensus`, `Fuel`, `critical`), and uniform-cutoff tree compilation (`Solves.compile`) |

### Field Theory and Ring Theory

| Module | License | Summary |
| --- | --- | --- |
| [FieldTheory/InseparableGeneration.lean](FieldTheory/InseparableGeneration.lean) | MIT | Finite generation over the subfield of $p$-th powers (`Generates`), uniform algebraic-closure generator bounds, independent Kummer $p$-th root towers, and the infinite-variable rational-function counterexample |
| [FieldTheory/LinearDisjointOver.lean](FieldTheory/LinearDisjointOver.lean) | Apache-2.0 | Linear disjointness of field extensions over a common subfield |
| [RingTheory/AdditivePolynomial.lean](RingTheory/AdditivePolynomial.lean) | Apache-2.0 | Additive polynomials in positive characteristic |

### Game Theory

| Module | License | Summary |
| --- | --- | --- |
| [GameTheory/ShapleyNetworkDesign.lean](GameTheory/ShapleyNetworkDesign.lean) | MIT | Undirected Shapley network design games (`ShapleyNetworkGame`), Rosenthal's exact potential and $H_n$-sandwich, pure Nash existence, price of stability, and pairwise acyclicity (properness) |

### Geometry

| Module | License | Summary |
| --- | --- | --- |
| [Geometry/Jung.lean](Geometry/Jung.lean) | MIT | Jung's enclosing-ball theorem in $\mathbb{R}^d$ with sharp radius $\sqrt{\frac{d}{2(d+1)}} \operatorname{diam}(S)$ via Helly's theorem |
| [Geometry/QuaternionRotation.lean](Geometry/QuaternionRotation.lean) | MIT | Low-dimensional Euclidean helpers, Hamilton quaternion linear isometries on $\mathbb{R}^4$, $\mathrm{SO}(3)$ unit-quaternion rotations, and exact $B^4$ spherical-cap volume (`volume_b4_cap_eq`) |
| [Geometry/RadoBallCovering.lean](Geometry/RadoBallCovering.lean) | MIT | Dimension-generic Radó congruent unit-ball covering constants, conflict-graph edge deletion, tie-broken Voronoi radial homothety, and Blichfeldt lattice counting |
| [Geometry/TolerantPartition.lean](Geometry/TolerantPartition.lean) | MIT | Tolerant Tverberg partitions of finite point sets in $\mathbb{R}^d$ and exact `ENat` thresholds |
| [NumberTheory/Transcendence/Packing.lean](NumberTheory/Transcendence/Packing.lean) | Apache-2.0 | Finite packing (`card_le`, `ncard_le`) and $\varepsilon$-net existence (`exists_net`) in finite-dimensional real normed spaces (retained at its Transcendence path due to deep `Vojta/` imports) |
| [Geometry/EuclideanPeriodization.lean](Geometry/EuclideanPeriodization.lean) | MIT | Dimension-generic unit-distance-avoiding sets, upper cube density, measurable chromatic-number obstructions, periodic box colorings, and torus periodization in $\mathbb{R}^d$ |
| [Geometry/TorusSpectralDual.lean](Geometry/TorusSpectralDual.lean) | MIT | Multidimensional torus Parseval autocorrelation, scale-derivative Bessel-ladder transfer, isotropic planar rotation frames, planar hypermetric cuts, and radial dual density bounds in $\mathbb{R}^d$ |
| [Geometry/SphericalRotationalAverage.lean](Geometry/SphericalRotationalAverage.lean) | MIT | Normalized spherical Fourier kernel `sphericalOmega`, Wallis moments, derivative identities, series remainders, spherical caps, and `unitDistanceSupremeDensity_le_of_sphericalLadder` for $d \ge 2$ |

### Information Theory

| Module | License | Summary |
| --- | --- | --- |
| [InformationTheory/BinaryAdder.lean](InformationTheory/BinaryAdder.lean) | MIT | Binomial laws and order-$a$ power sums (`Count`, `bin`, `fair_bin`, `binPowers`), coordinatewise integer sums of independent binary word laws (`Word`, `Output`, `Inputs`, `mass`, `Laws`, `copies`, `fair`), and Rényi sum-entropy bounds (`sumEntropy_le_fair_of_power_sum_lower`) |
| [InformationTheory/BinaryEntropy.lean](InformationTheory/BinaryEntropy.lean) | MIT | Pinsker's sharp quadratic tangent upper bound, unit-curvature tangent relaxation, and binary cross-entropy bound for `Real.binEntropy` |
| [InformationTheory/DyadicLog.lean](InformationTheory/DyadicLog.lean) | MIT | Repeated dyadic-squaring integer-grid upper/lower bounds on `Real.exp` and `Real.log` certifiable by pure natural-number arithmetic (`decide +kernel`) |
| [InformationTheory/ExponentialPacking.lean](InformationTheory/ExponentialPacking.lean) | MIT | Weighted and uniform exponential log-partition bounds (`weighted_log`, `uniform_log`), injective product and exponential packing bounds (`pack`, `pack_exp`), and oriented coordinate markings with first-moment factorization (`Mark`, `markScale`, `moment`) |
| [InformationTheory/FiniteEntropy.lean](InformationTheory/FiniteEntropy.lean) | MIT | Finite probability laws (`Law`) allowing zero masses, natural-log Shannon entropy, Gibbs variational inequality, subadditivity, and conditioning monotonicity |
| [InformationTheory/SubsetEntropy.lean](InformationTheory/SubsetEntropy.lean) | MIT | Coordinate binary-entropy upper bounds (`Law.info_le_bits`), single-coordinate conditional entropy lower bounds (`Law.lower_bits`), and insertion-odds concavity (`phi_mix`, `Law.odds_lower`) |

### Linear Algebra

| Module | License | Summary |
| --- | --- | --- |
| [LinearAlgebra/Permanent.lean](LinearAlgebra/Permanent.lean) | MIT | `Matrix.permanent` identities (permutation invariance, conjugation, scaling, block-diagonal multiplicativity) |
| [LinearAlgebra/RegularMatrixDecomposition.lean](LinearAlgebra/RegularMatrixDecomposition.lean) | MIT | Regular nonnegative integer matrices as sums of permutation matrices |
| [LinearAlgebra/Unitary.lean](LinearAlgebra/Unitary.lean) | MIT | Complex Hilbert–Schmidt inner product, orthonormal Hermitian basis, commuting real-symmetric eigenbasis, and smooth unitary exponential curves |
| [LinearAlgebra/ArcMatrix.lean](LinearAlgebra/ArcMatrix.lean) | MIT | Finite arcs, Chowdhury's determinant matrix, and the projective Vandermonde formula |
| [LinearAlgebra/Determinant/Cyclic.lean](LinearAlgebra/Determinant/Cyclic.lean) | Apache-2.0 | Consecutive rows of a cyclic system over an integral domain |
| [LinearAlgebra/Determinant/Jacobi.lean](LinearAlgebra/Determinant/Jacobi.lean) | Apache-2.0 | Jacobi's determinant formula for a derivation |
| [LinearAlgebra/GeneralLinear/Basic.lean](LinearAlgebra/GeneralLinear/Basic.lean) | Apache-2.0 | Diagonal, permutation, and inverse-transpose matrices in $\mathrm{GL}_n$ |
| [LinearAlgebra/GeneralLinear/Bruhat.lean](LinearAlgebra/GeneralLinear/Bruhat.lean) | Apache-2.0 | Gaussian elimination and Bruhat decomposition |
| [LinearAlgebra/GeneralLinear/Unitriangular.lean](LinearAlgebra/GeneralLinear/Unitriangular.lean) | Apache-2.0 | Unipotent subgroups from root patterns (strict partial orders) |
| [LinearAlgebra/GreedyBasis.lean](LinearAlgebra/GreedyBasis.lean) | Apache-2.0 | Single basis adapted to all weight thresholds |
| [LinearAlgebra/Matrix/TraceTwo.lean](LinearAlgebra/Matrix/TraceTwo.lean) | Apache-2.0 | Two-dimensional trace relation (Cayley–Hamilton) |
| [LinearAlgebra/Unitriangular/Basic.lean](LinearAlgebra/Unitriangular/Basic.lean) | Apache-2.0 | Unitriangular matrix primitives |

### Measure Theory and Probability

| Module | License | Summary |
| --- | --- | --- |
| [MeasureTheory/WeakLimit.lean](MeasureTheory/WeakLimit.lean) | Apache-2.0 | Ultralimits of probability laws on varying spaces |
| [MeasureTheory/OrthogonalHaar.lean](MeasureTheory/OrthogonalHaar.lean) | MIT | Haar probability measure and the orthogonal group action on Euclidean space |
| [Probability/ProbabilityMixtures.lean](Probability/ProbabilityMixtures.lean) | MIT | Equal mixtures of probability measures |
| [Probability/NeymanPearson.lean](Probability/NeymanPearson.lean) | MIT | Randomized likelihood-ratio threshold tests attaining Neyman–Pearson oracle power and pointwise monotonicity across levels |
| [Probability/ProbabilisticPolynomials.lean](Probability/ProbabilisticPolynomials.lean) | MIT | Ring-universal probabilistic polynomials (`ProbPoly`, `RInd`), weighted Hamming-ball Möbius interpolation (`ballPoly`, `compose`), uniform product Hoeffding bounds (`hoeffding_count`), and majority amplification |

### Operator Theory

| Module | License | Summary |
| --- | --- | --- |
| [OperatorTheory/Kreiss.lean](OperatorTheory/Kreiss.lean) | MIT | Discrete-time Kreiss constants and arbitrary-norm multipliers (`IsKreissBounded`, `kreissConstant`, `arbitraryNormKreissConstant`), divided differences, Banach first-power Cauchy bound, and nilpotent shift lower bounds |
| [OperatorTheory/Resolvent.lean](OperatorTheory/Resolvent.lean) | MIT | Bounded-operator resolvent, isometric conjugation, finite-dimensional invariant restriction, and analytic inverse lemmas |
| [OperatorTheory/CoupledBlocks/Blocks.lean](OperatorTheory/CoupledBlocks/Blocks.lean) | Apache-2.0 | Cyclic nilpotent blocks and weighted polynomial ideals $I_1^{(k)}$ |
| [OperatorTheory/CoupledBlocks/Multipliers.lean](OperatorTheory/CoupledBlocks/Multipliers.lean) | Apache-2.0 | Root-of-unity polynomial multipliers with prescribed slot divisibility |
| [OperatorTheory/CoupledBlocks/Slots.lean](OperatorTheory/CoupledBlocks/Slots.lean) | Apache-2.0 | Orthogonal slot direct sums $K^D$ |
| [OperatorTheory/CoupledBlocks/Step.lean](OperatorTheory/CoupledBlocks/Step.lean) | Apache-2.0 | Coupled-block inductive steps (2-root and 3-root DFT splitting in $I_1^{(3)}$) |
| [OperatorTheory/CoupledBlocks/Tower.lean](OperatorTheory/CoupledBlocks/Tower.lean) | Apache-2.0 | Coupled-block towers, Hilbert embeddings into $\ell^2$, SOT limit operators, and $(T^2, T^3)$-transitivity (`Tower.no_invariant_subspace_of_sq_and_cube`) |

### Verification and Pure-Kernel Certificate Engines

| Module | License | Summary |
| --- | --- | --- |
| [Verification/DegreeDiameterCertificate.lean](Verification/DegreeDiameterCertificate.lean) | MIT | Multi-slice `SimpleGraph` soundness bridge (`G.Connected`, `G.degree v ≤ Δ`, `G.dist u v ≤ D`) and diameter-3 two-slice soundness (`degreeDiameterLowerBound_of_twoSlices`) |
| [Verification/IntervalBnB.lean](Verification/IntervalBnB.lean) | MIT | Exact rational interval arithmetic, box squared-distance enclosures, and adaptive branch-and-bound certificate trees |
| [Verification/IntervalChainEngine.lean](Verification/IntervalChainEngine.lean) | MIT | Zero-Mathlib pure-kernel interval-chain, balanced-search, and `PTree` slot-stream engine |
| [Verification/IntervalChainSoundness.lean](Verification/IntervalChainSoundness.lean) | MIT | Mathematical soundness for `IntervalChainEngine` |
| [Verification/PureKernelGraphCert.lean](Verification/PureKernelGraphCert.lean) | MIT | Zero-Mathlib pure-kernel simple-graph degree/symmetry slice verifier, pairwise-coprime weight checker, and product-divisibility reachability evaluator |
| [Verification/PureKernelStreamEngine.lean](Verification/PureKernelStreamEngine.lean) | MIT | Zero-Mathlib strict WHNF forcing combinators, pure `Nat` order/reciprocal/list helpers, even-odd binary radix lookup/coverage trees (`PTree`), and `O(1)` bitmask primitives |
| [Verification/PureKernelStreamSoundness.lean](Verification/PureKernelStreamSoundness.lean) | MIT | Mathematical soundness proofs for `PureKernelStreamEngine` (`PTree` indexing/coverage, `Nat.testBit`, scaled ceiling reciprocals) |
| [Verification/KernelFixedPoint.lean](Verification/KernelFixedPoint.lean) | MIT | Zero-Mathlib sign-magnitude fixed-point arithmetic (`SInt`), interval predicates, and range-reduced $2^{31}$-scale $(\sin, \cos)$ Horner evaluator for `decide +kernel` |
| [Verification/TrigHornerSoundness.lean](Verification/TrigHornerSoundness.lean) | MIT | Real-analytic soundness for `KernelFixedPoint` (`SInt` semantics, Lagrange Taylor remainders, certified `evalSinCosNat` enclosures) |
| [Verification/SignedKernelEngine.lean](Verification/SignedKernelEngine.lean) | MIT | Zero-Mathlib CPS WHNF-strict `SInt` accumulator combinator (`withStrictSInt`) |
| [Verification/SignedKernelSoundness.lean](Verification/SignedKernelSoundness.lean) | MIT | Zero-Mathlib soundness bridges (`powNat_eq`, `withStrictSInt_eq`) |
| [Verification/BesselFixedPoint.lean](Verification/BesselFixedPoint.lean) | MIT | Shared $2^{60}$-scale positive nested-ratio Horner Bessel series evaluators (`evalPosHorner`, `evalSeriesUW`) and denominator tables ($J_0, \Omega_4, \Omega_6, \Omega_8$) |
| [Verification/BesselIntervalSoundness.lean](Verification/BesselIntervalSoundness.lean) | MIT | Fixed-point Bessel interval soundness bridging $2^{60}$-scale Horner evaluation on $[0, 16)$ and `SInt` Hankel WKB approximations on $[16, \infty)$ to real Bessel bounds |
| [Verification/SphericalBesselChecker.lean](Verification/SphericalBesselChecker.lean) | MIT | Zero-Mathlib $2^{136}$/$2^{40}$-scale positive Horner series evaluator and radial dual LP / planar hypermetric cut checker (`RationalRadius`, `RawPlanarCut`) |
| [Verification/SphericalBesselHorner.lean](Verification/SphericalBesselHorner.lean) | MIT | Mathlib-backed real-analytic soundness for `SphericalBesselChecker` (Horner error envelopes, $M = 3$ Hankel WKB bases, single-step recurrence and near-origin bounds) |
| [Verification/SphericalDualLP.lean](Verification/SphericalDualLP.lean) | MIT | Real-analytic soundness for `SphericalBesselChecker` rational radius tables, integer-grid planar hypermetric cut embedding, and radial multiplier aggregation |
| [../KroneckerSDP/README.md](../KroneckerSDP/README.md) *(sibling package)* | MIT | Zero-import Kronecker-product integer Gram/Cholesky/PSD certificate engine (`KroneckerSDP/Core.lean`, `KroneckerSDP/Sound.lean`) |

---

### Number Theory

#### Standalone MIT Foundations

| Module | Summary |
| --- | --- |
| [NumberTheory/AbcCounting/Triples.lean](NumberTheory/AbcCounting/Triples.lean) | Primitive positive `abc` triples (`RawTriple`, `Admissible`) mapped to reduced rational fractions `frac t = a / c ∈ (0, 1)` (`reduced`, `frac_inj`, `logHeight_frac`, `unit_fractions`), product radical `rad t`, logarithmic defect `defect t` (`defect_le`), endpoint log-coordinate `position t`, and reciprocal-defect cluster occupancy predicate `BoundedClusters` |
| [NumberTheory/AbcCounting/PlaceFrames.lean](NumberTheory/AbcCounting/PlaceFrames.lean) | Unimodular cluster reflection bases (`Axis`, `Choice`, `Label`, `values`, `index`, `identityFrame`, `frames`, `frames_apply`) and placewise endpoint-versus-difference score comparisons at infinity (`endpoints`, `score`, `score_inf`) and finite places (`score_fin`) |
| [NumberTheory/AbcCounting/LinearFormsCluster.lean](NumberTheory/AbcCounting/LinearFormsCluster.lean) *(Apache-2.0)* | Endpoint odds-ratio height mean (`height_frac`, `log_sum_le`, `score_mean`, `loss_eq`, `tuple_bound`) and affine-chart Nullstellensatz avoidance of a homogeneous exceptional equation (`sample`) |
| [NumberTheory/AbcCounting/OddPrimeSupply.lean](NumberTheory/AbcCounting/OddPrimeSupply.lean) | Odd primes up to a real cutoff (`oddPrimes`, `oddPrimeCount`, `oddPrimeLogSum`, `mem_oddPrimes`), PNT asymptotics (`oddPrimeCount_ratio`, `oddPrimeCount_atTop`, `oddPrimeLogSum_ratio`), partial-summation logarithmic-deficit lower bound (`oddPrime_saving`), and prime-deficit cutoff existence and cardinality bounds (`exists_oddPrimes`, `oddPrime_card_bounds`) |
| [NumberTheory/AbcCounting/PrimeWordCollisions.lean](NumberTheory/AbcCounting/PrimeWordCollisions.lean) | One-sided exponent-word discrepancy (`wordDist`, `wordDist_comm_of_sum_eq`, `wordDist_add`), dyadic modulus selection (`choose_power`), odd prime-power evaluation and `MOD 2^m` collision cancellation to primitive `abc` triples (`value`, `value_pos`, `triple_with_ratio`, `triple_of_collision`), and logarithmic height-versus-radical AM–GM comparison (`eventually_log_cube`, `eventually_log_log`, `compare_saving_with_factor`) |
| [NumberTheory/AbcCounting/RatioCount.lean](NumberTheory/AbcCounting/RatioCount.lean) | Global joint-radical cancellation (`cluster_loss`), bounded occupancy from `uniformFormsBound` (`boundedClusters_of_forms`), short-interval and defect-transfer bounds (`IntervalBound`, `DefectBound`, `FullBound`, `RatioBound`), and uniform `abc` interval and radical-ratio counts (`local_count`, `ratio_count`) |
| [NumberTheory/AbcCounting/SignedTriples.lean](NumberTheory/AbcCounting/SignedTriples.lean) | Ordered signed zero-sum primitive triples (`Signed`, `Solution`, `Primitive`, `peak`, `productRad`, `unsigned`, `signed_card`, `SignedBound`, `signed_count`), Kane/Mazur and strict product-radical sets (`Restricted`, `mazur`, `mazur_finite`, `SignedBound.mazur_upper`, `hits`, `box`, `box_finite`, `RatioBound.box_upper`, `power_upper`, `power_gap`), and common-divisor reduction (`common`, `reduce`, `dilate`, `recover`, `primitive_reduce`, `peak_dilate`, `radical_after_division`) |
| [NumberTheory/AdelicPlaceCharges.lean](NumberTheory/AdelicPlaceCharges.lean) | Discrete finite-place step and valuation bounds (`at_infinity`, `nat_le`, `int_le`, `log_step_le`, `ord`, `step_le_ord`, `unit_coprime`), mean-gauge place decompositions (`contribution`, `contribution_mean`), logarithmic pole cancellation (`mul_eq_one_of_le_one`, `penalty_add_log_denom_le`), short-interval cluster partitions (`bin_bound`), and dimension-generic unit-polydisc envelopes and projective Nullstellensatz gradient bounds (`UnitBox`, `ideal_bound`, `normalize_unit_sphere`, `ProjectiveSmooth`, `ProjectiveLoss`, `ProjectiveSmooth.loss`) |
| [NumberTheory/Campana/Powerful.lean](NumberTheory/Campana/Powerful.lean) | $k$-full integers (`Full`, `full_power`), unique canonical residual $k$-th power factorization $n = a x^k$ for $k \ge 1$ with prime valuations in $\{0\} \cup (k, 2k)$ (`Residual`, `coeff`, `root`, `decompose`, `identify`), and $k(k+1)$ radical-power saving (`index`, `radical_power`, `radical_saving`, `pad`, `radical_triple_le`) |
| [NumberTheory/Campana/EllipseSieve.lean](NumberTheory/Campana/EllipseSieve.lean) | Positive diagonal coefficient triples (`Form`, `Form.weight`) and positive-quadrant ellipse mesh/area geometry (`Form.quad`, `Form.disc`, `Form.cell`, `Form.area`), signed quadrant lifts (`signed`, `Signs`), coprime-restricted Möbius lattice density $\sum_{\gcd(d,m)=1} \mu(d)/d^2 \ge 1/4 > 0$ (`factor`, `density`, `density_pos`, `sieveCost`), and abstract coset primitive-vector discrepancy (`coset_scale_error`, `coset_primitive_error`, `Form.primitive_error`) |
| [NumberTheory/Campana/LabelVariation.lean](NumberTheory/Campana/LabelVariation.lean) | Bounded-weight coefficient-triple counts and dyadic tail summation (`labels_bound`, `dyadic`), two-scale height comparison and weighted total variation (`Comparison`, `Comparison.block`, `Comparison.weighted_block`, `Comparison.weighted_small`, `Comparison.finite`), radius-exponent rescaling (`power_scale`), fiberwise `HasSum` decomposition (`fiberwise_hasSum`), and power-saving asymptotic limits (`limit_of_saving`) |
| [NumberTheory/DedekindIdealAndDiscriminantBounds.lean](NumberTheory/DedekindIdealAndDiscriminantBounds.lean) | Class-number-free $B (1 + \log B)^{[K:\mathbb{Q}]-1}$ bounded-norm Dedekind ideal count (`card_nonzero_ideals_absNorm_le_mul_log_pow`) and Serre–Dedekind–Hensel discriminant bound for extensions unramified outside $S$ (`natAbs_discr_le_of_unramified_outside`) |
| [NumberTheory/MinkowskiFractionalIdealAndCovering.lean](NumberTheory/MinkowskiFractionalIdealAndCovering.lean) | Class-number-free Minkowski fractional-ideal generator scaling (`exists_minkowski_fractionalIdeal_generator`), Voronoi-cylinder $\mathcal{O}_K$ covering radius (`exists_ringOfIntegers_arch_approx`), and coprime Dedekind-ideal trace split (`exists_sIntegral_trace_approx`) |
| [NumberTheory/ModPow.lean](NumberTheory/ModPow.lean) | Fuel-bounded $O(\log e)$ structurally recursive binary modular exponentiation (`modPowNat`, `modPowNat_eq`, `modPowNat_cast_zmod`); also serves as the CI Lean-config smoke target |
| [NumberTheory/NumberFieldHeightsAndSUnits.lean](NumberTheory/NumberFieldHeightsAndSUnits.lean) | Degree-normalized absolute logarithmic Weil height (`absoluteLogHeight`), finite-place valuation orders (`ordPlace`), prime-unit fractional ideals (`primeUnitIdeal`), $S$-integrality (`IsSIntegral`), $S$-units (`IsSUnit`), `siegelLogConductor`, and base-change bounds |
| [NumberTheory/PowerFree/MomentBounds.lean](NumberTheory/PowerFree/MomentBounds.lean) | Repeated prime-factor excess (`excess`, `radical_excess`, `excess_dvd`, `power_dvd_excess`, `marked_le`), convergent $p$-series moments (`series`, `moment_of_distribution`, `power_sum`), univariate integer evaluation and separability (`value`, `Simple`, `count_roots`), and weighted power-divisor counts (`LargeValues`, `hit`, `actual`, `Weighted`, `weighted_of_tails`) |
| [NumberTheory/PowerFree/PeriodicCRT.lean](NumberTheory/PowerFree/PeriodicCRT.lean) | Periodic root counts and zero-removed discrepancy (`congruence`, `rawCount`, `rho`, `frequency`, `certifies`, `periodic`, `raw_compare`, `discrepancy`, `small_error`), Chinese-remainder root multiplicativity and squarefree prime-set moduli (`same_residue`, `rho_mul`, `modulus`, `modulus_injective`, `modulus_squarefree`), and $N^{1/k}$-split discrepancy (`Prefix`, `summable_of_prefix`, `summable_residues`, `Distribution`, `distribution_of_weighted`) |
| [NumberTheory/PowerFree/EulerSieve.lean](NumberTheory/PowerFree/EulerSieve.lean) | Finite prime-subset inclusion-exclusion (`localProduct`, `survives`, `sifted`, `finite_sieve`), Euler-product convergence and positivity criterion (`density`, `summable_frequency`, `product_limit`, `density_pos_iff`), $k$-free cutoff removal (`Free`, `free_two`, `count`, `error_le_total`, `count_of_distribution`), and two-scale squarefree prefix cancellation (`prefix_error`, `prefix_sieve`, `prefix_means`) |
| [NumberTheory/PowerFree/BelyiDivisors.lean](NumberTheory/PowerFree/BelyiDivisors.lean) | Integral marked Belyi two-fibre cover for separable integer polynomials (`Pullback`, `Simple.cover`), primitive signed-triple projection and excess-radical saving (`Pullback.triple`, `Pullback.radical_gain`, `Pullback.multiplicity`, `Pullback.bounds`), and `abc`-driven power-divisor moments (`Simple.large_values`, `large_values`, `power_divisors`, `frequencies`) |
| [NumberTheory/SurfaceSieve/PlaneCurveSieve.lean](NumberTheory/SurfaceSieve/PlaneCurveSieve.lean) | Planar Bézout intersection bound for a prime polynomial not dividing a second curve (`plane_bezout`), curve-sparsity avoidance (`locus`, `Sparse`, `Sparse.avoid`), second-moment residue-class selector preserving non-concentration on irreducible plane curves (`rich`, `rich_mass`, `select_class`), Bertrand/Chebyshev dyadic prime supply (`prime_supply`, `fresh_primes`), separating linear labels (`Label`, `Good`, `Close`, `iterate_sieve`), and dyadic exponent scaling (`choose_sieve_scale`, `dyadic_chart_bound`) |
| [NumberTheory/SurfaceSieve/ProjectiveTangent.lean](NumberTheory/SurfaceSieve/ProjectiveTangent.lean) | Four-coordinate projective evaluation (`Fin 4` / $\mathbb{P}^3$ hypersurfaces and weighted lifts) and affine line restrictions (`Vec`, `Point`, `Form`, `frame`, `proj`, `Small`, `part`, `scale_eval`, `restrictLine`, `restrictLine_top_coeff`), affine plane slices and homogeneous cone lifts (`slice`, `cone`, `cone_bound`), division-free integer pivot elimination (`coeffBound`, `small_relation`, `lift_relation`, `shadow`, `exceptional_card`), mod-$q$ Taylor jets, $3 \times 3$ collinearity minors, and Schwartz–Zippel prime covers (`jet_mod`, `minor_zero`, `parallel`, `field_zeros`, `plane_mod`, `cover`) |
| [NumberTheory/SurfaceSieve/ShearedJacobian.lean](NumberTheory/SurfaceSieve/ShearedJacobian.lean) | Height-controlled separating slope labels (`slope`, `cross`, `slopeLabel`, `slope_cross_ne`, `slope_cross_natAbs_le`), multi-point parameter space `Slot m` and simultaneous generic avoidance (`params`, `initial`, `subs`, `simultaneous`), block-triangular Kähler determinants (`det_blocks`, `shear`, `logDer`, `area`, `pd`, `modeDeterminant`), ultrafield relative-Jacobian transfer (`SieveBatch`, `few_of_batch_limits`, `cheap_batch`, `supply_batch`), and product-formula balance (`select_batch`, `balance_bound_batch`, `contradict_batch_balance`) |

#### Public Entry-Point Map for Large Apache-2.0 Number Theory Libraries (~2,180 files)

The nine subtrees below adapt large upstream number-theory libraries (see [NOTICE](NOTICE) for full attributions and revisions). Rather than scanning ~2,180 internal proof files, import directly from these public entry points:

| Subtree (files) | Primary Importable Entry Points & Headline Results |
| --- | --- |
| **ExplicitPrimeBounds/** (1) | [NumberTheory/ExplicitPrimeBounds/ChebyshevEffective.lean](NumberTheory/ExplicitPrimeBounds/ChebyshevEffective.lean) — explicit Chebyshev $\psi(x)$ and $\theta(x)$ bounds (`chebyshev_psi_ge`, `chebyshev_psi_le`, `chebyshev_theta_error_bounds`, `sum_primes_Ioc_eq_theta_sub`) |
| **Sieve/** (2) | [NumberTheory/Sieve/DivisorHarmonicBounds.lean](NumberTheory/Sieve/DivisorHarmonicBounds.lean) (`log_add_one_le_sum_inv`, `sum_pow_cardDistinctFactors_le_self_mul_log_pow`); [NumberTheory/Sieve/SelbergLinearForms.lean](NumberTheory/Sieve/SelbergLinearForms.lean) (`siftedSum_le_div_selbergSum_add`, `linearFormSolutionCount_mul_of_coprime`) |
| **Approximation/** (1) | [NumberTheory/Approximation/Weak.lean](NumberTheory/Approximation/Weak.lean) — weak approximation over global fields (`weak_approximation`) |
| **SingleFold/** (27) | [NumberTheory/SingleFold/Main.lean](NumberTheory/SingleFold/Main.lean) (`recursively_enumerable_sf`, `main`), plus reusable interfaces `DescentMap.lean`, `QuadraticHeight.lean`, `Rank.lean`, `CounterMachine.lean`, `RecursiveEnumeration.lean` |
| **Arith/** (213) | Shared arithmetic foundations across places, heights, local fields, Artin $L$-functions, and Tate's thesis:<br>• **Places & adelic budgets**: [Arith/Adelic/Defs.lean](NumberTheory/Arith/Adelic/Defs.lean), [Arith/Place/Defs.lean](NumberTheory/Arith/Place/Defs.lean), [Arith/Place/Value.lean](NumberTheory/Arith/Place/Value.lean), [Arith/Place/Padic.lean](NumberTheory/Arith/Place/Padic.lean), [Arith/Place/Product.lean](NumberTheory/Arith/Place/Product.lean), [Arith/Place/Budget.lean](NumberTheory/Arith/Place/Budget.lean), [Arith/Place/LocalBounds.lean](NumberTheory/Arith/Place/LocalBounds.lean), [Arith/Place/Below.lean](NumberTheory/Arith/Place/Below.lean)<br>• **Algebraic heights & gauges**: [Arith/AlgHeight/Basic.lean](NumberTheory/Arith/AlgHeight/Basic.lean), [Arith/AlgHeight/Operations.lean](NumberTheory/Arith/AlgHeight/Operations.lean), [Arith/AlgHeight/Int.lean](NumberTheory/Arith/AlgHeight/Int.lean), [Arith/AlgHeight/Roots.lean](NumberTheory/Arith/AlgHeight/Roots.lean), [Arith/AlgHeight/Budget.lean](NumberTheory/Arith/AlgHeight/Budget.lean), [Arith/Gauge/NFLaws.lean](NumberTheory/Arith/Gauge/NFLaws.lean), [Arith/Gauge/SinglePlace.lean](NumberTheory/Arith/Gauge/SinglePlace.lean)<br>• **Local & cyclotomic fields**: [Arith/Local/CpEmb.lean](NumberTheory/Arith/Local/CpEmb.lean), [Arith/Local/CycBridge.lean](NumberTheory/Arith/Local/CycBridge.lean), [Arith/Local/CycloBasis.lean](NumberTheory/Arith/Local/CycloBasis.lean), [Arith/Local/ModCyc.lean](NumberTheory/Arith/Local/ModCyc.lean), [Arith/Local/StdEmb.lean](NumberTheory/Arith/Local/StdEmb.lean), [Arith/Local/Unramified.lean](NumberTheory/Arith/Local/Unramified.lean)<br>• **Artin formalism, CFT & Hecke $L$-functions**: [Arith/Artin/AnalyticContinuation.lean](NumberTheory/Arith/Artin/AnalyticContinuation.lean), [Arith/Artin/AnalyticDedekind.lean](NumberTheory/Arith/Artin/AnalyticDedekind.lean), [Arith/Artin/AnalyticLead.lean](NumberTheory/Arith/Artin/AnalyticLead.lean), [Arith/Artin/GaloisAPI.lean](NumberTheory/Arith/Artin/GaloisAPI.lean), [Arith/CFT/Field.lean](NumberTheory/Arith/CFT/Field.lean), [Arith/Thesis/Continuation.lean](NumberTheory/Arith/Thesis/Continuation.lean), [Arith/Thesis/LTheory.lean](NumberTheory/Arith/Thesis/LTheory.lean)<br>• **Prime-counting, Tauberian & Chebotarev density**: [Arith/Prime/PrimeCounting.lean](NumberTheory/Arith/Prime/PrimeCounting.lean) (`psi_ratio`, `theta_ratio`, `primes_ratio`, `tendsto_div_log_atTop`), [Arith/Prime/Tauberian.lean](NumberTheory/Arith/Prime/Tauberian.lean), [Arith/Prime/PrimeIdeal.lean](NumberTheory/Arith/Prime/PrimeIdeal.lean), [Arith/Prime/Chebotarev.lean](NumberTheory/Arith/Prime/Chebotarev.lean) |
| **ABC/** (218) | [NumberTheory/ABC/Main.lean](NumberTheory/ABC/Main.lean) (`abc`, `abc.variants.quality`, `abc.variants.lt_constant_mul`), [ABC/Effective/Statement.lean](NumberTheory/ABC/Effective/Statement.lean), [ABC/HeightBounds.lean](NumberTheory/ABC/HeightBounds.lean), [ABC/Curve/HomogeneousEvaluation.lean](NumberTheory/ABC/Curve/HomogeneousEvaluation.lean), [ABC/Basic.lean](NumberTheory/ABC/Basic.lean) |
| **Vojta/** (191) | [NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean](NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean) (`uniformFormsBound`), [Vojta/Unbounded/LinearForms/JointRadical.lean](NumberTheory/Vojta/Unbounded/LinearForms/JointRadical.lean) (`light_jointRad`), [Vojta/Unbounded/Switch/RationalJacobianBound.lean](NumberTheory/Vojta/Unbounded/Switch/RationalJacobianBound.lean) (`rationalJacobianBound_of_jointRadical`), [Vojta/Unbounded/BelyiPolynomial.lean](NumberTheory/Vojta/Unbounded/BelyiPolynomial.lean), [Vojta/Geometry/Ultrafield/Basic.lean](NumberTheory/Vojta/Geometry/Ultrafield/Basic.lean), [Vojta/Geometry/Ultrafield/BoundedHeight.lean](NumberTheory/Vojta/Geometry/Ultrafield/BoundedHeight.lean), [Vojta/Geometry/LogDifferential/Basic.lean](NumberTheory/Vojta/Geometry/LogDifferential/Basic.lean), [Vojta/Geometry/ArithmeticJacobian/Ramification.lean](NumberTheory/Vojta/Geometry/ArithmeticJacobian/Ramification.lean) |
| **ExtendedRiemannHypothesis/** (540) | [NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean](NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) (`exists_isDedekindZeta`, `IsDedekindZeta.eqOn`, `extended_riemann_hypothesis`), [ExtendedRiemannHypothesis/Main.lean](NumberTheory/ExtendedRiemannHypothesis/Main.lean) (`dedekindZeta_criticalLine`), [LFunction/ClassFieldTheory.lean](NumberTheory/ExtendedRiemannHypothesis/LFunction/ClassFieldTheory.lean), [LFunction/Galois.lean](NumberTheory/ExtendedRiemannHypothesis/LFunction/Galois.lean), [Zeta/Trivial.lean](NumberTheory/ExtendedRiemannHypothesis/Zeta/Trivial.lean) |
| **Transcendence/** (988) | • **Assembled headline theorems**: [Proofs/CurvePeriodSubspace.lean](NumberTheory/Transcendence/Proofs/CurvePeriodSubspace.lean) (`ProjectiveTheorem.assembled`, `IntegerTheorem.assembled`), [Proofs/IndependentLogarithms.lean](NumberTheory/Transcendence/Proofs/IndependentLogarithms.lean) (`LogAI.assembled`), [Proofs/HoffmanBasis.lean](NumberTheory/Transcendence/Proofs/HoffmanBasis.lean) (`HoffmanBasis.assembled`, `FreeGenerators.assembled`, `PiOddIndependent.assembled`), [Proofs/ZetaAndExponentials.lean](NumberTheory/Transcendence/Proofs/ZetaAndExponentials.lean), [Proofs/CurvePeriodFoundations.lean](NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean), [Exponential/LindemannWeierstrass.lean](NumberTheory/Transcendence/Exponential/LindemannWeierstrass.lean) (`independent`), [PadicLogarithms/Theorems.lean](NumberTheory/Transcendence/PadicLogarithms/Theorems.lean) (`MeasureBound.assembled`, `FourExponentials.assembled`), [PadicLogarithms/Regulators.lean](NumberTheory/Transcendence/PadicLogarithms/Regulators.lean)<br>• **Reusable algebra, fields & interpolation**: [Transcendence/Basic.lean](NumberTheory/Transcendence/Basic.lean), [Transcendence/Hermite.lean](NumberTheory/Transcendence/Hermite.lean), [Fields/Core.lean](NumberTheory/Transcendence/Fields/Core.lean), [Fields/Disjoint.lean](NumberTheory/Transcendence/Fields/Disjoint.lean), [Fields/Kaehler.lean](NumberTheory/Transcendence/Fields/Kaehler.lean), [Fields/Linear.lean](NumberTheory/Transcendence/Fields/Linear.lean), [Fields/TopAuto.lean](NumberTheory/Transcendence/Fields/TopAuto.lean), [Shared/Rank.lean](NumberTheory/Transcendence/Shared/Rank.lean), [Shared/KroneckerRank.lean](NumberTheory/Transcendence/Shared/KroneckerRank.lean), [Shared/IntegerSiegel.lean](NumberTheory/Transcendence/Shared/IntegerSiegel.lean), [Shared/PrimeLogs.lean](NumberTheory/Transcendence/Shared/PrimeLogs.lean), [Shared/GaloisOrbit.lean](NumberTheory/Transcendence/Shared/GaloisOrbit.lean), [Shared/DenseNF.lean](NumberTheory/Transcendence/Shared/DenseNF.lean), [MatrixApprox/Basic.lean](NumberTheory/Transcendence/MatrixApprox/Basic.lean), [MatrixApprox/Factor.lean](NumberTheory/Transcendence/MatrixApprox/Factor.lean)<br>• **Packing, spectral books & tensor rate**: [Transcendence/Packing.lean](NumberTheory/Transcendence/Packing.lean), [Shared/SpectralBooks/Energy.lean](NumberTheory/Transcendence/Shared/SpectralBooks/Energy.lean), [Shared/SpectralBooks/Extraction.lean](NumberTheory/Transcendence/Shared/SpectralBooks/Extraction.lean), [TensorRate/FlatLaw.lean](NumberTheory/Transcendence/TensorRate/FlatLaw.lean), [TensorRate/Rank.lean](NumberTheory/Transcendence/TensorRate/Rank.lean), [TensorRate/MeanWidth.lean](NumberTheory/Transcendence/TensorRate/MeanWidth.lean), [Schanuel/CAT/Basic.lean](NumberTheory/Transcendence/Schanuel/CAT/Basic.lean) |
