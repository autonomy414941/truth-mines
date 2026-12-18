# TruthMines Lean 4 Formalizations

Every Lean 4 module under `TruthMines/` is discovered automatically by `lakefile.toml` (`globs = ["TruthMines.+"]`) and audited in CI by `tools/verify_lean.py` for zero `sorry` warnings, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Each problem lives in its own topic-named directory (`TruthMines/<Topic>/`) with its own `README.md`. No central package list or root import file is maintained manually.

## Shared theory foundations

### Euclidean geometry and spectral bounds

`Core.EuclideanPeriodization` defines the density problem. `Core.TorusSpectralDual`
reduces an upper bound to inequalities for a radial profile. `Core.SphericalRotationalAverage`
supplies the isotropic frame and the density theorem
`unitDistanceSupremeDensity_le_of_sphericalLadder` for every dimension `d ≥ 2`, while
`Core.BesselKernels` and `Core.BesselEnvelopes` provide integer-order Bessel functions `J_n`,
the radial kernel `Ω₄`, alternating power-series remainders, `[4, ∞)` ODE energy decay bounds, and
`[16, ∞)` Hankel WKB enclosures.

The even-dimensional certificates from 10D through 20D use explicit sums of integer-order
Bessel functions. [SphericalProfiles](UnitDistanceDensity10D/SphericalProfiles.lean)
identifies the profiles through `Ω₁₀` with `sphericalOmega`. Each higher even dimension adds
one profile using `eq_sphericalOmega_add_two` and obtains its factorial series bound from
`abs_sphericalOmega_sub_even_series_le`. Larger dimensions import these proofs and preserve
their local names with `export` and `alias`.

For an example, see the [12D profile](UnitDistanceDensity12D/SphericalTwelveProfile.lean),
[rotational average](UnitDistanceDensity12D/RotationalAverage.lean) and
[spectral bound](UnitDistanceDensity12D/SpectralDual.lean). The spectral bound uses
`J₂ = Ω₄ − Ω₂` to express the certificate's last term in the same spherical basis.

| Module | Role |
| --- | --- |
| [Core/EuclideanPeriodization.lean](Core/EuclideanPeriodization.lean) | Dimension-generic unit-distance-avoiding sets, upper cube density, measurable chromatic-number obstructions, explicit periodic box colorings, and torus periodization in $\mathbb{R}^d$ |
| [Core/TorusSpectralDual.lean](Core/TorusSpectralDual.lean) | Multidimensional torus Parseval autocorrelation, scale-derivative Bessel-ladder transfer, isotropic planar rotation frames, planar hypermetric cuts, and spectral/radial dual density upper bounds in $\mathbb{R}^d$ |
| [Core/SphericalRotationalAverage.lean](Core/SphericalRotationalAverage.lean) | Normalized spherical Fourier kernel `sphericalOmega`, Wallis moments, derivative identities, series remainders, spherical caps, isotropic planar frames and radial density bounds for `d ≥ 2` |
| [Core/SphericalDualLP.lean](Core/SphericalDualLP.lean) | Mathlib-backed real-analytic soundness for `Core/SphericalBesselChecker.lean` rational radius tables, exact integer-grid planar hypermetric cut embedding into `TorusSpectralDual.PlanarHypermetricCut`, and radial multiplier aggregation (`aggregatedRadii_eq_unit_sub_planarCuts`) |
| [Core/BesselKernels.lean](Core/BesselKernels.lean) | Integer-order Bessel functions $J_n$ via Hansen–Bessel's integral, four-dimensional radial kernel $\Omega_4$, derivative and three-term recurrences, Bessel's second-order ODE, and quadratic interpolation lower bounds |
| [Core/BesselEnvelopes.lean](Core/BesselEnvelopes.lean) | Lagrange Taylor remainders, Wallis alternating Bessel series remainders ($J_0, \Omega_4$), Pohlke $[4, \infty)$ ODE energy decay bounds, and $M = 3$ Hankel WKB Lyapunov enclosures on $[16, \infty)$ |
| [Core/HarmonicTensors.lean](Core/HarmonicTensors.lean) | Explicit symmetric traceless tensor feature maps and integration-free Gegenbauer spherical harmonic PSD kernels (degrees $1$ to $5$, all $d \ge 1$) |
| [Core/Jung.lean](Core/Jung.lean) | Jung's enclosing-ball theorem in $\mathbb{R}^d$ with sharp radius $\sqrt{\frac{d}{2(d+1)}} \operatorname{diam}(S)$ via Helly's theorem |

### Certified arithmetic and matrix certificates

| Module | Role |
| --- | --- |
| [Core/PureKernelStreamEngine.lean](Core/PureKernelStreamEngine.lean) | Zero-Mathlib strict WHNF forcing combinators, pure `Nat` order/reciprocal/list helpers, even-odd binary radix lookup/coverage trees (`PTree`), and `O(1)` bitmask range/sieve primitives |
| [Core/PureKernelStreamSoundness.lean](Core/PureKernelStreamSoundness.lean) | Mathematical soundness proofs for `PureKernelStreamEngine` covering `PTree` indexing and duplicate-free coverage, `Nat.testBit` bitmask operations, and scaled ceiling reciprocals |
| [Core/KernelFixedPoint.lean](Core/KernelFixedPoint.lean) | Zero-Mathlib sign-magnitude fixed-point arithmetic (`SInt`), interval predicates, and range-reduced `2^31`-scale `(sin, cos)` Horner evaluator for fast kernel reduction (`decide +kernel`) |
| [Core/TrigHornerSoundness.lean](Core/TrigHornerSoundness.lean) | Real-analytic proofs for `KernelFixedPoint` covering `SInt` semantics, Lagrange Taylor remainders, and certified `evalSinCosNat` Horner enclosures |
| [Core/BesselFixedPoint.lean](Core/BesselFixedPoint.lean) | Shared $2^{60}$-scale positive nested-ratio Horner Bessel series evaluators (`evalPosHorner`, `evalSeriesUW`) and denominator tables ($J_0, \Omega_4, \Omega_6, \Omega_8$) |
| [Core/BesselIntervalSoundness.lean](Core/BesselIntervalSoundness.lean) | Fixed-point Bessel interval soundness bridging $2^{60}$-scale `evalPosHorner` and `evalSeriesUW` on $[0, 16)$ and `SInt` Hankel WKB approximations on $[16, \infty)$ to real Bessel bounds |
| [Core/SphericalBesselChecker.lean](Core/SphericalBesselChecker.lean) | Zero-Mathlib `2^136`/`2^40`-scale positive Horner series evaluator (`omEvenDensFrom`, `omOddDensFrom`, `evalPosHorner`, `evalSeriesUW`, `rphUbNat`, `errUbNat`) and radial dual LP / planar hypermetric cut checkers (`RationalRadius`, `RawPlanarCut`) |
| [Core/SphericalBesselHorner.lean](Core/SphericalBesselHorner.lean) | Mathlib-backed real-analytic soundness for `Core/SphericalBesselChecker.lean`: `evenOddHorner_eq_sphericalOmegaSeries`, `evalPosHorner_sound`/`evalSeriesUW_sound` error envelopes, $M = 3$ Hankel WKB asymptotic bases (`J₁, J₂, Ω₄, Ω₆`), single-step `sphericalOmegaStep_sound` recurrence bound, and near-origin/second-derivative bounds |
| [KroneckerSDP](KroneckerSDP/README.md) | Rational Kronecker-product PSD certificate engine |
| [Core/IntervalBnB.lean](Core/IntervalBnB.lean) | Exact rational interval arithmetic, box squared-distance enclosures, and adaptive branch-and-bound certificate trees |

### Operator theory and matrix analysis

| Module | Role |
| --- | --- |
| [Core/Resolvent.lean](Core/Resolvent.lean) | Shared bounded-operator resolvent, isometric conjugation, finite-dimensional invariant restriction, and analytic inverse lemmas |
| [Core/Unitary.lean](Core/Unitary.lean) | Shared complex Hilbert–Schmidt inner product, orthonormal Hermitian basis, commuting real-symmetric eigenbasis, and smooth unitary exponential curves |
| [Core/Permanent.lean](Core/Permanent.lean) | Shared `Matrix.permanent` identities (permutation invariance, conjugation, scaling, block-diagonal multiplicativity) |
| [Core/RegularMatrixDecomposition.lean](Core/RegularMatrixDecomposition.lean) | Regular nonnegative integer matrices as sums of permutation matrices |
| [Core/ArcMatrix.lean](Core/ArcMatrix.lean) | Finite arcs, Chowdhury's determinant matrix, and the projective Vandermonde formula |

### Combinatorics and discrete geometry

| Module | Role |
| --- | --- |
| [Core/PureKernelGraphCert.lean](Core/PureKernelGraphCert.lean) | Zero-Mathlib pure-kernel simple-graph degree/symmetry slice verifier, pairwise-coprime vertex-weight checker, and product-divisibility reachability slice evaluator |
| [Core/DegreeDiameterCertificate.lean](Core/DegreeDiameterCertificate.lean) | Multi-slice `SimpleGraph` soundness bridge (`G.Connected`, `G.degree v ≤ Δ`, `G.edist u v ≤ D`, `G.dist u v ≤ D`) and diameter-3 two-slice soundness theorem `degreeDiameterLowerBound_of_twoSlices` |
| [Core/WellCoveredGraphs.lean](Core/WellCoveredGraphs.lean) | Induced-region and global well-covered simple graphs, two-leaf swap non-well-coveredness certificates, isolatable vertices, and graph distance powers |
| [Core/RadoBallCovering.lean](Core/RadoBallCovering.lean) | Dimension-generic Radó congruent unit-ball covering constants (`f(B^d) ≤ 1 / 2^d`), conflict-graph edge deletion, tie-broken Voronoi radial homothety, and Blichfeldt lattice counting |
| [Core/QuaternionRotation.lean](Core/QuaternionRotation.lean) | Low-dimensional Euclidean helpers, Hamilton quaternion linear isometries on $\mathbb{R}^4$, $\mathrm{SO}(3)$ unit-quaternion rotations, and exact $B^4$ spherical-cap volume `volume_b4_cap_eq` |
| [Core/BipartiteListColoring.lean](Core/BipartiteListColoring.lean) | König edge coloring and Galvin list edge coloring for finite bipartite multigraphs |
| [Core/Combinatorics/GraphDegeneracy.lean](Core/Combinatorics/GraphDegeneracy.lean) | Strict time-ordered predecessor layers and girth tree-branching (`OrderData`, `OrderData.layer`, `OrderData.Branches`, `OrderData.branches_of_girth`, `OrderData.ofRanking`), graph degeneracy and bounded backward-degree rankings (`Degenerate`, `Degenerate.rank`, `Strict`, `back`, `Bound`, `Bound.induce`), proper colorings from strict rankings (`coloringOfRanking`), and rounded-up block multiples (`roundUp_mul`) |
| [Core/ChvatalHanson.lean](Core/ChvatalHanson.lean) | Edge bound for a graph with bounded maximum degree and matching number |
| [Core/AntipodalShattering.lean](Core/AntipodalShattering.lean) | Counting antipodal sign families via VC-shattering (Cover's bound $2 V(n - 1, d)$) and Hamming-ball avoidance |
| [Core/TolerantPartition.lean](Core/TolerantPartition.lean) | Tolerant Tverberg partitions of finite point sets in $\mathbb{R}^d$ and exact `ENat` threshold definitions |
| [Core/OrderStatisticTuran.lean](Core/OrderStatisticTuran.lean) | Hypergraph Turán $(n, s, r)$-systems, Katona–Nemetz–Simonovits monotonicity, order-statistic segment surgery, and calibrated bipartite double-counting |
| [Core/Combinatorics/SimplicialComplex.lean](Core/Combinatorics/SimplicialComplex.lean) | Augmented finite simplicial complexes (`Complex`, `Facet`, `Facet.exists_superset`, `Facet.card_le_and_eq`), Frohmader constructible complexes (`Constructible`, `Constructible.isComplex`), interval partitionability (`Partitionable`, `BoundaryIncidence`), Boolean interval partitions (`Partitions`, `Partitions.of_singletons`), and product-finset row fibers (`prodRow`, `sum_card_prodRow`) |
| [Core/Combinatorics/StanleyDecomposition.lean](Core/Combinatorics/StanleyDecomposition.lean) | Fine-multigraded Stanley spaces (`Space`, `Space.contains`), exponent-family Stanley decompositions (`Decomposes`, `Decomposes.eq_and_contains_min`, `Decomposes.comap`, `Decomposes.of_fibers`), coordinate clamping (`clamp`, `Decomposes.of_clamp`), Herzog–Vlădoiu–Zheng squarefree cube restriction and interval lifting (`Decomposes.squarefree_partition_hit`, `Partitions.lift_stanley`, `Decomposes.of_supp`), and monomial-ideal ordinary powers (`ordinary`, `Upper`, `Upper.ordinary`) |
| [Core/Combinatorics/VanDerWaerden/BitWindows.lean](Core/Combinatorics/VanDerWaerden/BitWindows.lean) | Pure-kernel (`Init`-only) packed bit-word stride gathering (`low`, `gatherStride`, `bit_gatherStride`), bounded Boolean range checks (`allBelow`, `allBelow_spec`, `allBelow_succ`), parallel cyclic-window and generator-dilation verifiers (`stepHits`, `unique_of_disjoint`, `check`, `Windows`, `check_sound`), period doubling and two-end dyadic window coverage (`stretch`, `seen`, `bit_seen`), and coset bitmask builders (`residueRow`, `table`, `rows`, `binaryRows`) |
| [Core/Combinatorics/VanDerWaerden/Palette.lean](Core/Combinatorics/VanDerWaerden/Palette.lean) | AP-avoiding intervals, Hales–Jewett forcing thresholds, and Kim interval palette inflation (`Avoids`, `Forces`, `Polychromatic`, `Polychromatic.inflate`, `W`, `lt_W_iff`, `Polychromatic.mul_lt_W`, `Polychromatic.cubic_pair_lt_W`), Lucas-primality primitive-root certification and discrete-logarithm window dilation (`Generator`, `certify`, `Windows.progression`, `Windows.normalize`), and plain, additive-twist, and one-endpoint binary character blocks (`label`, `plain`, `twistLabel`, `twist_block`, `binary_base`) |

### Game theory and network design

| Module | Role |
| --- | --- |
| [Core/GameTheory/ShapleyNetworkDesign.lean](Core/GameTheory/ShapleyNetworkDesign.lean) | Undirected Shapley network design games (`ShapleyNetworkGame`, `Profile`, `edgeLoad`, `playerCost`, `socialCost`, `IsPureNash`), Rosenthal's exact potential and harmonic-number bounds (`harmonicSum`, `rosenthalPotential`, `socialCost_le_rosenthalPotential`, `rosenthalPotential_le_harmonicSum_mul_socialCost`, `IsRosenthalMinimizer`, `exists_rosenthalMinimizer`, `exists_isPureNash`), price of stability (`optSocialCost`, `bestNashSocialCost`, `priceOfStability`, `div_le_priceOfStability`), direct-edge deviations (`singleEdgePath`, `playerCost_update_singleEdge`), and pairwise equilibrium acyclicity (`nash_pair_isAcyclic`, `nash_subpath_eq`) |

### Finite automata and synchronization

| Module | Role |
| --- | --- |
| [Core/Automata/Basic.lean](Core/Automata/Basic.lean) | Complete deterministic finite automata (`Automaton`), word evaluation, subset image/preimage calculus, reset words and reset threshold (`resetThreshold`), single-letter merge existence, sink strongly connected component reduction (`sinkFinset`, `sinkAutomaton`), and the corank-length / corank-gap / generalized-corank hierarchy |
| [Core/Automata/Krylov.lean](Core/Automata/Krylov.lean) | Rational subset indicators (`indicatorVec`), linear pushforward operators (`Automaton.pushMap`) and pushforward-preimage duality, rational Krylov difference-variation filtrations (`Automaton.variations`, `orbit_growth`, `mem_short_variations`), subset-transversal subspace stabilization, and short-to-global preimage-sum propagation (`sum_preimage_eq_of_short`) |

### Information theory and certified logarithms

| Module | Role |
| --- | --- |
| [Core/InformationTheory/DyadicLog.lean](Core/InformationTheory/DyadicLog.lean) | Scale- and depth-parameterized repeated-squaring integer-grid exponential and logarithm bounds (`DyadicLog.steps`, `steps_unit_le_exp`, `steps_add_le_exp`) and `10^9`-scale `40`-step kernel logarithm verifiers (`Grid.log_upper`, `Grid.log_lower`) |
| [Core/InformationTheory/BinaryEntropy.lean](Core/InformationTheory/BinaryEntropy.lean) | Natural-log binary entropy expansion (`binEntropy_eq_neg_mul_log`), sharp Pinsker quadratic tangent upper bound (`binEntropy_quadratic_upper` from $h''(z) \le -4$), unit-curvature tangent bound (`binEntropy_tangent`), and binary cross-entropy bound (`binEntropy_le_cross`) |
| [Core/InformationTheory/FiniteEntropy.lean](Core/InformationTheory/FiniteEntropy.lean) | Finite probability laws (`Law`), expectation calculus, discrete Shannon entropy in nats, finite Gibbs variational inequality (`Law.gibbs`), pushforward observations (`Law.observe`, `Law.info`), conditional code comparisons (`Law.code`, `Law.code_cond`), and subadditivity / conditioning monotonicity (`Law.subadd`, `Law.marginal_gain`) |
| [Core/InformationTheory/SubsetEntropy.lean](Core/InformationTheory/SubsetEntropy.lean) | Random finite subset coordinate indicators (`off`, `hit`), coordinatewise upper and conditional lower entropy bounds (`Law.info_project`, `Law.info_le_bits`, `Law.project_lower`, `Law.lower_bits`), tilted insertion-odds potential `phi` and perspective concavity (`phi_mix`), and edge-insertion entropy bounds (`Law.edge`, `Law.odds_lower`) |

### Subword complexity and automatic sequences

| Module | Role |
| --- | --- |
| [Core/Combinatorics/Words/SubwordComplexity.lean](Core/Combinatorics/Words/SubwordComplexity.lean) | Free ultrafilter scale sampling (`Sampling`, `standardSampling`, `along`, `sampling_of_frequently`), subword blocks and branching factor complexity (`block`, `words`, `branches`, `count_branches`, `words_mono`, `few_branches`), repetition spreading and sublinear-ratio scale extraction (`spread`, `complexity_of_first_repetition`, `few_at_multiples`, `few_blocks_of_not_growth`), radix-$b$ fractional expansions and finite prefix padding (`pref`, `tail`, `code`, `digit`, `complexity`, `LinearBound`, `PrefixBound`, `PrefixBound.padded`, `PrefixBound.extend`), monotone dyadic window selection (`dyadic_window`), and finite $q$-kernel automatic sequences (`kernel`, `IsAutomatic`, `IsAutomatic.finite_range`, `IsAutomatic.words_le`, `IsAutomatic.linearBound`) |
| [Core/Combinatorics/Words/RauzyMarking.lean](Core/Combinatorics/Words/RauzyMarking.lean) | Short-transition Fine–Wilf overlap links and affine-cocycle commutation (`Links`, `Links.overlap`, `Links.commute_cocycle`, `Links.commute`, `Links.extend`), Rauzy branching markings and forced deterministic gap bounds (`Marking`, `marking`, `Marking.Gap`, `Marking.split`, `Marking.propagate`, `Marking.gap_bound`, `Marking.gap_word`), tag-pair short-transition links (`Marking.tagRel`, `Marking.tagLinks`, `Marking.tagRel_sub`), and bounded forced-gap lookup tables (`Marking.forced_table`) |

### Analysis, probability and algebra

| Module | Role |
| --- | --- |
| [Core/BetaIntegral.lean](Core/BetaIntegral.lean) | Real beta integrals and the fundamental theorem of calculus on open intervals |
| [Core/NeymanPearson.lean](Core/NeymanPearson.lean) | Randomized likelihood-ratio threshold tests attaining Neyman–Pearson oracle power and pointwise monotonicity across levels |
| [Core/WeightedVariance.lean](Core/WeightedVariance.lean) | Weighted Cauchy–Schwarz inequality and weighted-mean equality characterization on finite sets |
| [Core/FiniteAbelianTwoTorsion.lean](Core/FiniteAbelianTwoTorsion.lean) | Two-torsion and the sum of all elements in finite abelian groups |
| [Core/AbelianCharacterFourier.lean](Core/AbelianCharacterFourier.lean) | `Matrix.circulant` row sums and `AddEquiv` determinant invariance, rank-1 constant-shift determinant identities, general `N > 0` cyclotomic root identities, orthogonal character pairings, and fraction-free Dedekind–Frobenius determinant diagonalization |
| [Core/GroupRingFrobenius.lean](Core/GroupRingFrobenius.lean) | Group-ring Frobenius powers, difference-set correlation coefficients, finite-group convolution, and integral `p`-adic Witt linearization on Mathlib's `AddMonoidAlgebra` |
| [Core/ModPow.lean](Core/ModPow.lean) | Fuel-bounded `O(log e)` binary modular exponentiation `modPowNat` and `ZMod m` cast bridge |
| [Core/FieldTheory/InseparableGeneration.lean](Core/FieldTheory/InseparableGeneration.lean) | Finite generation over the subfield of $p$-th powers (`Generates`, `generators`, `adjoin_cons_le_restrictScalars`), independent Kummer $p$-th root towers (`root_degree`, `independent_roots`), and the infinitely-many-variable rational-function counterexample field (`RationalField`, `not_generated`) |
| [Core/Algebra/TensorStrength.lean](Core/Algebra/TensorStrength.lean) | Adiprasito–Kazhdan–Ziegler trilinear slice rank and finite-basis cover descent (`Table`, `contraction`, `form`, `codim`, `codim_ker_le`, `finrank_quotient_eq_codim`, `sliceRank`, `full_rank`, `descend`, `define_cover`), lower-tail base-$p$ digit price bounds and $(27/32)^m$ exponential gaps (`short`, `tail_bound`, `exp_gap_27_32`), and $p$-nilpotent degree filtrations with tensor-product root shifting (`layer`, `high_space`, `table`, `assemble`, `assemble_basis`, `shift_nil`, `shifted_high_space`, `extension`) |
| [Core/OperatorTheory/Kreiss.lean](Core/OperatorTheory/Kreiss.lean) | Discrete-time Kreiss constants and arbitrary-norm multipliers (`IsKreissBounded`, `kreissConstant`, `powerSup`, `normKreissMultiplier`, `arbitraryNormKreissConstant`, `le_of_mul_pow_le_for_Ioo`), commuting linear factors and quadratic annihilation (`linear_factor_comm`, `IsAnnihilatedByQuadratic`), first-order power divided differences and Newton/resolvent operator identities (`dividedDiff`, `pow_eq_smul_one_add_dividedDiff`, `sub_smul_eq_resolvent`), all-dimension Banach first-power Cauchy bound (`norm_le_four_mul_of_banach`), and general index-$(m+1)$ nilpotent shift lower bounds (`normKreissMultiplier_ge_of_finrank_ge`) |

### Number theory and Diophantine geometry

| Module | Role |
| --- | --- |
| [Core/NumberFieldHeightsAndSUnits.lean](Core/NumberFieldHeightsAndSUnits.lean) | Degree-normalized Weil logarithmic height `absoluteLogHeight`, finite-place valuation orders `ordPlace`, prime-unit fractional ideals `primeUnitIdeal`, $S$-integrality (`IsSIntegral`), $S$-units (`IsSUnit`), `siegelLogConductor`, and base-change height/conductor bounds |
| [Core/MinkowskiFractionalIdealAndCovering.lean](Core/MinkowskiFractionalIdealAndCovering.lean) | Class-number-free Minkowski fractional-ideal generator scaling (`exists_minkowski_fractionalIdeal_generator`), basis-free Voronoi-cylinder $\mathcal{O}_K$ covering radius bound (`exists_ringOfIntegers_arch_approx`), and coprime Dedekind-ideal trace split (`exists_sIntegral_trace_approx`) |

### Frontier metadata

| Module | Role |
| --- | --- |
| [Frontier.lean](Frontier.lean) | Kernel-checked `@[open_question]` and `#frontier` metadata |

Place reusable theories under `Core/` or alongside `KroneckerSDP` so that other topics can import them.
