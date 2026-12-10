# TruthMines Lean 4 Formalizations

Every package under `TruthMines/` is imported by [TruthMines.lean](../TruthMines.lean) and audited in CI by `tools/verify_lean.py` for zero `sorry` warnings, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Shared theory foundations

| Package | Role | Consumers |
| --- | --- | --- |
| [Core/ArcMatrix.lean](Core/ArcMatrix.lean) | Finite arcs, Chowdhury’s determinant matrix, and the projective Vandermonde formula | `ChowdhuryArcMatrixRankSeparation`, `ChowdhuryBinaryFormDuality`, `ArcMatrixKernelRigidity`, `FanSubfieldObstruction` |
| [Core/BetaIntegral.lean](Core/BetaIntegral.lean) | Real beta integrals and the fundamental theorem of calculus on open intervals | `BivariateFModes`, `ReciprocalGammaLogConcavity` |
| [Core/BipartiteListColoring.lean](Core/BipartiteListColoring.lean) | König edge coloring and Galvin list edge coloring for finite bipartite multigraphs | `TotalColoringIndependentBlowups` |
| [Core/ChvatalHanson.lean](Core/ChvatalHanson.lean) | Edge bound for a graph with bounded maximum degree and matching number | `SunflowerBounds` |
| [Core/FiniteAbelianTwoTorsion.lean](Core/FiniteAbelianTwoTorsion.lean) | Two-torsion and the sum of all elements in finite abelian groups | `RyserLatinSquareTransversal` |
| [Core/HarmonicTensors.lean](Core/HarmonicTensors.lean) | Explicit symmetric traceless tensor feature maps and integration-free Gegenbauer spherical harmonic PSD kernels (degrees $1$ to $5$, all $d \ge 1$) | `KissingNumberObstructions` |
| [Core/Permanent.lean](Core/Permanent.lean) | Shared `Matrix.permanent` identities (permutation invariance, conjugation, scaling, block-diagonal multiplicativity) | `CholletBipartiteCorrelations` |
| [Core/RegularMatrixDecomposition.lean](Core/RegularMatrixDecomposition.lean) | Regular nonnegative integer matrices as sums of permutation matrices | `LatinTableauConjecture`, `Core/BipartiteListColoring` |
| [Core/Resolvent.lean](Core/Resolvent.lean) | Shared bounded-operator resolvent, isometric conjugation, finite-dimensional invariant restriction, and analytic inverse lemmas | `QuadraticKreissPowerBounds`, `LaurentLocalPerturbations`, `ToeplitzSpectralValueJumps` |
| [Core/Unitary.lean](Core/Unitary.lean) | Shared complex Hilbert–Schmidt inner product, orthonormal Hermitian basis, commuting real-symmetric eigenbasis, and smooth unitary exponential curves | `AlmostHadamardAmplification` |
| [KroneckerSDP](KroneckerSDP/README.md) | Rational Kronecker-product PSD certificate engine | `AlpernRendezvous`, `HypercubeC6Turan` |
| [Frontier.lean](Frontier.lean) | Kernel-checked `@[open_question]` and `#frontier` metadata | All registered question modules |

New general domain theories extracted on demand belong in shared modules alongside `KroneckerSDP` rather than duplicated inside single-problem folders.

## All packages (117)

| Package | Summary | Palomar Registry |
| --- | --- | --- |
| [AdjacentDivisors](AdjacentDivisors/README.md) | Least preimages of OEIS A251758 (`adjacentDivisorRatio`) | |
| [AlmostHadamardAmplification](AlmostHadamardAmplification/README.md) | Universal order-four Hadamard and cyclic Fourier characterizations of flat unitaries for $E_p$, phase-selection minimality, explicit order-16 cutoff, and real flat orthogonal Hessian splitting | |
| [AlpernRendezvous](AlpernRendezvous/README.md) | Alpern's symmetric rendezvous value on the line ($4.199 \le R^s \le 4.25452$) | [`PALOMAR-2026-12-05-000052`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000052&version=1) |
| [AmbidextrousMovingSofa3dCorridor](AmbidextrousMovingSofa3dCorridor/README.md) | Two-angle $SO(3)$ upper bounds for the 3D snaky-corridor moving sofa ($V^*(K_M) \le \frac{14}{5} < 2\sqrt{2}$ for $M > 2 + \sqrt{2}$, $V^*(K_4) \le \frac{557}{200} < 2\sqrt{2}$) and geodesic swept-block soundness | |
| [AngularGaussianModes](AngularGaussianModes/README.md) | Modes and extrema classification of the elliptically symmetric angular Gaussian distribution | |
| [ApproxUnionClosed](ApproxUnionClosed/README.md) | Strictly positive universal frequency constants across all $c \in (0, 1]$ and $k \ge 2$, sharp mean-constrained multivariate entropy theorem, and disjoint-block upper bounds for approximate ($k$-)union-closed set systems | |
| [ArcMatrixKernelRigidity](ArcMatrixKernelRigidity/README.md) | All-dimension normal-rational-curve gluing, Chowdhury double projection, exact characteristic-3 eight-arc rigidity (`H4*(5)`), Cayley–Bacharach form-relation kernels, and projected-NRC slope barriers | |
| [BiTwistedConjugacyUpperBound](BiTwistedConjugacyUpperBound/README.md) | Bi-twisted conjugacy upper bounds in finite groups | |
| [BivariateFModes](BivariateFModes/README.md) | Joint and conditional modes, conditional bimodality counterexample, and sharp $\mathrm{TP}_2$ boundary of the El-Bassiouny–Jones bivariate $F$ distribution | |
| [BlochAndLandauConstants](BlochAndLandauConstants/README.md) | Certified multi-radius lower bounds for Bloch's and Landau's constants ($\mathcal{B} \ge 44841271/100000000 > \sqrt{3}/4 + 77/5000$, $\mathcal{B} \le \mathcal{B}_\infty \le 1$) | |
| [BondyLongestCycle](BondyLongestCycle/README.md) | Bondy's 1980 longest-cycle conjecture (minimum-degree version, $k = 4$, all $n$) | [`PALOMAR-2026-12-05-000066`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000066&version=1) |
| [BorsukEightDimensionalCover](BorsukEightDimensionalCover/README.md) | 8-dimensional Borsuk partition into at most 86 parts with squared diameter $\le \frac{599{,}677}{600{,}000}D^2$ (improving Tolmachev's $b(8) \le 89$) | |
| [BorsukLowDimension](BorsukLowDimension/README.md) | Four-dimensional Borsuk five-part coverings across the four-contact strip $R^2 \in [93/250, 3/8]$, minimal-circumball Jung–Gram contact stratification, Plane-2 Chebyshev–Jung staircase and polar acute cap, all-angle $SO(2)$-invariant adaptive-frame splitting, and continuous/finite-frame obstructions | |
| [BoundedLatticeComplementGraphs](BoundedLatticeComplementGraphs/README.md) | Complement graphs of bounded lattices | |
| [BucklingPlateRatio](BucklingPlateRatio/README.md) | Universal upper bounds on buckling and clamped-plate eigenvalue ratios in the plane ($\Lambda_2/\Lambda_1 < 991/500$, $\Gamma_2/\Gamma_1 < 2501/500$) and in all dimensions | |
| [CaccettaHaggkvistGirth](CaccettaHaggkvistGirth/README.md) | Harmonic feedback arc bound $\beta(D) \le \frac{2063}{2500}\gamma(D) = 0.8252\gamma(D)$ and minimum out-degree / out-fork nonedge bounds for $3$-free digraphs | |
| [CernyCubicResetBound](CernyCubicResetBound/README.md) | Unconditional all-$n$ reset bound $\operatorname{rt}(A) \le \frac{41}{250}n^3 + 42n^2$, asymptotic bound $(7/48 - 10^{-13})n^3$, and source-defect / fiber-multiplicity corank-gap bounds for synchronizing automata | |
| [CholletBipartiteCorrelations](CholletBipartiteCorrelations/README.md) | Strong self-conjugate permanent inequality, quantitative logarithmic edge gap, and equality classification for bipartite PSD supports | |
| [ChowdhuryArcMatrixRankSeparation](ChowdhuryArcMatrixRankSeparation/README.md) | Fixed-field separation over the field of order nine, classification for odd fields, and the converse to Fan’s rank interval | |
| [ChowdhuryBinaryFormDuality](ChowdhuryBinaryFormDuality/README.md) | Characteristic-free local GRS binary-form duality for Chowdhury's lifted arc matrix, all-field $b \ge 2, e \ge 0$ rank-deficiency criteria at dual degrees $d = 0$ and $d = 1$ (extending Fan's positive-characteristic full row rank to $\mathrm{char}(F) = 0$, planar conic criterion for $\mathrm{char}(F) \ne 2$, all-dimension $\mathrm{char}(F) = 2$ kernel dimension at least $b+1$ via point minors, and $b \ge 3, e = 0, \mathrm{char}(F) = 3$ constant kernel), individual-arc sub-arc and quotient left-kernel transfers, universal all-field Gale–Plücker left kernel at $m = 2b + 1$, sign-free cubic reciprocity, and Frobenius-socle slack invariants | |
| [CirculantEvenCycles](CirculantEvenCycles/README.md) | Circulant even cycle decompositions | |
| [ConwayNinetyNineGraph](ConwayNinetyNineGraph/README.md) | Conway's 99-graph automatic regularity, second-neighborhood bijection, Schläfli pure-triangle embedding, and $p \ge 27$ partial-pair bound for $33$-triangle partitions | |
| [CyclicPhaseMomentMatching](CyclicPhaseMomentMatching/README.md) | Exact acyclic order cost ($n$ or $n + 1$), sharp Bobbio–Horváth–Telek compact-strip cap, cyclic feedback witnesses ($n \ge 3$), and initial-atom removal crossover $x_* = (n + 5) / (n + 2)$ for three-moment phase-type matching | |
| [CyclicShiftRearrangement](CyclicShiftRearrangement/README.md) | Weighted cyclic shift least numerical range rearrangements | |
| [DirichletEigenvalueRatioBounds](DirichletEigenvalueRatioBounds/README.md) | Planar Dirichlet Laplacian eigenvalue ratio bounds ($\lambda_3/\lambda_1 < \frac{3775663}{1024000}$, $(\lambda_2+\lambda_3)/\lambda_1 < \frac{5400747}{1024000}$) | |
| [DisconnectedRealizationSpace](DisconnectedRealizationSpace/README.md) | 12-point rank-3 oriented matroid with a disconnected realization space | [`PALOMAR-2026-12-05-000064`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000064&version=1) |
| [DivisibleGroupWordEquations](DivisibleGroupWordEquations/README.md) | Hillar–Levine–Rhea Conjecture 1.4: universal word equations in uniquely divisible groups | |
| [DoubleBroomWeakSaturation](DoubleBroomWeakSaturation/README.md) | Minimum weakly saturated double brooms | |
| [EarIntersectingTriangulations](EarIntersectingTriangulations/README.md) | Exact ear-intersecting Kalai–Meagher conjecture for convex $n$-gon triangulations ($n \ge 4$) | [`PALOMAR-2026-12-06-000008`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000008&version=1) |
| [ErdosMatchingNearPerfect](ErdosMatchingNearPerfect/README.md) | Explicit quadratic near-perfect clique range for the Erdős matching conjecture ($k \ge 5$ and $5$-uniform $s \ge 138$) | |
| [EvasivenessTenVertices](EvasivenessTenVertices/EngstromOrbits.lean) | Engström orbits and fixed-point values for 10-vertex evasiveness | |
| [FanSubfieldObstruction](FanSubfieldObstruction/README.md) | Degree-two $\mathbb{F}_{81}$ Chowdhury height rigidity on the eleven-point $\mathbb{F}_9$-subfield ten-arc projection families (`Glynn10` and `NRC10` toward degree-five normal rational curves; general 11-arcs and dimension-30 MDS remain open), refutation of standalone $D_3^{(2)}(9)$ rigidity, and projection vacuity | |
| [FanSystemConicRigidity](FanSystemConicRigidity/README.md) | Sharp projective conic rigidity of Fan's reduced matching system $D_2^{(1)}(H)$ on planar six-arcs and all-dimension Cremona linear vanishing | |
| [FiniteDimensionalRotationStability](FiniteDimensionalRotationStability/README.md) | Quartic $\ell_4^3$ two-plane isometry-extension obstruction ($\|T\|^4 \ge 68608/66929$) and tensor-power exponential lower bound ($\|T\|^4 \ge (68608/66929)^h$ over $\mathbb{R}$ and $\mathbb{C}$) | |
| [FirschingPolytopality](FirschingPolytopality/README.md) | 4-dimensional polytope realizability of Firsching's 12-vertex neighborly 3-sphere $F_{374225}$ | [`PALOMAR-2026-12-05-000095`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000095&version=1) |
| [FlatCoEulerianGraphs](FlatCoEulerianGraphs/README.md) | Flat co-Eulerian graphs over $\mathbb{F}_2$ | |
| [FusionSystemDadeCancellation](FusionSystemDadeCancellation/Main.lean) | Master alternating-sum cancellation for saturated fusion systems (abstract KLLS Conjectures 2.11 & 2.12 schemas) | |
| [GallaiPathDecomposition](GallaiPathDecomposition/README.md) | Sub-$\frac{2}{3}n$ path decomposition bounds for regular ($d \ge 4$) and bounded-ratio graphs | [`PALOMAR-2026-12-05-000070`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000070&version=1) |
| [GaussGroupFunction](GaussGroupFunction/README.md) | Group-theoretical Gauss function below three | |
| [GlobalAlignmentKernel](GlobalAlignmentKernel/README.md) | Global alignment kernel PSD characterization and Gaussian counterexample | |
| [HadamardOpenOrders](HadamardOpenOrders/README.md) | Odd-prime signed automorphism candidate superset at open order $2676$, Paley-quaternion construction of a $12 \times 12$ odd orbit frame ($A A^{\mathsf{T}} = 2676 I_{12}$) with exact block-circulant lift equivalence, unconditional Sylow-normalizer prime obstructions across open Hadamard orders, and sharp $2$-group stabilizer bound $8$ for $4 \times 4$ odd frames at $p \equiv 11 \pmod{12}$ | |
| [HadwigerK7](HadwigerK7/README.md) | In an 8-contraction-critical graph with no $K_7$ minor, a degree-nine vertex whose open neighborhood is $K_4$-free with minimum degree at least four has a unique possible neighborhood, the 19-edge graph $H_{9,19}$. | |
| [HalperinToralRank](HalperinToralRank/README.md) | Negative answer to the Ames–Cagliero–Cruz multigrading question at $(5, 15)$ ($\dim Z(\mathfrak{g}) = 1085$), infinite-family exponential Euler-polynomial deficit $\le \exp(-z/800) 2^z$, and minimal-Sullivan Poincaré CDGA multigrading transfer for Halperin's toral rank conjecture | |
| [HeilbronnTriangle](HeilbronnTriangle/README.md) | Exact unit-disk values for three through six points, the all-orders convex-position formula, and Beyleveld’s fourteen-point square construction ($h(14) > 0.024303979620992486$) | |
| [HigherDerivativeSendovAsymptotics](HigherDerivativeSendovAsymptotics/README.md) | Fixed-order limit in Sendov's Conjecture 5 ($\lim_{n \to \infty} \rho_{n, s} = 1$ for all $s \ge 1$) and two-sided quantitative bounds for higher-derivative Sendov radii | |
| [HigherDimErdosSzekeres](HigherDimErdosSzekeres/README.md) | Higher-dimensional Erdős–Szekeres and convex-hole lower bounds ($g^{(5)}(9), h^{(5)}(9), g^{(4)}(8), h^{(4)}(8) \ge 13$) | [`PALOMAR-2026-12-05-000096`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000096&version=1) |
| [HypercubeC6Turan](HypercubeC6Turan/README.md) | Hypercube $C_6$ edge Turán density upper bound ($\pi_e(C_6) \le \frac{36{,}037{,}459}{100{,}663{,}296}$) | [`PALOMAR-2026-12-03-000065`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000065&version=1) |
| [JacobianConjecture](JacobianConjecture/README.md) | Integral-exponent case of `[GGV1]` Theorem 2.6 (`central`) and Homogeneous Joseph Lemma 2.2, `esquina(3)` direction determination, polynomial-Laurent GGHV Proposition 4.3 reduction, and pre-inversion Cases (a)/(b) exclusion at degree pair $(72, 108)$ | |
| [JacobiCubePartialSums](JacobiCubePartialSums/README.md) | Real zeros of the partial sums of Jacobi's cube identity (Vishnyakova's AimPL Conjecture 8.1) | |
| [JensenRenyiConvexity](JensenRenyiConvexity/README.md) | Exact joint-convexity classification ($\alpha = 1$), Ben Hamza–Krim refutation, and $\frac{1}{2}\log d + O_\alpha(1)$ convexity-defect bounds for classical Jensen–Rényi divergence | |
| [KaryLegendrePairs](KaryLegendrePairs/README.md) | Composite $k$-ary Legendre pairs | |
| [KissingNumberObstructions](KissingNumberObstructions/README.md) | Quantitative near-antipodal stability ($5 \le d \le 8$), above-record antipodal pair caps in $\mathbb{R}^6$ and $\mathbb{R}^7$, and integration-free exact antipodal kissing numbers ($\tau_{\mathrm{ant}}(5..8) = 40, 72, 126, 240$) | |
| [KriesellMinimallyTough](KriesellMinimallyTough/README.md) | Universal minimum-degree bound for minimally unit-tough graphs | [`PALOMAR-2026-12-06-000009`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000009&version=1) |
| [KroneckerSDP](KroneckerSDP/README.md) | Reusable rational Kronecker-product PSD certificate engine | |
| [KrzyzUniformBound](KrzyzUniformBound/README.md) | Eighth-coefficient bound $|a_8| < \frac{19}{25}$ globally ($< \frac{2}{e}$ outside $|f(0)| \in (e^{-27/8}, e^{-181/200})$) and uniform all-$n$ bound $|a_n| < \frac{85084}{100000}$ for Krzyż's conjecture | [`PALOMAR-2026-12-03-000074`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000074&version=1) (v1: $<\frac{86587}{100000}$) |
| [KuperbergQuadrilateral](KuperbergQuadrilateral/README.md) | Kuperberg's quadrilateral conjecture bound $\mathrm{Area}(Q) \le \frac{141}{100}\mathrm{Area}(K)$ | [`PALOMAR-2026-12-05-000045`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000045&version=1) |
| [LatinTableauConjecture](LatinTableauConjecture/README.md) | Latin Tableau Conjecture for Young diagrams with at most two part sizes | |
| [LaurentLocalPerturbations](LaurentLocalPerturbations/README.md) | Counterexample to the first equality of Böttcher–Embree–Lindner Conjecture 7.4 for locally perturbed Laurent operators | |
| [LefschetzMatrixDeterminantDegree](LefschetzMatrixDeterminantDegree/README.md) | Determinant degree of the weak Lefschetz matrix family | |
| [LinearAlternatingPseudoRotations](LinearAlternatingPseudoRotations/README.md) | Two-sided linear bounds on alternating labels in ultra-formal pseudo-rotations, answering the order-of-growth part of Çineli–Ginzburg–Gürel Remark 6.4 | |
| [LuQiKengBergmanZeros](LuQiKengBergmanZeros/README.md) | Bergman kernel zeros on convex and strongly convex real-analytic domains in $\mathbb{C}^2$ | [`PALOMAR-2026-12-05-000038`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000038&version=1) |
| [MatrixGeneralizedCommutator](MatrixGeneralizedCommutator/README.md) | Generalized commutators on matrix algebras $M_n(F)$ | |
| [MetacyclicGroupDeterminants](MetacyclicGroupDeterminants/README.md) | Integer group determinants for $C_{p^2} \rtimes C_p$ | |
| [ModularIsomorphismVarieties](ModularIsomorphismVarieties/README.md) | Modular isomorphism varieties in characteristic two | |
| [MooreGraphDegree57](MooreGraphDegree57/README.md) | Exclusion of all abelian order-$135$ automorphism subgroups ($C_{135}, C_{45} \times C_3, C_{15} \times C_3^2$), pure-$\mathbb{Z}$ Brauer trace–rank laws ($p \in \{2, 7, 11, 13, 19\}$), odd-order subgroup obstructions across orders $21, 39, 49, 57, 75, 147, 171, 275, 375$, and universal order-$135$ Petersen-core structure for a degree-$57$ Moore graph | |
| [MoserWormProblem](MoserWormProblem/README.md) | Moser's worm problem: mirror-symmetric kite $SE(2)$ universal cover bound ($\mu_{\mathrm{conv}}^{SE(2)} \le \frac{6586486847528767067}{25548294529600000000} \approx 0.257805$) and chirality obstruction to $E(2) \to SE(2)$ transfer | |
| [MulticolorRamsey](MulticolorRamsey/README.md) | Four-vertex certificates for multicolor Ramsey upper bounds, including $R(4,5,5) \le 1201$ and $R(3,6,6) \le 1330$ under explicit literature hypotheses | |
| [MultipartiteQuadrilateralRamsey](MultipartiteQuadrilateralRamsey/README.md) | Three-color quadrilateral Ramsey thresholds for balanced multipartite graphs, including $r_5(C_4,3)=4$ and $r_6(C_4,3)=3$, with explicit lower-bound colorings | |
| [MultiplicativeComplexity](MultiplicativeComplexity/Basic.lean) | Multiplicative complexity separations and output projections | |
| [NumberFieldSubexponentialAbc](NumberFieldSubexponentialAbc/README.md) | Subexponential $abc$ inequality over every fixed number field $K$, with $h_K(x)\le C_{K,\varepsilon}\exp(\varepsilon r_K(x))$ for each $\varepsilon>0$ and normalized logarithmic radical $r_K(x)$ | |
| [OddNearMdsPglCodes](OddNearMdsPglCodes/README.md) | Odd-characteristic $\mathrm{PGL}(2, q)$-invariant near-MDS codes | |
| [OnlineListEdgeColouring](OnlineListEdgeColouring/Main.lean) | Disproof of Schauz's online list edge colouring conjecture via $G_8$ separation | |
| [OpaqueSets](OpaqueSets/README.md) | Planar opaque set lower bounds for the square, disk, and equilateral triangle | [`PALOMAR-2026-12-05-000065`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000065&version=1) |
| [OpenlyDisjointCycles](OpenlyDisjointCycles/README.md) | Openly disjoint cycles in regular digraphs: uncapped transitive-chain family $D^*(b, l)$ and sub-$(3 - \sqrt{5})$ quartic asymptotic bound $C^* \approx 0.761819594$ | |
| [ParitySeparatedPartitions](ParitySeparatedPartitions/README.md) | Parity-separated integer partitions | |
| [PartialPetrial](PartialPetrial/PathExtension.lean) | Partial Petrial path extension and Schur corank | |
| [PermanentalStars](PermanentalStars/README.md) | Permanental stars direct-sum disproof and edge classification | |
| [PermRootParity](PermRootParity/README.md) | Parity of $k$-th roots of permutations | |
| [PlanarSignUncertainty](PlanarSignUncertainty/README.md) | Upper bound $A_+(2) \le 3021/4000$ for the planar positive sign uncertainty constant | |
| [PlanarUnitDistanceFractionalBound](PlanarUnitDistanceFractionalBound/README.md) | Two-fold seven-colorability and fractional chromatic bound $\chi_f(G) \le 7/2$ for all planar unit-distance graphs on $\|V\| \le 11$ vertices ($n^* \ge 12$) | |
| [PolytopeInvariants](PolytopeInvariants/README.md) | Free-sum rank of centered convex polytopes | |
| [PostHocOraclePowerLoss](PostHocOraclePowerLoss/README.md) | Exact minimax power loss $\frac{1 - a/b}{4}$ for post-hoc significance levels on a menu $A \subseteq (0, 1]$ with $a = \inf A$ and $b = \sup A$ | |
| [PostnikovStanley](PostnikovStanley/README.md) | Single-chain Newton polytopes of Postnikov–Stanley polynomials | |
| [ProjectivePlaneOrderTwelve](ProjectivePlaneOrderTwelve/README.md) | Sharp $8$/$10$ classification of two-bounded order-$3$ subplane families in $S(2, 4, 40)$ (universal cap $\le 10$, abstract Barlotti $9 \to 10$ extension, Witt–Möbius $S(3, 4, 10)$ rigidity to $\mathrm{PG}(3, 3)$, sharp non-$\mathrm{PG}(3, 3)$ cap $\le 8$), and conditional lift to maximal $(40, 4)$-arcs in projective planes of order $12$ | |
| [PropertyD](PropertyD/README.md) | Property $\mathcal{D}$ in finite groups | |
| [QuadraticKreissPowerBounds](QuadraticKreissPowerBounds/README.md) | Sharp fixed-$K$ quadratic Kreiss power bound $P_2(2, K) = 2(K + \sqrt{K^2 - 1})$, $C_2(2) = 4$, and $C(2) \le \frac{128599}{25920} < 5$ | |
| [QuadraticPermutationEquivalence](QuadraticPermutationEquivalence/README.md) | Quadratic permutation equivalence and fiberwise-linear shears | |
| [RadoBallCovering](RadoBallCovering/README.md) | Radó's congruent unit-ball covering bounds in $\mathbb{R}^3$ and general dimensions | [`PALOMAR-2026-12-05-000039`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000039&version=1) |
| [RadoBoundedness](RadoBoundedness/README.md) | Three-variable Rado boundedness ($\mathrm{minColours}(a) \le 12$) | |
| [RadoDiskCovering](RadoDiskCovering/README.md) | Radó's unit-disk covering lower bound $f(B^2) \ge 571/2500$ | [`PALOMAR-2026-12-05-000039`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000039&version=1) |
| [RadoLatticeCovering](RadoLatticeCovering/README.md) | Universal non-sharpness of Blichfeldt's bound for all $d \ge 2$ and $D_4$/$E_8$ records | [`PALOMAR-2026-12-05-000039`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000039&version=1) |
| [RadoModular](RadoModular/README.md) | Rado boundedness modulo a prime in fixed characteristic | |
| [ReciprocalGammaLogConcavity](ReciprocalGammaLogConcavity/README.md) | Sharp positive-parameter classification for reciprocal Gamma Turánians | |
| [RepeatedFrameMinimizers](RepeatedFrameMinimizers/README.md) | Transition exponent for balanced repetitions of an orthonormal basis | |
| [RyserLatinSquareTransversal](RyserLatinSquareTransversal/README.md) | Integer weights on Latin squares and transversal extensions under prime-order autotopisms | |
| [ShortestShadowPathsOnCubes](ShortestShadowPathsOnCubes/Challenge.lean) | Shortest shadow paths on realized combinatorial $d$-cubes (Black Open Problem 3.5) | [`PALOMAR-2026-12-06-000010`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000010&version=1) |
| [SidonDistinctDistanceConstant](SidonDistinctDistanceConstant/README.md) | Every positive Sidon set has reciprocal sum at most $2.189998999999$, improving the published upper bound $2.247307$ for the distinct distance constant | |
| [SphericalSoftPacking](SphericalSoftPacking/README.md) | Spherical soft-packing energy in the orthoplex-bound range | |
| [StochasticVotingAcyclicity](StochasticVotingAcyclicity/README.md) | Acyclicity of strictly beneficial structural transitions under simple voting | |
| [SunflowerBounds](SunflowerBounds/README.md) | Upper and lower bounds for rank-3 sunflower-free families ($86 \le f(3, 5) \le 132$, $f(3, 6) \le 232$, $266 \le f(3, 7) \le 417$) | |
| [TetrahedronPackingDensity](TetrahedronPackingDensity/README.md) | Congruent regular-tetrahedron packing density upper bound in $\mathbb{R}^3$ ($\le 1 - 3 \times 10^{-12}$, arbitrary rotations) | |
| [ThirteenBlockTripleCoverings](ThirteenBlockTripleCoverings/README.md) | Fractional $52/27$ thirteen-block triple-covering obstruction, infinite exact family $C(2k - c, k, 3) = 14$ ($2k \ge 27c$, $c \ge 2$), and $C(79, 41, 3) = 14$ | |
| [ToeplitzSpectralValueJumps](ToeplitzSpectralValueJumps/README.md) | Disproof of Böttcher–Grudsky Conjecture 2.3, sharp Laurent band span 3 threshold, and exact hole-selection criterion for analytic polynomial Toeplitz operators | |
| [TolerantRadon](TolerantRadon/README.md) | Finite tolerant Radon bounds and counterexamples to the generalized McMullen formula | |
| [TolerantTverberg](TolerantTverberg/README.md) | Universal lower bound for tolerant Tverberg numbers | |
| [TotalColoringIndependentBlowups](TotalColoringIndependentBlowups/README.md) | Block-list edge coloring, prescribed-base total coloring, and sharp one-factorization threshold of independent blowups | |
| [TransferKrullPositiveSemirings](TransferKrullPositiveSemirings/README.md) | Transfer Krull positive semirings | |
| [UnitDistanceDensity3D](UnitDistanceDensity3D/README.md) | Unconditional upper density bound $m_1(\mathbb{R}^3) \le \frac{185537}{1250000} = 0.1484296 < \frac{14843}{100000}$ for all Lebesgue-measurable unit-distance-avoiding sets in $\mathbb{R}^3$ | |
| [UnitDistanceDensity4D](UnitDistanceDensity4D/README.md) | Unconditional upper density bound $m_1(\mathbb{R}^4) \le \frac{447209}{5000000} = 0.0894418 < \frac{44721}{500000}$ and measurable chromatic lower bound $\chi_m(\mathbb{R}^4) \ge 12$ | |
| [UnitDistanceDensity7D](UnitDistanceDensity7D/README.md) | Unconditional upper density bound $m_1(\mathbb{R}^7) \le \frac{1833}{200000} = 0.009165 < \frac{917}{100000}$ and measurable chromatic lower bound $\chi_m(\mathbb{R}^7) \ge 110$ | |
| [VossCycles](VossCycles/README.md) | Disproof at $k = 5$ of Voss's 1991 cycle conjecture | |
| [WeaklyZeroDivisorConnectivity](WeaklyZeroDivisorConnectivity/README.md) | Vertex connectivity of weakly zero-divisor graphs of commutative rings | |
| [WeakTilingSmallIntegerSets](WeakTilingSmallIntegerSets/README.md) | Cyclic weak tiles of at most seven elements, anchored cyclotomic divisors, and prime-power cyclic groups | |
| [WellCoveredCartesianSquares](WellCoveredCartesianSquares/README.md) | Characterization of well-covered Cartesian squares | |
| [WellCoveredPrisms](WellCoveredPrisms/Classification.lean) | Classification of triangle-free well-covered prisms | |
| [WilfKunzCertificates](WilfKunzCertificates/README.md) | Strict asymptotic Wilf density gap, finiteness of Wilf counterexamples at every fixed embedding dimension, and negative answer to Zhai's limiting density equality question | |
| [ZarembaHyperbinaryRadical](ZarembaHyperbinaryRadical/README.md) | Universal seed-reduced and hyperbinary radical bounds $\operatorname{srad}^*(q) \le \max(\operatorname{hrad}(q) - 1, 3) \le \max(\operatorname{brad}(q) - 1, 3)$ strictly sharpening Shulga's $\operatorname{rad}(q) - 1$ bound for Zaremba's conjecture, with exact hyperbinary thresholds at bounds $3$, $4$, and $5$ | |
