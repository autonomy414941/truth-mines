# Quantum Information, Channels, Entropy, and Separability

## Scope

This directory provides finite-dimensional quantum information foundations under namespace
`TruthMines.Core.InformationTheory.Quantum`, covering quantum channels and data processing,
Lieb concavity and strong subadditivity of von Neumann entropy, and bipartite separability and
positive-map decomposability:

- **`DensityAndPartialTrace.lean`**: Finite-dimensional density operators `DensityMatrix ι`
  (with pure, basis, uniform, unitary-conjugated, Kronecker product via Mathlib's
  `Matrix.PosSemidef.kronecker`, and marginal states), canonical bipartite partial traces
  `partialTraceRight` / `partialTraceLeft` (reused directly by
  `TruthMines/Results/AbsolutePPTSeparability`) with Hilbert–Schmidt adjoint duality
  (`hsInner_partialTraceRight`, `hsInner_partialTraceLeft` — track interface for Target 2
  relative-entropy and many-body local observable duality), positivity preservation
  (including positive definiteness under the right partial trace over a nonempty factor), and
  Target 2 groundwork for von Neumann spectral entropy `DensityMatrix.vonNeumannEntropy` bridged
  directly to `TruthMines.Core.InformationTheory.Law` (`0 ≤ S(ρ) ≤ log |ι|`, unitary invariance,
  and `S(ρ) = 0 ↔ ρ² = ρ`).
- **`ComplementTwirl.lean`**: A single family of signed-permutation unitaries realizes the
  normalized complementary partial trace as an average of unitary conjugations, uniformly
  for every input matrix. Both relative-entropy monotonicity and finite-volume observable
  localization use this same theorem.
- **`ChoiKraus.lean`**: Positive (`IsPositiveMap`), completely positive (`IsCompletelyPositive`),
  and trace-preserving (`IsTracePreserving`) superoperators, the star-algebra block equivalence
  `cstarBlockStarAlgEquiv` (`CStarMatrix α α (Matrix ι ι ℂ) ≃⋆ₐ[ℂ] Matrix (α × ι) (α × ι) ℂ`) and
  exact interoperability equivalence `isCompletelyPositive_iff_exists_completelyPositiveMap` with
  Mathlib's `CompletelyPositiveMap` (`Matrix ι ι ℂ →CP Matrix κ κ ℂ`), the Choi matrix `choiMatrix`,
  Kraus superoperators `krausSuperop`, **Choi's Theorem**
  (`isCompletelyPositive_iff_choiMatrix_posSemidef` and `isCompletelyPositive_iff_exists_kraus` with
  Kraus rank `r ≤ |ι| · |κ|`), the Kraus trace-preservation criterion
  `isTracePreserving_krausSuperop_iff` (`∑_r K_rᴴ K_r = I`), and packaged CPTP maps
  `QuantumChannel ι κ` (implementing `LinearMapClass` and `CompletelyPositiveMapClass`, closed under
  identity, composition, unitary conjugation, and partial trace).
- **`Stinespring.lean`**: Isometric matrices `IsIsometryMatrix`, Stinespring dilation and
  complementary superoperators (`stinespringSuperop`, `complementarySuperop`,
  `QuantumChannel.complementaryOfStinespring` — track interface for degradable / coherent-information
  channel capacity bounds), **Stinespring's Representation of Completely Positive Maps**
  (`isCompletelyPositive_iff_exists_stinespring` with `r ≤ |ι| · |κ|`), **Isometric Stinespring
  Dilation of CPTP Channels** (`isCPTP_iff_exists_isometry_stinespring` with `Vᴴ * V = 1`), and
  square-unitary environment dilation `QuantumChannel.exists_unitary_dilation`.
- **`TraceDistance.lean`**: Spectral bridge (`cfc_posPart_eq_spectral`, `cfc_negPart_eq_spectral`)
  to Mathlib's continuous-functional-calculus Jordan–Hahn parts `H⁺` and `H⁻`, Hermitian trace
  norm `hermitianTraceNorm` with unitary variational characterization and unitary invariance,
  quantum effects `IsQuantumEffect`, trace distance `traceDistance ρ σ = ½ ‖ρ - σ‖₁` (metric
  axioms, `[0, 1]` bound, **Holevo–Helstrom Variational Theorem**
  `re_hsInner_effect_sub_le_traceDistance` / `re_hsInner_posProj_sub_eq_traceDistance`),
  Hermiticity preservation of positive maps `IsPositiveMap.isHermitian`, and **Ruskai's Trace-Norm
  and Trace-Distance Contractivity** for arbitrary positive trace-preserving maps and CPTP
  `QuantumChannel`s (`hermitianTraceNorm_apply_le_of_positive_tracePreserving`,
  `traceDistance_mapPositiveTracePreserving_le`, `QuantumChannel.traceDistance_le`).
- **`UhlmannFidelity.lean`**: Spectral characterization `cfc_sqrt_eq_spectral` of Mathlib's
  `CFC.sqrt`, unitary polar decomposition `exists_unitary_polar_right`, root and squared Uhlmann
  fidelity (`rootFidelity`, `uhlmannFidelity`) built directly on `CFC.sqrt`, **Uhlmann's
  Purification Theorem** in both matrix and vector forms
  (`norm_trace_purification_le_rootFidelity`, `exists_purification_eq_rootFidelity`,
  `norm_inner_vector_purification_le_rootFidelity`, `exists_vector_purification_eq_rootFidelity`),
  symmetry, `[0, 1]` bounds, normalization and faithfulness (`rootFidelity_self`,
  `rootFidelity_eq_one_iff`, `uhlmannFidelity_eq_one_iff`), unitary invariance, **Quantum
  Data-Processing Monotonicity of Uhlmann Fidelity** (`QuantumChannel.rootFidelity_le`,
  `QuantumChannel.uhlmannFidelity_le`), and the **Fuchs–van de Graaf Upper Inequality**
  (`traceDistance_sq_add_uhlmannFidelity_le_one`, `traceDistance_le_sqrt_one_sub_uhlmannFidelity`).
- **`SchmidtDecomposition.lean`**: Matrix singular value decomposition
  (`Matrix.exists_svd`: `A = W * diagonal s * Uᴴ` with `U` unitary, `s ≥ 0`,
  `Wᴴ * W` the diagonal support projection of `s`, and
  `Aᴴ * A = U * diagonal (s ^ 2) * Uᴴ`), the **Schmidt Decomposition** of a
  bipartite vector (`exists_schmidt_decomposition`), identification of the
  marginals of a pure bipartite state with the Gram matrices of its coefficient
  matrix (`DensityMatrix.marginalLeft_pureVec`, `DensityMatrix.marginalRight_pureVec`),
  equality of their nonzero eigenvalues with multiplicity
  (`DensityMatrix.filter_ne_zero_roots_marginalLeft_pureVec`), and equality of
  their von Neumann entropies (`DensityMatrix.vonNeumannEntropy_marginalLeft_pureVec`),
  so the entanglement entropy of a pure bipartite state is well defined.

- **`GeometricMean.lean`**: Kubo–Ando operator geometric mean `geomMean`, its Riccati identity,
  the Pusz–Woronowicz extremal theorem, and joint monotonicity and concavity on positive-definite
  matrices (`geomMean_mono`, `geomMean_concave`).
- **`LiebConcavity.lean`**: the complementary-exponent case of Lieb's joint concavity theorem
  (Lieb 1973, Corollary 1.1), in Kronecker operator and rectangular trace forms
  (`lieb_concavity_kronecker`, `lieb_concavity_trace`), and its Wigner–Yanase–Dyson trace
  specialization (`wigner_yanase_dyson_trace_concave`).
- **`RelativeEntropy.lean`**: Umegaki relative entropy on positive-definite matrices
  (`posDefRelativeEntropy`), joint convexity (`posDefRelativeEntropy_convex`), monotonicity under
  either partial trace (`posDefRelativeEntropy_partialTraceRight_le`,
  `posDefRelativeEntropy_partialTraceLeft_le`), and the equal-trace case of Klein's inequality
  (`posDefRelativeEntropy_nonneg_of_trace_eq`). This module treats positive-definite matrices,
  not arbitrary quantum channels.
- **`StrongSubadditivity.lean`**: Lieb–Ruskai strong subadditivity
  (`DensityMatrix.vonNeumannEntropy_strongSubadditivity`) and weak monotonicity
  (`DensityMatrix.vonNeumannEntropy_weakMonotonicity`) for every finite tripartite density
  matrix. The second inequality applies the first to a purification and uses the equality of
  complementary pure-state marginal entropies. Both inequalities also hold for arbitrary
  positive semidefinite matrices, without trace normalization
  (`matrixVonNeumannTraceEntropy_liebRuskai`).
- **`RelativeEntropyDataProcessing.lean`**: extended-real Umegaki relative entropy for
  arbitrary positive semidefinite matrices, with a finite trace-log branch on supported
  pairs and positive infinity otherwise (`matrixUmegakiRelativeEntropy`). Lindblad's
  data processing holds under any native CPTP channel
  (`QuantumChannel.matrixUmegakiRelativeEntropy_le`).
- **`Holevo.lean`**: finite ensembles and finite-outcome POVMs, their native CPTP
  measurement channels and Born-probability laws, and the **Holevo information bound**
  (`holevo_bound`): label–outcome mutual information is at most the mean-state
  entropy minus the average entropy of the ensemble members.


## Native binary Pauli and Clifford theory

- [Stabilizer](Stabilizer/README.md): actual Hermitian Pauli strings on
  finite qubit registers, binary symplectic commutation, Parseval completeness,
  signed-Pauli unitary normalizers, concrete H/S and binary linear-permutation
  gates, and constructive Clifford normalization of Darboux and isotropic frames.

## Separability and Positive-Map Decomposability (`Separability/`)

Under `TruthMines/Core/InformationTheory/Quantum/Separability/` (in namespace
`TruthMines.Core.InformationTheory.Quantum`), extending `ChoiKraus.lean` (`liftLeft`, `choiMatrix`,
`IsPositiveMap`, `IsCompletelyPositive`, `apply_eq_sum_choiMatrix`,
`isCompletelyPositive_iff_choiMatrix_posSemidef`) and `DensityAndPartialTrace.lean`:

- **`Separability/Basic.lean`**: Rank-one outer products `pureProj` (via Mathlib's
  `Matrix.vecMulVec`), local congruences `localCongruence` (via Mathlib's Kronecker product `⊗ₖ`
  and `TruthMines.Core.NumberTheory.Transcendence.Groups.vecTensor`), partial transposition
  (`partialTransposeB`, `partialTransposeA`),
  the positive-partial-transpose predicate `IsPPT` (`isPPT_iff_partialTransposeA`,
  `isPPT_localCongruence`), Schmidt rank `HasSchmidtRankAtMost`, unnormalized Terhal–Horodecki
  Schmidt-number cones `InSchmidtCone k`, separability `IsSeparable` (`InSchmidtCone 1`),
  **Peres's PPT criterion** (`isSeparable_isPPT`), and isometric bipartite embeddings
  `embedBipartite`.
- **`Separability/Duality.lean`**: `k`-positivity `IsKPositive k` defined directly via
  `liftLeft (Fin k)`, bridged cleanly to `ChoiKraus.IsPositiveMap`
  (`isKPositive_one_iff_isPositiveMap`) and `ChoiKraus.IsCompletelyPositive`
  (`forall_isKPositive_iff_isCompletelyPositive`), decomposable maps `IsDecomposableMap`
  (`isDecomposableMap_iff_exists_posSemidef`), Choi tensor-factor swap duality (`swapChoiMap`,
  `isKPositive_swapChoiMap_iff`, `isDecomposableMap_swapChoiMap_iff`), and two-way
  **Terhal–Horodecki duality** (`isKPositive_iff_choiMatrix_dotProduct_nonneg`,
  `isKPositive_iff_trace_choiMatrix_mul_nonneg`).
- **`Separability/ConeSeparation.lean`**: Finite-dimensional closedness of `InSchmidtCone k` and
  the decomposable Choi cone, Frobenius closest-point hyperplane separation, and universal
  finite-dimensional biconjugate duality
  (`inSchmidtCone_iff_forall_isKPositive_trace_nonneg`,
  `isDecomposableMap_iff_forall_isPPT_trace_nonneg`,
  `forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone`, and its `k = 1`
  specialization `forall_isPositiveMap_isDecomposableMap_iff_forall_isPPT_isSeparable`).
- **`Separability/SchurReduction.lean`**: `k × k` compression characterization of `k`-positivity
  (`compressMap`, `isKPositive_iff_forall_compressMap_isCompletelyPositive`) and `2 ⊗ n`
  product-kernel PPT Schur reduction (`twoByN_ppt_schur_reduction`,
  `twoByN_ppt_product_kernel_peel`, `isSeparable_twoByTwo_of_product_kernel`).
- **`Separability/ChoiPeelOff.lean`**: Spectral Moore–Penrose pseudoinverse `psdPseudoInv` for
  Hermitian matrices, general block-PSD Schur complement (`posSemidef_fromBlocks_iff_schur`),
  **Choi / Yang–Leung–Tang `(r + 1)`-positive peel-off** (`choi_peelOff_kPositive`), and the
  dimension-drop theorem (`twoPositive_decomposable_of_onePositive_decomposable`).
- **`Separability/TwoQubit.lean`**: **Peres–Horodecki `2 ⊗ 2` PPT separability**
  (`isSeparable_of_isPPT_twoByTwo`), **Størmer's `M_2(ℂ) → M_2(ℂ)` positive-map decomposability
  theorem** (`isDecomposableMap_of_isPositive_fin2_fin2` and
  `isDecomposableMap_of_isOnePositive_fin2_fin2`), and `2 ⊗ (n + 1)` product-kernel compression.
- **`Separability/WoronowiczAndQutrit.lean`**: **Woronowicz / Horodecki `2 ⊗ 3` and `3 ⊗ 2`
  positive-map decomposability and PPT separability** (`isSeparable_of_isPPT_twoByThree`,
  `isSeparable_of_isPPT_threeByTwo`, `isDecomposableMap_of_isPositive_fin2_fin3`,
  `isDecomposableMap_of_isOnePositive_fin2_fin3`, `isDecomposableMap_of_isPositive_fin3_fin2`,
  `isDecomposableMap_of_isOnePositive_fin3_fin2`), and **Yang–Leung–Tang (2016, Theorem 3.2
  and Corollary 3.6 / Remark 3.7, resolving the Sanpera–Bruß–Lewenstein 2001 conjecture)
  `3 ⊗ 3` `2`-positive decomposability and PPT Schmidt-number-`≤ 2` theorems**
  (`isDecomposableMap_of_isTwoPositive_fin3_fin3`, `inSchmidtCone_two_of_isPPT_fin3_fin3`).

## Mathematical References

- Man-Duen Choi, *"Completely positive linear maps on complex matrices"*, Linear Algebra and its
  Applications **10** (1975), 285–290, <https://doi.org/10.1016/0024-3795(75)90075-0>.
- W. Forrest Stinespring, *"Positive functions on $C^*$-algebras"*, Proceedings of the American
  Mathematical Society **6** (1955), 211–216, <https://doi.org/10.2307/2032342>.
- Carl W. Helstrom, *"Quantum detection and estimation theory"*, Journal of Statistical Physics
  **1** (1969), 231–252, <https://doi.org/10.1007/BF01007479>.
- Alexander S. Holevo, *"Statistical decision theory for quantum systems"*, Journal of
  Multivariate Analysis **3** (1973), 337–394, <https://doi.org/10.1016/0047-259X(73)90028-6>.
- Alexander S. Holevo, *"Bounds for the Quantity of Information Transmitted by a Quantum
  Communication Channel"*, Problems of Information Transmission **9** (1973), 177–183,
  <https://www.mathnet.ru/eng/ppi/v9/i3/p3>.
- Mary Beth Ruskai, *"Beyond strong subadditivity? Improved bounds on the contraction of
  generalized relative entropy"*, Reviews in Mathematical Physics **6** (1994), 1147–1161,
  <https://doi.org/10.1142/S0129055X94000407>.
- Armin Uhlmann, *"The 'transition probability' in the state space of a $^*$-algebra"*, Reports
  on Mathematical Physics **9** (1976), 273–279, <https://doi.org/10.1016/0034-4877(76)90060-4>.
- Christopher A. Fuchs and Jeroen van de Graaf, *"Cryptographic distinguishability measures for
  quantum-mechanical states"*, IEEE Transactions on Information Theory **45** (1999), 1216–1227,
  <https://doi.org/10.1109/18.761271>.
- Erhard Schmidt, *"Zur Theorie der linearen und nichtlinearen Integralgleichungen"*,
  Mathematische Annalen **63** (1907), 433–476.
- Michael A. Nielsen and Isaac L. Chuang, *Quantum Computation and Quantum Information*,
  Cambridge University Press (2010), Theorem 2.5 and §2.5.
- Elliott H. Lieb, *"Convex trace functions and the Wigner–Yanase–Dyson conjecture"*, Advances
  in Mathematics **11** (1973), 267–288, <https://doi.org/10.1016/0001-8708(73)90011-X>.
- Elliott H. Lieb and Mary Beth Ruskai, *"Proof of the strong subadditivity of quantum-mechanical
  entropy"*, Journal of Mathematical Physics **14** (1973), 1938–1941, Theorem 2(i)–(ii),
  <https://doi.org/10.1063/1.1666274>.
- Tsuyoshi Ando, *"Concavity of certain maps on positive definite matrices and applications
  to Hadamard products"*, Linear Algebra and its Applications **26** (1979), 203–241,
  <https://doi.org/10.1016/0024-3795(79)90179-4>.
- Göran Lindblad, *"Completely positive maps and entropy inequalities"*, Communications in
  Mathematical Physics **40** (1975), 147–151, <https://doi.org/10.1007/BF01609396>.
- Hisaharu Umegaki, *"Conditional expectation in an operator algebra. IV. Entropy and
  information"*, Kodai Mathematical Seminar Reports **14** (1962), 59–85,
  <https://doi.org/10.2996/kmj/1138844604>.
- Erling Størmer, *"Positive linear maps of operator algebras"*, Acta Mathematica **110**
  (1963), 233–278, <https://doi.org/10.1007/BF02391860>.
- Stanisław L. Woronowicz, *"Positive maps of low dimensional matrix algebras"*, Reports on
  Mathematical Physics **10** (1976), 165–183, <https://doi.org/10.1016/0034-4877(76)90038-0>.
- Asher Peres, *"Separability Criterion for Density Matrices"*, Physical Review Letters **77**
  (1996), 1413–1415, <https://doi.org/10.1103/PhysRevLett.77.1413>.
- Michał Horodecki, Paweł Horodecki, and Ryszard Horodecki, *"Separability of mixed states:
  necessary and sufficient conditions"*, Physics Letters A **223** (1996), 1–8,
  <https://doi.org/10.1016/S0375-9601(96)00706-2>.
- Barbara M. Terhal and Paweł Horodecki, *"Schmidt number for density matrices"*, Physical Review A
  **61** (2000), 040301(R), <https://doi.org/10.1103/PhysRevA.61.040301>.
- Anna Sanpera, Dagmar Bruß, and Maciej Lewenstein, *"Schmidt-number witnesses and bound
  entanglement"*, Physical Review A **63** (2001), 050301,
  <https://doi.org/10.1103/PhysRevA.63.050301>.
- Yu Yang, Denny H. Leung, and Wai-Shing Tang, *"All 2-positive linear maps from $M_3(\mathbb{C})$
  to $M_3(\mathbb{C})$ are decomposable"*, Linear Algebra and its Applications **503** (2016),
  233–247, <https://doi.org/10.1016/j.laa.2016.03.050>.
