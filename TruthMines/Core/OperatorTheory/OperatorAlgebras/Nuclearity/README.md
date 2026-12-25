# Nuclearity, CPAP, Arveson Extension, and Choi–Effros Lifting

Shared Lean 4 infrastructure for Track 11 (`operator-algebras-ktheory`, item 1, part 2) in
[FOUNDATIONS.md](../../../FOUNDATIONS.md): the completely positive approximation property (CPAP),
Arveson's extension theorem for operator systems, permanence properties of CPAP (including
commutative C*-algebras and dense directed unions), Arveson's quasicentral approximate unit
theorem, and the Choi–Effros lifting theorem for separable unital C*-algebras with CPAP.

All modules build directly on Mathlib's `CStarAlgebra`, `CStarMatrix`, `CompletelyPositiveMap`,
`ContinuousFunctionalCalculus`, `PartitionOfUnity`, `WeakDual`, and `approximateUnit`, and on
[CStarGNS](../CStarGNS/README.md) (`States`, `Representation`, `GNS`, `CompletePositivity`,
`Stinespring`). Every theorem is proved in Lean's kernel using only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.

## Modules

| Module | Contents |
| --- | --- |
| [CPAP.lean](CPAP.lean) | Core CP/CPC/UCP API reusing `CompletelyPositiveMap` (`IsCPC`, `IsUCP`, `isCPC_iff_norm_one_le_one`, `isCPC_iff_map_one_le_one`, `cpId`, `cpComp`, `cpZero`, `cpAdd`, `cpOfStarAlgHom`, `cpRankOne`, `cpConj`, `cpOfTendsto`, `cpMapMatrix`, `IsCPC.mapMatrix`), matrix positivity utilities (`cstarMatrixMapStarAlgHom`, `cstarMatrix_nonneg_iff_of_injective_rep`, `cpOfUniversalKernel`, `cstarMatrix_complex_nonneg_iff`, `cstarMatrixNestedEquiv` [generalizing the entries of `cstarBlockStarAlgEquiv` in `InformationTheory.Quantum.ChoiKraus` to arbitrary C*-algebras while specializing indices to `Fin m` and `Fin k`; distinct from `matMulEquiv` in `CStarKTheory/MatrixBasic.lean` in using `Fin m × Fin k` indices on `CStarMatrix` with its C*-order; `cstarMatrixMapStarAlgHom` transports `CStarKTheory.mapMat` through `CStarMatrix.ofMatrixStarAlgEquiv`], `cstarMatrixProdEquiv`, `cstarMatrix_sum_apply`, `cstarMatrix_norm_le_sum_norm`), matrix diagonal vector states and normalized trace states (`diagState`, `normTraceState`), and the definitions `HasCPAP` / `HasUCPAP` with their equivalence `hasCPAP_iff_hasUCPAP` for unital C*-algebras (Brown–Ozawa, Proposition 2.2.6 & Definition 2.3.1). |
| [Arveson.lean](Arveson.lean) | Unital operator systems (`OperatorSystem`, `OperatorSystem.ofStarSubalgebra`, `OperatorSystem.matrix`, `IsPositiveOnSystem`, `IsCPOnSystem`), Hahn–Banach extension of positive linear functionals (`exists_positiveLinearMap_extension`), Arveson's extension theorem for matrix codomains (`arveson_extension_matrix`, `arveson_extension_matrix_of_subalgebra`), and Arveson's full extension theorem `arveson_extension` into `H →L[ℂ] H` for any complete complex Hilbert space `H` via finite-dimensional compressions and weak-operator compactness (Arveson 1969, Theorem 1.2.3; Paulsen, Theorem 7.5; Brown–Ozawa, Theorem 1.6.1). |
| [Permanence.lean](Permanence.lean) | Matrix algebras (`hasUCPAP_matrix`, `hasCPAP_matrix`), invariance under `≃⋆ₐ[ℂ]` (`hasUCPAP_of_starAlgEquiv`, `hasCPAP_of_starAlgEquiv`), CPC/UCP retracts and conditional expectations (`hasCPAP_of_retract`, `hasUCPAP_of_retract`, `hasCPAP_of_conditionalExpectation`), finite products and finite matrix direct sums (`hasUCPAP_pi`, `hasCPAP_pi`, `hasUCPAP_pi_matrix`, `hasUCPAP_prod`, `hasCPAP_prod`), commutative C*-algebras via `hasCPAP_continuousMap_of_hasCPAP`, `CStarMatrix.toOneByOne`, and Gelfand duality (`hasUCPAP_continuousMap`, `hasUCPAP_of_commCStarAlgebra`, `hasCPAP_of_commCStarAlgebra`), matrix amplifications (`hasCPAP_matrix_amplification`, `hasUCPAP_matrix_amplification`), dense directed unions of closed `*`-subalgebras (`hasCPAP_of_dense_directed_union`), and `C(X, A)` for compact Hausdorff `X` (`hasCPAP_continuousMap_of_hasCPAP`) (Brown–Ozawa, §§2.2–2.4, Proposition 2.4.2; Blackadar, IV.3). |
| [Quasicentral.lean](Quasicentral.lean) | Decomposition of continuous linear functionals into four positive functionals (`exists_four_positive_decomposition`, proved via weak-`*` compactness of the state space and Hahn–Banach separation), the closed two-sided `*`-ideal `kerIdeal π` of a unital `*`-homomorphism `π : B →⋆ₐ[ℂ] Q`, weak commutator vanishing along `CStarAlgebra.approximateUnit (kerIdeal π)` (`tendsto_commutator_approximateUnit`), Arveson's quasicentral approximate unit theorem (`exists_quasicentral_approx`, for positive `u₀ ∈ kerIdeal π` with `‖u₀‖ < 1`; Arveson 1977, Theorem 1), uniform polynomial/CFC commutator bound (`cfc_commutator_lt`), and the quotient-norm estimate `norm_sqrt_one_sub_mul_le`. |
| [ChoiEffros.lean](ChoiEffros.lean) | Matrix CPC and UCP lifting along any surjective unital `*`-homomorphism `π : B →⋆ₐ[ℂ] Q` (`choi_effros_lift_matrix_cpc` for `Fin n`, `choi_effros_lift_matrix_ucp` for `Fin (n + 1)`), and the Choi–Effros lifting theorem for separable unital C*-algebras with `HasCPAP A`: `choi_effros_lifting_cpc` (CPC lifts), `choi_effros_lifting_ucp` (UCP lifts, assuming `[Nontrivial Q]`), and `choi_effros_lifting_starAlgHom` (UCP lifts of unital `*`-homomorphisms `σ : A →⋆ₐ[ℂ] Q`, assuming `[Nontrivial Q]`) (Choi–Effros 1976, Theorem 3.10; Arveson 1977, Theorems 6–7; Brown–Ozawa, Lemma C.2 & Theorem C.3). |

## Exact theorem hypotheses

- Every `CStarAlgebra` appearing in `HasCPAP`, `HasUCPAP`, `OperatorSystem`, `arveson_extension*`,
  `hasCPAP_*`, `hasUCPAP_*`, `Quasicentral`, and `ChoiEffros` is unital and carries explicit
  `[PartialOrder _] [StarOrderedRing _]` instances matching Mathlib's C*-order interface, except
  that `tendsto_commutator_approximateUnit`, `exists_quasicentral_approx`, and
  `norm_sqrt_one_sub_mul_le` in `Quasicentral.lean` omit `[PartialOrder Q] [StarOrderedRing Q]`
  (and `mem_kerIdeal` and `kerIdeal_mul_left` omit all four order instances).
- `arveson_extension` takes an `OperatorSystem A`, a complete complex Hilbert space `H`, and a
  linear map `φ : S.toSubmodule →ₗ[ℂ] (H →L[ℂ] H)` satisfying `IsCPOnSystem S φ`, and returns a
  completely positive map `Φ : A →CP (H →L[ℂ] H)` agreeing with `φ` on `S.toSubmodule` (no
  separability hypothesis on `A` or `H` is required).
- `hasCPAP_of_dense_directed_union` assumes `[Nonempty ι]`, a directed family
  `B : ι → StarSubalgebra ℂ A` of closed unital `*`-subalgebras with `Dense (⋃ i, (B i : Set A))`,
  and `∀ i, HasCPAP (B i)`.
- `choi_effros_lift_matrix_ucp` assumes dimension `n + 1` (if `Q` is trivial and `B` is nontrivial,
  a unital map `M_0(ℂ) → Q` exists with no UCP lift into `B`, while when `Q` is nontrivial `n = 0`
  is vacuous); `choi_effros_lift_matrix_cpc` holds for all `n : ℕ`.
- `choi_effros_lifting_cpc`, `choi_effros_lifting_ucp`, and `choi_effros_lifting_starAlgHom`
  assume `[TopologicalSpace.SeparableSpace A]`, `HasCPAP A`, and a surjective unital
  `*`-homomorphism `π : B →⋆ₐ[ℂ] Q` (rather than explicitly forming a quotient algebra `B ⧸ J`).
  `choi_effros_lifting_ucp` and `choi_effros_lifting_starAlgHom` additionally assume `[Nontrivial Q]`,
  which ensures `A` is nontrivial and prevents `M_0(ℂ)` from appearing in a UCP factorization of a
  unital map into `Q` (when `Q` is trivial the CPC statement lifts trivially via the zero map).

## Integration and reuse

- **CStarGNS reuse:**
  - `CPAP.lean` builds on `universalGNSRep`, `injective_universalGNSRep`, `norm_universalGNSRep`,
    `stateSet_nonempty`, `toPositiveLinearMap`, `cpMap_norm_apply_le_norm_one_mul`,
    `cpOfPositiveLinearMap`, `cpMap_sum_inner_nonneg`, and `IsCompletelyPositive` from
    `CStarGNS` (`States`, `Representation`, `CompletePositivity`, `Stinespring`).
  - `Arveson.lean` uses `toPositiveLinearMap`, `cpMap_norm_apply_le_norm_one_mul`,
    `IsCompletelyPositive`, and `cpMapOfDilation`.
  - `Quasicentral.lean` reuses `stateSet`, `stateSet_nonempty`, `isCompact_stateSet_weakDual`,
    `stateSet_convex`, `exists_state_map_eq_norm_of_nonneg`, `toPositiveLinearMap`,
    `toPositiveLinearMap_apply`, `PositiveLinearMap.GNS`, `gnsStarAlgHom`, `gnsCyclicVector`, and
    `inner_gnsStarAlgHom_cyclicVector` from `CStarGNS`.
  - `ChoiEffros.lean` uses `universalGNSRep` (and reuses `cpMap_map_one_nonneg` defined in
    `CPAP.lean`, `cfc_sqrt_one_sub_eq` and `cfc_sqrt_one_sub_sq` in `Quasicentral.lean`, and
    `maxEntProj_posSemidef` / `blockSlice_maxEntProj` from
    `TruthMines.Core.InformationTheory.Quantum.ChoiKraus`).
- **Core reuse & non-overlap:**
  - `CPAP.lean` transports `mapMat` from `TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.MatrixBasic`
    through `CStarMatrix.ofMatrixStarAlgEquiv`.
  - `OperatorTheory.Resolvent` and `LinearAlgebra.Unitary` (other Track 11 modules) are not needed
    here because spectral bounds and contractions come directly from Mathlib's CFC and order APIs.
- **Mathlib reuse:**
  - `CStarMatrix`, `CStarMatrix.ofMatrix`, `Matrix.single`, `Matrix.diagonal`,
    `NonUnitalStarAlgHom.map_le_map_iff`, `map_nonneg` (via `StarRingHomClass.instOrderHomClass`),
    `IsSelfAdjoint.le_algebraMap_norm_self`, `IsSelfAdjoint.neg_algebraMap_norm_le_self`,
    `StarOrderedRing.nonneg_iff_spectrum_nonneg`,
    `CStarAlgebra.nonneg_iff_eq_star_mul_self`, `CStarAlgebra.norm_or_neg_norm_mem_spectrum`,
    `CStarAlgebra.norm_le_one_iff_of_nonneg`, `CStarAlgebra.increasingApproximateUnit`,
    `CStarAlgebra.approximateUnit`, `ContinuousFunctionalCalculus` (`cfc`, `cfc_mul`, `cfc_sub`,
    `cfc_id`, `cfc_const_one`, `cfc_const_zero`, `cfc_congr`, `cfc_nonneg`, `norm_cfc_le`),
    `WeakDual`, `StrongDual.extendRCLike`, `RCLike.geometric_hahn_banach_closed_point`,
    `LinearMap.dualEmbedding_surjective`, `Subtype.starOrderedRing`, `StarAlgHom.ofId`,
    `CStarMatrix.mapₙₐ`, `CStarMatrix.ofMatrixStarAlgEquiv`, `Matrix.toEuclideanCLM`,
    `Matrix.blockDiagonal'RingHom`, `Matrix.blockDiagonal'_conjTranspose`,
    `Matrix.blockDiagonal'_smul`, `Matrix.PosSemidef.submatrix`, `Matrix.posSemidef_gram`,
    `Matrix.nonneg_iff_posSemidef` (`MatrixOrder`), `Matrix.matrix_eq_sum_single`,
    `Matrix.compAlgEquiv`, `AlgEquiv.mapMatrix`, `CStarMatrix.toOneByOne`,
    `star_left_conjugate_nonneg`, `star_left_conjugate_le_conjugate`,
    `IsSelfAdjoint.conjugate_le_conjugate`,
    `NonUnitalStarAlgHom.inl`, `NonUnitalStarAlgHom.inr`, `ContinuousLinearMap.single`,
    `ContinuousLinearMap.sum_comp_single`, `CFC.posPart_nonneg`, `CFC.le_posPart`,
    `CFC.one_le_iff`, `cfc_apply_zero`, `cfc_apply_one`, `IsClosed.mem_of_mapClusterPt`,
    `CStarAlgebra.isClosed_nonneg`, `realPart`, `imaginaryPart`, `realPart_apply_coe`,
    `realPart_add_I_smul_imaginaryPart`, `Matrix.sum_apply`, `CStarMatrix.ofMatrixₗ`,
    `Matrix.diagonal_conjTranspose`, `Matrix.diagonal_mul_diagonal`,
    `Matrix.PosSemidef.diag_nonneg`, `Matrix.tracePositiveLinearMap`, `Matrix.trace_one`,
    `ContinuousLinearMap.adjoint_adjoint`, `Pi.single_mul`, `WeakDual.instContinuousSMul`,
    `WeakBilin.instIsScalarTower`, `Subtype.semilatticeSup`, `Directed.finite_le`,
    `convex_Ici`, `Convex.inter`, `convex_closedBall`, `cauchySeq_shift`,
    `spectrum.add_mem_add_iff`, `spectrum.singleton_sub_eq`, `CStarMatrix.map_injective`,
    `Equicontinuous.isClosed_setOfPred_tendsto`, `NormedSpace.equicontinuous_TFAE`,
    `CFC.sqrt_eq_real_sqrt`, `CFC.sqrt_mul_sqrt_self`, `CFC.norm_sqrt`, `map_continuous`,
    `WithConv`, `ContinuousLinearMap.IntrinsicStar.isSelfAdjoint_iff_map_star`,
    `NonUnitalStarSubalgebra.comap`, `NonUnitalStarSubalgebra.copy`,
    `NonUnitalStarAlgebra.mem_bot`, `Matrix.singleLinearMap`, `LinearMap.mkContinuous₂`,
    `InnerProductSpace.continuousLinearMapOfBilin`, `Pi.single_star`,
    `exists_extension_norm_eq`, `ContinuousLinearMap.monotone_iff_opNorm_eq_map_one`,
    `exists_clusterPt_of_compactSpace`, `Convex.exists_mem_add_smul_eq`,
    `PartitionOfUnity.finsum_smul_mem_convex`, `realPart.norm_le`,
    `isCompletelyPositive_iff_sum_inner_nonneg`, `PartitionOfUnity.exists_isSubordinate`,
    `exists_polynomial_near_of_continuousOn`, and `WeakDual.characterSpace` (Gelfand duality).

## Scope limits

Not covered in this package:

- Equivalence between CPAP and uniqueness of the C*-tensor norm (Choi–Effros / Kirchberg nuclearity
  characterization), and general C*-tensor product permanence.
- Non-unital C*-algebras and non-unital CPAP / lifting (e.g., via forced unitization).
- Exactness, local reflexivity, or the weak expectation property.
- Explicit quotient-algebra phrasing `B ⧸ kerIdeal π` in Choi–Effros lifting (stated instead for
  any surjective unital `*`-homomorphism `π : B →⋆ₐ[ℂ] Q`).
- `exists_quasicentral_approx` gives the finite-set, `ε`-form of Arveson's theorem for ideals of
  the form `kerIdeal π`, rather than constructing an increasing quasicentral approximate-unit net.
- `arveson_extension` into `H →L[ℂ] H` is a standalone theorem in this package; the permanence
  results use only the matrix-codomain form via `arveson_extension_matrix_of_subalgebra`.

## References

- W. Arveson, *Subalgebras of $C^*$-algebras*, Acta Math. 123 (1969), 141–224.
- W. Arveson, *Notes on extensions of $C^*$-algebras*, Duke Math. J. 44 (1977), 329–355.
- B. Blackadar, *Operator Algebras: Theory of $C^*$-Algebras and von Neumann Algebras*, Springer,
  2006.
- N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*, GSM 88, AMS,
  2008.
- M.-D. Choi and E. G. Effros, *The completely positive lifting problem for $C^*$-algebras*,
  Ann. of Math. 104 (1976), 585–609.
- M.-D. Choi and E. G. Effros, *Nuclear $C^*$-algebras and the approximation property*,
  Amer. J. Math. 100 (1978), 61–79.
- V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2002.
