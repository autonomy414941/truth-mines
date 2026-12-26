# C*-Algebra K-Theory (`K₀` and `K₁`)

Foundation package for Track 11 (`operator-algebras-ktheory`), item 2 in
[TruthMines/Core/FOUNDATIONS.md](../../../FOUNDATIONS.md), developing `K₀` and `K₁` for unital
and general (possibly non-unital) complex C*-algebras under the namespace
`TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory`.

All definitions and theorems are unconditional, carry no `sorry`, no `native_decide`, no custom
axioms (only Lean's standard `propext`, `Classical.choice`, `Quot.sound`), and no `maxHeartbeats`
overrides.

## Module layout

| Module | Lines | Summary |
| :--- | ---: | :--- |
| `MatrixBasic.lean` | 576 | `Mat n A := Matrix (Fin n) (Fin n) A`, `reindexStarAlgEquiv` (extending `Matrix.reindexAlgEquiv`; see note below), size casts `castMat`, `reindex_finSumFinEquiv_mul`/`_one` (via `Matrix.submatrix_mul_equiv`/`Matrix.submatrix_one_equiv`), shared rectangular block-diagonal sum `rectDiagSum` (with `diagSum` specialized from it, `trace_diagSum`, and `diagSum_mapMat` via `diagSum_mapMatNU`), stabilization `unitaryEmbed`, entrywise functoriality `mapMat` (extending `AlgHom.mapMatrix` via `Matrix.conjTranspose_map`) / `mapMatNU` (thin adapter over `CStarMatrix.mapₙₐ`), `unitaryCast`/`unitaryMapMat` via `Unitary.mapEquiv`/`Unitary.map`, block flattening `matMulEquiv` (extending `Matrix.compAlgEquiv` and `Matrix.reindexAlgEquiv`), rotation path `rotPath`, and Whitehead homotopy `whitehead_joined`. |
| `Projections.lean` | 480 | `MvNEq`, `UnitaryEq`, `ProjHomotopic` on Mathlib's `IsStarProjection` (using `IsStarProjection.two_mul_sub_one_mem_unitary`, `IsStarProjection.mul_one_sub_self`, `IsStarProjection.one_sub_mul_self`, `CFC.sqrt`, `CFC.sqrt_mul_sqrt_self`, `CFC.isUnit_sqrt_iff`, `CFC.continuousOn_sqrt`, `Commute.cfc_nnreal`, and `Joined.mul`), closeness lemma (`‖p - q‖ < 1` implies unitary equivalence via `pathComponent 1` and homotopy), homotopy implies unitary equivalence and Murray–von Neumann equivalence, `p ∼ q ⇒ p ⊕ 0 ∼_u q ⊕ 0`, and stabilized equivalence `ProjZeroEq` on `ProjInf A`. |
| `K0Unital.lean` | 792 | `isStarProjection_reindex` (via `reindexStarAlgEquiv`), shared `proj_conjTranspose_mul` / `proj_mul_conjTranspose`, commutative monoid `VMonoid A` (reusing `rectDiagSum` from `MatrixBasic.lean`, `finAddFlip` for commutativity, and deriving `zero_add`/`add_zero` from `projZeroEq_diagSum_zero_right` and `projZeroEq_add_comm`), `VMonoid.mapNonUnital` (using `Matrix.map_mul` and `Matrix.conjTranspose_map`, with `VMonoid.map` specialized from it), Grothendieck group `K0Unital A := Algebra.GrothendieckAddGroup (VMonoid A)`, universal property `K0Unital.lift`, standard picture (`K0Unital.exists_eq_classOf_sub`, `K0Unital.classOf_eq_iff_exists_add_one`), functoriality, homotopy invariance, and finite products `K0Unital.prodEquiv`. |
| `K0.lean` | 962 | Scalar quotient `unitizationProjHom` on Mathlib's `Unitization ℂ A`, `K0 A := (K0Unital.map (unitizationProjHom A)).ker`, functoriality, `K0.ofNonUnitalStarAlgEquiv`, `K0.NonUnitalStarAlgHomHomotopic.starMap`, homotopy invariance, canonical natural isomorphism `K0.equivK0Unital` for unital algebras (via `unitizationSplitEquiv` built from `StarAlgHom.prod` and `Unitization.starLift`), standard picture `K0.classOfSubScalar` / `K0.exists_eq_classOfSubScalar`, unitary path-component lifting (using `Unitary.map_mem`), half-exactness `K0.halfExact`, and split-exactness `K0.splitExactEquiv` (via `Function.Exact.splitSurjectiveEquiv` and `AddMonoidHom.toIntLinearMap`). |
| `K1.lean` | 1195 | `UInf A`, stabilized path-component equivalence `UOneEq`, `K1Unital A` with `AddCommGroup` structure via Whitehead's lemma (reusing `Joined.mul`), `K1Unital.classOf_mul`, functoriality, homotopy invariance, finite products `K1Unital.prodEquiv` (sharing `unitaryProdInl` and `prodInlHom` via the product-swap homomorphism), and general `K1 A := K1Unital (Unitization ℂ A)` with functoriality, `K1.ofNonUnitalStarAlgEquiv`, and homotopy invariance (reusing `K0.NonUnitalStarAlgHomHomotopic.starMap`). |
| `ComplexK.lean` | 565 | Path-connectedness of `U(n, ℂ)` (`unitary_complex_joined_one`, reusing `TruthMines.Core.unitary_col_normSq_sum`, `TruthMines.Core.unitary_row_normSq_sum`, `Matrix.diagonal_mem_unitary`, and `Pi.mem_unitary_iff`), `proj_complex_trace_eq_rank` (via `LinearMap.IsProj.trace` and `Matrix.trace_toLin'_eq`), shared `permUnitary` (via `Matrix.submatrix_equiv_mem_unitary`) and `permMatrix_conj_eq_reindex` (backed by `Matrix.permMatrixHom`, `PEquiv.toMatrix_toPEquiv_mul`, and `PEquiv.mul_toMatrix_toPEquiv`), `proj_complex_eigenvalues_zero_or_one` (via `isStarProjection_iff_spectrum_subset_and_isSelfAdjoint` and `Matrix.IsHermitian.eigenvalues_mem_spectrum_real`), `stdProjℂ` / `exists_unitary_conj_eq_stdProjℂ` (using `Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary` and `Equiv.extendSubtype`), `vMonoidComplexEquiv : VMonoid ℂ ≃+ ℕ` (derived from `exists_unitary_conj_eq_stdProjℂ` and `Matrix.rank_one`), `k0UnitalComplexEquiv : K0Unital ℂ ≃+ ℤ`, `k0ComplexEquiv : K0 ℂ ≃+ ℤ`, `Subsingleton (K1Unital ℂ)`, `K1.equivK1Unital : K1 A ≃+ K1Unital A` for unital C*-algebras, `Subsingleton (K1 ℂ)` (derived from `K1.equivK1Unital`), and `k1ComplexEquiv : K1 ℂ ≃+ Unit`. |
| `Stability.lean` | 1726 | Top-left corner embedding `cornerHom` (via `Matrix.single`), `vMonoidStabilityEquiv` (reusing `proj_conjTranspose_mul` / `proj_mul_conjTranspose`, `VMonoid.mapNonUnital`, and `IsStarProjection.map`), `K0Unital.stabilityEquiv` (with `K0Unital.stabilityEquiv_naturality`), `K0.stabilityEquiv : K0 (Mat n C) ≃+ K0 C` (reusing `exists_unitary_conj_eq_stdProjℂ`, `mul_star_mul_self_eq_self` + associativity, and `unitizationMatInclRaw` via `Unitization.starLift`), `K1Unital.stabilityEquiv` (reusing `permUnitary`, `permMatrix_conj_eq_reindex`, `Equiv.extendSubtype`, `reindexStarAlgEquiv`, `finProdFinEquiv_symm_apply`, and `Unitary.map_mem`, and sharing `k1StabToU_embedTo` and `k1StabToU_corner_joined_embed` across both inverse laws), and `K1.stabilityEquiv : K1 (CStarMatrix (Fin n) (Fin n) C) ≃+ K1 C` (via `unitizationMatIncl`, composed from `unitizationMatInclRaw` and `Unitization.starMap`, with shared `unitizationMatInclLift`) for `0 < n`. |
| `IndexMap.lean` | 1766 | `K₁` half-exactness `K1.halfExact`, split-exact injectivity `K1.map_injective_of_splitExact`, split-exactness `K1.splitExactEquiv` (reusing `classOf_unitary_conj` from `Stability.lean`), connecting index map `K1.indexMap : K1 B →+ K0 I` (with naturality `K1.indexMap_naturality`), and exactness of the six-term left exact sequence `K₁(I) → K₁(A) → K₁(B) →[δ₁] K₀(I) → K₀(A) → K₀(B)` (`K1.exact_map_indexMap`, `K1.exact_indexMap_map`). |
| `Suspension.lean` | 987 | Suspension `Suspension A := C₀(Set.Ioo 0 1, A)` and cone `Cone A := C₀(Set.Ioc 0 1, A)` built on Mathlib's `ZeroAtInftyContinuousMap`, exact sequence `0 → SA → CA → A → 0`, cone contractibility (`Cone.subsingleton_K0`, `Cone.subsingleton_K1`), suspension isomorphism `Suspension.k1EquivK0 : K1 A ≃+ K0 (Suspension A)` with naturality, circle model `Suspension.circleEquiv`, `Suspension.circleMap` (via `ContinuousMap.compStarAlgHom`), `Suspension.circleEval`/`Suspension.circleEvalOne`, and `Suspension.k1EquivKerEvalOne : K1 (Suspension A) ≃+ (K1Unital.map (Suspension.circleEvalOne A) _).ker` with naturality. |
| `Bott.lean` | 5323 | Unital Bott map `Bott.bottMapUnital : K0Unital A →+ K1Unital C(Circle, A)` (reusing `Circle.norm_coe`, `Circle.coe_ne_zero`, `Circle.exp_arg`, `Suspension.circleEval`, `circleConst`, and `matMulEquiv`/`continuous_matMulEquiv` from `MatrixBasic.lean`), polar retraction and invertible matrix homotopy, Fejér kernel and uniform Laurent polynomial approximation, companion linearization of matrix polynomials, Cauchy spectral idempotent and Blackadar Prop. 4.6.2 projection formula (`Bott.idemToProj`), injectivity (`Bott.bottMapUnital_injective`) and surjectivity onto `ker(K₁(ev₁))` (`Bott.bottMapUnital_surjective_ker`), unital Bott periodicity `Bott.bottEquivUnital` with naturality, `K0.k1SuspensionKerEquiv`, and general Bott periodicity `K0.bottEquiv : K0 A ≃+ K1 (Suspension A)` with naturality `K0.bottEquiv_naturality`. |
| `SixTerm.lean` | 681 | Surjectivity and exactness preservation for the suspension functor (`Suspension.map_surjective` via hat-function lifting and Banach geometric series, `Suspension.exact_map` via `ContinuousLinearMap.exists_preimage_norm_le`), exponential map `K0.expMap : K0 B →+ K1 I` with naturality `K0.expMap_naturality`, exactness at `K₀(B)` and `K₁(I)` (`K0.exact_map_expMap`, `K0.exact_expMap_map`), and the cyclic six-term exact sequence `sixTermExact`. |

Total: 15053 lines of Lean 4.

## Literature correspondence

Standard references:

- **RLL**: M. Rørdam, F. Larsen, N. J. Laustsen, *An Introduction to K-Theory for C\*-Algebras*,
  Cambridge University Press, 2000, Ch. 2 (Sections 2.1–2.3), Ch. 3 (Sections 3.1–3.3), Ch. 4
  (Sections 4.1–4.3), Ch. 8 (Sections 8.1–8.2), Ch. 9 (Sections 9.1–9.3), Ch. 10 (Section 10.1),
  Ch. 11 (Sections 11.1–11.3), and Ch. 12 (Section 12.1).
- **Bla**: B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press,
  1998, Ch. II (§3, incl. Prop. 3.4.1; §4.6, incl. Prop. 4.6.2), Ch. III–IV (§8–§9, incl. Thm. 9.3.1).
- **WO**: N. E. Wegge-Olsen, *K-Theory and C\*-Algebras*, Oxford University Press, 1993, Ch. 5–9.

| Classical result | Literature reference | Lean declaration |
| :--- | :--- | :--- |
| Whitehead lemma (`u ⊕ u⁻¹ ∼_h 1`) | RLL Ch. 2 / Section 8.1; Bla Ch. II, Prop. 3.4.1; WO 7.1.3 | `whitehead_joined` |
| Block swap (`u ⊕ v ∼_h v ⊕ u`) and `uv ⊕ 1 ∼_h u ⊕ v` | RLL Section 8.1; WO 7.1.4 | `unitaryDiagSum_comm_joined`, `unitaryDiagSum_mul_one_joined` |
| Nearby projections (`‖p - q‖ < 1`) are unitarily equivalent via `U₀` and homotopic | RLL Section 2.2; Bla §4.6 (incl. Prop. 4.6.6); WO 5.2.6–5.2.8 | `exists_unitary_pathComponentOne_conj_of_norm_sub_lt_one`, `proj_unitaryEq_of_norm_sub_lt_one`, `proj_homotopic_of_norm_sub_lt_one` |
| Homotopic projections are unitarily equivalent via `U₀` and Murray–von Neumann equivalent | RLL Section 2.2; Bla §4.6 (incl. Prop. 4.6.6); WO 5.2.10 | `ProjHomotopic.exists_unitary_pathComponentOne`, `ProjHomotopic.mvNEq` |
| `p ∼ q ⇒ p ⊕ 0 ∼_u q ⊕ 0` | RLL Section 2.2; WO 5.2.5 | `MvNEq.unitaryEq_diagSum_zero` |
| Unital `K₀(A)` standard picture | RLL Section 3.1; Bla III.5; WO 6.3 | `K0Unital.exists_eq_classOf_sub`, `K0Unital.classOf_eq_iff_exists_add_one` |
| Homotopy invariance of unital `K₀` | RLL Section 3.2 / Section 4.1; Bla III.5; WO 6.4 | `K0Unital.map_eq_of_homotopic` |
| Finite products for unital `K₀` | RLL Section 3.2 / Section 4.3 | `K0Unital.prodEquiv` |
| Non-unital `K₀(A) = ker(K₀(π) : K₀(Ã) → K₀(ℂ))` and standard picture | RLL Sections 4.1–4.2; Bla III.5; WO 6.2 | `K0`, `K0.classOfSubScalar`, `K0.exists_eq_classOfSubScalar` |
| Agreement `K₀(A) ≅ K₀_unital(A)` for unital `A`, naturally | RLL Section 4.1; WO 6.2 | `K0.equivK0Unital`, `K0.equivK0Unital_naturality` |
| Homotopy invariance of non-unital `K₀` | RLL Section 4.1 | `K0.map_eq_of_homotopic` |
| Lifting unitaries in `U₀` across surjective unital `⋆`-homomorphisms | RLL Ch. 2 | `K0.unitary_lift_pathComponentOne` |
| Half-exactness of `K₀` | RLL Section 4.3; Bla Thm. 5.6.1; WO 6.4 | `K0.halfExact` |
| Split-exactness of `K₀` | RLL Section 4.3; WO 6.4 | `K0.map_injective_of_splitExact`, `K0.splitExactEquiv` |
| Product-to-sum identity `[uv]₁ = [u]₁ + [v]₁` | RLL Section 8.1; WO 7.1.5 | `K1Unital.classOf_mul` |
| Homotopy invariance of `K₁` (unital and non-unital) | RLL Section 8.2; Bla IV.8; WO 7.1 | `K1Unital.map_eq_of_homotopic`, `K1.map_eq_of_homotopic` |
| Finite products for unital `K₁` | RLL Section 8.2 | `K1Unital.prodEquiv` |
| Path-connectedness of `U(n, ℂ)` | RLL Section 2.1 | `unitary_complex_joined_one` |
| `V(ℂ) ≅ ℕ`, `K₀(ℂ) ≅ ℤ` | RLL Section 3.3 / Section 4.1; Bla III; WO 6.3 | `vMonoidComplexEquiv`, `k0UnitalComplexEquiv`, `k0ComplexEquiv` |
| `K₁(ℂ) = 0` and `K₁(A) ≅ K₁_unital(A)` for unital `A` | RLL Section 8.1; WO 7.1 | `k1ComplexEquiv`, `K1.equivK1Unital` |
| Matrix stability of `V(A)` and unital `K₀` (with naturality) | RLL Section 4.3; Bla III; WO 6.4 | `vMonoidStabilityEquiv`, `K0Unital.stabilityEquiv`, `K0Unital.stabilityEquiv_naturality` |
| Matrix stability of non-unital `K₀` (`K₀(M_n(C)) ≃+ K₀(C)`) | RLL Section 4.3; Bla III; WO 6.4 | `K0.stabilityEquiv` |
| Matrix stability of `K₁` (unital and non-unital) | RLL Section 8.2; Bla IV.8; WO 7.1 | `K1Unital.stabilityEquiv`, `K1.stabilityEquiv` |
| Half-exactness and split-exactness of `K₁`, connecting index map `δ₁ : K₁(B) →+ K₀(I)`, and naturality | RLL Sections 9.1–9.3; Bla IV.8; WO 8 | `K1.halfExact`, `K1.map_injective_of_splitExact`, `K1.splitExactEquiv`, `K1.indexMap`, `K1.indexMap_naturality` |
| Exactness of six-term left exact sequence at `K₁(B)` and `K₀(I)` | RLL Section 9.3; Bla IV.8; WO 8 | `K1.exact_map_indexMap`, `K1.exact_indexMap_map` |
| Contractibility of the cone `CA` (`K₀(CA) = 0`, `K₁(CA) = 0`) | RLL Ch. 10; WO 8 | `Cone.subsingleton_K0`, `Cone.subsingleton_K1` |
| Suspension isomorphism `θ_A : K₁(A) ≃+ K₀(SA)` and naturality | RLL Theorem 10.1.3; Bla IV.9; WO 8 | `Suspension.k1EquivK0`, `Suspension.k1EquivK0_naturality` |
| Circle model `K₁(SA) ≃+ ker(K₁(ev₁))` for unital `A` | RLL Ch. 10–11; WO 8–9 | `Suspension.circleEquiv`, `Suspension.k1EquivKerEvalOne`, `Suspension.k1EquivKerEvalOne_naturality` |
| Projection associated to an idempotent (`p = ee*(1 + (e - e*)(e* - e))⁻¹`) | Bla Ch. II, Prop. 4.6.2 | `Bott.idemToProj` |
| Bott periodicity `β_A : K₀(A) ≃+ K₁(SA)` (unital and general) and naturality | RLL Theorem 11.1.2; Bla IV.9; WO 9 | `Bott.bottEquivUnital`, `Bott.bottEquivUnital_naturality`, `K0.bottEquiv`, `K0.bottEquiv_naturality` |
| Suspension exactness (`0 → SI → SA → SB → 0`) | RLL Ch. 10; WO 8 | `Suspension.map_surjective`, `Suspension.exact_map` |
| Exponential map `δ₀ : K₀(B) →+ K₁(I)` and naturality | RLL Section 12.1; Bla IV.9; WO 9 | `K0.expMap`, `K0.expMap_naturality` |
| Six-term exact sequence in C\*-algebra K-theory | RLL Theorem 12.1.2; Bla Ch. IV, Thm. 9.3.1; WO 9 | `sixTermExact` |

Notes on exact hypotheses:

- `K0.stabilityEquiv` holds for every `[NonUnitalCStarAlgebra C]` and `n : ℕ` with `0 < n`, using
  `Mat n C` via `unitizationMatInclRaw` and `K0Unital.stabilityEquiv` (no order typeclasses needed).
- `K1.stabilityEquiv` is stated for `CStarMatrix (Fin n) (Fin n) C` with
  `[NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]` and `0 < n`, because Mathlib
  places the `NonUnitalCStarAlgebra` instance on `CStarMatrix` rather than on `Matrix`.
- `K0.halfExact` and `K0.splitExactEquiv` take `NonUnitalStarAlgHom` maps `φ : I →⋆ₙₐ[ℂ] A` and
  `ψ : A →⋆ₙₐ[ℂ] B` with `Function.Injective φ`, `Function.Surjective ψ`, `Function.Exact φ ψ`
  (and for `K0.splitExactEquiv`, a splitting `s : B →⋆ₙₐ[ℂ] A` with `ψ.comp s = NonUnitalStarAlgHom.id ℂ B`).
- `K1Unital.map_eq_of_homotopic` uses `K0Unital.StarAlgHomHomotopic` (pointwise-continuous
  homotopy of unital `⋆`-homomorphisms); `K0.map_eq_of_homotopic` and `K1.map_eq_of_homotopic` use
  `K0.NonUnitalStarAlgHomHomotopic`.

## Reuse and non-duplication

This package builds directly on existing Mathlib and repository APIs without redefining them:

- **Mathlib** (pinned `v4.35.0`, `56a005855ea17e0b0958f73ec801ae140b0a1679`): `CStarAlgebra`,
  `NonUnitalCStarAlgebra`, `Unitization` (including `Unitization.starMap`,
  `Unitization.starMap_injective`, `Unitization.starLift`, `Unitization.continuous_inr`,
  `Unitization.inrNonUnitalStarAlgHom`, `Unitization.starMap_inr`, and `Unitization.starMap_surjective`),
  `ZeroAtInftyContinuousMap` (including `ZeroAtInftyContinuousMap.instCompleteSpace` and
  `ZeroAtInftyContinuousMap.norm_toBCF_eq_norm`), `ContinuousMap` (including `ContinuousMap.compStarAlgHom`; note `ContinuousMap.evalStarAlgHom` requires `[CommSemiring R]` and therefore does not cover general non-commutative C*-algebras), `Circle` (including `Circle.norm_coe`, `Circle.coe_ne_zero`, and `Circle.exp_arg`),
  `ContinuousLinearMap.exists_preimage_norm_le`, `ContinuousOn.circleIntegrable`, `IsUnit.map`, `IsUnit.map_ringInverse`, `Ring.inverse_of_isUnit`, `IsUnit.mul_val_inv`, `IsUnit.val_inv_mul`, `Ring.mul_inverse_cancel`, `Ring.inverse_mul_cancel`, `IsNilpotent.isUnit_one_sub`, `unitary` (including
  `Unitary.map`, `Unitary.mapEquiv`, `Unitary.map_mem`, and
  `Unitary.mem_pathComponentOne_iff`, `Unitary.star_eq_inv`, `Unitary.conjStarAlgAut`,
  `IsUnit.mem_unitary_of_star_mul_self`, and `ContinuousStar`/`ContinuousInv` on `unitary`),
  `IsSelfAdjoint.ringInverse`, `IsUnit.ringInverse`, `star_mul_self_eq_zero`,
  `IsStarProjection` (including `IsStarProjection.map`,
  `IsStarProjection.one_sub`, `IsStarProjection.zero`, `IsStarProjection.one`,
  `IsStarProjection.two_mul_sub_one_mem_unitary`,
  `IsStarProjection.mul_one_sub_self`, and `IsStarProjection.one_sub_mul_self`), `Function.Exact.splitSurjectiveEquiv`, `AddMonoidHom.toIntLinearMap`, `StarAlgHom.prod`, `finAddFlip`, `Fin.card_filter_val_lt`,
  `StarAlgHom.ofId`, `AlgHom.mapMatrix`, `RingHom.mapMatrix`,
  `NonUnitalStarAlgHom.instContinuousLinearMapClassComplex` (via `open scoped CStarAlgebra`),
  `CStarMatrix` (including `CStarMatrix.mapₙₐ`, `CStarMatrix.ofMatrixStarAlgEquiv`, `CStarMatrix.ofMatrixL`, and
  `CStarMatrix.ofMatrix`), `Matrix.diagonal_mem_unitary`, `Matrix.submatrix_equiv_mem_unitary`, `Pi.mem_unitary_iff`, `Continuous.matrix_elem`, `Matrix.compAlgEquiv`, `Matrix.reindexAlgEquiv`,
  `Matrix.conjTranspose_reindex`, `Matrix.conjTranspose_map`, `Matrix.map_mul`, `Matrix.fromBlocks_conjTranspose`, `Matrix.fromBlocks_map`, `Matrix.map_injective`, `Matrix.submatrix_mul_equiv`, `Matrix.submatrix_one_equiv`,
  `Matrix.fromBlocks_multiply`, `Matrix.single` (with `Matrix.smul_single`, `Matrix.single_add`,
  `Matrix.single_mul_single_same`, `Matrix.conjTranspose_single`), `Matrix.permMatrixHom`,
  `PEquiv.toMatrix_toPEquiv_mul`, `PEquiv.mul_toMatrix_toPEquiv`,
  `Equiv.extendSubtype`, `finProdFinEquiv_symm_apply`, `Joined.mul`, `Joined.inv`,
  `Continuous.matrix_reindex`, `Continuous.matrix_fromBlocks`, `Continuous.matrix_diagonal`,
  `Continuous.matrix_map`,
  `ContinuousFunctionalCalculus` (`CFC.sqrt`, `CFC.sqrt_mul_sqrt_self`, `CFC.isUnit_sqrt_iff`,
  `CFC.sqrt_nonneg`, `CFC.sqrt_one`, `CFC.continuousOn_sqrt`, `CFC.sqrt_eq_cfc`,
  `Commute.cfc_nnreal`), `isStarProjection_iff_spectrum_subset_and_isSelfAdjoint`,
  `Algebra.GrothendieckAddGroup`, `LinearMap.IsProj.trace`, `Matrix.trace_toLin'_eq`,
  `Matrix.rank`, `Matrix.rank_one`, `Matrix.trace`,
  `Matrix.IsHermitian.eigenvalues_mem_spectrum_real`, and
  `Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary` (`open scoped ComplexOrder` is used for `CStarMatrix` over
  `ℂ` when reusing `mul_star_mul_self_eq_self` in `Stability.lean`). Note that
  `Matrix.reindexStarAlgEquiv` does not exist in pinned Mathlib `v4.35.0`
  (`Mathlib/LinearAlgebra/Matrix/Reindex.lean` ends at line 277 with `det_reindexAlgEquiv`, and
  `CStarMatrix.reindexₐ` applies only to `CStarMatrix`), so `MatrixBasic.lean` defines the
  minimal `reindexStarAlgEquiv` extension of `Matrix.reindexAlgEquiv` using
  `Matrix.conjTranspose_reindex`.
- **`TruthMines/Core/LinearAlgebra/Unitary.lean`**: `ComplexK.lean` directly imports this module
  and reuses `TruthMines.Core.unitary_col_normSq_sum` and `TruthMines.Core.unitary_row_normSq_sum` in the proof of path-connectedness of
  `U(n, ℂ)`. The rest of that module covers Frobenius (Hilbert–Schmidt) inner products, Kronecker
  products, a Hermitian matrix basis, simultaneous real symmetric diagonalization, and exponential
  curves on `Matrix ι ι ℂ`.
- **Existing `TruthMines/Core/OperatorTheory/OperatorAlgebras/`**:
  `Bicommutant.lean`, `RegularRepresentation.lean`, `GroupVonNeumann.lean`, `GroupTrace.lean`,
  and `GroupFactor.lean` cover Track 11 item 3 (von Neumann bicommutant theorem and group von
  Neumann algebras `L(Γ)`), and `CStarGNS/` (`States.lean`, `GNS.lean`,
  `CompletePositivity.lean`, `Stinespring.lean`, `Representation.lean`) covers GNS
  representations and Stinespring dilation for C*-algebras, and `L2Invariants/`
  (`ChainComplex.lean`, `Dimension.lean`, `DirectFiniteness.lean`) covers `L²`-Betti numbers and
  direct finiteness of group algebras. None of these define `K₀`/`K₁` or
  projection equivalence theory.
- **`TruthMines/Core/OperatorTheory/Resolvent.lean`**: covers resolvent and `resolventSet`
  bounds on `E →L[ℂ] E` and Banach algebras (isometric conjugation, finite-dimensional invariant
  subspaces, scalar rescaling, derivative of `(1 - w • A)⁻¹ʳ`).
- **`TruthMines/Results/ComplexityRankCorners/Projections.lean`**: `exists_conj` conjugates close
  projections by a unitary near `1` under the stronger bound `‖e - g‖ ≤ 1 / 16` with quantitative
  estimate `‖u - 1‖ ≤ 32 * ‖e - g‖`, whereas `Projections.lean` proves the sharp `‖p - q‖ < 1`
  K-theory lemma producing a unitary in `pathComponent 1` and a projection homotopy.
- **`TruthMines/Core/InformationTheory/Quantum/ChoiKraus.lean`**: defines
  `cstarBlockStarAlgEquiv` (line 69) only for complex `CStarMatrix α α (Matrix ι ι ℂ)` blocks with
  product indices `Matrix (α × ι) (α × ι) ℂ`, whereas `matMulEquiv` in `MatrixBasic.lean` covers
  arbitrary unital `ℂ`-`⋆`-algebras `A` and `Fin (m * n)` indices (extending `Matrix.compAlgEquiv`
  and `Matrix.reindexAlgEquiv`).
- **`TruthMines/Core/Geometry/Hodge/ChernWeil/SmoothProjectorKZero.lean`**: constructs the
  Grothendieck ring and Chern character of smooth projectors (a distinct geometric object, not
  C*-algebra `K₀`/`K₁`).
- **`TruthMines/Results/WeakComplexityRankRealRank/`**: formalizes weak complexity rank at most one and
  real rank zero for unital C*-algebras; it defines no `K₀`/`K₁` groups.
- **External Lean prior art**: `google-deepmind/formal-papers` includes
  `PaperLib/Analysis/OperatorAlgebraClassification/KTheoryIndex.lean`, which works with
  `NonUnitalK0`/`NonUnitalK1` for an index map, also proves half-exactness for
  `NonUnitalK0`/`NonUnitalK1`, and imports `SplitExactness` and `MatrixStability`. It is
  independent of this Mathlib-based `Core/` foundation package.

## Verification

All 11 modules use Lean 4 `module` mode with narrow `public import`s (and proof-only `import`s where appropriate) and `@[expose] public section`.
The package builds cleanly with `lake build`, passes a single-session combined `import` + `#check`
+ `#print axioms` check across all 11 modules, and passes
`tools/verify_lean.py --compiled --require-compiled` with standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`).
