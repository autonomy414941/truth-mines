# Monodromy Weight Filtration

Pure-MIT Lean 4 formalization of Deligne's monodromy weight filtration theorem and its
fundamental properties for nilpotent endomorphisms on finite-dimensional vector spaces,
following:

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), Prop. 1.6.1 and
  §§1.6.2–1.6.10.
* W. Schmid, *Variation of Hodge structure: the singularities of the period mapping*,
  Invent. Math. **22** (1973), Lemma 6.4.
* C. A. M. Peters and J. H. M. Steenbrink, *Mixed Hodge Structures*, Springer (2008),
  §11.1.3, Lemma 11.9.
* N. Bourbaki, *Groupes et algèbres de Lie*, Ch. VIII §1.

All statements are formulated directly on standard Mathlib types (`Module.End k V`,
`Submodule k V`, `Module.Dual k V`, `LinearMap.BilinForm k V`, `TensorProduct k V₁ V₂`,
`V₁ →ₗ[k] V₂`, and `IsSl2Triple`).

## Modules and exact hypotheses

| File | Field assumption | Contents |
| --- | --- | --- |
| [Filtration.lean](Filtration.lean) | Any field `k` | Finite ascending `ℤ`-filtrations and associated graded quotients (`gr`, `grMk`, `grCast`, `grMap`, `grPow`); nilpotent cyclic (Jordan-block) decomposition (`nilpotent_cyclic_decomposition`); existence & uniqueness centered at `0` and arbitrary `w : ℤ` (`existsUnique_monodromyWeightFiltration`, `existsUnique_monodromyWeightFiltrationCentered`, `monodromyWeightFiltration`, `monodromyWeightFiltrationCentered`); support bounds (`monodromyWeightFiltration_eq_bot_of_pow_eq_zero`, `monodromyWeightFiltration_neg_eq_range`, `monodromyWeightFiltration_sub_one_eq_ker`, `monodromyWeightFiltration_eq_top_of_pow_eq_zero`); explicit sum and dual intersection formulas (`monodromyWeightFiltration_eq_iSup_ker_inf_range`, `monodromyWeightFiltration_eq_iSup_ker_inf_range_single`, `monodromyWeightFiltration_eq_iInf_ker_sup_range`); direct-sum compatibility (`monodromyWeightFiltration_prod`); functoriality (`map_monodromyWeightFiltration_le`, `grMapFun`, `grMapFun_comp_grPow`), isomorphism invariance (`map_monodromyWeightFiltration_eq_of_equiv`), scalar/sign invariance (`monodromyWeightFiltration_smul`, `monodromyWeightFiltration_neg`); and explicit non-strictness counterexamples (`nonStrictness_inclusion_counterexample`, `nonStrictness_projection_counterexample`). |
| [PrimitiveDecomposition.lean](PrimitiveDecomposition.lean) | Any field `k` | Hard Lefschetz equivalence (`hardLefschetzEquiv`), injectivity of `grPow` (`grPow_injective_of_le`, `grPow_injective_on_primitive`), primitive subspaces (`primitiveSubspace`) and Lefschetz summands (`lefschetzSummand`), internal direct-sum primitive decomposition (`lefschetz_splitting`, `lefschetz_primitive_decomposition_nat`, `lefschetz_primitive_decomposition`), symmetry (`finrank_gr_neg`), primitive dimension difference (`finrank_primitiveSubspace_add`, `finrank_primitiveSubspace`), unimodality (`finrank_gr_add_two_le`), and Jordan-block multiplicity identity (`finrank_primitiveSubspace_eq_jordan_count`). |
| [DualityAndForms.lean](DualityAndForms.lean) | Any field `k` (`NeZero (2 : k)` for `lefschetzForm_isAlt_of_isSymm_odd`) | Dual compatibility `W_i(V*, -N.dualMap) = (W_{-i-1}(V, N)).dualAnnihilator` (`monodromyWeightFiltration_dual`, `monodromyWeightFiltration_dualMap`, `grDualAnnihilatorEquiv`, `grDualEquiv`); bilinear-form orthogonality `W_i^{⊥_S} = W_{-i-1}` (`orthogonalBilin_monodromyWeightFiltration`); induced nondegenerate graded pairing (`gradedPairing`, `gradedPairing_nondegenerate`) and Lefschetz forms (`lefschetzForm`, `lefschetzForm_nondegenerate`); symmetry/alternating laws (`lefschetzForm_flip_of_isSymm`, `lefschetzForm_flip_of_isAlt`, `lefschetzForm_isSymm_of_isSymm_even`, `lefschetzForm_isAlt_of_isAlt_even`, `lefschetzForm_isSymm_of_isAlt_odd`, `lefschetzForm_isAlt_of_isSymm_odd` with `[NeZero (2 : k)]`); orthogonality and nondegeneracy on every primitive summand (`lefschetzForm_orthogonal_summands`, `lefschetzForm_nondegenerate_restrict_summand`, `lefschetzForm_nondegenerate_restrict_primitive`); `(-1)^j`-isometry under `grPow` (`lefschetzForm_grPow_isometry`); and a sharp `ZMod 2` counterexample showing `S_1` need not be alternating when `char k = 2` (`charTwo_lefschetzForm_not_isAlt_counterexample`). |
| [Sl2AndTensor.lean](Sl2AndTensor.lean) | Any field `k` for `jacobson_morozov_gl`; `[CharZero k]` for `𝔰𝔩₂`, tensor, and `Hom` theorems | `𝔰𝔩₂`-relations (`SatisfiesSl2Relations`, bridged to Mathlib's `IsSl2Triple` via `satisfiesSl2Relations_of_isSl2Triple` and `isSl2Triple_of_satisfiesSl2Relations`), Jacobson–Morozov for `𝔤𝔩(V)` (`jacobson_morozov_gl`, bridged to `IsSl2Triple` when `[CharZero k]` and `N ≠ 0`), `𝔰𝔩₂`-triple characterization over arbitrary `[CharZero k]` fields via complete reducibility over `AlgebraicClosure k` and Lagrange-interpolation descent (`sl2_weight_filtration_eq_of_relations`, `sl2_weight_filtration_eq`, `eigenspaceFiltration`), tensor product compatibility (`monodromyWeightFiltration_tensor`), internal `Hom` compatibility (`monodromyWeightFiltration_hom`), and sharp `ZMod 2` counterexamples (`charTwo_tensorProduct_counterexample`, `charTwo_hom_counterexample`). |

## Out of scope

Deligne's *relative* monodromy weight filtration with respect to a pre-existing filtration
(*Weil II*, §1.6.13) is intentionally out of scope.
