# L²-Invariants and Murray–von Neumann Dimension

Unconditional Murray–von Neumann dimension, Kaplansky trace bounds and direct finiteness, and
free finite-type Hilbert `L(Γ)`-chain complexes with reduced `L²`-homology and `L²`-Betti numbers
for discrete groups `Γ`, built directly on
[Bicommutant.lean](../Bicommutant.lean) (`amplify`),
[GroupFactor.lean](../GroupFactor.lean) (`leftTranslation_mem_groupVonNeumann`),
[GroupTrace.lean](../GroupTrace.lean), [GroupVonNeumann.lean](../GroupVonNeumann.lean), and
[RegularRepresentation.lean](../RegularRepresentation.lean).

All theorems hold for arbitrary discrete groups `Γ` without countability assumptions (except
`l2Dim_eq_finrank_div_card`, which assumes `[Fintype Γ]`; `exists_restrictEquiv_l2Dim`, which
assumes `[Finite (Γ ⧸ H)]`; and `l2Betti_zero_cayleyOneComplex`, which assumes a finite generating
set `S : Fin m → Γ`).

| Module | Main results |
| --- | --- |
| [Dimension.lean](Dimension.lean) | `l2Vec Γ n` (`ℓ²(Γ)^n`), `diagRight` (defined via `Bicommutant.amplify`), `entryCLM` (rectangular generalization of `Bicommutant.entry`), `IsGammaEquiv`, equivalence with matrix entries in `L(Γ)` (`isGammaEquiv_iff_entries_mem`), unnormalized matrix trace `matrixTrace`, closed `Γ`-invariant submodules `IsL2Module`, and Murray–von Neumann dimension `l2Dim`. Proves normalization (`l2Dim_bot`, `l2Dim_top`), bounds (`l2Dim_nonneg`, `l2Dim_le`), faithfulness (`l2Dim_eq_zero_iff` under `IsL2Module V.topologicalClosure`, `l2Dim_eq_nat_iff` under `IsL2Module V`), monotonicity (`l2Dim_mono`), orthogonal additivity (`l2Dim_add_orthogonal`, `l2Dim_add_inf_orthogonal`), modularity (`l2Dim_sup_add_inf`), rank–nullity via bounded resolvent approximations `(T* T + ε)⁻¹ T* T` (`l2Dim_ker_add_range`, `l2Dim_rank_nullity`, using `ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map`), weak-isomorphism invariance (`l2Dim_eq_of_weak_iso`), additivity on weakly exact short sequences (`l2Dim_exact`), normality under monotone increasing unions and antitone decreasing intersections (`tendsto_l2Dim_iSup_of_monotone`, `l2Dim_iSup_of_monotone`, `tendsto_l2Dim_iInf_of_antitone`, `l2Dim_iInf_of_antitone`, using `Submodule.starProjection_tendsto_closure_iSup` and `Submodule.iInf_orthogonal`), finite-group agreement (`l2Dim_eq_finrank_div_card`, using `LinearMap.trace_eq_sum_inner` and `LinearMap.IsProj.trace`), and finite-index subgroup restriction (`exists_restrictEquiv_l2Dim`, using `Submodule.starProjection_map_apply`). |
| [DirectFiniteness.lean](DirectFiniteness.lean) | Matrix-trace formula for orthogonal projections (`matrixTrace_projection_eq_l2Dim_range`, using `isStarProjection_iff_eq_starProjection_range`), range bounds (`matrixTrace_projection_nonneg`, `matrixTrace_projection_le` for any `IsStarProjection p`), Kaplansky faithfulness for `Γ`-equivariant projections (`matrixTrace_projection_eq_zero_iff`, `matrixTrace_projection_eq_nat_iff`), scalar `groupTrace` bounds (`groupTrace_projection_bounds`, proving `0 ≤ (groupTrace p).re ≤ 1` and `(groupTrace p).im = 0` for any `IsStarProjection p`) and faithfulness on `L(Γ)` (`groupTrace_projection_eq_zero_iff`, `groupTrace_projection_eq_one_iff`), stable/direct finiteness (`isGammaEquiv_direct_finite` assuming `IsGammaEquiv S`, `groupVonNeumann_direct_finite` assuming `a ∈ groupVonNeumann Γ`), and **Kaplansky's direct finiteness theorem for `ℂ[Γ]`** (`groupRing_direct_finite`). |
| [ChainComplex.lean](ChainComplex.lean) | Free finite-type Hilbert `L(Γ)`-chain complexes (`L2ChainComplex`), `cycles`, `boundaries` (topological closure of `im (C.d p)`), `reducedHomology`, and `l2Betti`. Proves bounds and vanishing (`L2ChainComplex.l2Betti_nonneg`, `L2ChainComplex.l2Betti_le_dim`, `L2ChainComplex.l2Betti_eq_zero_iff`), the **Euler–Poincaré identity** for bounded complexes with `C.dim (N + 1) = 0` (`l2_euler_poincare`), **chain-homotopy invariance** under `Γ`-equivariant chain maps and homotopies (`L2ChainHomotopyEquiv` with `hC_equiv`, `hD_equiv`; `l2Betti_eq_of_homotopyEquiv`), the dimension of `L²`-invariant vectors (`l2Dim_l2InvariantsVec`: `1 / Nat.card Γ` if `Finite Γ`, else `0`), and the zeroth `L²`-Betti number of the Cayley `1`-skeleton of a finitely generated group (`l2Betti_zero_cayleyOneComplex`). |

## References

* W. Lück, *L²-Invariants: Theory and Applications to Geometry and K-Theory*, Sections 1.1, 1.2, 1.3, and 6.2.
* F. J. Murray, J. von Neumann, *On rings of operators IV*, Ann. of Math. 44 (1943).
* I. Kaplansky, *Fields and Rings*, Part III (direct finiteness of group algebras).
