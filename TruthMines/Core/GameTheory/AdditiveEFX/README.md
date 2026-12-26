# Complete Strong `EFX₀` Allocations for Three Additive Agents

Lean namespace `TruthMines.Core.GameTheory.AdditiveEFX` (MIT license).

This subtree provides the shared additive fair-division model and unconditional existence theorem
for complete strong zero-tolerant envy-free up to any item (`EFX₀`) allocations among three agents
with nonnegative additive valuations over `ℝ` and `ℤ`.

## Modules

- [`Basic.lean`](Basic.lean): core additive fair-division definitions (`bundleVal`,
  `IsNonnegProfile`, `IsPosProfile`, `IsBundleAllocation`, `IsCompleteAllocation`, `allocOfAssign`,
  `IsEFX0`, `IsEFXPos`), the bijection between item assignments and complete bundle partitions
  (`allocOfAssign_injective`, `isCompleteAllocation_allocOfAssign`,
  `exists_assign_of_isCompleteAllocation`), and equivalence of `IsEFX0` and `IsEFXPos` on strictly
  positive profiles (`IsEFX0.isEFXPos`, `isEFX0_iff_isEFXPos_of_isPosProfile`).
- [`NonDegenerate.lean`](NonDegenerate.lean): integer-to-real reduction
  (`exists_complete_efx0_int_of_real`), empty-item base case (`exists_complete_efx0_of_isEmpty`),
  bounded integer linear-combination non-degeneracy (`IsBoundedCoeffFree`, `IsNormalizedPosNonDeg`),
  and finite-precision base-8 positive perturbation and row-sum normalization
  (`exists_normalized_pos_nondeg_reduction`) pulling back `IsEFX0` allocations to arbitrary
  nonnegative additive profiles.
- [`SeededPR2.lean`](SeededPR2.lean): max-after-one-removal bundle valuation `remVal u S`,
  characterization `isEFX0_iff_remVal_le`, removal-value bounds (`remVal_erase_le_sub`,
  `two_min_subtraction_bound`, `two_efx_sharp_floor`), and the two-sided seeded Plaut–Roughgarden
  2-agent split theorem (`exists_seeded_pr2_split`).
- [`ThreeAgentsComplete.lean`](ThreeAgentsComplete.lean): minimal-cardinality bundle trimming
  (`exists_min_subset_gt`), 3-bundle single-agent Plaut–Roughgarden EFX partitioning
  (`exists_pr3_efx_partition`), seeded 2-agent split above a threshold (`exists_pr2_above_bound`),
  the Akrami–Alon–Chaudhury–Garg–Mehlhorn–Mehta Section 4.1 potential-monotone 3-agent invariant
  and transition (`IsEFXFeasible3`, `phi3`, `IsAAC3Inv`, `aac3_step_or_efx0`), complete 3-agent
  `EFX₀` existence on any finite good subset under strictly positive non-degenerate valuations
  (`exists_bundle_efx0_three_agents_pos_nondeg`), and unconditional complete 3-agent `EFX₀`
  existence over `ℝ` and `ℤ` (`exists_complete_efx0_three_agents_real`,
  `exists_complete_efx0_three_agents_int`).

## Literature References and Theorem Mapping

- B. Plaut and T. Roughgarden, *Almost Envy-Freeness with General Valuations*, *SIAM Journal on
  Discrete Mathematics* 34(2):1039–1068, 2020 (originally SODA 2018).
- B. R. Chaudhury, J. Garg, and K. Mehlhorn, *EFX Exists for Three Agents*, *Journal of the ACM*
  71(1), Article 4, 2024 (originally EC 2020).
- H. Akrami, N. Alon, B. R. Chaudhury, J. Garg, K. Mehlhorn, and R. Mehta, *EFX: A Simpler
  Approach and an (Almost) Optimal Guarantee via Rainbow Cycle Number*, *Operations Research*
  73(2):903–914, 2025 (published online 2024; `arXiv:2205.07638`, Section 4.1).
- T. Y. J. Neoh and N. Teh, *On the Existence and Multiplicity of EFX Allocations*, *Proceedings of
  the AAAI Conference on Artificial Intelligence* (AAAI 2025), `arXiv:2504.03951` (Definitions 2.1,
  2.2, and 5.1).

| Classical concept / theorem | Literature locator | Lean declaration |
| :--- | :--- | :--- |
| Complete bundle partition, strong `EFX₀`, positive-good `IsEFXPos`, assignment bijection | Neoh–Teh (AAAI 2025, Defs. 2.1, 2.2, 5.1); Plaut–Roughgarden (SIDMA 2020) | `IsCompleteAllocation`, `IsEFX0`, `IsEFXPos`, `allocOfAssign_injective`, `exists_assign_of_isCompleteAllocation`, `isEFX0_iff_isEFXPos_of_isPosProfile` |
| Non-degenerate positive perturbation and pullback to arbitrary nonnegative additive profiles | Chaudhury–Garg–Mehlhorn (JACM 2024, §2); Akrami et al. (Oper. Res. 2024/2025, §2) | `IsBoundedCoeffFree`, `IsNormalizedPosNonDeg`, `exists_normalized_pos_nondeg_reduction` |
| Max-after-one-removal operator and seeded 2-agent Plaut–Roughgarden EFX split with sharp `1/3` floor | Plaut–Roughgarden (SIDMA 2020); Akrami et al. (`arXiv:2205.07638`, §4.1) | `remVal`, `isEFX0_iff_remVal_le`, `two_efx_sharp_floor`, `exists_seeded_pr2_split` |
| 3-bundle single-agent Plaut–Roughgarden EFX partition and minimal trimming | Plaut–Roughgarden (SIDMA 2020); Akrami et al. (`arXiv:2205.07638`, §4.1) | `exists_min_subset_gt`, `exists_pr3_efx_partition`, `exists_pr2_above_bound` |
| 3-agent potential-monotone `EFX₀` existence on non-degenerate positive valuations | Akrami et al. (`arXiv:2205.07638`, §4.1) | `phi3`, `IsAAC3Inv`, `aac3_step_or_efx0`, `exists_bundle_efx0_three_agents_pos_nondeg` |
| Unconditional complete strong `EFX₀` existence for 3 additive agents over `ℝ` and `ℤ` | Chaudhury–Garg–Mehlhorn (JACM 2024, Thm. 1.1); Akrami et al. (Oper. Res. 2024/2025, §4.1) | `exists_complete_efx0_three_agents_real`, `exists_complete_efx0_three_agents_int` |

## Downstream Consumers & Scope

- [`TruthMines/Results/AdditiveEFX/`](../../../Results/AdditiveEFX/README.md) imports
  `TruthMines.Core.GameTheory.AdditiveEFX.Basic` for its universal count-`n` complete `EFX₀`
  multiplicity theorems.
- All proofs in this subtree are unconditional Lean 4 kernel proofs using only the standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no `native_decide`, and no custom
  axioms.
