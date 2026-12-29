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
  (`exists_complete_efx0_int_of_real`), bounded integer linear-combination non-degeneracy
  (`IsBoundedCoeffFree`, `IsPosNonDeg`, `IsBoundedCoeffFree.bundleVal_ne_of_ne`), and
  finite-precision base-3 positive perturbation (`exists_pos_nondeg_reduction`) pulling back
  `IsEFX0` allocations to arbitrary nonnegative additive profiles.
- [`RemVal.lean`](RemVal.lean): max-after-one-removal bundle valuation `remVal u S`, attainment
  at a minimum-value good (`exists_mem_remVal_eq`), basic bounds (`remVal_nonneg`,
  `remVal_le_bundleVal`, `remVal_le_iff`), and nonnegative `EFX₀` characterization
  (`isEFX0_iff_remVal_le`).
- [`ThreeAgentsComplete.lean`](ThreeAgentsComplete.lean): minimal-cardinality bundle trimming
  (`exists_min_subset_gt`), 3-bundle single-agent Plaut–Roughgarden EFX partitioning
  (`exists_pr3_efx_partition`), 2-bundle Plaut–Roughgarden split above a threshold
  (`exists_pr2_above_bound`), the Akrami–Alon–Chaudhury–Garg–Mehlhorn–Mehta Section 4.1
  potential-monotone 3-agent invariant and transition (`IsEFXFeasible3`, `phi3`, `IsAAC3Inv`,
  `aac3_step_or_efx0`), complete 3-agent `EFX₀` existence on any finite good subset under strictly
  positive non-degenerate valuations (`exists_bundle_efx0_three_agents_pos_nondeg`), and
  unconditional complete 3-agent `EFX₀` existence over `ℝ` and `ℤ`
  (`exists_complete_efx0_three_agents_real`, `exists_complete_efx0_three_agents_int`).

## Literature References and Theorem Mapping

- I. Caragiannis, D. Kurokawa, H. Moulin, A. D. Procaccia, N. Shah, and J. Wang, *The Unreasonable
  Fairness of Maximum Nash Welfare*, *ACM Transactions on Economics and Computation* 7(3), Article
  12, 2019 (originally EC 2016; Definition 4.5 for positive-good EFX).
- B. Plaut and T. Roughgarden, *Almost Envy-Freeness with General Valuations*, *SIAM Journal on
  Discrete Mathematics* 34(2):1039–1068, 2020 (originally SODA 2018; Definition 2.3 for `EFX₀`).
- B. R. Chaudhury, J. Garg, and K. Mehlhorn, *EFX Exists for Three Agents*, *Journal of the ACM*
  71(1), Article 4, 2024 (originally EC 2020; Theorem 1.1).
- H. Akrami, N. Alon, B. R. Chaudhury, J. Garg, K. Mehlhorn, and R. Mehta, *EFX: A Simpler
  Approach and an (Almost) Optimal Guarantee via Rainbow Cycle Number*, *Operations Research*
  73(2):738–751, 2025 (DOI `10.1287/opre.2023.0433`, `arXiv:2205.07638`, Section 4.1).
- T. Y. J. Neoh and N. Teh, *Understanding EFX Allocations: Counting and Variants*, *Proceedings of
  the AAAI Conference on Artificial Intelligence* (AAAI 2025), `arXiv:2504.03951` (Definitions 2.1,
  2.2, and 5.1).

| Classical concept / theorem | Literature locator | Lean declaration |
| :--- | :--- | :--- |
| Complete bundle partition, strong `EFX₀`, positive-good `IsEFXPos`, assignment bijection | Plaut–Roughgarden (SIDMA 2020, Def. 2.3); Caragiannis et al. (ACM TEAC 2019, Def. 4.5); Neoh–Teh (AAAI 2025, Defs. 2.1, 2.2, 5.1) | `IsCompleteAllocation`, `IsEFX0`, `IsEFXPos`, `allocOfAssign_injective`, `exists_assign_of_isCompleteAllocation`, `isEFX0_iff_isEFXPos_of_isPosProfile` |
| Non-degenerate positive perturbation and pullback to arbitrary nonnegative additive profiles | Chaudhury–Garg–Mehlhorn (JACM 2024, §2); Akrami et al. (Oper. Res. 2025, §2) | `IsBoundedCoeffFree`, `IsPosNonDeg`, `IsBoundedCoeffFree.bundleVal_ne_of_ne`, `exists_pos_nondeg_reduction` |
| Max-after-one-removal operator and nonnegative `EFX₀` characterization | Plaut–Roughgarden (SIDMA 2020); Akrami et al. (`arXiv:2205.07638`, §4.1) | `remVal`, `exists_mem_remVal_eq`, `isEFX0_iff_remVal_le` |
| Minimal trimming, 3-bundle and 2-bundle Plaut–Roughgarden EFX partitioning | Plaut–Roughgarden (SIDMA 2020); Akrami et al. (`arXiv:2205.07638`, §4.1) | `exists_min_subset_gt`, `exists_pr3_efx_partition`, `exists_pr2_above_bound` |
| 3-agent potential-monotone `EFX₀` existence on non-degenerate positive valuations | Akrami et al. (`arXiv:2205.07638`, §4.1) | `phi3`, `IsAAC3Inv`, `aac3_step_or_efx0`, `exists_bundle_efx0_three_agents_pos_nondeg` |
| Unconditional complete strong `EFX₀` existence for 3 additive agents over `ℝ` and `ℤ` | Chaudhury–Garg–Mehlhorn (JACM 2024, Thm. 1.1); Akrami et al. (Oper. Res. 2025, §4.1) | `exists_complete_efx0_three_agents_real`, `exists_complete_efx0_three_agents_int` |

## Downstream Consumers & Scope

- [`TruthMines/Results/AdditiveEFX/`](../../../Results/AdditiveEFX/README.md) imports
  `TruthMines.Core.GameTheory.AdditiveEFX.Basic` for its universal count-`n` complete `EFX₀`
  multiplicity theorems.
- Theorem 1 of Akrami et al. (*Oper. Res.* 2025) covers one additive agent and two general monotone
  agents; this formalization establishes the three-additive-agents specialization
  (Chaudhury–Garg–Mehlhorn, *JACM* 2024, Theorem 1.1) using the Section 4.1 potential-monotone
  proof structure.
- All proofs in this subtree are unconditional Lean 4 kernel proofs using only the standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no `native_decide`, and no custom
  axioms.
