# Universal Upper-Bound Realization $n$ for Minimum Complete $\mathrm{EFX}_0$ Multiplicity (`TruthMines.AdditiveEFX`)

This directory provides a Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) proving that **for every $n \ge 1$ and every $m \ge n + 1$, there exists a strictly positive integer additive valuation profile on $n$ agents and $m$ indivisible goods admitting exactly $n$ complete labelled $\mathrm{EFX}_0$ (and positive-good `IsEFXPos`) allocations**, paired with an independent deterministic certificate suite in [`certificates/additive-efx-existence/`](../../certificates/additive-efx-existence/README.md).

## Problem Context & Literature Comparison

Given a finite set of agents $\iota$ ($|\iota| = n$) and a finite set of indivisible goods $G$ ($|G| = m$) with additive valuations $v_i : G \to \mathbb{Z}$ ($v_i(S) = \sum_{g \in S} v_i(g)$), a complete bundle partition $X = (X_i)_{i \in \iota}$ of $G$ (`IsCompleteAllocation X`) satisfies **strong $\mathrm{EFX}_0$** (`IsEFX0 v X`, matching Definition 2.2 `EFX` of Neoh and Teh, *AAAI 2025*, `arXiv:2504.03951`) if

$$\forall i, j \in \iota,\; \forall g \in X_j,\quad v_i(X_j \setminus \{g\}) \le v_i(X_i),$$

explicitly allowing removal of zero-valued goods $v_i(g) = 0$. (Plaut and Roughgarden's positive-good relaxation `IsEFXPos v X` restricts removal to goods with $v_i(g) > 0$; unlike Neoh and Teh's Definition 5.1 `EFX+`, which adds $g$ to $X_i$ and coincides with `IsEFX0` for additive valuations, `IsEFXPos` differs when $v$ has zeros and coincides identically with `IsEFX0` whenever `IsPosProfile v` holds.)

Neoh and Teh (*AAAI 2025*, `arXiv:2504.03951`) studied the minimum number of complete labelled EFX allocations across $n$-agent, $m$-good instances under monotone valuations (Conjecture 6.1: *"With $n$ agents, there are at least $n$ EFX allocations"*). While non-additive submodular counterexamples (`arXiv:2604.18216`) refute general monotone EFX existence for $n \ge 3$, both the lower and upper bounds remain central for additive valuations:

- For $m \le n$, the exact minimum is $\frac{n!}{(n - m)!}$ (Neoh–Teh Proposition 3.5), and for $m = n + 1$ the exact minimum is $n$ (Neoh–Teh Proposition 3.6).
- For $m = n + 2$, Neoh and Teh proved a lower bound of $n$ (Theorem 3.8) and an additive upper-bound construction with at most **$n^2$** EFX allocations (Theorem 3.7, reporting an empirical random-search minimum of $14$ at $n = 5, m = 7$).
- For identical valuations with $m \ge n$, the exact minimum is $n!$ (Neoh–Teh Theorem 3.13), giving the general upper bound **$n!$** across arbitrary $m \ge n$ (Neoh–Teh Corollary 3.14).
- Recent follow-ups gave a 3-agent family of multiplicity $3$ for $n = 3, m \ge 4$ (`jb11206/EFX_three-agent-multiplicity`) and computer-enumerated finite witnesses for $n = 4, 5 \le m \le 10$ and $(5, 8)$ (Pullagurla, `Zenodo 24615834`; Flanagan 2026, noting an infinite family achieving count $n$ at $m = n + 2$ as open).

`sharpPosProfile n m` realizes the **upper bound $n$ across all $n \ge 1$ and all $m \ge n + 1$** using strictly positive integer additive valuations:

1. **General upper bound ($m \ge n + 1$)**: Improves Neoh and Teh's Corollary 3.14 upper bound from $n!$ to $n$ across all $n \ge 1, m \ge n + 1$ (`exists_pos_profile_exact_efx0_count_eq`).
2. **Exact matching bound at excess two ($m = n + 2$)**: Tightens Neoh and Teh's Theorem 3.7 upper bound from $n^2$ to $n$, matching Theorem 3.8's lower bound $n$ (`exists_pos_profile_excess_two_efx0_count_eq`).

## Module Overview

| Module | Lines | Main Formalized Results |
| :--- | ---: | :--- |
| `Basic.lean` | 168 | `bundleVal`, `IsNonnegProfile`, `IsPosProfile`, `IsBundleAllocation`, `IsCompleteAllocation`, `allocOfAssign` bijection (`allocOfAssign_injective`, `isCompleteAllocation_allocOfAssign`, `exists_assign_of_isCompleteAllocation`), and `IsEFX0` vs. `IsEFXPos` (`isEFX0_iff_isEFXPos_of_isPosProfile`). |
| `MultiplicityProfile.lean` | 431 | Closed-form strictly positive two-parameter family `sharpPosProfile n m : Fin n → Fin m → ℤ`, `isPosProfile_sharpPosProfile`, `sharpAssign_injective`, and sufficiency `isEFX0_allocOfAssign_sharpAssign`. |
| `MultiplicitySharpness.lean` | 766 | Converse uniqueness `eq_sharpAssign_of_isEFX0`, exact assignment and complete bundle-partition characterizations (`isEFX0_allocOfAssign_sharpPosProfile_iff`, `isCompleteAllocation_and_isEFX0_sharpPosProfile_iff`), and exact count-$n$ theorems (`card_efx0_assign_sharpPosProfile`, `card_complete_efx0_sharpPosProfile`, `exists_pos_profile_exact_efx0_count_eq`, `exists_pos_profile_excess_two_efx0_count_eq`). |


## Three Types of Goods: Multiplicity-Vector Reduction & Separable Walrasian Water-Filling (Campaign in Progress)

Toward unconditional complete strong $\mathrm{EFX}_0$ existence for four agents and three types of goods across arbitrary multiplicity vectors $(m_0, m_1, m_2) \in \mathbb{N}^3$ (posed as open in Davidiuk et al., *AAAI 2026*, `arXiv:2601.03438`, Open Question 1, and Atashbar 2026, `hexagon:2612.00537v1`), the following modules formalize the exact multiplicity-matrix reduction and general-$n$ Walrasian water-filling machinery (`0 sorry`, `0 native_decide`):

| Module | Lines | Main Formalized Results |
| :--- | ---: | :--- |
| `GoodTypes.lean` | 511 | `exists_complete_efx0_typed_iff` (bundle–multiplicity equivalence), `typedPerturb` / `isTypeCountEFX0_of_typedPerturb` (strict-order positive perturbation), and `isTypeCountEFX0_add_favRound` / `exists_typeCount_efx0_of_exhausted_fav` (favorite-round lifting). |
| `TypeEnvyCycle.lean` | 300 | `IsTypeCountAlloc.comp_perm`, `IsTypeCountEFX0.comp_perm_of_le`, welfare-maximizing `exists_typeCount_pareto_unenvied`, and iterative least-type insertion `exists_typeCount_efx0_add_min_type`. |
| `TwoGoodTypes.lean` | 668 | Closed-form general-$n$ two-good-type complete $\mathrm{EFX}_0$ theorem (`exists_typeCount_efx0_two_types`, `exists_complete_efx0_two_types`; Gorantla–Marwaha–Velusamy, *SODA 2023*) and general-$n$ three-type common-worst theorem (`exists_typeCount_efx0_three_types_of_common_worst`). |
| `ThreeTypesReduction.lean` | 429 | `exists_typeCount_efx0_perm_types`, `exists_typeCount_efx0_three_types_of_zero_stock`, `exists_typeCount_efx0_coalition_split`, and `four_agents_three_types_reduces_to_scarce_fav` (reducing arbitrary 4-agent 3-type instances to $1 \le m_0 < |N_0| \le 4$ with no common worst type). |
| `SubFavoriteLifting.lean` | 201 | Restricted sub-favorite round lifting (`isTypeCountEFX0_add_subfavRound_mul`, `isTypeCountEFX0_add_subfavRound_mul_of_support`) and uniform single-type shift invariance (`isTypeCountEFX0_add_uniform_mul`). |
| `SeparableWalrasian.lean` | 618 | Discrete water-filling (`exists_discrete_waterfill`, `pos_of_discrete_waterfill_above_catchup`) and general-$n$ three-type separable Walrasian numéraire water-filling (`isTypeCountEFX0_of_walrasian_waterfill`, `exists_typeCount_efx0_separable_walrasian_above_catchup`, `exists_typeCount_efx0_separable_walrasian_disjoint`). |
| `DisjointWalrasian.lean` | 638 | `scarce_fav_disjoint_capacity_le_four` ($m_0 + u_1 \le 4$ under $\text{max\_worst} \le 2$) and disjoint-singleton Walrasian reductions. |
| `AlmostCommonWorst.lean` | 410 | Almost-common-worst ($3$ agents sharing a worst type) reduction to $\text{max\_worst} \le 2$. |
| `RealTypedEFX.lean` | 112 | Real-valuation lifting from integer typed-good existence to $\mathbb{R}_{\ge 0}$ valuations. |
| `SellerOptimalWaterfill.lean` | 431 | Multi-item seller-optimal Bellman–Ford Walrasian prices and discrete water-filling (`exists_max_scaled_welfare_perm`, `exists_seller_optimal_walrasian_prices`, `exists_seller_optimal_waterfill_bundle`). |
| `FrozenCoalitionReduction.lean` | 259 | Frozen-singleton reduction (`four_agents_three_types_reduces_to_unfreezable_catchup`), narrowing the remaining 4-agent 3-type gap to unfreezable catch-up regimes under $\text{max\_worst} \le 2$. |
| `ThreeZerosHighSurplus.lean` | 833 | Explicit closed-form Dual Walrasian water-filling for $m_0 = 3 < |N_0|$, $\text{max\_worst} \le 2$, closing the entire High-Surplus regime (`exists_typeCount_efx0_three_zeros_high_surplus`, both $r_1 = 0$ and $r_1 = 1$ Regimes A/B, both orientations). |
| `ThreeZerosScarceSubfav.lean` | 402 | Unconditional $m_0 = 3$, $\min(m_1, m_2) \le 1$ complete $\mathrm{EFX}_0$ existence (`exists_typeCount_efx0_three_zeros_min_subfav_le_one`) combining High-Surplus Walrasian water-filling with closed-form low-surplus catch-up and balanced splitting. |
