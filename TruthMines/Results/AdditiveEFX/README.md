# Universal Upper-Bound Realization $n$ for Minimum Complete $\mathrm{EFX}_0$ Multiplicity (`TruthMines.Results.AdditiveEFX`)

This directory provides a Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) proving that **for every $n \ge 1$ and every $m \ge n + 1$, there exists a strictly positive integer additive valuation profile on $n$ agents and $m$ indivisible goods admitting exactly $n$ complete labelled $\mathrm{EFX}_0$ (and positive-good `IsEFXPos`) allocations**, paired with an independent deterministic certificate suite in [`certificates/additive-efx-existence/`](../../../certificates/additive-efx-existence/README.md).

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

Shared fair-division definitions (`bundleVal`, `IsNonnegProfile`, `IsPosProfile`, `IsBundleAllocation`, `IsCompleteAllocation`, `allocOfAssign`, `IsEFX0`, `IsEFXPos`) and bundle-assignment bijection lemmas are imported from [`TruthMines/Core/GameTheory/AdditiveEFX/Basic.lean`](../../Core/GameTheory/AdditiveEFX/Basic.lean) (see [`TruthMines/Core/GameTheory/AdditiveEFX/README.md`](../../Core/GameTheory/AdditiveEFX/README.md)).

| Module | Lines | Main Formalized Results |
| :--- | ---: | :--- |
| `Statement.lean` | 64 | Closed `Claim.*` specifications importing the shared fair-division model from `TruthMines.Core.GameTheory.AdditiveEFX.Basic`. |
| `Solution.lean` | 22 | Public theorem bijection discharging `Claim.exists_pos_profile_exact_efx0_count_eq` and `Claim.exists_pos_profile_excess_two_efx0_count_eq`. |
| `MultiplicityProfile.lean` | 432 | Closed-form strictly positive two-parameter family `sharpPosProfile n m : Fin n → Fin m → ℤ`, `isPosProfile_sharpPosProfile`, `sharpAssign_injective`, and sufficiency `isEFX0_allocOfAssign_sharpAssign`. |
| `MultiplicitySharpness.lean` | 766 | Converse uniqueness `eq_sharpAssign_of_isEFX0`, exact assignment and complete bundle-partition characterizations (`isEFX0_allocOfAssign_sharpPosProfile_iff`, `isCompleteAllocation_and_isEFX0_sharpPosProfile_iff`), and exact count-$n$ theorems (`card_efx0_assign_sharpPosProfile`, `card_complete_efx0_sharpPosProfile`, `exists_pos_profile_exact_efx0_count_eq`, `exists_pos_profile_excess_two_efx0_count_eq`). |
