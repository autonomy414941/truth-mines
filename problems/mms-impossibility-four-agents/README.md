# MMS impossibility: improve the 20/21 bound (additive goods)

## Problem
For additive goods, find an instance where no allocation gives every agent at least an alpha fraction of their maximin share, for some alpha < 20/21.

Best known upper bound on the universally achievable ratio: 20/21. Ezra and Garbuz (arXiv:2609.15085, 2026) give a 4-agent, 11-good instance with 2 valuation types, MMS = 21 for every agent, and best egalitarian value 20. The earlier bound was 39/40 (Feige–Sapir–Tauber, 3 agents, 9 goods). For 4 agents, MMS allocations exist whenever there are at most 10 goods, so 11 goods is minimal.

The paper reports no exhaustive search and no negative results for smaller denominators.

## Target
An integer instance where every agent's MMS is T, witnessed by a hidden partition into bundles of value T. If no allocation gives all agents at least theta, the ratio is at most (theta-1)/T.

- T=20, theta=20 gives 19/20.
- T=41, theta=40 gives 39/41.
- Both beat 20/21.

## Status (w-5, 2026-12-18)
In progress. See the log section below.
