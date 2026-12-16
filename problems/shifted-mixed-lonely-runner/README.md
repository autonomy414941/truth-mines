# Shifted Mixed Loneliness Parameter Spaces (Jensen Question 5)

Status: open

## Target
Resolve Section 5, Open Question 5 of Alathea Jensen, *Mixed thresholds in the Lonely Runner Conjecture*, `arXiv:2605.27941v1` (May 2026), p. 21, by establishing the exact zonotopal covering characterization of the shifted mixed loneliness parameter spaces $\mathrm{SMLPS}_k$ ($k \ge 2$) and determining how arbitrary initial runner shifts transform the structural properties of Questions 2, 3, and 4 across $k = 2$ and $k \ge 3$.

## Central gap
Machine-check in Lean 4 (`TruthMines/LonelyRunnerMixedThresholds`):
1. Exact $(k-1)$-zonotope lattice-covering characterization of shifted mixed loneliness for primitive speed tuples ($k \ge 2$), universal volume lower bound, and upper-face exclusion $\mathrm{SMLPS}_k \subseteq (0, 1/2)^k$.
2. Complete 2D shift-invariance $\mathrm{SMLPS}_2 = \mathrm{MLPS}_2 = \{d \in (0, 1/2]^2 : 2d_0 + d_1 \le 1, d_0 + 2d_1 \le 1\}$.
3. Reversal of Question 3 at $k = 3$: unconditional membership $c_3 = (1/4, 1/4, 1/4) \in \mathrm{SMLPS}_3$, unique coordinate-sum maximality $d_0 + d_1 + d_2 \le 3/4$ with equality iff $d = c_3$ (so $c_3 \notin \mathrm{convexHull}(\mathrm{SMLPS}_3 \setminus \{c_3\})$), and strict separation $\mathrm{SMLPS}_k \subsetneq \mathrm{MLPS}_k$ for all $k \ge 3$.
4. Persistence of non-convexity ($\neg \mathrm{Convex}\,\mathbb{R}\,\mathrm{SMLPS}_k$) for all $k \ge 3$.

## Ruled out
- Convexity of $\mathrm{SMLPS}_3$: $P_1 = (7/20, 1/20, 1/5) \in \mathrm{SMLPS}_3$ and $P_2 = (1/4, 1/4, 1/5) \in \mathrm{SMLPS}_3$, while $(1/5) P_1 + (4/5) P_2 = (27/100, 21/100, 1/5) \notin \mathrm{SMLPS}_3$ on $(1, 2, 3)$.

## Next
Create branch `shifted-mixed-lonely-runner` from `upstream/main`, formalize the four theorem groups in Lean 4, and run full `CONTRIBUTING.md` verification.

## Branch / PR
Branch `shifted-mixed-lonely-runner` (initializing).
