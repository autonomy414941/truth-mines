# Odd cycles of cliques and Hedetniemi's conjecture

Status: open

## Target

Tardif's question in Zhu, [Question 6.5](https://arxiv.org/abs/2502.16078).
For each d ≥ 2, can J = C_{2d+1}[K_m] have both χ(J) > n and χ(K_n^J) > n?

## Central gap

Write n = 2m+k. Previously 0 < dk < m was at issue, by the clique bound
and χ(J) = 2m + ⌈m/d⌉. Merged [PR #644](https://github.com/tomato414941/truth-mines/pull/644) (`TruthMines.CycleBlowup.tardif`) proved χ(K_{2m+k}^J) ≤ 2m+k in Lean whenever (2d−1)k ≤ m, leaving

    m/(2d−1) < k < m/d.

Multi-block index compression gives (2d−1)k − ⌊m/((d−1)k+1)⌋ ≤ m (saving O(1) colors, which does not change the asymptotic slope 1/(2d−1)). For d=2 (C_5[K_m]), the full problem reduces to coloring `Good 4` in r_last = 2m−2k ≥ 2k+2 colors; k ≤ 2 is completely proved mathematically (see Progress), so the first remaining case for d=2 is m=7, k=3, n=17 (where r_last = 8). Moreover, proving standalone `χ(P_H(m, k)) ≤ αk + O(1)` for any `α < 2` immediately gives `χ(Good 4) ≤ (2+α)k + O(1)` and strictly improves the asymptotic slope `1/3` to `2/(4+α)`.

## Ruled out

- **[Lean] (#644).** Theorem `tardif` excludes every k > 0 with (2d−1)k ≤ m (`blowup_bound` works for any connected-ordered base on p ≥ 2 vertices whenever (p−2)k ≤ m and χ(J) > n).
- **[argument]** A rule certifying a color solely by its support through one common family of sets with pairwise cross-adjacency cannot work when k > 0 and n ≥ 2d+1.
- **[computation] + [argument] (Two-row & unordered-A_2 barriers).** After shrinking by A_{2d−1} into [m+k], any coloring rule on `Good 4` (d=2) depending only on `(I_x, ψ_x|_{S_0 ∩ S_2}, ψ_x(t_x))` fails to save 2 colors once both index-block and value-interval pigeonholes fail: exact CP-SAT proves `(m=5, |I|=3, N=7 → R=5)` is `INFEASIBLE`. Fixing `c = ψ_x(t_x)` for `ψ_x(t_x) < R` and letting `c ∈ ψ_x(S_0 ∩ S_2) ∩ [R]` depend only on `(ψ_x(t_x), ψ_x(S_0 ∩ S_2), set(ψ_x(A_2)))` (forgetting tuple order of A_2 and Row-1 slots) is `UNSAT` on full unrestricted `G_4(4, 2)` (`N=6 → R=4`, exact lazy CP-SAT in 6 iterations / 954 realized 4-row edges).
- **[computation] (Bipartiteness of `P_H(m, 2)` refuted).** Although `P_H(m, 2)` is triangle-free for all m and `C_5, C_7`-free at m=3, exact BFS + SAT on `P_{H,const}(3, 2)` finds odd cycles of length ≥ 9 (at 2,645 expanded states) while confirming `χ(P_H(3, 2)) = 3`; full `P_{H,const}(2, 2)` (25,920 vertices, 87,840 edges) is connected and 4-colorable (`C=2` UNSAT).
- **[computation] + [argument] (Pinned-`shrink` color-sharing barrier at k ≥ 3).** Pinning `P_1` to `c_1(x) = shrink (2m) k (A_2(x) ++ A_3(x)) t_x ∈ [0, k)` and `P_2` to `k + c_2(x) = k + shrink (2m) k (A_0(x) ++ A_1(x)) t_x ∈ [k, 2k)` cannot extend to `P_H(m, 3)` in ≤ 9 colors (`pinned-7`, `pinned-8`, `pinned-9` are all `UNSAT` on the 3,000-vertex BFS ball around the relabeled 4-clique of `P_{H,const}(4, 3)`, which embeds into all `m ≥ 4`, including `m=7, k=3` where `r_last = 8`).

## Progress

- **[argument] (Constant-row-`2d` retraction, cross-edge `H`-localization & clique bound `ω(Good 4) = 2k`).** Replacing Row `2d` of each `x ∈ Good (2d)` by `(t_x, …, t_x)` (for a value `t_x` repeated ≥ 2 times in Row `2d`) retracts `Good (2d)` onto `Good_const(2d)`. On `Good 4` (`d=2`), `S_0(x) ∩ S_3(x) ⊆ H_x` and across every edge `x ~ y` both `S_0(x) ∩ S_3(y) ⊆ H_x ∩ H_y` and `S_3(x) ∩ S_0(y) ⊆ H_x ∩ H_y`; every clique has pairwise distinct `t`-values inside `[2m+k] \ (S_0(x_1) ∪ S_3(x_1))` of size `≤ 2k`, giving `ω(Good 4) = 2k` for `m ≥ k`.
- **[argument] + [computation] (Sharp clique bound `ω(P_H(m, k)) ≤ ⌊4k/3⌋` & `2k`-colorability of dense `Good_const 4` balls).** For any clique `C ⊆ P_H(m, k)` anchored at `z_0 ∈ C` with four-bucket counts `a_{10} + a_{01} + a_{11} + a_{00} = |H_{z_0}| = k` (by membership in `S_0(z_0)` and `S_3(z_0)`), vertices with `t ∈ S_1(z_0)` and `t ∈ S_2(z_0)` consume pairwise disjoint replacement elements in `H_{z_0} \ S_0(z_0)` and `H_{z_0} \ S_3(z_0)` respectively while satisfying `#(S_1) ≤ a_{01} + a_{11}`, `#(S_2) ≤ a_{10} + a_{11}`, and `#(H) ≤ a_{00}`, giving `|C| ≤ (k − a_{11}) + min(2a_{11}, a_{00}) ≤ ⌊4k/3⌋`. Exact symbolic SAT over full `P_{H,const}(m, k)` confirms `ω(P_H(2,2)) = ω(P_H(3,2)) = 2`, `ω(P_H(2,3)) = ω(P_H(3,3)) = ω(P_H(4,3)) = 4`, `ω(P_H(3,4)) = ω(P_H(4,4)) = 5`, and `ω(P_H(3,5)) = 6`. Furthermore:
  - Standalone `3,500`-vertex BFS balls around maximum cliques of `P_{H,const}` satisfy `χ ≤ k+1`: `P_H(2,3)` (46,915 edges), `P_H(3,3)` (57,807 edges), `P_H(4,3)` (83,481 edges) are 4-colorable, and `P_H(3,4)` (29,186 edges around a 5-clique) is 5-colorable (matching full `P_H(1,3)` and `P_H(1,4)`).
  - Unpinned clique-seeded BFS balls of full `Good_const 4(m, k)` are `2k`-colorable across every tested case: `Good_const 4(2,2)` (5,000 nodes, 31,467 edges) in 4 colors, `Good_const 4(3,3)` (2,500 nodes, 86,926 edges) and `Good_const 4(4,3)` (3,500 nodes, 118,829 edges seeded with both a 6-clique and a `P_H` 4-clique) in 6 colors, and `Good_const 4(4,4)` (3,000 nodes, 302,728 edges around an 8-clique) in 8 colors.
- **[argument] (Three-part decomposition `Good 4 = P_1 ⊔ P_2 ⊔ P_H` and complete 6-coloring for `k = 2`).** `c_1` colors `P_1` in `k` colors and `c_2` colors `P_2` in `k` colors (`P_H(m, 1)` consists of isolated vertices, giving `χ(Good 4(m, 1)) = 2`). For `k = 2`, partitioning `P_H(m, 2)` into `Q_{10}` (colored by `c_2 ∈ {0, 1}`, zero edges to `P_1`), `Q_{01}` (colored by `2 + c_1 ∈ {2, 3}`, zero edges to `P_2`), and `Q_{00} ⊔ Q_{11}` (2-colored in `{4, 5}` by the sign of `π_z = A_1(z) ++ A_2(z) ++ [t_z, u_z] ∈ S_{2m+2}`, which changes by a single transposition across every internal edge) proves `χ(Good 4(m, 2)) ≤ 6 ≤ 2m−4` for all `m ≥ 5`. (Prior-art check including `arXiv:2611.07924` / `IIS-C-3193` confirmed disjoint scope: list-coloring clique partitions `f'(G,m)`, not exponential graphs.)

## Next

Convert the `O(k)` chromatic bound on `P_H(m, k)` or `Good 4(m, k)` into an explicit Lean-formalizable coloring for general `k ≥ 3`:
1. **Asymptotic slope break (`1/3 → 2/(4+α)`) via standalone `P_H(m, k)` coloring**: Generalize the `Q`-bucket + permutation-parity decomposition of `P_H(m, 2)` to `P_H(m, k)` using the four-bucket decomposition `H_z \ {t_z} = H_{10} ⊔ H_{01} ⊔ H_{11} ⊔ H_{00}`. Note that any explicit `(2k − εk)`-coloring of `P_H(m, k)` (such as `⌊3k/2⌋ + O(1)` or `k + O(1)`) immediately yields `χ(Good 4) ≤ 2k + χ(P_H) ≤ (4−ε)k + O(1)`, strictly improving PR #644's slope `1/3` (and extending to `d ≥ 3` on `Good (2d)` where `(2d−2)k ≤ m` leaves `r_last = 2m − (2d−2)k`).
2. **Full `C_5[K_m]` resolution (`χ(Good 4) ≤ 2k + 2 ≤ 2m − 2k`)**: Extract an explicit `2k`-coloring (or `(2k+2)`-coloring) invariant from SAT models on full `Good_const 4(2, 2)` (129,600 vertices) and `Good_const 4(3, 3)`.

## Branch / PR

[Merged PR #644](https://github.com/tomato414941/truth-mines/pull/644) (`TruthMines/CycleBlowup`). Follow-up exploration in progress; no new PR opened yet (holding PR creation until an asymptotic slope improvement or full `C_5[K_m]` resolution is proved and formalized).
