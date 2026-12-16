# Odd cycles of cliques and Hedetniemi's conjecture

Status: open

## Target

Tardif's question in Zhu, [Question 6.5](https://arxiv.org/abs/2502.16078).
For each d ≥ 2, can J = C_{2d+1}[K_m] have both χ(J) > n and χ(K_n^J) > n?

## Central gap

Write n = 2m+k. Previously 0 < dk < m was at issue, by the clique bound
and χ(J) = 2m + ⌈m/d⌉. Merged [PR #644](https://github.com/tomato414941/truth-mines/pull/644) (`TruthMines.CycleBlowup.tardif`) proved χ(K_{2m+k}^J) ≤ 2m+k in Lean whenever (2d−1)k ≤ m, leaving

    m/(2d−1) < k < m/d.

Multi-block index compression gives (2d−1)k − ⌊m/((d−1)k+1)⌋ ≤ m (saving O(1) colors, which does not change the asymptotic slope 1/(2d−1)). For d=2 (C_5[K_m]), the full problem reduces to coloring `Good 4` in r_last = 2m−2k colors; k ≤ 2 is now completely proved mathematically (see Progress), so the first remaining case for d=2 is m=7, k=3, n=17 (where r_last = 8).

## Ruled out

- **[Lean] (#644).** Theorem `tardif` excludes every k > 0 with (2d−1)k ≤ m (`blowup_bound` works for any connected-ordered base on p ≥ 2 vertices whenever (p−2)k ≤ m and χ(J) > n).
- **[argument]** A rule certifying a color solely by its support through one common family of sets with pairwise cross-adjacency cannot work when k > 0 and n ≥ 2d+1.
- **[computation] + [argument] (Two-row & unordered-A_2 barriers).** After shrinking by A_{2d−1} into [m+k], any coloring rule on `Good 4` (d=2) depending only on `(I_x, ψ_x|_{S_0 ∩ S_2}, ψ_x(t_x))` fails to save 2 colors once both index-block and value-interval pigeonholes fail: exact CP-SAT proves `(m=5, |I|=3, N=7 → R=5)` is `INFEASIBLE`. Fixing `c = ψ_x(t_x)` for `ψ_x(t_x) < R` and letting `c ∈ ψ_x(S_0 ∩ S_2) ∩ [R]` depend only on `(ψ_x(t_x), ψ_x(S_0 ∩ S_2), set(ψ_x(A_2)))` (forgetting tuple order of A_2 and Row-1 slots) is `UNSAT` on full unrestricted `G_4(4, 2)` (`N=6 → R=4`, exact lazy CP-SAT in 6 iterations / 954 realized 4-row edges).
- **[computation] (Bipartiteness of `P_H(m, 2)` refuted).** Although `P_H(m, 2)` is triangle-free for all m and `C_5, C_7`-free at m=3, exact BFS + SAT on `P_{H,const}(3, 2)` finds odd cycles of length ≥ 9 (at 2,645 expanded states) while confirming `χ(P_H(3, 2)) = 3`.
- **[computation] + [argument] (Pinned-`shrink` color-sharing barrier at k ≥ 3).** Pinning `P_1` to `c_1(x) = shrink (2m) k (A_2(x) ++ A_3(x)) t_x ∈ [0, k)` and `P_2` to `k + c_2(x) = k + shrink (2m) k (A_0(x) ++ A_1(x)) t_x ∈ [k, 2k)` cannot extend to `P_H(m, 3)` in ≤ 9 colors (`pinned-7`, `pinned-8`, `pinned-9` are all `UNSAT` on the 3,000-vertex BFS ball around the relabeled 4-clique `t ∈ {7, 8, 9, 10}` of `P_{H,const}(4, 3)`, which embeds into all `m ≥ 4`, including `m=7, k=3` where `r_last = 8`). Reason: even though every `z ∈ P_H(m, k)` has at most `k−1` candidate `t_x`-values among its `P_1`-neighbors (`C_1(z) = (S_1(z) \ S_3(z)) ⊔ H_free(z)`, `|C_1(z)| = |H_3(z)| + |H_free(z)| ≤ k−1`), `Compress.shrink` assigns different colors to non-adjacent `P_1`-neighbors sharing the same `t_x` depending on which slot of `A_2(x)` absorbs `t_z`, allowing `1,227/3,000` `P_H` nodes (containing 638 triangles and a 4-clique) to have all `2k = 6` pinned colors forbidden simultaneously.

## Progress

- **[argument] (Constant-row-`2d` retraction & clique bound `ω(Good 4) = 2k`).** Replacing Row `2d` of each `x ∈ Good (2d)` by the constant tuple `(t_x, …, t_x)` (for a chosen entry `t_x` repeated ≥ 2 times in Row `2d`) is a graph retraction `Good (2d) → Good_const(2d)`, so `χ(Good (2d)) = χ(Good_const(2d))`. On `Good 4` (`d=2`), every clique's `t`-values are pairwise distinct inside `[2m+k] \ (S_0(x_1) ∪ S_3(x_1))` of size `≤ 2k` (`≤ 2k−1` if `x_1 ∈ P_H`), proving `ω(Good 4) ≤ 2k` (`ω = 4` at `k=2`, `ω = 6` at `k=3` verified by PySAT) and showing no `2k`-clique can intersect `P_H`.
- **[argument] + [computation] (Multi-block index & value-interval compressions).** Partitioning `[m]` into `s = ⌊m/((d−1)k+1)⌋` disjoint slot blocks on `I_0(x) = S_0(x) ∩ S_{2d−2}(x)` (using `S_0(x) ∩ S_{2d−1}(y) ⊆ H_x` so `I_0(x) ∩ S_{2d−1}(y) = ∅`) proves `χ(K_{2m+k}^J) ≤ 2m+k` whenever `(2d−1)k − ⌊m/((d−1)k+1)⌋ ≤ m`; partitioning `[R]` into value intervals saves `s_val = ⌊(m+k)/(dk)⌋` colors. Both save `O(1)` colors as `k = αm → ∞`.
- **[argument] (Exact three-part decomposition `Good 4 = P_1 ⊔ P_2 ⊔ P_H` for `C_5[K_m]`).** Partitioning `Good 4` by `t_x ∈ [2m+k] = S_1(x) ⊔ S_2(x) ⊔ H_x` (`|H_x| = k`), `c_1` colors `P_1` in `k` colors and `c_2` colors `P_2` in `k` colors, so `χ(P_1 ∪ P_2) ≤ 2k ≤ 2m−2k−2` for all `0 < 2k < m`. Moreover, for every `z ∈ P_H`, its `P_1`-neighborhood `N_{P_1}(z)` has `t_x ∈ (S_1(z) \ S_3(z)) ⊔ H_free(z)` of size `≤ k−1` (hence `N_{P_1}(z)` is `(k−1)`-colorable), and `N_{P_2}(z)` has `t_y ∈ (S_2(z) \ S_0(z)) ⊔ H_free(z)` of size `≤ k−1`.
- **[argument] + [computation] (Complete 6-coloring proof of `Good 4` for `k = 2`, settling all `k ≤ 2` for `C_5[K_m]`).** For `k = 2` (`H_z = {t_z, u_z}` on `P_H(m, 2)`), partition `P_H(m, 2)` into `Q_{10}` (`u_z ∈ S_0 \ S_3`), `Q_{01}` (`u_z ∈ S_3 \ S_0`), and `Q_{00} ⊔ Q_{11}` (`u_z ∈ S_0 ↔ u_z ∈ S_3`):
  1. `Q_{10}` has zero edges to `P_1` (`S_0 ∪ S_2 ∪ S_3 ∪ {t_z} = [2m+2]`) and every internal edge has `t_w ∈ S_2(z)` (hence avoiding `S_0(z) ⊔ S_1(z)`), so `c_2(z) ∈ {0, 1}` properly colors `Q_{10}` inside `P_1`'s palette `{0, 1}`.
  2. Symmetrically, `2 + c_1(z) ∈ {2, 3}` properly colors `Q_{01}` inside `P_2`'s palette `{2, 3}` with zero edges to `P_2`.
  3. On `Q_{00} ⊔ Q_{11}`, every edge changes at most 1 slot of `A_1 ++ A_2` (`s = 2` is impossible because `u_z ∈ S_0 ∩ S_3` cannot enter `S_1(w) ⊔ S_2(w)`, and non-transposition `s = 1` subcases contradict `u ∈ S_0 ↔ u ∈ S_3`), so the full permutation `π_z = A_1(z) ++ A_2(z) ++ [t_z, u_z] ∈ S_{2m+2}` differs by a single transposition across every edge (`same_par = 0` verified by exact PySAT for `m = 3, 4, 5, 6`), coloring `Q_{00} ⊔ Q_{11}` in `{4, 5}`. Hence `χ(Good 4) ≤ 6 ≤ 2m−4` for all `m ≥ 5` at `k = 2` (in particular settling `m=5, k=2, n=12`), while unpinned 2,500-node balls of `Good_const 4` at `(3,2),(4,2),(5,2)` are even 4-colorable and stratified balls at `(4,3)` remain 6-colorable.

## Next

Investigate unpinned colorings of `Good_const 4` for `k ≥ 3` (starting with `m=4, k=3` and `m=7, k=3`, `r_last = 8`) to achieve a qualifying advance beyond PR #644 (either settling `C_5[K_m]` or strictly improving the asymptotic slope `1/(2d−1)`):
1. Check via exact lazy CEGAR / dense clique-rich subgraphs on `Good_const 4(4, 3)` whether unpinned `χ(Good_const 4(4, 3))` is `6` (`= 2k`), `7`, `8` (`= r_last` at `m=7, k=3`), or `> 8`.
2. Since `|C_1(z)| ≤ k−1` guarantees `N_{P_1}(z)` is `(k−1)`-colorable for every `z ∈ P_H`, test whether `P_1` (or `P_1` after reclassifying boundary vertices) admits a `k`-coloring whose image on `N_{P_1}(z)` has size `≤ k−1` (independent of which slot of `A_2(x)` absorbs `t_z`), or whether permutation-sign / cycle-parity invariants on `A_1 ++ A_2 ++ H_z` generalize from `k=2` to `k ≥ 3`.

## Branch / PR

[Merged PR #644](https://github.com/tomato414941/truth-mines/pull/644) (`TruthMines/CycleBlowup`). Follow-up exploration in progress; no new PR opened yet (holding PR creation until an asymptotic slope improvement or full `C_5[K_m]` resolution clears the review bar).
