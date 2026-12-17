# Odd cycles of cliques and Hedetniemi's conjecture

Status: parked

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
- **[argument] + [computation] (Set-only / slot-forgetting barrier for `k ≥ 3`).** Although the slot-forgetting quotient `Good4_set(m, 2)` is 4-colorable at `m=2` (exact full graph: 8,100 vertices, 110,250 edges) and on 4,000-node balls at `m=3` (because `G_pair(N, 2)` is a disjoint union of `K_2`s, hence 2-colorable for all `N`), for every `k ≥ 3` the `P_1` part `P_{1,set}(m, k)` maps onto `G_pair(2m+k, k)` whose rank-1 layer contains the shift graph `Sh(2m+k, 2)`. Thus `χ(Good4_set(m, k)) → ∞` as `m → ∞` for `k ≥ 3`: any `O(k)` coloring for `k ≥ 3` must genuinely use the slot-order `Agree` constraints.
- **[computation] + [argument] (Two-row & unordered-A_2 barriers).** After shrinking by A_{2d−1} into [m+k], any coloring rule on `Good 4` (d=2) depending only on `(I_x, ψ_x|_{S_0 ∩ S_2}, ψ_x(t_x))` fails to save 2 colors once both index-block and value-interval pigeonholes fail: exact CP-SAT proves `(m=5, |I|=3, N=7 → R=5)` is `INFEASIBLE`. Fixing `c = ψ_x(t_x)` for `ψ_x(t_x) < R` and letting `c ∈ ψ_x(S_0 ∩ S_2) ∩ [R]` depend only on `(ψ_x(t_x), ψ_x(S_0 ∩ S_2), set(ψ_x(A_2)))` (forgetting tuple order of A_2 and Row-1 slots) is `UNSAT` on full unrestricted `G_4(4, 2)` (`N=6 → R=4`, exact lazy CP-SAT in 6 iterations / 954 realized 4-row edges).
- **[computation] (Bipartiteness of `P_H(m, 2)` refuted).** Although `P_H(m, 2)` is triangle-free for all m and `C_5, C_7`-free at m=3, exact BFS + SAT on `P_{H,const}(3, 2)` finds odd cycles of length ≥ 9 (at 2,645 expanded states) while confirming `χ(P_H(3, 2)) = 3`; full `P_{H,const}(2, 2)` (25,920 vertices, 87,840 edges) is connected and 4-colorable (`C=2` UNSAT).
- **[computation] + [argument] (Pinned-`shrink` color-sharing, bucket-splitting, and finite `shrink`-quotient barriers at `k = 3`).**
  - Pinning `P_1` to `c_1` and `P_2` to `k + c_2` cannot extend to `P_H(m, 3)` in ≤ 9 colors (`pinned-7/8/9` UNSAT on 3,000-node ball around the 4-clique of `P_{H,const}(4, 3)`).
  - Splitting `P_H(m, 3)` into the 10 four-bucket types of `H_z \ {t_z}` leaves 4 mixed buckets (`{(0,1),(1,0)}`, `{(0,0),(1,1)}`, `{(0,1),(1,1)}`, `{(1,0),(1,1)}`) on which none of `c_1`, `c_2`, `s_{12} = shrink(A_1 ++ A_2, k, t)`, or `parity(A_1 ++ A_2 ++ [t] ++ sort(H\{t}))` is proper; moreover, on `P_H(2, 3)` (2,500-node balls), each of `{(0,0),(1,1)}`, `{(0,1),(1,1)}`, `{(1,0),(1,1)}` already has `χ = 4` individually (and `{(0,1),(1,0)}` has `χ = 3`).
  - The finite `m`-independent quotient `(τ(z), c_1(z), c_2(z))` (where `τ(z)` records the `(in S_0, in S_3)` types of `H_z` indexed by `shrink(A_1 ++ A_2, k, ·)`) has 0 self-loops on full `P_H(2, 2)` and across 55,000 random edges of `P_H(2,3)`, `P_H(3,3)`, `P_H(4,3)`, yet its quotient graph (`|Q| = 432`) has `χ > 8` (`C = 8` UNSAT on random-edge subgraphs for all `m ∈ {2, 3, 4}`).

## Progress

- **[argument] (Constant-row-`2d` retraction, cross-edge `H`-localization, `Agree` rigidity & clique bound `ω(Good 4) = 2k`).** Replacing Row `2d` of each `x ∈ Good (2d)` by `(t_x, …, t_x)` retracts `Good (2d)` onto `Good_const(2d)`. On `Good 4` (`d=2`), `S_0(x) ∩ S_3(x) ⊆ H_x` and across every edge `x ~ y` both `S_0(x) ∩ S_3(y) ⊆ H_x ∩ H_y` and `S_3(x) ∩ S_0(y) ⊆ H_x ∩ H_y`; `ω(Good 4) = 2k` for `m ≥ k`. Unlike the slot-forgetting quotient, `Agree` blocks standard `Sh(N, 3)` shift-graph embeddings into `P_H(m, 3)`.
- **[argument] + [computation] (Sharp clique bound `ω(P_H(m, k)) ≤ ⌊4k/3⌋` & `2k`-colorability of dense `Good_const 4` balls).** Anchoring any clique `C ⊆ P_H(m, k)` at `z_0 ∈ C` with four-bucket counts `a_{10} + a_{01} + a_{11} + a_{00} = k` yields `|C| ≤ (k − a_{11}) + min(2a_{11}, a_{00}) ≤ ⌊4k/3⌋`. Exact symbolic SAT over full `P_{H,const}(m, k)` confirms `ω(P_H(2,2)) = ω(P_H(3,2)) = 2`, `ω(P_H(2,3)) = ω(P_H(3,3)) = ω(P_H(4,3)) = 4`, `ω(P_H(3,4)) = ω(P_H(4,4)) = 5`, and `ω(P_H(3,5)) = 6`. Clique-seeded 3,500-node BFS balls satisfy `χ(P_H) ≤ k+1` (`4` for `(2,3),(3,3),(4,3)`, `5` for `(3,4)`) and `χ(Good_const 4) ≤ 2k` (`4` for `(2,2)`, `6` for `(3,3),(4,3)`, `8` for `(4,4)`).
- **[argument] (Three-part decomposition `Good 4 = P_1 ⊔ P_2 ⊔ P_H`, general-`k` pure buckets, and complete 6-coloring for `k = 2`).** For all `k`: `c_1` properly `k`-colors `P_1 ∪ {z ∈ P_H : S_0(z) ∩ H_z = ∅}` (and `c_2` symmetrically on `P_2 ∪ {z ∈ P_H : S_3(z) ∩ H_z = ∅}`), while `Q_{all-11} = {z ∈ P_H : H_z \ {t_z} ⊆ S_0(z) ∩ S_3(z)}` is 2-colored by `parity(A_1 ++ A_2 ++ [t_z] ++ sort(H_z \ {t_z}))`. For `k = 2`, these cover all of `Good 4` in 6 colors (`χ(Good 4(m, 2)) ≤ 6 ≤ 2m−4` for all `m ≥ 5`). (Prior-art check including `arXiv:2611.07924` / `IIS-C-3193` confirmed disjoint scope.)

## Next

Parked after exhausting direct `shrink`-quotient and bucket-splitting extensions from `k = 2` to `k ≥ 3`. What would unblock this problem:
1. A non-`shrink` `Agree`-preserving coloring mechanism on `Good 4(m, k)` (or `P_H(m, k)`) that avoids both the `G_pair` shift-graph obstruction and the `|Q| = 432` `(τ, c_1, c_2)` blow-up, yielding either `χ(P_H(m, k)) ≤ (2 − ε)k + O(1)` (breaking slope `1/3`) or `χ(Good 4(m, k)) ≤ 2k + 2` (settling `C_5[K_m]`).
2. Alternatively, a global high-chromatic subgraph construction in `Good_const 4(m, 3)` (beyond local BFS balls) testing whether `χ(Good 4(m, 3))` actually exceeds `8` or grows with `m`.

## Branch / PR

[Merged PR #644](https://github.com/tomato414941/truth-mines/pull/644) (`TruthMines/CycleBlowup`). Parked without opening a new PR (holding PR creation until an asymptotic slope improvement or full `C_5[K_m]` resolution is proved).
