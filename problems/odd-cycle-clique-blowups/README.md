# Odd cycles of cliques and Hedetniemi's conjecture

Status: open

## Target

Tardif's question in Zhu, [Question 6.5](https://arxiv.org/abs/2502.16078).
For each d ≥ 2, can J = C_{2d+1}[K_m] have both χ(J) > n and χ(K_n^J) > n?

## Central gap

Write n = 2m+k. Previously 0 < dk < m was at issue, by the clique bound
and χ(J)=2m+⌈m/d⌉. Merged [PR #644](https://github.com/tomato414941/truth-mines/pull/644) (`TruthMines.CycleBlowup.tardif`) proved χ(K_{2m+k}^J) ≤ 2m+k in Lean whenever (2d−1)k ≤ m, leaving

    m/(2d−1) < k < m/d

(and m=(2d−1)k−1 by 1-slot index compression). For d=2 (C_5[K_m]), the remaining window is m/3 < k < m/2, with first unresolved case after 1-slot compression at m=7, k=3, n=17 (where r_last = 2m−2k = 8 colors remain on `Good 4`).

## Ruled out

- **Lean (#644).** Theorem `tardif` excludes every k>0 with (2d−1)k ≤ m (`blowup_bound` works for any connected-ordered base on p ≥ 2 vertices whenever (p−2)k ≤ m and χ(J)>n).
- **Argument.** A rule certifying a color solely by its support through one common family of sets with pairwise cross-adjacency cannot work when k>0 and n≥2d+1.
- **Computation + Argument (Two-row & unordered-C_2 barriers).** After shrinking by A_{2d−1} into [m+k], any coloring rule on `Good 4` (d=2) depending only on `(I_x, ψ_x|_{S_0 ∩ S_2}, ψ_x(t_x))` fails to save 2 colors once both index-block and value-interval pigeonholes fail: exact CP-SAT proves `(m=5, |I|=3, N=7 → R=5)` is `INFEASIBLE` (33,000 edges on 600+600 bipartite states). Moreover, fixing `c = ψ_x(t_x)` for `ψ_x(t_x) < R` and letting `c ∈ ψ_x(S_0 ∩ S_2) ∩ [R]` depend only on `(ψ_x(t_x), ψ_x(S_0 ∩ S_2), set(ψ_x(A_2)))` (forgetting tuple order of A_2 and Row-1 slots) is `UNSAT` on full unrestricted `G_4(4, 2)` (`N=6 → R=4`, proved by exact lazy CP-SAT in 6 iterations / 954 realized 4-row edges), even though multi-fiber subgraphs of `G_4(4, 2)` (5,760 states / 31,248 edges and 12-system slot-changing 3,071 states / 6,801 edges) and `G_4(7, 3)` are `2k`-colorable.

## Progress

- **Argument + Computation (Value-interval compression).** Partitioning `[R]` into `s` disjoint value intervals on `F'_x = ψ_x(S_0 ∩ S_{2d−2}) ∩ [R]` cancels `s` in `R − ℓ + s − 1 = dk − 1` (`R = m+k−s`, `ℓ = m−(d−1)k`), saving `s_val = ⌊(m+k)/(dk)⌋` colors without `Agree` on `S_0 ∩ S_{2d−2}` (verified by CP-SAT at `m=5, |I|=3, N=6 → R=4` and `m=6, |I|=3, N=6 → R=4`, where `s_val = 2 > 1 = s_idx`), though `s_val = 1` at `d=2, m=7, k=3`.
- **Argument + Computation (Exact three-part decomposition `Good 4 = P_1 ⊔ P_2 ⊔ P_H` for `C_5[K_m]`).** Partition `Good 4` by the location of a blocking repeated entry `t_x` of Row 4 relative to `[2m+k] = S_1(x) ⊔ S_2(x) ⊔ H_x` (`|H_x| = k`):
  1. **Argument (`χ(P_1) ≤ k` and `χ(P_2) ≤ k` unconditionally):** If `t_x ∈ S_1(x)`, then `t_x` lies in both Row 1 and Row 4 of `x`, hence avoids `S_2(y) ⊔ S_3(y)` for every neighbor `y` (`|S_2 ⊔ S_3| = 2m`); thus `shrink (2m) k (A_x 2 ++ A_x 3) t_x` properly colors `P_1` in `k` colors. Symmetrically, `shrink (2m) k (A_x 0 ++ A_x 1) t_x` properly colors `P_2` (`t_x ∈ S_2(x)`) in `k` colors. Consequently `χ(P_1 ∪ P_2) ≤ 2k ≤ 2m−2k−2 < r_last` for **all** `0 < 2k < m`, isolating the entire remaining obstruction for `C_5[K_m]` inside the hole class `P_H` (`t_x ∈ H_x \ (S_0(x) ∪ S_3(x))`) with `2m−4k ≥ 2` unused colors still spare!
  2. **Argument + Computation (Structure of `P_H`):** Every `x ∈ P_H` satisfies `|[2m+k] \ (S_0(x) ∪ S_3(x))| ≤ 2k−1`. At `k=1`, `P_H` has zero edges (`χ(P_H) ≤ 1`). At `k=2`, Row-1 vs Row-2 slot-parity reversal proves `P_H(m, 2)` is triangle-free for all `m` (`ω = 2`; exact PySAT CaDiCaL confirms `K_3`-free at `m=3,4,5`, `C_5, C_7`-free at `m=3`, `C_5`-free at `m=4`). At `k=3`, exact PySAT proves `ω(P_H(m, 3)) = 4` (`q=4` SAT, `q=5` UNSAT for `m=4,5`, embedding into all `m ≥ 4`), so at `(d=2, m=7, k=3, r_last=8)` where `2m−4k = 2 < 4`, `P_H` must share at least 2 colors with `P_1 ∪ P_2`.

## Next

Test color-sharing between `P_H` and `P_1 ∪ P_2` on `C_5[K_m]`: specifically, check via exact lazy SAT/CP-SAT (keeping ordered tuples `(A_0, A_1, A_2, A_3)`) whether `P_H` decomposes into `P_{H,1}` (where `t_z` avoids `S_2` of same-class neighbors, sharing `P_1`'s `k` colors via `shrink (2m) k (A_2 ++ A_3)`), `P_{H,2}` (sharing `P_2`'s `k` colors via `shrink (2m) k (A_0 ++ A_1)`), and a `≤ (2m−4k)`-colorable core—which would settle `C_5[K_m]` for all `0 < 2k < m` (or at least improve the asymptotic threshold from `k ≤ m/3` to `k ≤ 2m/5`, `5k ≤ 2m`).

## Branch / PR

[Merged PR #644](https://github.com/tomato414941/truth-mines/pull/644) (`TruthMines/CycleBlowup`). Follow-up exploration in progress; no new PR opened yet.
