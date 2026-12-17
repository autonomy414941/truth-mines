# Superlinear reset thresholds for automata with a letter of small rank

Status: open

## Target

Establish an explicit $\Omega(n^{4/3})$ reset-threshold lower bound for synchronizing automata with a letter of small rank ([Volkov, Entry A7](https://arxiv.org/abs/2508.15655), $|Q \cdot a| \le \sqrt[3]{6|Q| - 6}$, where the survey records the upper bound $(n - 1)^2$ of [Berlinkov and Szykuła, Corollary 13](https://arxiv.org/abs/1412.8363) and lists the lower bound as unknown).

## Verified Results

- **Lean.** Ready PR [#758](https://github.com/tomato414941/truth-mines/pull/758) (`TruthMines/SmallRankReset/`, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, all Ready CI/submission/prior-art checks passed):
  - `TruthMines.SmallRankReset.modular_resetThreshold`: For all coprime $2 \le r < n$, `modular n r` on `Fin n` ($a(x) = x \bmod r$ of image rank $r$, $b(x) = (x + 1) \bmod n$) is strongly connected, synchronizing, and satisfies $\operatorname{rt}(\mathrm{modular}\;n\;r) = (r - 1)n + (n \bmod r)$ (matching Berlinkov–Szykuła's general rank-$2$ upper bound $n + 1$ at $r = 2$, odd $n \ge 3$).
  - `TruthMines.SmallRankReset.small_rank_strongly_connected_family`: For every $r \ge 2$, $n = \lfloor (r^2 + 5)/6 \rfloor r + 1$ gives an $n$-state strongly connected binary synchronizing DFA in Volkov's class A7 ($|Q \cdot a| = r$, $r^3 + 6 \le 6n \le r^3 + 5r + 6$) with exact reset threshold $(r - 1)n + 1 \sim \sqrt[3]{6}\,n^{4/3}$ and $3n^4 \le 4\,\operatorname{rt}^3$.
  - `TruthMines.SmallRankReset.small_rank_all_orders_lower_bound`: For every integer $n \ge 3$, `padded n r m` ($r = \lfloor \sqrt[3]{6n - 6} \rfloor$, $m = \lfloor (n - 1)/r \rfloor r + 1$) gives an $n$-state binary synchronizing DFA in Volkov's class A7 ($|Q \cdot a|^3 + 6 \le 6n$) satisfying $n^4 \le 4\,\operatorname{rt}^3$ (sharp at $n = 4, \operatorname{rt} = 4$).
- **Computation.** Exact formula $\operatorname{rt}(M_{n, r}) = (r - 1)n + (n \bmod r)$ cross-checked via exhaustive subset-BFS on all $128$ coprime pairs ($2 \le r \le 7, r < n < 40$), $156{,}606$ transition checks of the backward potential $\Phi(c, d)$, and $491$ explicit reset-word simulations ($2 \le r \le 17, r < n < 60$).

## Next Concrete Steps

1. Monitor Ready PR [#758](https://github.com/tomato414941/truth-mines/pull/758) through CI and review; once merged, mark this card `solved` and remove the worktree.
2. Open follow-up question (distinct problem): determine whether any synchronizing DFA in Volkov's class A7 ($|Q \cdot a| \le \sqrt[3]{6|Q| - 6}$) can exceed $\Theta(n^{4/3})$ toward the $(n - 1)^2$ upper bound.
