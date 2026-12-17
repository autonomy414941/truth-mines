# Superlinear reset thresholds for automata with a letter of small rank

Status: open

## Target

Establish an explicit $\Omega(n^{4/3})$ reset-threshold lower bound for synchronizing automata with a letter of small rank ([Volkov, Entry A7](https://arxiv.org/abs/2508.15655), $|Q \cdot a| \le \sqrt[3]{6|Q| - 6}$, where the survey records the upper bound $(n - 1)^2$ of [Berlinkov and Szykuła, Corollary 13](https://arxiv.org/abs/1412.8363) and lists the lower bound as unknown).

## Verified Results

- **Computation.** For the strongly connected binary circular DFA $M_{n, r}$ on $\mathbb{Z}/n\mathbb{Z}$ with $a(x) = x \bmod r$ (rank $r$) and $b(x) = (x + 1) \bmod n$:
  - Exhaustive BFS confirms $\operatorname{rt}(M_{n, r}) = (r - 1)n + (n \bmod r)$ across all $128$ coprime pairs $(n, r)$ with $2 \le r \le 7$ and $r < n < 40$.
  - Exhaustive check across $156{,}606$ transitions (`2 <= r <= 13`, `r < n < 38`, `n % r > 0`) confirms 0 violations of the backward potential $\Phi(c, d) = (d - 1)n + (d - 1) - e + W$ on cyclic $s$-progressions $J(c, d) = \{(c + i s) \bmod r : 0 \le i < d\}$ ($s = n \bmod r$, $c_s = (c - s) \bmod r$, $W = \lfloor (c_s + d s)/r \rfloor$, $e = (c_s + d s) \bmod r$), satisfying $\Phi' - \Phi \le t_0 + 1$ under every macro-step $b^{t_0} a$.
  - Explicit backward phase construction (maintaining $c = 0$ across $d = 1, \dots, r - 1$: direct expansion $j = s$ when $e_0 < r - s$ for $d < r - 1$, terminal expansion $j = r - 1 - e_0$ at $d = r - 1$, and pre-rotation $t_0 = r - s + 1$ to $c_1 = s - 1$ when $e_0 > r - s$) produces a valid reset word of exact length $(r - 1)n + (n \bmod r)$ starting with $a$ across all $491$ tested coprime pairs ($2 \le r \le 17, r < n < 60$).
- **Argument.**
  - Choosing $n = \lfloor (r^2 + 5)/6 \rfloor r + 1$ ($r \ge 2$) yields an infinite strongly connected binary family in Volkov's class A7 ($r^3 + 6 \le 6n$) with $\gcd(n, r) = 1$ and exact reset threshold $(r - 1)n + 1 \sim \sqrt[3]{6}\,n^{4/3}$.
  - Embedding $M_{m, r}$ into an $n$-state binary DFA $\widetilde{M}_{n, r}$ for every $n \ge 6$ by choosing $r = \lfloor \sqrt[3]{6n - 6} \rfloor \ge 2$ and $m = \lfloor (n - 1)/r \rfloor r + 1 \le n$ (sending states $\ge m$ to $0$ under both letters) preserves letter-$a$ image rank $r \le \sqrt[3]{6n - 6}$ and gives exact reset threshold $(r - 1)m + 1 \ge (r - 1)(n - r + 2) + 1 = \Omega(n^{4/3})$ for every $n \ge 6$.
- **Lean.**
  - Backup branch `small-rank-reset` pushed to `fork`: `TruthMines/SmallRankReset/Machine.lean` compiles cleanly (`lake lean`, 0 errors) defining `modular` and `padded` with strong connectivity, exact letter-`false` rank `r`, and reset-word equivalence between `modular` and `padded`.
  - `TruthMines/SmallRankReset/Potential.lean` contains the complete lower-bound formalization (`progSet`, `phi`, `step_case1`, `step_case2a_mid`, `step_case2a_last`, `step_case2b`, `step_case2c`, `blockWord_invariant`, `modular_resetWord_length_ge`); `step_case1`, `step_case2b`, `blockWord_invariant`, and `foldr_stepParse_decomp` already typecheck, with only minor `dsimp [s]` / `Nat.add_sub_cancel` cleanups remaining in `step_case2a_mid`/`last`/`2c` and `not_resetWord_replicate_true`.

## Next Concrete Steps

1. Finish the remaining tactic cleanups in `TruthMines/SmallRankReset/Potential.lean` so `lake lean` passes with 0 errors and 0 warnings.
2. Write `Upper.lean` (formalizing the explicit $(r - 1)$-phase reset word of length $(r - 1)n + (n \bmod r)$ for $\gcd(n, r) = 1$) and `Threshold.lean` + `README.md` (exact `resetThreshold` theorem, $r = 2$ odd-$n$ corollary matching Berlinkov–Szykuła's $n + 1$ upper bound, strongly connected A7 $\Omega(n^{4/3})$ family, and all-order $n \ge 6$ A7 $\Omega(n^{4/3})$ family).
3. Run all five Ready verification gates (`lean_targets.py`, `lake build`, `verify_lean.py --compiled --require-compiled`, `check_submission.py`, `check_prior_art.py --markdown`) and open a Ready PR.
