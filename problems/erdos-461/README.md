Status: parked

# Erdos Problem 461 (Distinct t-Smooth Components in Consecutive Integers)

## Status
Parked after computational and theoretical obstruction analysis (no complete proof or disproof established).

## Problem Statement (`Erdos461.erdos_461`)
Let $s_t(m)$ be the $t$-smooth component of $m$ (product of all prime factors $p < t$ of $m$ counted with multiplicity, strict inequality $p < t$), and
$$f(n, t) = \bigl|\{s_t(n+1), \dots, s_t(n+t)\}\bigr|.$$
Conjecture: $\exists c > 0$ such that $f(n, t) \ge c t$ for all $n, t \in \mathbb{N}$.

## Prior Art (Checked 2026-12-18, `complete=true`)
- Genuinely open; no complete proof or disproof on arXiv, Palomar, Hexagon, FormalConjectures, or Left to Solve.
- Partial results: Erdos-Graham $f(n, t) \gg t / \log t$; `egeoztass/erdos-461-lean` ($\sqrt{t}$ and $t^{1-\varepsilon}$); `lefttosolve` ($n \le t^2$); `RexHannes/Erdos-461B-Lean` (non-relevant fourth excess $2\Sigma_{\mathrm{nr}}^{(4)} \le t$ via a square-wheel sieve mod $44100$, leaving composite excess 461A $\Sigma_{\mathrm{rel}} \le 2 S_{\mathrm{rel}}$ open).

## Verified Computational Evidence
Exact prime-power residue parameterization ($r_p \equiv -n \pmod{p^{e_p}}$ with $p^{e_p} > t$ and optional exponent bumps $\delta_p \in \{0,1,2\}$) was verified 100% against exact Python `smoothComponent` after CRT reconstruction of explicit $n$ on all 35 saved configurations with $t \le 30$ (0 mismatches).

1. **Exact exhaustive search ($t = 2..11$)**:
   - $\min_n f(n, t)/t \in [0.5000, 0.7500]$ ($1/2, 2/3, 3/4, 3/5, 4/6, 4/7, 5/8, 5/9, 6/10, 6/11$).
   - Minimizers use centered palindromic alignment ($r_p \approx (t+1)/2$), producing paired fibers and $\Sigma_{\mathrm{rel}} = 0$.
2. **Multi-start simulated annealing ($t = 12..500$)**:
   - $\min_n f(n, t)/t$ stabilizes at $0.4433$--$0.4700$ ($0.4433$ at $t=300$, $0.4500$ at $t=500$).
   - $\max \Sigma_{\mathrm{rel}} / S_{\mathrm{rel}} = 0.6296$ (at $t=200$, $34/54$); zero violations of 461A ($\Sigma_{\mathrm{rel}} \le 2 S_{\mathrm{rel}}$).
3. **Structured scaling tests ($t = 500..10000$)**:
   - Greedy small-to-large, large-to-small, and difference-basis packing of large primes yield $\min f(n, t)/t \in [0.4685, 0.4840]$ ($0.4729$ at $t=10000$, $\Sigma_{\mathrm{rel}} / S_{\mathrm{rel}} \le 0.600$), remaining just above the random-integer asymptotic $1 - e^{-\gamma} \approx 0.4385$, with no downward drift toward $0$.
4. **Bipartite charging / Hall max-flow diagnostics ($t \le 1000$, 29 configs with $\Sigma_{\mathrm{rel}} > 0$, 462 composite fibers with $|F_u| \ge 3$)**:
   - Divisibility graph $u \mid v$ passes 29/29 at capacity $C=1$; immediate-multiple graph `step_u` ($|i-j|=u$, i.e., $n+j = u(q \pm 1)$) passes 29/29 at capacity $C=2$ (fails at $C=1$); $v=u p$, $v=u p^a$, and $|i-j|=1$ fail badly even at $C=4$.

## Verified Mathematical Obstructions
1. **Disproof route unsupported**: No CRT construction up to $t=10000$ drives $f(n, t)/t$ below $\sim 0.443$.
2. **Fixed-order moment method on $p \le t^{1/d}$**: The truncated Dickman Hausdorff-moment Hankel matrix remains strictly PSD on $[0, 1]$ for every fixed $d$, so fixed-order moments cannot force $\mathbb{P}(s_t(m) \ge t) > 0$ (yielding only $f(n, t) \ge t^{1-\varepsilon}$).
3. **Independent pointwise rough-quotient sieve**: Summing $|F_u| \le 2(t/u)/\log(t/u)$ independently over $u \le M$ yields $2t \log(\log t / \log(t/M)) = t \implies M = t^{1 - e^{-1/2}}$, which is sublinear.
4. **Truncated log-mass conservation**: Even after removing the single maximum-$v_p$ index $i_p$ per prime so $\sum_{i=1}^t \log \tilde{s}_t(n+i) \ge t \log t - 2t$, a tiny singleton set $S$ of size $O((t \log(1/\varepsilon)) / \log t) = o(t)$ can absorb $t \log(1/\varepsilon)$ of log-mass solely from primes $p \in (\varepsilon t, t]$, matching the full log-mass deficit of $(1-\varepsilon)t$ non-singletons with $u \le \varepsilon t$.
5. **Global $\Sigma_{\mathrm{rel}} \le S_{\mathrm{rel}}$ and $u \mid v$ at capacity $C=1$ are asymptotically false**: For random $n$ as $t \to \infty$, $\Sigma_{\mathrm{rel}}/t \to e^{-\gamma} \approx 0.5615$ while $S_{\mathrm{rel}}/t \to 1 - e^{-\gamma} \approx 0.4385$, so $\Sigma_{\mathrm{rel}}/S_{\mathrm{rel}} \to e^{-\gamma}/(1-e^{-\gamma}) \approx 1.2803 > 1$. Finite-$t$ experiments up to $10^4$ only observe $\le 0.63$ because of slow $O(\log\log t / \log t)$ convergence.
6. **Local `step_u` charging ($|i-j|=u$) fails universally for any fixed capacity $C$**: For a fixed composite $u$ (e.g. $u=4$), CRT modulo $\prod_{p < t} p$ can force $q_1, q_2, q_3$ to be $t$-rough while every $q_j \pm 1$ has small $t$-smooth component belonging to repeated fibers, giving $u$ zero singleton neighbors in `step_u`.
7. **Global $u \mid v$ charging at capacity $C=2$ (461A)**: Hall's condition over all composite subsets $A$ is equivalent to $\Sigma_{\mathrm{rel}} \le 2 S_{\mathrm{rel}}$ itself (circular without an unconditional global rough-fiber / discrepancy estimate preventing $s_t(n+i)$ from concentrating on $o(t)$ values).
