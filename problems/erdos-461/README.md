# Erdos Problem 461 (Distinct t-Smooth Components in Consecutive Integers)

## Problem
Let $s_t(m)$ be the product of all prime factors $p < t$ of $m$ counted with multiplicity, and
$$f(n, t) = \bigl|\{s_t(n+1), \dots, s_t(n+t)\}\bigr|.$$
Determine whether there exists $c > 0$ such that $f(n, t) \ge c t$ for all $n, t \in \mathbb{N}$ (`Erdos461.erdos_461`).

## Prior Art (Checked 2026-12-18)
- `tools/check_prior_art.py --live` (`complete=true`): genuinely open; no complete proof or disproof on arXiv, Palomar, Hexagon, FormalConjectures, or Left to Solve.
- Partial results: Erdos-Graham $f(n, t) \gg t / \log t$; `egeoztass/erdos-461-lean` ($\sqrt{t}$ and $t^{1-\varepsilon}$); `lefttosolve` ($n \le t^2$); `RexHannes/Erdos-461B-Lean` (non-relevant fourth excess $2\Sigma_{\mathrm{nr}}^{(4)} \le t$, leaving relevant composite excess 461A open).

## Investigation Plan
1. Adversarial CRT optimization of $f(n, t)/t$ and $\Sigma_{\mathrm{rel}}/S_{\mathrm{rel}}$ across $t \le 500$, plus structured scaling tests up to $t = 10000$.
2. Structural and charging-graph (divisibility poset / Hall max-flow) diagnostics on extremal configurations to determine whether a universal composite charging bound holds or whether $f(n, t)/t$ can be pushed toward $0$.
