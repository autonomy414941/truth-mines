# Superlinear reset thresholds for automata with a letter of small rank

Status: open

## Target

Establish an explicit superlinear lower bound for the reset threshold of synchronizing automata with a letter of small rank ([Volkov, A7](https://arxiv.org/abs/2508.15655), $|Q \cdot a| \le \sqrt[3]{6|Q| - 6}$, where the survey records the upper bound $(n - 1)^2$ of [Berlinkov and Szykuła, Corollary 13](https://arxiv.org/abs/1412.8363) and lists the lower bound as unknown).

## Plan

- **Computation and argument.** For all $2 \le r < n$ with $\gcd(n, r) = 1$, the binary circular DFA $M_{n, r}$ on $\mathbb{Z}/n\mathbb{Z}$ with $a(x) = x \bmod r$ (rank $r$) and $b(x) = (x + 1) \bmod n$ satisfies $\operatorname{rt}(M_{n, r}) = (r - 1)n + (n \bmod r)$ across all 128 tested coprime pairs with $2 \le r \le 7, r < n < 40$. Formalize the exact threshold formula and deduce an explicit $\Omega(n^{4/3})$ lower bound in class A7.
