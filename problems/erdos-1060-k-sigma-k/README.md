# Erdős Problem #1060: Multiplicity of $k \sigma(k) = n$

Status: open
Target: Complete resolution of Erdős Problem #1060 (`Erdos1060.erdos_1060.parts.i`: $f(n) \le n^{o(1/\log\log n)}$, and/or `Erdos1060.erdos_1060.parts.ii`: $f(n) = O((\log n)^C)$), where $f(n) = \#\{k \le n : k \sigma_1(k) = n\}$.

## Context & Prior Art (Verified 2026-12-18)
- Guy, Unsolved Problems in Number Theory, B11; `erdosproblems.com/1060`.
- Both parts remain open across `erdosproblems`, `isitsolved`, `lefttosolve`, Palomar, arXiv, OpenAlex, and live GitHub checks.
- Known partial upper bounds: constant-exponent chain/valuation packing bounds ($C_1 \approx 0.2634$), and conditional little-o bounds restricted to small primes $p \le o(\log n \log\log n)$ with bounded exponents $\in \{0,1,2,3,5\}$.

## Research Plan
- Track A (Disproof of `parts.ii` / `parts.i`): Search for and analyze pairwise-coprime collision gadgets $(a_j, b_j)$ with $a_j \neq b_j$, $a_j \sigma(a_j) = b_j \sigma(b_j)$, and $\gcd(a_i b_i, a_j b_j) = 1$ (sharing small primes freely in $\sigma$), and test whether an unconditional infinite family exists with sub-exponential growth of $\log(a_j \sigma(a_j))$.
- Track B (Proof of `parts.i`): Combine the Unique Squarefree Solution Lemma (fixing squarefull part $k_2$ uniquely determines squarefree part $k_1$) with the 3-region prime/exponent freezing reduction ($(\log n)^{1/2} < p \le (\log n)^M$, $1 \le v_p(n) < M$) to attack the remaining sparse-prime / bounded-exponent core.
