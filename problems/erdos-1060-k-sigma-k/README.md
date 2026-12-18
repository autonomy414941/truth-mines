# Erdős Problem #1060: Multiplicity of $k \sigma(k) = n$

Status: parked
Target: Complete resolution of Erdős Problem #1060 (`Erdos1060.erdos_1060.parts.i`: $f(n) \le n^{o(1/\log\log n)}$, and/or `Erdos1060.erdos_1060.parts.ii`: $f(n) = O((\log n)^C)$), where $f(n) = \#\{k \le n : k \sigma_1(k) = n\}$.

## Context & Prior Art (Verified 2026-12-18)
- Guy, Unsolved Problems in Number Theory, B11; `erdosproblems.com/1060`.
- Both parts remain open across `erdosproblems`, `isitsolved`, `lefttosolve`, Palomar, arXiv, OpenAlex, and live GitHub checks (complete=true, 2026-12-18).

## Verified Findings & Obstructions (2026-12-18)

### Track A — Disproof via Pairwise-Coprime Collision Gadgets ($g(k) = k \sigma(k)$)
- Exhaustive sieve up to $k \le 2 \times 10^7$: `643,975` collision groups (`max_mult = 5`); `12,022` odd collision groups (`max_mult = 2`), every one a multiple of the single primitive odd pair `(315, 351)`; **zero** collisions with $\gcd(k, 6) = 1$ up to $2 \times 10^7$.
- MILP search over smooth prime powers found the first genuine large-prime primitive collisions:
  - $\gcd(ab, 6) = 1$: `a = 13^2 * 17 * 31 * 37^3 * 61 * 67^2 * 73 * 97 * 137`, `b = 5 * 7^2 * 23 * 31^3 * 37^2 * 61^2 * 67 * 137^2` (43-digit $g$, verified exact).
  - $\gcd(ab, 2310) = 1$ (all prime factors $\ge 13$): `a = 13^2 * 19^2 * 23^3 * 31 * 61 * 79 * 83^2 * 97 * 181 * 331`, `b = 13 * 19^3 * 23^2 * 31^2 * 61^2 * 83^3 * 127 * 367` (50-digit $g$, verified exact).
- **Obstruction to an unconditional disproof**:
  - 2-prime smooth-ratio pairs $(p, q)$ with $q \mid \sigma(p^4)$ and $p \mid (q+1)$ (giving $g(p^4)/g(p^3 q)$ free of $p, q$) have density only $O(\log\log X)$ (confirmed: `0` smooth pairs up to $X = 20{,}000$) because $q \equiv -1 \pmod p$ imposes an extra $1/p$ condition.
  - Direct pigeonhole over $k = \prod_{p \in (B, X]} p^{a_p}$ fails because the $X$-smooth image exponent-vector entropy per prime ($\approx e(E+1)$) exceeds the domain ($E+1$). Linear algebra over $\mathbb{Q}$ gives high nullity (`210` for $P_0=29, X=2000, E=3$), but unconditionally extracting a $\{-1, 0, +1\}$ collision vector (at most one $+1$ and one $-1$ per prime) for arbitrarily large $P_0$ without unproved polynomial-smoothness / prime-tuple conjectures remains obstructed.

### Track B — Proof of `parts.i` ($f(n) \le n^{o(1/\log\log n)}$)
- Established three clean elementary reductions:
  1. **Unique Squarefree Solution Lemma**: Fixing the squarefull part $k_2$ uniquely determines the squarefree part $k_1$ (by descending induction on the largest prime $P \mid m$: for $P \ge 5$, $P \nmid p+1$ for any prime $p \le P$).
  2. **3-Region Freezing Reduction**: For any fixed integer $M \ge 2$, freezing $v_p(k)$ on $p \le (\log n)^{1/2}$, $p > (\log n)^M$, and $v_p(n) \ge M$ costs at most $\exp(\frac{3\log(M+1)}{M}\frac{\log n}{\log\log n})$, reducing `parts.i` to active primes $\mathcal{P} \subset ((\log n)^{1/2}, (\log n)^M]$ with $1 \le v_p(N) < M$.
  3. **Feedback Vertex Set Bound**: $f_{\text{mid}}(N) \le M^{\mathrm{fvs}(G_M(\mathcal{P}))}$, where $G_M(\mathcal{P})$ has directed edge $r \to p$ iff $p \mid \sigma(r^e)$ for some $1 \le e < M$.
- **Obstruction to a complete proof**:
  - By Mertens' theorem, for $r = Y^\alpha \in (Y^2, Y^M]$ and $e \ge 2$, the expected number of upward edges from $r$ into $(Y^M, Y^{2M}]$ is $\Theta(\log M)$ (constant in $Y$, not $O(1/\log Y)$), matched by $\Theta(\log M)$ downward edges back into $(Y^2, Y^M]$.
  - Verified computationally via Tarjan SCC decomposition on $(Y, Y^3]$ and $(Y^2, Y^3]$: even on the high sparse interval $(Y^2, Y^3]$ alone with $E_{\max} = 4$, a giant SCC emerges (`|SCC| = 562` on `(1600, 64000]` at $Y=40$ vs budget $T = Y^2/\log(Y^2) \approx 217$).
  - Since $\pi((\log n)^{1/2}) = o(T)$, small-prime constraints alone cannot break $\Omega(T)$ coupled cycles on sparse primes $\mathcal{P} \subset ((\log n)^{1+\delta}, (\log n)^M]$ without an unproved incidence/sieve bound for higher-degree cyclotomic factors on arbitrary sparse prime subsets.
- Parked cleanly without a partial submission.
