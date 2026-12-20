# Domination Polynomials with Only Real Roots

Bounded-order computational checks for Oboudi's conjecture (every connected graph of order at least two whose domination polynomial has only real roots is sunlike) and finite residual, bounded-parameter, and random-graph checks for seven algebraic leafless-cluster theorems (Theorems 1–7). These checks corroborate Oboudi's conjecture on the tested finite classes and discharge the finite residual cases of the analytic theorems; they do not by themselves establish the general conjecture or the full infinite parameter families proved analytically.

## Claims

1. **`c-engine-cross-checks` (`standard`)**: Builds `leafed.c`, `trees.c`, and `core_leaves.c` and cross-checks their domination polynomial computations and sunlike classification against direct subset enumeration (`brute_check.py`, `brute_check_trees.py`, `brute_check_core.py`) across complete pure-Python catalogues of connected graphs (orders 2–5), trees (orders 2–9), and core-plus-pendant families.
2. **`algebraic-leafless-cluster-theorems` (`heavy`)**: Requires `cypari2`. Checks the finite residual cases, bounded parameter sweeps, random-graph divisibility sanity checks, and Hankel moment criteria for the seven leafless-vertex and leafless-cluster theorems (`isolated_leafless_vertex.py`, `odd_leaf_counts.py`, `dominated_leafless_vertex.py`, `low_degree_leafless_vertex.py`, `cluster_moment_criterion.py`).
3. **`exhaustive-oboudi-search` (`heavy`)**: Requires `nauty` (`geng`, `gentreeg`) and `cypari2`. Replays the bounded search over connected graphs up to order 12, trees up to order 24, and core-plus-pendant graphs ($r \le 8, M = 4$ and $r = 9, M = 2$), checking all Newton-passing non-sunlike polynomials via PARI's `polsturm`.

## Proof of the 9 and 13 real-root bounds

For an isolated leafless vertex $w$ whose $a + b + c = \deg w \ge 2$ neighbors carry $a$ single leaves, $b$ pairs of leaves, and $c$ triples of leaves, the cluster factor is

$$h_w(x) = (1+x)(x+2)^a f_2(x)^b f_3(x)^c - x^{b+2c}, \qquad f_2(x)=x^2+3x+1,\quad f_3(x)=x^3+4x^2+3x+1.$$

On $[0,\infty)$, $h_w(0) = 2^a$ (or $2^a-1 \ge 3$ when $b=c=0$) and $f_m(x) > x^{m-1}$ for $x>0$, so $h_w$ has no root in $[0,\infty)$. On $(-\infty,0)$, write $h_w(x) = x^{b+2c}(\varphi(x)-1)$ where

$$\varphi(x) = (1+x)(x+2)^a \left(\frac{f_2(x)}{x}\right)^b \left(\frac{f_3(x)}{x^2}\right)^c.$$

The negative roots of $h_w$ are the solutions of $\varphi(x)=1$ with the same multiplicities. On $(-\infty,0)$, the zeros of $\varphi$ lie among at most five points ($-1$, $-2$, the two negative roots of $f_2$, and the unique real root of $f_3$, whose discriminant is $-31$) when $c > 0$, splitting $(-\infty,0)$ into at most $6$ open intervals; when $c=0$, there are at most four zeros and at most $5$ open intervals. On each interval where $\varphi > 0$, taking $L = \ln\varphi$ gives

$$L'(x) = \frac{1}{1+x} + \frac{a}{x+2} + b\left(\frac{f_2'(x)}{f_2(x)} - \frac{1}{x}\right) + c\left(\frac{f_3'(x)}{f_3(x)} - \frac{2}{x}\right) = \frac{N(x)}{E(x)}.$$

- **With threes ($c > 0$):** $E(x) = (1+x)(x+2)\,x\,f_2(x)\,f_3(x)$ has degree $8$. Each term of $L'$ behaves like a constant over $x$ for large $x$, so $N$ has degree $7$ and leading coefficient $1+a+b+c > 0$. Because $N = E\,L'$ holds by continuity at any root of $E$ inside an interval where $\varphi > 0$, every zero of $L'$ in such an interval is a zero of $N$ of at least the same multiplicity. By Rolle's theorem, each interval holds at most one more zero of $L$ (counted with multiplicity) than zeros of $N$, yielding at most $7 + 6 = 13$ real roots for $h_w$.
- **Without threes ($c = 0$):** $E(x) = (1+x)(x+2)\,x\,f_2(x)$ has degree $5$, so $N$ has degree $4$ with leading coefficient $1+a+b > 0$. Summing over the at most $5$ intervals yields at most $4 + 5 = 9$ real roots for $h_w$.

For a dominated leafless vertex (`dominated_leafless_vertex.py`), the factor is $g(x) = (1+x)^{1+c_{\mathrm{dom}}}\prod_v f_{m_v}(x) - x^K$ with $c_{\mathrm{dom}} \ge 1$. Multiplying $\varphi$ by $(1+x)^{c_{\mathrm{dom}}}$ adds $c_{\mathrm{dom}}/(1+x)$ to $L'$ and $c_{\mathrm{dom}}\,E(x)/(1+x)$ to $N(x)$, preserving $\deg N$ ($4$ without threes, $7$ with threes) and the same $9$ and $13$ upper bounds. Therefore any instance of degree $\ge 14$ automatically has a non-real root, and `isolated_leafless_vertex.py` and `dominated_leafless_vertex.py` exhaustively check the finite remaining cases of degree $\le 13$.

## Files

- `leafed.c`, `trees.c`, `core_leaves.c`: C domination polynomial generators and Newton-inequality filters.
- `brute_check.py`, `brute_check_trees.py`, `brute_check_core.py`: direct dominating-set enumerators.
- `check_c_engines.py`: self-contained catalogue generator, C-engine cross-checker, negative-control runner, and nauty+PARI pipeline driver.
- `real_roots.py`, `real_roots_tagged.py`: exact PARI Sturm real-root checkers.
- `isolated_leafless_vertex.py`, `odd_leaf_counts.py`, `dominated_leafless_vertex.py`, `low_degree_leafless_vertex.py`, `cluster_moment_criterion.py`: PARI verifiers for the leafless-cluster theorems.
