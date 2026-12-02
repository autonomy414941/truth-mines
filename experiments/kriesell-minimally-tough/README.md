# Universal Minimum-Degree Bound for Minimally $1$-Tough Graphs

This directory contains the prior-art record, exact Python computational verifier, and unit test suite accompanying the universal upper bound on the minimum degree of minimally $1$-tough finite simple graphs:

$$\delta(G) < \frac{33}{100} n + 6 \qquad \text{for every minimally } 1\text{-tough graph } G \text{ on } n \ge 1 \text{ vertices.}$$

## Context and Comparison with Prior Work

Kriesell's Conjecture (2003, Hájek workshop) predicts that every minimally $1$-tough graph satisfies $\delta(G) = 2$. Katona, Soltész, and Varga (*Discrete Mathematics* 341, 2018; `DOI: 10.1016/j.disc.2017.08.033`, `arXiv:1604.02746v2`, Theorem 1.7) proved the universal upper bound $\delta(G) \le \frac{n}{3} + 1$ for all minimally $1$-tough graphs (the earlier `arXiv:1604.02746v1` abstract stated $\frac{n + 2}{3}$). Later work (2022–2026) improved bounds under subclass restrictions (such as girth $\ge 4$, claw-free, bipartite, series-parallel, simplicial vertices, or forbidden induced subgraphs) or constructed counterexamples for $t > 1$.

Our theorem lowers the universal asymptotic slope from $\frac{1}{3}$ to $\frac{33}{100}$ with no girth, claw-free, or forbidden-subgraph restrictions and without external Hamiltonicity theorems (in particular without Häggkvist–Nicoghossian). Comparing the real bounds directly,

$$\left(\frac{1}{3} n + 1\right) - \left(\frac{33}{100} n + 6\right) = \frac{1}{300} n - 5,$$

so $\frac{33}{100} n + 6$ strictly improves Katona–Soltész–Varga's $\frac{n}{3} + 1$ for all $n > 1500$.

**Definition convention ($K_1, K_2, K_3$):** Both the Lean formalization (`IsMinimallyUnitTough`) and the small-graph census check the edge-minimal $1$-tough class ($G$ is $1$-tough and $G - e$ is not $1$-tough for every $e \in E(G)$). Katona–Soltész–Varga additionally require exact toughness $\tau(G) = 1$, which excludes only $K_1, K_2, K_3$ (complete graphs have $\tau = \infty$, while $K_n$ for $n \ge 4$ remains $1$-tough after deleting any edge; non-complete graphs with $\tau > 1$ are $3$-connected and cannot lose $1$-toughness upon deleting a single edge). Thus the edge-minimal class strictly contains KSV's class, and our universal bound applies to both.

## Proof Architecture

1. **Toughness-critical cutsets (Claims 0 and 0b):** For $n \le 2$, $\delta(G) \le 1 < 6$ holds trivially ($K_2$ is edge-minimal with unique violating cutset $S = \emptyset$, while $K_n$ is not minimally $1$-tough for $n \ge 4$). For $n \ge 3$, every edge $e = xy \in E(G)$ admits a nonempty cutset $S(e) \subsetneq V(G)$ with $\omega(G - S(e)) = |S(e)|$ and $\omega((G - e) - S(e)) = |S(e)| + 1$. Setting $k(e) := \min |S(e)|$ gives $|(N(x) \cup N(y)) \setminus \{x, y\}| \le n - k(e) - 1$.
2. **Lemma 1 (Sub-component splitting):** If $\delta(G) > \frac{n}{4} + 5$, then $n \ge 9$, $\delta(G) \ge 8$, and $k(e) \ge \delta(G) - 2$ for every edge $e \in E(G)$. A convexity bound handles $k \ge 3$, and splitting a smallest component $C^*$ of $(G - e) - S(e)$ along an internal edge $e' \in E(C^*)$ eliminates $k \in \{1, 2\}$ without external Hamiltonicity results.
3. **Lemma 2 (Zero-error KSV counting) and small-$n$ bridge:** For $c \in [\frac{33}{100}, \frac{1}{3}]$ and $C_0 \ge 5$, assuming $\delta(G) \ge c n + C_0$ and letting $B = S(e)$ with $|B| = \beta n$ yields $L(\beta) n^2 \le e(A, B) \le U(\beta) n^2$ with zero $O(n)$ error. Taking $c = \frac{1}{3}, C_0 = 5$ forces $\delta(G) < \frac{n}{3} + 5$ for all $n \ge 1$, which implies $\delta(G) < \frac{33}{100} n + 6$ for every $1 \le n \le 299$.
4. **Middle Region ($\beta \in [\frac{43}{125}, \frac{123}{250}]$):** At $c = \frac{33}{100}$, both $D_1 = L - U_1$ and $D_2 = L - U_2$ are strictly concave quadratics with positive values at $\frac{43}{125}$, $\beta^* = \frac{29}{75}$, and $\frac{123}{250}$ ($\frac{6}{15625}$, $\frac{22}{1125}$, and $\frac{13}{125000}$), giving a contradiction throughout $[\frac{43}{125}, \frac{123}{250}]$.
5. **Corner 1 ($\beta \in (\frac{33}{100}, \frac{43}{125})$, $n \ge 300$):** The largest component $K$ of $G - B$ has $t_1 > \frac{289}{1000} n$ and small missing-edge deficit $M(K) + 2 t_1 R_t \le \frac{67}{10000} n^2$. Taking a dense edge $u'v' \in E(K)$ and its cutset $S' = S(u'v')$ yields $e(K, B) < \frac{537}{100000} n^2$ (exact quadratic coefficient $\frac{5232}{1000000} + (\frac{116}{10000})^2 = \frac{536656}{10^8}$), leaving at least $\frac{781}{10000} n$ good components in $(G - K) - S'_{\mathrm{out}}$, one of size $\le 9$ whose vertices satisfy $d_G(z) < \frac{30941}{100000} n + \frac{17}{2} < \frac{33}{100} n + 6$ for all $n \ge 300$ (margin $\frac{3677}{1000}$ at $n = 300$).
6. **Corner 2 ($\lambda = \frac{1}{2} - \beta \in (0, \frac{1}{125})$, all $n \ge 1$):** Almost all vertices of $A$ are isolated in $G - B$ and almost all vertices of $B$ have degree at least $(\frac{29}{100} - 4\lambda) n$ into $A_1$. Applying $S' = S(ab)$ to an edge between $B_{\mathrm{high}}$ and $A_1$ splits into four subcases (Case A empty/nonempty, Case B empty/nonempty), each bounding $\omega((G - ab) - S')$ strictly below $\frac{33}{100} n + 5 \le |S'| + 1$ for every $n \ge 1$.

## Scope of Python Verification vs. Lean 4 Formalization

- **Python verifier (`verify_kriesell_minimally_tough.py`):** Uses exact arbitrary-precision `int` and `Fraction` arithmetic (no floating-point numbers and no `assert` statements) to verify two finite numerical components:
  - *Exhaustive small-graph census ($n \le 6$):* Enumerates all $33{,}867$ labeled simple graphs on $1 \le n \le 6$ vertices, confirming the exact counts of $1$-tough ($1, 1, 1, 10, 218, 10078$) and edge-minimal $1$-tough ($1, 1, 1, 3, 12, 60$; under KSV's $\tau(G) = 1$ convention, $0, 0, 0, 3, 12, 60$) graphs, Claim 0 ($n \ge 3$), Claim 0b, Kriesell's $\delta(G) = 2$ for $n \in \{3, 4, 5, 6\}$, the $K_2$ empty-cutset boundary case, and the non-minimality of $K_4, K_5, K_6$.
  - *Exact rational inequality checks:* Independently certifies the explicit rational polynomial identities, concavity/monotonicity signs, and endpoint margins used in the proof's numerical steps (sub-component splitting, KSV counting, the $n \le 299$ bridge, the $n > 1500$ KSV crossover, the central $\beta$-interval, the low-$\beta$ corner for $n \ge 300$, and the high-$\beta$ corner polynomials).
- **Lean 4 formalization (`TruthMines/KriesellMinimallyTough/`):** Establishes the complete, self-contained universal graph-theoretic proof for all nonempty finite simple graphs ($n \ge 1$), deriving every graph-theoretic reduction (including the secondary critical cut component bounds) and combining them with the exact rational arithmetic inside the Lean kernel.

## Files

- `prior-work.md`: Automated `tools/check_prior_art.py` report across all eight venues plus manual literature notes.
- `verify_kriesell_minimally_tough.py`: Standalone exact verifier implementing Pillars 1 and 2.
- `test_verify_kriesell_minimally_tough.py`: Unit test suite covering static AST hygiene, concrete graph controls ($K_2, K_4, C_4, K_{2,3}$), exhaustive census counts, exact proof values, and negative controls.

## Running the Verifier and Tests

Run from the repository root under both normal and `-O` execution:

```bash
python3 -B experiments/kriesell-minimally-tough/verify_kriesell_minimally_tough.py
python3 -B -m unittest discover -s experiments/kriesell-minimally-tough -v
python3 -O -B -m unittest discover -s experiments/kriesell-minimally-tough -v
python3 -B tools/check_records.py
```
