# Higher-dimensional Erdős–Szekeres and hole numbers: $g^{(5)}(9) = h^{(5)}(9) = 13$ and $g^{(4)}(8) = h^{(4)}(8) = 13$

This directory contains the exact-integer companion verifier, unit test suite, and prior-work record for two explicit $12$-point integer realizations settling four higher-dimensional Erdős–Szekeres and $k$-hole numbers.

## Main results and provenance

For integers $d \ge 2$ and $k \ge d + 1$:

- $g^{(d)}(k)$ is the smallest integer $n$ such that every set of $n$ points in $\mathbb{R}^d$ in general position (no $d + 1$ points on a common hyperplane) contains $k$ points in convex position (a *convex $k$-gon*).
- $h^{(d)}(k)$ is the smallest integer $n$ such that every such set contains a *$k$-hole* (a convex $k$-gon whose convex hull contains no other point of the set). Since every $k$-hole is a convex $k$-gon, $g^{(d)}(k) \le h^{(d)}(k)$ whenever $h^{(d)}(k)$ exists.

### What this work proves unconditionally (lower bounds)

We construct and verify two explicit $12$-point integer sets in strict general position:

1. **Five dimensions ($\mathbb{Z}^5$):** `FIVE_DIM_TWELVE_POINTS` $\subset \{0, \dots, 2000\}^5$ contains no convex $9$-gon (and therefore no $9$-hole), establishing
   $$g^{(5)}(9) \ge 13 \quad \text{and} \quad h^{(5)}(9) \ge 13.$$
2. **Four dimensions ($\mathbb{Z}^4$):** `FOUR_DIM_TWELVE_POINTS` $\subset \{0, \dots, 10^8\}^4$ contains no convex $8$-gon (and therefore no $8$-hole), establishing
   $$g^{(4)}(8) \ge 13 \quad \text{and} \quad h^{(4)}(8) \ge 13.$$

Both lower bounds are verified independently here in exact arbitrary-precision integer arithmetic and formalized in Lean 4.

### Combining with Scheucher's upper bounds

Manfred Scheucher (*A SAT attack on higher dimensional Erdős–Szekeres numbers*, `arXiv:2105.08406`; *Computing in Geometry and Topology* 2(1) (2023), 2:1–2:13) established the DRAT-certified acyclic-chirotope upper bounds
$$g^{(5)}(9) \le h^{(5)}(9) \le 13 \quad \text{and} \quad g^{(4)}(8) \le h^{(4)}(8) \le 13,$$
while realizing only $g^{(3)}(7) = 13$ as a geometric point set (and determining the remaining listed chirotopes non-realizable), leaving geometric realizations for $d \in \{4, 5\}$ (as well as $h^{(3)}(7) \in \{13, 14\}$) open. Deep Bhattacharjee and Ushashi Bhattacharya (2026-10-20, Zenodo `10.5281/zenodo.23485633`) subsequently obtained $g^{(4)}(8) \ge 12$ (leaving $g^{(4)}(8) \in \{12, 13\}$) and $g^{(4)}(9) \ge 14$. Combining our unconditional lower bounds with Scheucher's upper bounds settles four exact constants:

| Parameter | Lower bound (this work) | Upper bound (Scheucher 2023) | Exact value |
| :--- | ---: | ---: | ---: |
| $g^{(5)}(9)$ | $\ge 13$ | $\le 13$ | **$13$** |
| $h^{(5)}(9)$ | $\ge 13$ | $\le 13$ | **$13$** |
| $g^{(4)}(8)$ | $\ge 13$ | $\le 13$ | **$13$** |
| $h^{(4)}(8)$ | $\ge 13$ | $\le 13$ | **$13$** |

The three-dimensional $7$-hole number $h^{(3)}(7) \in \{13, 14\}$ remains open.

## Exact integer witnesses

### $12$ points in $\mathbb{Z}^5$ with no convex $9$-gon (`FIVE_DIM_TWELVE_POINTS`)

```text
 0: (   0,    0,    0,    0,    0)
 1: ( 192,  660,  504,  113,  225)
 2: (2000,    0,    0,    0,    0)
 3: ( 276,  236,  187,   42, 1028)
 4: (   0, 2000,    0,    0,    0)
 5: (  36,  260,  301,   65,  575)
 6: ( 118,  868,  467,  114,  260)
 7: ( 108,  839,  546,   46,  326)
 8: (   0,    0, 2000,    0,    0)
 9: (   0,    0,    0, 2000,    0)
10: (  51,  331, 1144,  277,  128)
11: (   0,    0,    0,    0, 2000)
```

### $12$ points in $\mathbb{Z}^4$ with no convex $8$-gon (`FOUR_DIM_TWELVE_POINTS`)

```text
 0: (        0,         0,         0,         0)
 1: ( 51960873,   5030361,  42728035,    228099)
 2: ( 50918848,   6508583,  42375831,    167428)
 3: ( 52054759,   4931635,  42805532,    185871)
 4: (100000000,         0,         0,         0)
 5: (        0, 100000000,         0,         0)
 6: ( 51704696,   6210888,  41884301,    170304)
 7: ( 52101152,   4908293,  42843732,    124844)
 8: ( 51872397,   5299070,  42654559,    146189)
 9: (        0,         0, 100000000,         0)
10: ( 51081167,   6724759,  41997834,    167004)
11: (        0,         0,         0, 100000000)
```

## Exact verification method and metrics

For each witness $P \subset \mathbb{Z}^d$ of size $12$, `verify_higher_dim_erdos_szekeres.py` checks two properties using exact integer arithmetic only (no floating-point operations and no `assert` statements):

1. **Strict general position:** Every $\binom{12}{d+1}$ affine matrix $[(1, p_i)]_{i \in \sigma}$ has a strictly nonzero exact determinant computed by Bareiss fraction-free elimination.
2. **Zero convex $k$-gons (hence zero $k$-holes):** For every $(d + 2)$-subset admitting an interior point, exact Cramer's rule produces a `BarycentricCertificate(simplex, interior, weights)` with strictly positive integer weights $w_0, \dots, w_d > 0$ satisfying
   $$\sum_{j=0}^{d} w_j P_{\sigma_j} = \left(\sum_{j=0}^{d} w_j\right) P_q$$
   identically in every coordinate. Every certificate is checked independently, and every $\binom{12}{k}$ subset of size $k$ is verified to contain at least one certified $(\sigma, q)$ pair (so $P_q$ lies strictly in the convex hull of $P_\sigma \subset K \setminus \{P_q\}$ and $K$ is not in convex position). A compact greedy set cover of verified certificates is also constructed and re-verified against all $k$-subsets.

| Witness | Simplices nonzero | $\min \lvert\det\rvert$ | Barycentric certificates | $k$-subsets covered | Greedy cover size |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `FIVE_DIM_TWELVE_POINTS` ($d=5, k=9$) | $924 / 924$ | $462{,}936{,}000$ | $156$ | $220 / 220$ | $41$ |
| `FOUR_DIM_TWELVE_POINTS` ($d=4, k=8$) | $792 / 792$ | $822{,}703{,}309{,}656{,}664{,}389$ | $251$ | $495 / 495$ | $64$ |

## Files

- `verify_higher_dim_erdos_szekeres.py` — Standalone exact-integer verifier for both $12$-point witnesses, Bareiss determinant checker, independent barycentric certificate checker, exhaustive $k$-subset coverage check, and greedy set-cover summary.
- `test_verify_higher_dim_erdos_szekeres.py` — `unittest` suite covering both witnesses, exact determinants, barycentric certificate validation, CLI exit code, and negative controls (affine-dependent points, $12$-point convex-position moment curves, invalid weights, duplicate/out-of-range indices, and float/bool rejection).
- `prior-work.md` — Unedited `tools/check_prior_art.py` report across all $8$ venues together with manual literature notes.

## Running the verifier and tests

Run from the repository root:

```bash
python3 -B experiments/higher-dim-erdos-szekeres/verify_higher_dim_erdos_szekeres.py
python3 -B -m unittest discover -s experiments/higher-dim-erdos-szekeres -v
python3 -O -B -m unittest discover -s experiments/higher-dim-erdos-szekeres -v
python3 -B tools/check_records.py
```
