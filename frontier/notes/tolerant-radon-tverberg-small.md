---
status: obstructed
---

# Tolerant Tverberg number N(2, 3, 1)

Checked on 2026-12-07. $N(d, k, t)$ is the least $n$ such that every $n$-point
set in $\mathbb{R}^d$ has a $k$-partition whose convex hulls still share a point
after deleting any $t$ points. In the plane, $12 \le N(2, 3, 1) \le 13$: the
lower bound is the Truth Mines $11$-point witness
([`experiments/tolerant-tverberg`](../../experiments/tolerant-tverberg/README.md)),
and the upper bound is Soberón–Strausz,
[DCG 47 (2012)](https://doi.org/10.1007/s00454-011-9379-z). This cycle tried to
find a $12$-point set with no $1$-tolerant $3$-partition. Such a set would prove
$N(2, 3, 1) = 13$ and show that Soberón–Strausz is tight here, as it is for
$(d, k, t) = (2, 2, 1)$ and $(2, 2, 2)$.

## Prior art

`tools/check_prior_art.py` was run at 2026-12-07T16:47:12Z and again at
2026-12-07T17:01:45Z. Queries: "tolerant Tverberg", "Tverberg partitions with
tolerance", "tolerant Tverberg plane exact value", "N(2,3,1) Tverberg". Neither
run found a result that decides $N(2, 3, 1)$. Hits: Bereg–Haghpanah
[arXiv:2002.09660](https://arxiv.org/abs/2002.09660), García-Colín–Raggi–Roldán-Pensado
[arXiv:1606.01559](https://arxiv.org/abs/1606.01559), Mulzer–Stein
[arXiv:1306.3452](https://arxiv.org/abs/1306.3452), the DeepMind `formal-papers`
`ToleratedTverberg` definitions (Soberón–Strausz and Mulzer–Stein only), and the
Truth Mines lower-bound repository. Venue status:

- Every venue except OpenAlex answered `ok` in at least one run. arXiv timed out
  in the first run and was `ok` in the second. GitHub issue and repository
  search returned HTTP 403 in the second run and were `ok` in the first.
- OpenAlex returned HTTP 429 in both runs, so it is not covered.

## Verified facts

- **Order type does not decide the predicate.** Whether three planar hulls
  share a point is not a function of the order type, so the order-type
  enumeration that settles $k = 2$ cases (Bereg–Haghpanah) does not carry over
  directly to $k = 3$. Exact example: $A = \{(-100, 0), (100, 0)\}$,
  $B = \{(-100, -100), (100, 100)\}$,
  $C = \{(\varepsilon, -100), (\varepsilon, 100), (90, 37)\}$. For
  $\varepsilon = 1$ and $\varepsilon = -1$ the $7$ points are in general
  position with identical orientations on all $35$ triples. The segments in
  $A$ and $B$ cross only at the origin, which lies in $\operatorname{conv} C$
  iff $\varepsilon \le 0$. A complete $12$-point case analysis therefore needs
  the geometry beyond the chirotope, and the $12$-point order types are not
  enumerated in any case.
- **Exact check of the floating-point search tool.** Take the integer
  $11$-point witness plus the point $(75, 0)$. The floating-point tool reports
  $586$ tolerant partitions out of $74{,}316$ $3$-partitions with all parts of
  size at least $2$. An exact `Fraction` halfplane-feasibility check confirms
  all $586$, and finds that none of $400$ randomly sampled partitions rejected
  by the float tool is tolerant.

## Search evidence (heuristic, not a proof)

The search tool is a floating-point local search. It moves one point at a time
and minimizes the number $T$ of tolerant $3$-partitions. Each move checks every
partition with parts of size at least $2$, with no deletion and with every
single-point deletion.

- **Calibration at $n = 11$.** From random starts ($T = 33$–$86$), $3$ of $4$
  runs reached $T = 0$ within $1{,}400$ moves.
- **$n = 12$.** Ten runs from different starts:
  - uniform random points;
  - six doubled clusters (pentagon plus centre, hexagon, parabola);
  - four tripled clusters on a square;
  - a doubled triangle with a reversed inner triangle;
  - a doubled pentagon plus two interior points;
  - the $11$-point witness plus one random point.

  Initial $T$ was $546$–$1{,}043$. Every run stalled at $T \ge 296$; the best
  values were $296, 337, 346, 360, 368, 368, 368, 384, 490, 672$.
- **Extending the $11$-point witness.** A $61 \times 61$ grid scan of a 12th
  point over $[-75, 75]^2$ in the witness's integer coordinates (step $2.5$)
  never went below $T = 467$.

So $12$-point sets seem to have hundreds of tolerant partitions, while
$11$-point sets reach zero easily. This suggests $N(2, 3, 1) = 12$, that is,
Soberón–Strausz is not tight at $(2, 3, 1)$. Proving it needs an argument that
holds for all $12$-point sets, and by the first fact above there is no obvious
reduction to a finite order-type check.

The counterexample direction looks unpromising. The upper bound
$N(2, 3, 1) \le 12$ remains open.
