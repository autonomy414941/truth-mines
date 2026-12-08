# Upper and Lower Bounds for Rank-3 Sunflower-Free Families

Let $f(3, r)$ denote the maximum cardinality of a $3$-uniform family of finite sets containing no
$r$-sunflower (that is, no $r$ distinct triples whose pairwise intersections all equal a common
core $C$, where $|C| \in \{0, 1, 2\}$ and $C = \emptyset$ is allowed).

This module gives a self-contained Lean 4 formalization of the rank-$3$ sunflower upper and lower
bounds established in [`experiments/sunflower-bounds`](../../experiments/sunflower-bounds/README.md),
together with a reusable core proof of the Chvátal–Hanson theorem in
[`TruthMines/Core/ChvatalHanson.lean`](../Core/ChvatalHanson.lean).

| Petals $r$ | Previous comparison bounds | Formalized bounds in Lean 4 |
|---:|---:|---:|
| 5 | $84 \le f(3, 5) \le 146$ | $86 \le f(3, 5) \le 132$ (`five_petal_bounds`) |
| 6 | $153 \le f(3, 6) \le 255$ | $f(3, 6) \le 232$ (`six_petal_upper_bound`) |
| 7 | $259 \le f(3, 7) \le 474$ | $266 \le f(3, 7) \le 417$ (`seven_petal_bounds`) |

## Main Formalized Theorems

- **Reusable Core Foundation (`TruthMines/Core/ChvatalHanson.lean`)**:
  - `TruthMines.Core.ChvatalHanson.chvatal_hanson_pair_family`: For any finite $2$-uniform pair
    family $E$ on any ground set $\alpha$ with maximum vertex degree at most $D$ and matching
    number at most $q$,
    $$|E| \le C(D, q) = Dq + \lfloor D / 2 \rfloor \left\lfloor q / \lceil D / 2 \rceil \right\rfloor,$$
    proved from Mathlib's `SimpleGraph.exists_isTutteViolator` via the Tutte–Berge join
    $G \vee K_{n - 2(q + 1)}$ and component-wise cut/clique bounds.
- **Three-Obstruction Characterization (`TruthMines/SunflowerBounds/Main.lean`)**:
  - `isSunflowerFree_iff_three_obstructions`: For $D \ge 1$ and any $3$-uniform family $F$,
    `IsSunflowerFree (D + 1) F` holds if and only if every matching in $F$ has size at most $D$,
    every vertex link `linkGraph F x` has matching number at most $D$, and every distinct pair has
    `pairDegree F x y ≤ D`.
- **Upper Bounds (`D = r - 1 ≥ 4`, arbitrary `[DecidableEq α]`)**:
  - `vertexDegree_le_sunflowerH` and `closedNeighborhood_card_le`: Every vertex has degree at most
    $h(D) = C(D, D)$, and every member $T \in F$ has closed-neighborhood size at most
    $B(D) = \lfloor (3h(D) + 3g(D) - 1) / 2 \rfloor$, where $g(D) = C(D, D - 1)$.
  - `intersecting_triples_star_of_gt_four_mul` and `intersecting_triples_card_le_h`: Every
    intersecting subfamily $P \subseteq F$ satisfies $|P| \le h(D)$, and whenever $|P| > 4D$ all
    members of $P$ share a common vertex.
  - `sunflower_free_triples_upper_bound`: Combining anchor-cover double-counting
    (`anchor_cover_double_count`) with simultaneous $1$- and $2$-center deletion exchanges
    (`unified_center_removal_exchange`, `center_removal_card_le`), every $3$-uniform
    $(D + 1)$-sunflower-free family satisfies $|F| \le \text{sunflowerUpperBound}(D)$.
  - `five_petal_upper_bound` ($|F| \le 132$ for $r = 5$), `six_petal_upper_bound` ($|F| \le 232$
    for $r = 6$), and `seven_petal_upper_bound` ($|F| \le 417$ for $r = 7$).
- **Lower-Bound Constructions**:
  - `five_petal_witness_exists`: Explicit $86$-triple $3$-uniform $5$-sunflower-free family on
    `Fin 22` ($66$-triple certificate block on $\{0, \dots, 10\}$ plus a disjoint $20$-triple
    apex double-$K_5$ component on $\{11, \dots, 21\}$).
  - `even_degree_sunflower_free_lower_bound`: For every $k \ge 1$ ($D = 2k$, $r = 2k + 1$),
    combining the signed-tournament simple triple system on $\mathbb{Z}/(D + 1) \times \{0, 1\}$
    with $D - \lfloor (2D + 2) / 3 \rfloor$ disjoint apex double-$K_{D + 1}$ components gives an
    explicit $3$-uniform $(D + 1)$-sunflower-free family of cardinality
    $$\frac{D(D + 1)(2D + 1)}{3} + \left(D - \left\lfloor \frac{2D + 2}{3} \right\rfloor\right) D(D + 1).$$
  - `seven_petal_witness_exists`: Specialization at $k = 3$ ($D = 6, r = 7$) yielding $266$
    triples on `Fin 44`.
- **Frontier Registry (`TruthMines/SunflowerBounds/Questions.lean`)**:
  - `#frontier` settles `RankThreeFivePetalSunflowerBounds`,
    `RankThreeSixPetalSunflowerUpperBound`, and `RankThreeSevenPetalSunflowerBounds`.

## Literature

- [Axante, Budala, Chitic, Dumitru, and Nacu (2026)](https://arxiv.org/abs/2609.06175), Corollary
  4.3 and Theorems 7.3 and 7.5 (previous rank-$3$ bounds for $r \in \{5, 6, 7\}$).
- [Chvátal and Hanson, *Degrees and matchings* (1976)](https://doi.org/10.1016/0095-8956(76)90004-6),
  *J. Combin. Theory Ser. B* 20, 128–138.
- [Frankl and Wang, Theorem 6.2](https://doi.org/10.37236/13277) (intersecting $3$-uniform bounds).

## Verification

```sh
lake build TruthMines.Core.ChvatalHanson TruthMines.SunflowerBounds
```
