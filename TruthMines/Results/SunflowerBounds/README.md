# Upper and Lower Bounds for Rank-3 Sunflower-Free Families

Let $f(3, r)$ denote the maximum cardinality of a $3$-uniform family of finite sets containing no
$r$-sunflower (that is, no $r$ distinct triples whose pairwise intersections all equal a common
core $C$, where $|C| \in \{0, 1, 2\}$ and $C = \emptyset$ is allowed).

This module gives a self-contained Lean 4 formalization of the rank-$3$ sunflower upper and lower
bounds established in [`experiments/sunflower-bounds`](../../../experiments/sunflower-bounds/README.md),
together with a reusable core proof of the Chvátal–Hanson theorem in
[`TruthMines/Core/Combinatorics/ChvatalHanson.lean`](../../Core/Combinatorics/ChvatalHanson.lean).

| Petals $r$ | Previous comparison bounds | Formalized bounds in Lean 4 |
|---:|---:|---:|
| 5 | $84 \le f(3, 5) \le 146$ | $86 \le f(3, 5) \le 132$ (`five_petal_bounds`) |
| 6 | $153 \le f(3, 6) \le 255$ | $f(3, 6) \le 232$ (`six_petal_upper_bound`) |
| 7 | $259 \le f(3, 7) \le 474$ | $266 \le f(3, 7) \le 417$ (`seven_petal_bounds`) |

## Iterated upper bounds for arbitrary petal counts

Put $D=r-1\ge 4$, $h=C(D,D)$, $g=C(D,D-1)$ and $B=\lfloor(3h+3g-1)/2\rfloor$,
with $C$ as defined below. The theorem `iterated_sunflower_bound` in
[IteratedBounds.lean](IteratedBounds.lean) gives $f(3,r)\le U_k(D)$ for every
depth $k\ge 0$. **For every $r\ge 11$, even $U_1(D)$ is strictly smaller than both**
the earlier `sunflowerUpperBound` and the integer part of the bound
$D(3h+g-1)/2$ in [Axante et al., Theorem 4.2](https://arxiv.org/pdf/2609.06175#page=10).
Here their $\max\{g,3D\}$ equals $g$ since $g\ge D(D-1)$.
Lean proves both comparisons, including rounding, in
`iteratedUpperBound_lt_sunflowerUpperBound` and `iteratedUpperBound_lt_axante`.

| Petals $r$ | Axante et al. | Earlier repository bound | Depth $k$ | $U_k(D)$ |
|---:|---:|---:|---:|---:|
| 11 | 2,120 | 1,888 | 1 | 1,885 |
| 12 | 2,706 | 2,443 | 1 | 2,415 |
| 13 | 3,630 | 3,292 | 1 | 3,187 |
| 21 | 16,490 | 15,546 | 1 | 14,162 |
| 51 | 253,100 | 247,188 | 2 | 208,545 |
| 101 | 2,012,450 | 1,988,726 | 2 | 1,617,951 |
| 1,001 | 2,001,249,500 | 1,998,874,751 | 4 | 1,536,814,908 |

`iterated_bound_values` in [Solution.lean](Solution.lean) checks every row.
For a simpler formula, `square_root_sunflower_bound` gives, for any integer $n\ge\sqrt D$,

$$4 f(3,D+1)\le D^2(6D+6+7n).$$

One can take $n=\lceil\sqrt D\rceil$. These comparisons concern explicit
finite estimates. The exact maxima and asymptotic optimality are outside the claim.

### Why deletion can be repeated

Start with a maximum matching $M$ of triples, called anchors. A private triple
of $T\in M$ meets $T$ and no other anchor. `NoExchange F M q` says that any
matching in $F$ using at most $q$ vertices outside $\bigcup M$ meets at least
as many anchors as its size. A maximum matching has this property for every $q$.
At $q\ge4$ it ensures both coverage and pairwise intersection of each private
family. In particular, two disjoint private triples at the same anchor would
give an improvement using at most four outside vertices.

For $q\ge4$, start with `NoExchange F M (2*q)` and mark every anchor with more
than $t=(2q-2)D$ private triples. Each marked private family is a star.
Delete all marked anchors and all triples through their star centers.
[CenterDeletion.lean](CenterDeletion.lean) proves that the remaining anchors
satisfy `NoExchange` at budget $q$, regardless of how many centers were deleted.

Indeed, take a proposed residual matching with outside vertex set $W$ of size
$w\le q$. Suppose $m$ deleted anchors meet $W$, so $m\le w$. Restore one
private triple for each such anchor, avoiding $W$ and the other restored
triples. With $i\le m-2$ already restored, each remaining star avoids the
other $m-1$ anchors. At most $w-(m-1)+2i\le 2q-3$ vertices can block choices.
Each blocks at most $D$ triples by the pair-degree bound. Thus more than $D$
choices remain in each of two stars. After removing the centers, the first
link contains two disjoint pairs, and at most four pairs in the second link
can meet both. This gives disjoint representatives. A lone initial star
needs to avoid only $W$. The lifted matching uses at most
$w-m+2m\le 2q$ outside vertices, contradicting the original condition if the
residual exchange was improving.

### Evaluating the bound

Let $C_0=B+h$. At depth $k+1$ put $q=4\cdot 2^k$, $t=(2q-2)D$,
$x=C_k-2h$ and $y=h-t$. If both weights are positive, set

$$C_{k+1}=\frac{x(B+t)+yC_k}{x+y}.$$

Otherwise keep $C_{k+1}=C_k$. Then $U_k(D)=\lfloor D C_k/2\rfloor$.
`deletionRatio` keeps the numerator and denominator separately, without
intermediate rounding.

To see the weights, let $a$ and $b$ count retained and deleted anchors,
respectively. Double counting gives $2|F|\le a(B+t)+b(B+h)$.
Induction on the residual family gives $2|F|\le aC_k+2bh$ since each deleted
center costs at most $h$ triples. Weighting these estimates by $x$ and $y$
makes the coefficients of $a$ and $b$ equal. Finally $|M|\le D$ by sunflower
freeness. Equal weights instead yield the simpler square-root estimate above.

## Main Formalized Theorems

- **Reusable Core Foundation (`TruthMines/Core/Combinatorics/ChvatalHanson.lean`)**:
  - `TruthMines.Core.ChvatalHanson.chvatal_hanson_pair_family`: For any finite $2$-uniform pair
    family $E$ on any ground set $\alpha$ with maximum vertex degree at most $D$ and matching
    number at most $q$,
    $$|E| \le C(D, q) = Dq + \lfloor D / 2 \rfloor \left\lfloor q / \lceil D / 2 \rceil \right\rfloor,$$
    proved from Mathlib's `SimpleGraph.exists_isTutteViolator` via the Tutte–Berge join
    $G \vee K_{n - 2(q + 1)}$ and component-wise cut/clique bounds.
- **Three-Obstruction Characterization (`TruthMines/Results/SunflowerBounds/Main.lean`)**:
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
- **Claims and Solutions (`TruthMines/Results/SunflowerBounds/Statement.lean`, `Solution.lean`)**:
  - Proves `Claim.rankThreeFivePetalSunflowerBounds`,
    `Claim.rankThreeSixPetalSunflowerUpperBound`, `Claim.rankThreeSevenPetalSunflowerBounds`,
    `Claim.rankThreeIteratedSunflowerBounds`, and `Claim.iterated_bound_values`.

## Literature

- [Axante, Budala, Chitic, Dumitru, and Nacu (2026)](https://arxiv.org/abs/2609.06175), Corollary
  4.3 and Theorems 7.3 and 7.5 (previous rank-$3$ bounds for $r \in \{5, 6, 7\}$).
- [Chvátal and Hanson, *Degrees and matchings* (1976)](https://doi.org/10.1016/0095-8956(76)90004-6),
  *J. Combin. Theory Ser. B* 20, 128–138.
- [Frankl and Wang, Theorem 6.2](https://doi.org/10.37236/13277) (intersecting $3$-uniform bounds).

## Verification

```sh
lake build TruthMines.Core.Combinatorics.ChvatalHanson TruthMines.Results.SunflowerBounds.Solution
```
