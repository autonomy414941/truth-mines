# Bounds for sunflower-free families of triples

Let $f(3,r)$ be the maximum number of distinct three-element sets in a family containing no $r$ members with all pairwise intersections equal. The common intersection can be empty.

| Petals $r$ | Previous bounds used for comparison | Bounds proved here |
|---:|---:|---:|
| 5 | $84\le f(3,5)\le146$ | $86\le f(3,5)\le132$ |
| 6 | $153\le f(3,6)\le255$ | $f(3,6)\le232$ |
| 7 | $259\le f(3,7)\le474$ | $266\le f(3,7)\le417$ |

The five-petal lower comparison follows from the recursion evaluated below. The other comparison values come from Corollary 4.3 and Theorems 7.3 and 7.5 of Axante, Budala, Chitic, Dumitru and Nacu. Our neighborhood bound extends their Lemma 5.3 and equation (5.1) from four petals. Our incidence inequality extends their private-family count in equation (5.8). We prove that one can remove the centers of two large private families simultaneously. The lower construction combines a balanced triple design with stars on disjoint supports. [Axante et al.](https://arxiv.org/abs/2609.06175)

## Upper bounds

Write $D=r-1\ge4$. Let $\mathcal F$ be such a family and $n=|\mathcal F|$. Its matching number is at most $D$. Each pair occurs in at most $D$ triples. In the link of any point, the graph of pairs obtained by deleting it from its incident triples, the maximum degree and matching number are both at most $D$. These three restrictions exclude the three possible sunflower core sizes.

For simple graphs of maximum degree at most $D$ and matching number at most $q$, the Chvátal–Hanson edge maximum is

$$
C(D,q)=Dq+\lfloor D/2\rfloor\left\lfloor q/\lceil D/2\rceil\right\rfloor.
$$

Put $h=C(D,D)$ and $g=C(D,D-1)$. Every point has degree at most $h$. [Chvátal and Hanson, *Degrees and matchings*](https://doi.org/10.1016/0095-8956(76)90004-6)

**Neighborhood of a triple.** Fix $T\in\mathcal F$. Let $u,s$ count the other triples meeting $T$ in exactly one and two points, respectively. For each $x\in T$ the pairs left by the triples meeting $T$ just at $x$ have matching number at most $D-1$. A matching in those pairs extends in the full link of $x$ by the edge $T\setminus\{x\}$. Thus $u\le3g$. Summing degrees on $T$ gives $u+2s\le3(h-1)$. Its closed neighborhood satisfies

$$
|N(T)|=1+s+u\le B=\left\lfloor(3h+3g-1)/2\right\rfloor.
$$

**Intersecting families.** Every intersecting subfamily $\mathcal P$ has at most $h$ members. When $|\mathcal P|>4D$ they all contain a point $x$. To see this, its minimum hitting set has size at most three because each member hits all members. A one-point hitting set gives the degree bound $h$. For a minimum hitting pair $\{x,y\}$ there are at most $D$ members through both points. The remaining members give two nonempty cross-intersecting graphs by deleting their unique point in the hitting pair. Each graph has maximum degree at most $D$. If each graph is intersecting, each has at most $D$ edges, since an intersecting simple graph is a star or is contained in a triangle. Otherwise one graph contains two disjoint edges, so the other has at most four edges. An edge of the latter meets every edge of the former, which therefore has at most $2D$ edges. In either case the two graphs contribute at most $3D$ since $D\ge4$. For a minimum hitting set of size three the classical Erdős–Lovász bound is ten. Finally $h\ge D^2\ge4D$. [Frankl and Wang, Theorem 6.2](https://doi.org/10.37236/13277)

**Counting with disjoint anchors.** Choose a maximum matching of $v\le D$ triples $T_i$, called anchors. Their union meets every member. Let $P_i$ contain all members meeting $T_i$ and avoiding every other anchor. Two disjoint members of $P_i$ would replace $T_i$ and enlarge the matching. Thus $P_i$ is intersecting. More generally, whenever a collection of disjoint anchors covers a family, counting a member once at each anchor it meets and once more if it meets just one gives

$$
2|\mathcal F|\ \le\ \sum_i \bigl(|N(T_i)|+|P_i|\bigr).
\tag{1}
$$

Call an anchor large if $|P_i|>4D$. All members of its private family contain a common point $x_i\in T_i$, since $T_i\in P_i$. Removing $x_i$ gives a simple graph $G_i$ of more than $4D$ pairs, with maximum degree at most $D$. Its vertices avoid all other anchors and may include the two other points of its own anchor.

**Removing centers.** Select any one or two large anchors. Delete all triples containing any of their centers, and retain the other anchors. The retained anchors cover the residual family, and each of their private families in this new cover is intersecting.

For the first assertion a counterexample would be a residual member meeting no retained anchor. For the second it would be two disjoint residual members meeting only the same retained anchor $T$. In either case call these members the candidates. Remove from the original matching the selected anchors actually touched by the candidates, and also remove $T$ in the two-candidate case. Write $t$ for the number of touched selected anchors. The candidates can be inserted together. To enlarge the original matching by one it suffices to find a private triple from each of the $t$ anchors disjoint from the candidates and from each other.

For $t=0$ the exchange is complete. For $t=1$, at most four candidate vertices can obstruct the private pairs. One candidate has only three vertices, and in the two-candidate case each has a vertex in $T$, which the private pairs avoid. At most $4D$ pairs are lost, leaving an available pair. Its center survived the candidate test because every candidate avoids the deleted centers.

For $t=2$, the private pairs of each touched anchor also avoid the other touched anchor, which contains at least one candidate vertex. At most three candidate vertices can obstruct each graph. Each remaining graph therefore has more than $D$ edges. They have disjoint representatives. Indeed, the first graph has two disjoint edges because an intersecting graph has at most $D$ edges. If every edge of the second met both, it would have at most four edges, a contradiction. Reinserting the centers preserves disjointness because each private graph avoids the other anchor. This finishes both exchanges.

If $q\in\{1,2\}$ large centers are removed, at most $qh$ triples are deleted. Apply (1) to the residual cover of $v-q$ anchors. Their neighborhoods have size at most $B$ and their private families have size at most $h$. Thus

$$
n\le qh+\left\lfloor (v-q)(B+h)/2\right\rfloor .
\tag{2}
$$

With no large anchors, (1) gives $\lfloor v(B+4D)/2\rfloor$. With exactly one, (1) gives $\lfloor(vB+(v-1)4D+h)/2\rfloor$, and (2) also applies with $q=1$. With at least two, use (2) with $q=2$. Each applicable bound increases with $v$, so substitution of $D$ for $v$ bounds every case. The empty family satisfies the bounds directly.

| $D$ | $h$ | $g$ | $B$ | None large | Exactly one | At least two | Maximum |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 20 | 14 | 50 | 132 | 125 | 110 | 132 |
| 5 | 27 | 22 | 73 | 232 | 227 | 204 | 232 |
| 6 | 42 | 33 | 112 | 408 | 417 | 392 | 417 |

## Lower construction

Let $D\ge2$ be even. Use points $(i,b)$ with $i\in\mathbb Z/(D+1)$ and $b\in\{0,1\}$. On three distinct indices take every signed triple whose bits sum to zero modulo two. Orient $i\to j$ when $j-i$ modulo $D+1$ belongs to $\{1,\ldots,D/2\}$. For every such arc take both triples consisting of the two points of $i$ and one point of $j$.

Each pair at distinct indices has $D-1$ completions on fresh indices and one on a repeated index, determined by the arc between them. A pair at a single index has two completions per outgoing arc, hence $D$ in all. Thus this simple triple system has $D(2D+2)(2D+1)/6$ members. Each point-link uses at most $2D+1$ points, so its matching number is at most $D$. The matching number of the triple system is at most $m=\lfloor(2D+2)/3\rfloor$.

On disjoint new supports append $D-m$ components, each consisting of a new apex over the edges of two vertex-disjoint complete graphs on $D+1$ points. Each contributes $D(D+1)$ triples and has matching number one. Its apex link has matching number $2\lfloor(D+1)/2\rfloor=D$ and maximum degree $D$. At a non-apex point the link is a star with $D$ edges. A nonempty core stays in one component, and matching numbers add across components. Consequently

$$
f(3,D+1)\ \ge\ \frac{D(D+1)(2D+1)}{3}+
\left(D-\left\lfloor\frac{2D+2}{3}\right\rfloor\right)D(D+1).
$$

At $D=6$ this gives $182+42+42=266$ triples on 44 points. For every positive multiple of six the expression equals $D^2(D+1)+D(D+1)/3$. The first term alone comes from taking $D$ disjoint apex components. A stronger comparison comes from Axante et al., Corollary 3.2 and equations (2.5), (2.6), (3.4) and (3.5). At rank three their recursion plus a disjoint star gives $Dg+(D/2)D+h=D^3+D^2+D$ for even $D$. Our excess over that expression is $D(D-2)/3$ for every positive multiple of six. Their separate seven-petal witness improves the recursive value 258 to 259. [Axante et al.](https://arxiv.org/abs/2609.06175)

### A five-petal witness

Take points 0 through 10. Include 10 with every pair from either of the disjoint five-point sets $A=\{0,1,2,3,4\}$ and $B=\{5,6,7,8,9\}$. Add the 46 triples in [the certificate](five-petal-block.txt), with each digit denoting one point. We found the 46 triples by integer-programming search. Their certificate can be checked by direct counting. The resulting 66 triples have the following pair degrees, obtained by counting the three pairs of each listed triple and the pairs of the twenty triples through 10.

| Pairs | Number | Degree |
|:---|---:|---:|
| $\{i,i+5\}$ for $0\le i<5$ | 5 | 0 |
| $\{1,8\}$ | 1 | 2 |
| Other pairs | 49 | 4 |

The link at 10 is two disjoint copies of $K_5$. Each other point misses its partner, so its link uses at most nine points. Thus all link matching numbers are at most four. The whole block has matching number at most three on eleven points. Append one disjoint apex over two disjoint copies of $K_5$ as above. This gives $66+20=86$ triples with all three core sizes controlled. At $D=4$ the cited recursion gives 84.

## Reproduction and literature

Run `python3 verify.py` for both constructions and the integer upper bounds. Use `python3 verify.py --emit-witness 5` or `python3 verify.py --emit-witness 7` to print the corresponding triples in increasing order. The verification also exercises examples with each of the three forbidden core sizes. The proofs above apply on arbitrary finite ground sets. Independent implementations and their scope are described in [the audit](AUDIT.md).

The [automated search record](prior-work.md) covers arXiv and GitHub among other sources. Supplementary title and number searches covered Zenodo via DataCite and the original papers. For four petals a separate GitHub investigation reports checks on the 39-triple example. For rank four, Babanskyy reports an upper bound of 68 and a Zenodo report claims 67. A different Zenodo deposit lists 79 in a comparison of lower bounds for three petals. We have not verified a 79-member witness. These records concern different parameters from the theorems above. [Four-petal investigation](https://github.com/jfairfaxball-348/Four-Petal-Sunflower-Free-Triple-Extremal-Threshold) · [Babanskyy](https://hexagonmath.org/2611.00552v1) · [Upper-67 deposit](https://doi.org/10.5281/zenodo.23647893) · [Conflicting deposit](https://doi.org/10.5281/zenodo.24646499)

For general rank, Park and Vondrák give the threshold estimate $p_c\le4q_c\log_2(7\ell)$ in the expectation-threshold formulation. A November 2026 manuscript on GitHub gives a fixed-petal exponential sunflower theorem with $\log B_r=O((\log r)^4(\log\log(2r))^{5/2})$. Our bounds concern rank three. [Park and Vondrák](https://arxiv.org/abs/2306.12576) · [November manuscript](https://github.com/openai/math/tree/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026)
