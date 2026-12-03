# A drawing of the complete graph on 2,643 vertices with 138,372 fewer crossings

The integer point set in `drawing.txt.xz` has **771,218,576,042** crossing pairs of straight edges. Thus the rectilinear crossing number of the complete graph satisfies

$$
\overline{\mathrm{cr}}(K_{2643})\le 771218576042.
$$

The drawing published by Aichholzer, Duque, Fabila-Monroy, García-Quintero and Hidalgo-Toscano has **771,218,714,414** crossings. Both coordinate files have 2,643 distinct points and no three collinear. To obtain the new drawing, we rounded continuous weights to integer multiplicities summing to 2,643, then transferred individual copies between nearby centers. We kept 1,482 single centers and replaced 527 centers by clusters of two to eight points on short parabolas. The other 634 centers supplied no points. Its certificate consists of the resulting integer coordinates. Checking them requires no assumptions about how they were found. [Published coordinates and project description](https://www.crossingnumbers.org/projects/crossingconstants/rectilinear.php)

A second certificate uses nonuniform masses on the **published** coordinates to give the following upper bound on the limiting rectilinear crossing constant, the infimum in the distributional version of Sylvester's four-point problem:

$$
q=\lim_{n\to\infty}\frac{\overline{\mathrm{cr}}(K_n)}{\binom n4}
\le \frac{20992434880122061363340358739115389761}
{55178041614182510784052722242100493921}
<0.380449075.
$$

This improves the explicit rational bound in Theorem 3 of the 2020 paper by more than $1.12\times10^{-7}$. A later paper gives the smaller decimal 0.380445 while citing the same result. Our fraction exceeds that decimal by about $4.075\times10^{-6}$. The asymptotic comparison established here is with the 2020 theorem. The finite comparison is with the specific drawing named in both papers. [2020 theorem](https://arxiv.org/pdf/1907.07796) · [Later paper, introduction and §3](https://arxiv.org/html/2404.13155v2)

## Counting crossings in the finite drawing

In a general-position drawing, a convex four-point subset gives one crossing pair, and a nonconvex four-point subset gives zero. For an ordered pair of points $i,j$, let $D_{ij}$ be the difference between the numbers of other points strictly to the left and right of the directed line. Then

$$
8\,\mathrm{cr}(P)=\sum_{i\ne j}D_{ij}^2-n(n-1)(n-2).
$$

Indeed, for an unordered pair with side counts $a,b$, the number of pairs on the same side is $\binom a2+\binom b2$. Summed over all pairs, this counts hull edges of four-point subsets, giving $3\binom n4+\mathrm{cr}(P)$. Substitution of $a+b=n-2$ and $(a-b)^2=D_{ij}^2$ gives the identity.

The verifier sweeps a line through each center across half a turn. It starts immediately before angle zero, with imbalance equal to the sum of initial signs times point weights. At an event of weight $w$ and initial side sign $s\in\{-1,1\}$, the imbalance on the event line equals the previous imbalance minus $sw$. Beyond the event it decreases by another $sw$. The sign is positive for rays in the upper half-plane, including the positive horizontal ray. All event directions are mapped to that half-plane. The angular key $-x/(|x|+y)$ is strictly increasing there. Integer buckets accelerate sorting, and exact cross-products resolve every bucket collision and reject collinear triples.

As a check using only the finite crossing count, Theorem 1 of the 2020 paper bounds $q$ by $(24c+3n^3-7n^2+30n/7)/n^4$ for a drawing with $c$ crossings and a halving matching. Every general-position set of odd order has such a matching. At each center a rotating line meets an open sector with equal side counts (the imbalance changes by two and reverses after half a turn). The corresponding lines pass through only one center apiece. The formula recovers Theorem 3 exactly from the historical drawing. On the new drawing it gives $43317363981064/113858494707069=0.380449118816\ldots$. [Theorem 1 and its hypotheses](https://arxiv.org/html/1907.07796v5)

## A weighted construction for the limiting constant

The distributional interpretation is due to Scheinerman and Wilf. Replacing vertices by small clusters has also been used in earlier crossing-number constructions. This certificate specifies nonuniform masses and evaluates the choices of tangent sector and bend for each mass. [Scheinerman and Wilf](https://doi.org/10.1080/00029890.1994.12004571) · [Earlier cluster constructions](https://arxiv.org/html/1907.07796v5)

Normalize nonnegative masses $w_i$ on the published seed by $W=\sum_i w_i$. At center $p_i$ choose a tangent vector $v_i$ whose line avoids all other centers, and a normal $u_i$ pointing to either side. For $t>0$, sample

$$
p_i+t U v_i+t^2 U^2 u_i,\qquad U\sim\mathrm{Uniform}[0,1],
$$

with probability $w_i/W$, independently each time. Every line meets each nondegenerate arc in finitely many points, so finite independent samples are almost surely in general position. For every $n\ge4$, the expected crossing count equals $\binom n4$ times the convex-four-point probability. This bounds the minimum, hence also its limiting normalized value. The limit in the definition of $q$ exists since averaging over all $n$-point subsets of an $(n+1)$-point drawing makes the normalized minimum nondecreasing, and it is at most one.

For the equivalent formulation over smooth planar densities, put equal masses in disjoint small smooth bumps around an optimal $n$-point drawing. Choose the radii small enough to preserve every triple orientation for distinct centers. Conditional on four distinct centers, the convex probability is the normalized crossing count of the drawing. The probability of a repeated center is at most $6/n$. Thus the infimum over smooth densities is at most $q$, while the sampling argument gives the reverse inequality.

For any such measure draw two points and let $L,R$ be the probabilities of its two open half-planes. With two further independent draws, the first pair is a hull edge with conditional probability $L^2+R^2$. Four points have three or four hull edges according as they are nonconvex or convex. Thus their convex probability is $6\mathbb E[L^2+R^2]-3=3\mathbb E[(L-R)^2]$.

Use unnormalized masses when evaluating the last expression. For ordered distinct centers $i,j$, let $D_{ij}$ now denote the exterior **mass** imbalance, excluding both centers. As $t\downarrow0$, every exterior center stays on its fixed side. Within end cluster $i$, a third sample lies on a side determined by the sign of its parameter minus the first sample's parameter, up to a fixed sign from transversality. Its signed mass contribution is therefore uniform on $[-w_i,w_i]$, as the first sample's parameter varies. The contribution from $j$ is independent and uniform on $[-w_j,w_j]$. Three times the mean squared total is $3D_{ij}^2+w_i^2+w_j^2$.

If both samples have label $i$, orient their chord by increasing parameter. Exterior centers have a fixed imbalance $D_i$ for the chosen tangent direction. The chord divides the arc into parameters between its endpoints and those outside, contributing $\pm w_i(1-2|U-V|)$. This random factor has mean $1/3$ and second moment $1/3$, by the density $2(1-h)$ of $h=|U-V|$. Choosing the bend gives the smaller cross term. The exterior imbalance can take its value in any of the open angular sectors between center lines; its sign disappears after choosing the bend. These local choices can all be realized together because all tangent directions avoid the other centers and distinct-label contributions are independent of those choices. For almost every fixed pair of parameters, the conditional side masses converge by bounded convergence on the third sample. A second application to the squared imbalance gives the limiting probability $Q$ below:

$$
W^4Q=\sum_{i\ne j}w_iw_j(3D_{ij}^2+w_i^2+w_j^2)
 +\sum_i w_i^2\min_{\text{sectors at }i}
       (3D_i^2-2w_i|D_i|+w_i^2).
$$

The event sweep evaluates this finite expression with integers. As $q$ is bounded by the probability for every positive $t$, we get $q\le Q$. The listed weights sum to 2,725,471,033. All figures here count crossing **pairs** of edges. For a convention also excluding triple edge crossings, a sufficiently small generic perturbation preserves all triple orientation signs, hence preserves every crossing pair.

## Reproduce

Python 3 and its standard library suffice. Run in this directory:

```sh
python3 -B verify.py --self-test
python3 -B verify.py
```

The first command compares the angular count with exhaustive segment intersections and checks affine invariance, scale invariance of the masses, the exact one- and two-arc probabilities and rejection of degenerate coordinates. The second checks both complete drawings, the exact limiting fraction and both literature comparisons. The compressed coordinate files expand into plain text, with the point count followed by one integer pair per line. The seed is the project file reproduced byte-for-byte after decompression. Entries in `weights.txt` correspond to its points in order.

## Literature search and scope

The initial search report is in `prior-work.md`. Searches on 3 December 2026 included arXiv, the project coordinate archive, GitHub, open-math-agents, Palomar, Hexagon and Zenodo. The project still distributes the 771,218,714,414-crossing file. A subsequent article gives 0.380445 near Proposition 4 but identifies the same 2,643-point seed and the same crossing count immediately after Lemma 12. Its cited source gives 0.3804491869 as the rounded upper endpoint. We found no separate construction for the smaller decimal in either paper. Another article gives 0.3804491. Our exact fraction is below this last decimal. A supplemental automated search for the two exact crossing counts hit an OpenAlex rate limit. The first search completed in all configured venues. No better explicit 2,643-point drawing was identified in the primary sources searched. [Project coordinates](https://www.crossingnumbers.org/projects/crossingconstants/rectilinear.php) · [Theorems 1 and 3](https://arxiv.org/html/1907.07796v5) · [Later article](https://arxiv.org/html/2404.13155v2) · [Duque et al.](https://doi.org/10.1016/j.ipl.2020.106028)

The repository of recent small-order record drawings and the associated 2026 literature were also checked. Their size range differs from the fixed order considered here. [Small-order drawings](https://github.com/rhyschappell/rcn-records) · [Zenodo record](https://doi.org/10.5281/zenodo.23677013)

## Independent checks

The independent weighted verifier in `independent/sylv_verify.py` partitions the four draws by the multiplicities of their center labels. It directly counts weighted four-center configurations, optimizes collisions within each center and checks the resulting directions. Its controls include exhaustive small instances, finite parabolic arcs and deliberately reversed side rules. Run these commands in Bash:

```bash
python3 -I independent/sylv_controls.py <(xz -dc seed.txt.xz) weights.txt
python3 -I independent/sylv_verify.py <(xz -dc seed.txt.xz) weights.txt
```

A second independent verifier accepts the compressed coordinates directly. It certifies general position both by grouping primitive directions and by checking adjacent rays after an exact angular sort. It compares two computations of every directed line's side count. Its small controls include large-integer near-collinear inputs and comparisons with all pairs of disjoint edges:

```sh
python3 -I independent/verify_rcn.py --selftest
python3 -I independent/verify_rcn.py --jobs 4 seed.txt.xz drawing.txt.xz
```

On the certificate data, the independent implementation returned 771,218,576,042 for the finite drawing and the displayed reduced fraction for the arc construction. Its 40 small weighted instances agreed with ordered-tuple enumeration. On parabolic test configurations, reversing the three-plus-one rule produced 3,528 disagreements, and declaring the two-plus-two pattern nonconvex produced 27,216. The historical drawing reproduced its published count. On each complete coordinate file, the finite verifier obtained identical half-plane counts for all 6,982,806 ordered point pairs and found zero collinear triples. Its small-case suite contains 1,660 general-position configurations and 1,377 degenerate configurations.

An independent Claude Opus 5.5 manuscript review accepted both bounds after checking the sweep initialization, the repeated-label terms and the comparison with the published constants. A two-equal-mass test now gives exactly one half and detects three separate mutations of the weighted formula.
