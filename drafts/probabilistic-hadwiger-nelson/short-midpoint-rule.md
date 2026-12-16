# Unit constraints with short midpoint convexity

Fix \(r>0\). A restricted rational coloring must assign different labels to rational points at unit distance and must obey the following local constraint: whenever two endpoints have the same label and lie at distance less than \(r\), their midpoint has that label. Call the second constraint the short midpoint rule. The minimum number of labels for this restricted problem is seven for \(0<r\le\sqrt7/2\), and at least seven for every \(r>0\). The lower bound uses the published polygonal theorem of [Sokolov–Voronov, Theorem 2](https://doi.org/10.1016/j.disc.2026.115321) after a reconstruction from rational data. This is not a bound on the ordinary rational unit-distance graph, nor a resolution of the unrestricted plane problem.

## From midpoints to every rational division

Suppose a segment with rational endpoints \(x,y\), \(|x-y|<r\), is given one common endpoint label \(i\). For every rational parameter \(p/q\in[0,1]\), the point of that parameter must have label \(i\). In fact there is a finite gadget: use the equally spaced grid of denominator
\[
 N=q\,2^{\,\lceil\log_2(2k)\rceil} M^k,\qquad
 M=\operatorname{lcm}\{j:\ j\text{ positive odd},\ j\le2k\}
\]
on the segment, where \(k\) is the number of available labels. Require midpoint constraints only on this grid.

In a finite integer interval, a midpoint-closed label's indices form an arithmetic progression with odd step, or contain at most one index. Any even gap between consecutive indices would insert its integer midpoint. If two successive odd gaps were unequal, the midpoint of the two outer indices would lie strictly in one gap. For nested segment grids of denominators \(N'\) and \(mN'\), if a label has at least two old occurrences then its progression steps satisfy
\[
 d_{\rm old}=d_{\rm new}/\gcd(d_{\rm new},m).
\]
This follows by intersecting the fine progression with the multiples of \(m\), and its step cannot decrease under refinement.

Use the \(k+1\) nested denominators \(q\,2^{\lceil\log_2(2k)\rceil} M^j\), \(0\le j\le k\). Assume the prescribed division point has another label, so the endpoint label cannot have step one at any stage. All dyadic subdivision points present in each grid have the endpoint label by iterating midpoints. They have spacing, in grid indices, of at most the current denominator divided by \(2k\). Any other label with step one must lie within one such gap. A label with step greater than \(2k\), or with at most one occurrence, also occupies at most the current denominator divided by \(2k\), plus one, indices. Thus some label at each stage has odd step in \([3,2k]\), since otherwise the \(k\) labels would not cover the grid. Such a label cannot have a step in \([3,2k]\) at the next stage: that next step would divide \(M\), forcing the old step to be one. Nor can its step later decrease. The \(k+1\) stages cannot all have different labels witnessing this condition. This proves the rational division claim.

## From rational labels to a proper polygonal map

Let \(F_i\) be the Euclidean closure of the rational points with label \(i\), and \(O_i=\operatorname{int} F_i\). In any open ball of diameter less than \(r\), rational points of label \(i\) are closed under rational segment division. Their closure, restricted to the ball, is convex: approximate chosen endpoints by rational points of label \(i\) and real parameters by rational ones. Every rational point in \(O_i\) has its original label \(i\); in a sufficiently small ball about it, choose three rational points of label \(i\) whose triangle contains it in its interior. Its barycentric coordinates are rational, so rational segment division gives the label. In particular the open sets \(O_i\) have disjoint interiors.

The closure of each connected component of \(O_i\) is closed, connected and locally convex: a small ball at one of its closure points intersects \(O_i\) in one convex open set belonging to that component, so within the ball the closures agree. By the [Tietze–Nakajima theorem](https://arxiv.org/abs/math/0701745), that component's closure is convex, and its interior is the original component (the interior is connected and lies in \(O_i\)). Moreover, two different components of the same label have closures at distance at least \(r\): interior points closer than \(r\) would fit in one small ball and hence lie in one component.

There is no same-label unit pair in the open components. If there were, approximate the first point by a rational point and the unit displacement by a rational unit vector (rational parametrization of the circle). Both approximating endpoints then remain in the prescribed open regions, contradicting the rational constraint. Each component is therefore bounded, with closure of diameter at most \(1\).

The component closures cover the plane: in each small open ball the finitely many convex sets \(F_i\) cover the ball, and the interiors of their full-dimensional members are dense there. These closures are locally finite, since a small ball can meet the interior of at most one component per label, and every closure point is approached by its own interior. Every component closure is a convex polygon. To see this, enclose it strictly inside a large square; finitely many component closures meet that square. Separate the given component from each of the others by a line. Its intersection description as the square intersected with those half-planes follows since every point in the interior of the intersection is excluded from the other components and the closures cover. The resulting plane subdivision has straight edges and locally finite vertices. Collinear degree-two points can be suppressed; any noncollinear degree-two point would make one incident region nonconvex. Adjacent open regions have different labels by the small-ball convexity.

Finally, select one vector not parallel to any boundary edge (only countably many directions are excluded). At each boundary point assign the label reached by moving a sufficiently small positive amount along that vector. Each edge gets one of its two labels uniformly, and every vertex gets an incident region label. Any fixed unit pair can be moved by the same sufficiently small displacement into the open regions carrying its selected labels, so the completed coloring is proper. The published Sokolov–Voronov polygonal theorem now gives the lower bound seven. Conversely, any locally finite tiling by convex cells with proper interior labels and closed same-label cells mutually separated by at least \(r\) gives the restricted rational coloring by the same boundary rule: nearby same-label points move into one convex cell, and so does their midpoint.

## Seven-color range and a density bound

Use the regular hexagonal tiling of circumradius \(R=1/2\), with center-lattice generators \((\sqrt3 R,0)\) and \((\sqrt3 R/2,3R/2)\). Give the center with coefficients \(a,b\) the label \(a+3b\bmod7\). Its same-label sublattice has generators \((-3,1),(1,2)\) in these coordinates, both of squared lattice norm seven and angle \(120^\circ\). The six shortest nonzero center displacements are rotations of the first. In Euclidean coordinates that first displacement is \(R(-5\sqrt3/2,3/2)\), and its nearest point on the doubled difference hexagon is \(R(-\sqrt3,1)\) (the difference vector is in the vertex's outward normal cone). Hence the closest such cells have separation \(\sqrt7 R\). All longer center displacements are at least \(\sqrt{63}R\) and their cell separations are at least \((\sqrt{63}-2)R\). In a single open hexagon all distances are less than one, so the boundary rule gives the desired coloring even at \(r=\sqrt7/2\).

For arbitrary \(r\), any such tiling also satisfies \(k\ge(1+r)^2\). Inflate every closed cell by the disk of radius \(r/2\); within each label the inflated interiors are disjoint. Since the original area is at most \(\pi/4\) by isodiametry, Brunn–Minkowski gives an inflated area at least \((1+r)^2\) times the original area. Sum over cells meeting a square of side \(L\); the inflated cells lie inside a square of side \(L+2+r\). Thus \((1+r)^2L^2\le k(L+2+r)^2\), and take \(L\to\infty\).

## A finite obstruction and a probability cut

For each \(r>0\), compactness gives a finite set of rational points with exact unit-pair constraints and short midpoint constraints that has no six-label assignment. This is an existential geometry statement; an effective but unbounded search for rational \(r\) enumerates the grids of mesh \(1/n!\) inside \([-n,n]^2\) and checks finite satisfiability, stopping at the first contradiction. All distance and midpoint tests in this search are rational. This witness is **not** a non-six-colorable unit-distance graph, since it also uses midpoint constraints.

For any measurable periodic six-coloring, place the finite witness by uniform period translation and uniform rotation, and take the union bound over its violated constraints. If there are \(e\) unit tests and \(m_\ell\) midpoint tests of half-length \(\ell<r/2\), then
\[
 e\,p(1)+\sum_\ell m_\ell\left(P(2\ell)-P_3(\ell,\ell)\right)\ge1.
\]
Here \(p(1)\) is the unit-distance defect (the probability of agreement at unit distance), \(P(s)\) is the pair agreement probability at distance \(s\), and \(P_3(\ell,\ell)\) is the probability that three equally spaced collinear points of step \(\ell\) share a label. The same inequality holds for isometry-invariant probability laws on labels. In particular, zero unit defect would force a positive rate of short ABA patterns at one of finitely many scales below \(r/2\). This differs from the earlier explicit five-point cuts, which reject particular prescribed triple moments without appealing to a polygonal coloring theorem.


[The interval-to-midpoint transfer](interval-midpoint-transfer.md) gives a constructive recipe for finite witnesses at radii above one, including a bounded recipe at radius 33/25 from Exoo's finite graph.


[The positive-measure ABA inequality](positive-measure-aba.md) spreads the midpoint tests over an interval of scales and an interval of ratios while controlling the unit-distance defect uniformly.
