# Smooth convex blocks and Croft's tortoise fail the five-point cut

The [five-point consistency cut](six-point-betweenness.md) also excludes the normalized single-color moments of Croft's classical tortoise packing, and those of any finite periodic arrangement of separated, smooth, positively curved convex blocks. This is a statement about realizing these particular moment functions as color marginals, not about the validity or density of the unit-distance-avoiding packings.

A block packing with density \(d_0\ge1/k\) supplies candidate moments as follows: apply a uniformly random orientation and a uniform period translation, and keep the resulting entire set with probability \(1/(k d_0)\), otherwise take the empty set. Denote its single-color membership moments by \(a_U\); use \(P_U=k a_U\) as the proposed monochromatic moments, as required by label symmetry. For sufficiently small test configurations all the multi-point membership overlaps occur within single blocks, since the blocks are separated. When there are \(m\) blocks in a period, let \(A\) be their total area.

## A small-erosion area formula

Let a planar convex block \(K\) have boundary made of finitely many straight segments and \(C^2\) arcs of positive curvature bounded above and away from zero on each arc, up to its endpoints. At a corner let \(\delta\in(0,\pi)\) be the exterior normal turning angle. Smooth junctions contribute zero. Let \(V\) be a fixed convex polygon or a segment; \(A(V)\) denotes its area, \(P(V)\) its perimeter, with both segment traversals counted. Suppose every corner angle is smaller than the separation between successive edge normals of \(V\) (for a segment the two switching directions are antipodal). For uniformly rotated \(V\), writing \(E_t=K\ominus tV=\bigcap_{v\in\operatorname{vert}V}(K-tv)\), we have
\[
 \mathbb E_{\rm rot}|E_t|=|K|-\frac{P(K)P(V)}{2\pi}t+
 \left(A(V)+\frac{\sum_{e\text{ of }V}|e|^2}{4\pi}
           \sum_{\text{corners of }K} I(\delta)\right)t^2+o(t^2),
 \qquad
 I(\delta)=\int_0^\delta\frac{\sin a\sin(\delta-a)}{\sin\delta}\,da
          =\frac{1-\delta\cot\delta}{2}.
\]

Here is a local derivation, including the correction at corners. For a fixed generic orientation no switching normal of \(V\) coincides with a straight edge normal or a corner endpoint normal of \(K\). Traverse \(\partial K\) counterclockwise, shifting each boundary portion by \(-tv\), where \(v\) maximizes the support in its outward normal direction. At every change of \(v\), join the shifted portions by a straight connector; a change inside a corner's normal cone uses the same original corner point at both ends. The resulting closed curve need not be simple, but its signed area is
\[
 |K|-t\int h_V(n)\,dS_K(n)+t^2 A(V).
\]
In the signed area integral \(\tfrac12\int\gamma\times d\gamma\), the continuous shifted portions contribute the old area and \(-t\int v\times d\gamma/2\). The linear connector terms contribute the same quantity by integration by parts, since \(\sum\gamma\times(v_+-v_-)=\int v\times d\gamma\). Along the original curve \(v\times d\gamma=h_V(n)\,ds\). The quadratic connector terms give \(t^2\sum v_-\times v_+/2=t^2 A(V)\). Straight edges of \(K\) are included as continuous segments of the original traversal.

Away from corners and switching neighborhoods the shifted curve is exactly on the boundary of \(E_t\). On a smooth arc, at normal distance at least a sufficiently large constant times \(t\) from a switching direction, the displacement \(t(w-v)\) for every other vertex \(w\) points inward by at least a constant times \(t^2\). A local tangent graph for \(K\) deviates from its tangent by at most a constant times the square of the tangential displacement, so the shifted point lies in every \(K-tw\). On a straight edge the same assertion holds on its portion at distance more than a sufficiently large constant times \(t\) from the endpoints: the test shifts have nonpositive normal component and remain in the flat chart. To make all bounds uniform over orientations, also omit portions of arclength \(O(t)\) around the original arc endpoints. The strict lower curvature bound makes a smooth-arc switching neighborhood of normal width \(O(t)\) have arclength \(O(t)\). There are only finitely many such omitted portions, and overlapping ones can be joined. The normal range of each omitted portion is \(O(t)\) or a single corner angle plus \(O(t)\), hence bounded strictly below \(\pi\). The corresponding actual erosion boundary between the two common endpoints has length \(O(t)\) as well: all its tangents have positive projection bounded away from zero along the bisector of their angular range, and its endpoint chord has length \(O(t)\). Consequently every local signed-area difference is \(O(t^2)\) uniformly in orientation. For a fixed smooth switching neighborhood the normal displacement relative to the common support line is \(O(t^2)\) over tangential length \(O(t)\), so its area difference is only \(O(t^3)\). A junction with no normal jump and no switch has zero limiting \(t^2\) correction.

At a corner, replace the local boundary by its tangent wedge. In an \(O(t)\) neighborhood the translated sides differ from this wedge by strips of width \(O(t^2)\), which change the comparison area by \(O(t^3)\) for each fixed generic orientation. If no switching normal is inside the cone, the same support vertex shifts both wedge sides, so there is no \(t^2\) correction. Otherwise there is precisely one switch. Let its distances from the two cone endpoints be \(a\) and \(\delta-a\), and let the corresponding edge of \(V\) have length \(\ell\). In the wedge model the two shifted side lines have a single meeting point, determined by their two supporting inequalities (intersecting all translated wedges simply takes the tightest inequality on each side). The formal connector between the shifted copies of the vertex has length \(t\ell\). Its endpoints and the actual intersection form a clockwise triangular loop in the formal traversal, so the true area is larger by
\[
 \frac{t^2\ell^2}{2(\cot a+\cot(\delta-a))}
 = \frac{t^2\ell^2\sin a\sin(\delta-a)}{2\sin\delta}.
\]
This also follows by resolving the two side slopes along the connector. The uniform \(O(t^2)\) bound above allows dominated convergence in averaging these corrections. Each switching direction is uniform under rotation, giving the \(I(\delta)\) coefficient. Finally the rotation mean of \(h_V\) is \(P(V)/(2\pi)\) by the planar width formula, which averages the signed-area linear term.

## The betweenness cut for the packing

Write \(B_0=(2\pi)^{-1}\sum I(\delta)\), summed over corners of all blocks. For the isotropic proposed pair mismatch probability \(q_2\) and the rainbow probability \(q_T\) for anchors on \(t T\), the area expansion gives
\[
 q_2(r)=c r-\frac{B_0}{A}r^2+o(r^2),\qquad
 q_T(t)=\frac{2mA(T)}{A}t^2+o(t^2).
\]
In the first equality a segment has two switches of equal length. In the second, the majority-area formula gives the normalized area combination “block area minus the three pair intersections plus twice the triple intersection.” The linear coefficients cancel by the perimeter identity for a triangle and its three sides. The corner coefficients cancel as well, because the sum of squared edge lengths of the three segment bodies is twice that of the triangle. Convexity and separation give zero ABA probability (equal endpoints and a different middle) on the short collinear tests.

Use the six points and four betweenness triples of the previous note, but take the physical anchor basis to be unit vectors \(B,C\) at \(120^\circ\), with \(A=0\), so \(L=-2B,\ D=-2C,\ F=2B+2C\). Scale everything by \(t\). The anchor area before scaling is \(\sqrt3/4\). The consecutive gap lengths on the four tested lines are \((2,1),(2,1),(\sqrt3,\sqrt3),(\sqrt3,\sqrt3)\), in units of \(t\). The four collinear bad probabilities are \(q_2(at)+q_2(bt)-q_2((a+b)t)\), for these four pairs \((a,b)\). Their sum is \((20 B_0/A)t^2+o(t^2)\). Therefore the cut is violated at sufficiently small \(t>0\) whenever
\[
    20B_0 < m\sqrt3/2.
\]
The polygon's successive switching normals are separated by at least \(60^\circ\), so the expansion applies when all the block corner angles are smaller than \(60^\circ\). For smooth positively curved blocks there are no corner terms and the strict inequality holds automatically. More generally, if every corner has \(\delta\le1/4\), then \(I(\delta)\le\delta^2/[6(1-\delta^2/6)]\) and \(\sum\delta\le2\pi m\). Consequently \(20B_0\le (16/19)m<(\sqrt3/2)m\), so this whole small-corner class is excluded as well.

For [Croft's packing as described by Keleti–Matolcsi–de Oliveira Filho–Ruzsa, pp. 1–2](https://arxiv.org/abs/1501.00168), a block is the intersection of the radius-\(1/2\) disk and the regular hexagon of height \(x\), with the blocks on the triangular lattice of spacing \(1+x\). For \(24/25\le x<1\) the caps are disjoint and there are exactly twelve corners of angle \(\delta=\arccos x<3/10\). Its period contains one block and these parameters include the reported optimum near \(0.96553\). The density is greater than \(1/5\) throughout this range: each of the six removed caps has height at most \(1/50\) and chord length at most \(7/25\), so the remaining area is at least \(\pi/4-42/1250\), while the period area is at most \(2\sqrt3\). Thus the normalization is available for every \(k\ge5\). Using \(\sin a\le a\) and \(\sin\delta\ge\delta(1-\delta^2/6)\) gives \(I(\delta)\le\delta^2/[6(1-\delta^2/6)]<3/197\). In particular \(20B_0<360/(197\pi)<3/5<\sqrt3/2\). The normalized Croft moment family therefore fails five-point restriction consistency as well.

The conclusion does not bound the density of general avoiding sets and does not exclude arbitrary five- or six-color moment assignments.


[The support-envelope proof and angular refinement](convex-corner-spectrum.md) remove the smoothness and finite-corner assumptions, optimize the betweenness template, and identify the corner-angle information in the triangle moments.
