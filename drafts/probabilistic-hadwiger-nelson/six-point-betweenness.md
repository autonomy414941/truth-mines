# A six-point obstruction without moment positivity

The [disk-based local color laws](three-point-obstruction.md) have genuine, restriction-consistent probability laws on all sets of up to four points. Their triple marginals have no restriction-consistent extension to all five-point sets: two specified five-point laws with a shared four-point restriction already contradict them. In particular there is no genuine probability law on their six-point union. This holds for every \(k\ge5\), with no global moment positivity or unit-distance constraints on the six points. It also gives a positive error threshold for extending these marginals approximately.

## A deterministic betweenness test

Use \(A=(0,0), B=(1,0), C=(0,1), L=(-2,0), D=(0,-2), F=(2,2)\). Call a collinear triple bad if the middle point's label is neither endpoint label. If \(A,B,C\) have three distinct labels and none of \((L,A,B),(D,A,C),(L,C,F),(F,B,D)\) is bad (the middle entry is the geometric middle point), the first two triples force \(L,D\) to have the label of \(A\). The third forces \(F\) to have the label of \(C\); the fourth is now bad. Thus every probability law on the six labels satisfies
\[
 \Pr(A,B,C\text{ all distinct})\le
 \sum_{T\in\{(L,A,B),(D,A,C),(L,C,F),(F,B,D)\}}\Pr(T\text{ bad}).
\]
The argument depends only on betweenness and therefore remains valid under nonsingular affine maps.

The same bound does not require a single law on the six points. Suppose there are laws on \(S_L=\{A,B,C,L,F\}\) and \(S_D=\{A,B,C,D,F\}\), agreeing on the four-point overlap. Let \(E\) be the anchor rainbow event. In \(S_L\), \(E\) together with \(F\ne C\) in label requires a bad test on \((L,A,B)\) or \((L,C,F)\). This bound on \(\Pr(E,\ F\ne C)\) carries to \(S_D\) by agreement on the overlap. In \(S_D\), \(E\) and \(D\ne A\) in label require a bad test on \((D,A,C)\). If neither mismatch happens on \(E\), \((F,B,D)\) is bad. The union bound in \(S_D\) yields the same inequality. Thus extension to all subsets of size at most five with restriction consistency is already impossible. Together with the four-point construction, five is the first failing order for this specific probability hierarchy.

For this deterministic test, six points are necessary when the three prescribed rainbow anchors are noncollinear. With up to two extra points, the rule “middle uses an endpoint label” can always be obeyed while keeping the anchors rainbow. An extra point is on at most one of the three anchor-pair lines. If both extras lie on the same anchor-pair line, use the two anchor labels there with a single change between the anchors. If they lie on different anchor-pair lines, the line joining the extras contains no anchor: an anchor on one of those lines would force the other extra onto it, and the two distinct lines already involve all three anchors. Hence the two anchor-pair constraints can be satisfied independently. Otherwise there is at most one anchor-pair constraint involving an extra; choose that extra first (or either one if there is no such constraint). There is at most one further collinear triple containing both extras and an anchor, and the remaining label can always be chosen to satisfy it. The cases of fewer extras are immediate. This does not show that all five-point restrictions of the disk probability data have compatible extensions; it is a minimality statement for the deterministic betweenness test only.

## Failure for the disk model

Apply \((x,y)\mapsto t(x+y/2,\sqrt3\,y/2)\), with \(t=1/200\). The three anchors are equilateral of side \(t\); the four collinear tests have endpoint distances \(3t,3t,2\sqrt7\,t,2\sqrt7\,t\). All six points are within mutual distance \(6t<1\), so any disk intersections here use ordinary planar lifts (a nonzero lattice translate has length at least \(2\)). In a collinear triple with endpoint distance below \(1\), disk membership at both endpoints implies membership at the middle: the same disk must contain both. Consequently the given label law has no ABA pattern with different middle label, and its probability of a bad triple equals its rainbow probability.

As above, let \(\ell(s)=(\arccos s-s\sqrt{1-s^2})/2\) be the area of the intersection of two disks of radius \(1/2\) with center separation \(s\), and let \(q=\pi/4\) be the area of one disk. Write \(\ell(s)=q-s+e(s)\). The derivative \(e'(s)=1-\sqrt{1-s^2}\) gives \(0\le e(s)\le s^3/3\) for \(0\le s\le1\). For a collinear triple with consecutive gaps \(a,b\), the three-disk intersection is the lens of the endpoint disks, since the midpoint center lies between the other centers. By the majority-area formula for the triple law, its rainbow probability is
\[
 \frac{q-\ell(a)-\ell(b)+\ell(a+b)}q
 =\frac{e(a+b)-e(a)-e(b)}q
 \le\frac{4(a+b)^3}{3\pi}.
\]

For the equilateral anchor triangle the rainbow probability is **exactly** \(2\sqrt3\,t^2/\pi\). To compute it, the three pair-intersection vertices on the boundary of the common disk region form an equilateral triangle of circumradius \(\rho=(\sqrt{1-t^2}-t/\sqrt3)/2\). The bounding arc of each radius-\(1/2\) disk has central angle \(\theta=2\arccos t-\pi/3\). Thus the triple intersection area is \(J=(3\sqrt3/4)\rho^2+(3/8)(\theta-\sin\theta)\), the sum of the interior triangle and three circular segments. Substituting \(\sin\theta=t\sqrt{1-t^2}+(\sqrt3/2)(1-2t^2)\) gives \(2J-3\ell(t)+q=(\sqrt3/2)t^2\). The majority probability in the active-pattern calculation is \((3\ell(t)-2J)/q\), so its complement is as stated.

The six-point deterministic inequality therefore fails by at least
\[
 \frac{2\sqrt3\,t^2-(72+448\sqrt7/3)t^3}{\pi}>8\cdot10^{-6}.
\]
For the last rational comparison use \(\sqrt3>17/10\), \(\sqrt7<8/3\), and \(\pi<22/7\). In particular, for any law on the six-point set (or the two five-point laws agreeing on the overlap) at least one of the five indicated triple marginals has total variation distance greater than \(1.6\cdot10^{-6}\) from its prescribed disk-based law (each tested event changes by at most that marginal's total variation). This does not rule out other color marginals or provide a non-\(k\)-colorable unit-distance graph.


## A linear cut on single-color moment models

For a nonempty subset \(U\) let \(P_U\) denote the probability that all its points have the same label (regardless of which label). For endpoints \(a,b\) and middle \(m\), the bad-event probability is \(1-P_{am}-P_{mb}+P_{amb}\), while the anchor rainbow has probability \(1-P_{AB}-P_{AC}-P_{BC}+2P_{ABC}\). Thus five-point consistency imposes the following constraint using only moments through order three:
\[
 2P_{ABC}-P_{AB}-P_{AC}-P_{BC}
 +\sum_{(a,m,b)}(P_{am}+P_{mb}-P_{amb})\le3,
\]
where the four summands are the triples in the betweenness test. On symmetrizing color names, one may instead put the probability of a **specified** common label in each term and replace \(3\) by \(3/k\). It is therefore a partition-derived linear cut on candidate single-color moment functions. This differs from constraints valid for a single actual unit-distance-avoiding set: the disk-based moments come from such a set but violate this cut.

For example, in an isometry-invariant candidate with no ABA probability on sufficiently short collinear triples, write \(q_2(r)\) for the pair mismatch probability and \(q_3(t)\) for the rainbow probability on the equilateral triangle of side \(t\). The same cut reads
\[
 q_3(t)\le
 2[q_2(t)+q_2(2t)-q_2(3t)]
 +2[2q_2(\sqrt7\,t)-q_2(2\sqrt7\,t)].
\]
Thus exact betweenness convexity and \(q_2(r)=c r+o(r^2)\) force \(q_3(t)=o(t^2)\). The disk test violates this because it has a positive quadratic rainbow term. No such expansion assumptions are needed for the linear cut in the general moment variables.


[The convex-block expansion](convex-block-moments.md) uses the same cut to exclude Croft's tortoise and separated smooth convex blocks as sources of color marginals, by analyzing the pair and triangle areas to second order.
