# Alternative steps for the three-distance bound

These arguments give alternative proofs for two steps of [Proof.md](Proof.md),
with the same theorem and no additional assumptions. They are author arguments.
The Lean packing proof uses finite coordinate boxes in
[BoxBuffer.lean](BoxBuffer.lean) and [SignedPacking.lean](SignedPacking.lean).
The alternative terminal argument below is an author argument, not a
Lean proof of that route. The separate formal angular route is mapped in
[README.md](README.md). The two routes share the central credit recurrence.

## Box content and its slice formula

Fix real linear coordinates on the d-dimensional space. A box
is a product of closed bounded intervals, possibly degenerate.
For a finite union of boxes A, collect the endpoints at each
coordinate. The content V(A) is the sum of the products of side
lengths of the open grid cells wholly contained in A. Each
full-dimensional open cell is either in A or outside A; cells
in its complement outside the finite bounding box contribute
zero. Coordinate grid walls contribute zero. The definition is
unchanged by adding endpoints, because splitting an interval
adds its two lengths and distributes the product. Use a
common refinement for any two representations of A.

This gives monotonicity, additivity on disjoint finite box
unions, translation invariance, and V(sA)=s^d V(A) for s>0.
Additivity also holds when overlap is contained in grid walls.
At s=0 and d>=1 the content of a scaled nonempty box union
is zero. In dimension zero the singleton has content one.

For the fibre in a fixed coordinate j, over an open base
cell in the other coordinates, the collection of boxes with
nonempty fibre is constant. Grouping the grid sum by these
base cells expresses V(A) as a sum of
(base-cell content) times (one-dimensional fibre content).
Consequently a pointwise inequality of fibre contents implies
the same inequality for V, using a common finite base grid.
There is no integration over an arbitrary set.

## Symmetric fibre compression for boxes

Keep an empty fibre empty, and replace any nonempty
one-dimensional fibre F by the centered closed interval of
length V(F). A nonempty zero-content fibre becomes {0}.
This gives a finite box union C_j(A): for each nonempty
subset S of the original boxes, intersect their base boxes,
and take the product of this intersection with the centered
interval whose length is the content of the union of their
j-th intervals. At any base point the active boxes form one
set of indices S_x. Its centered interval contains all the
intervals from subsets of S_x, and these are exactly the
contributing products. This also handles zero-length fibres
and all base boundary points. The slice formula proves
V(C_j(A))=V(A), and the base support is unchanged.

For nonempty one-dimensional finite unions F,G of closed
intervals and nonnegative a,b, the weighted sum aF+bG
contains both
  aF+b*min G,   a*max F+bG.
Their intersection is at most a point: the former is at
or below a*max F+b*min G and the latter at or above it.
Their contents sum to a V(F)+b V(G), including weight zero.
Therefore V(aF+bG)>=a V(F)+b V(G).

Now let X,Y be finite box unions. Weighted sums are again
finite box unions, since the weighted sum of two boxes is
the product of the weighted sums of their intervals.
For fixed output base position z, the admissible input
base pairs (u,v) with a*u+b*v=z are the same before and
after compression in j; check only nonempty fibres.
After compression the possible output intervals are
centered, with lengths a V(X_u)+b V(Y_v). There are only
finitely many distinct possible lengths, since each fibre
is determined by the active subset of its finite box list.
Their union has the largest such length. Before compression
the contributing pair attaining that length supplies at
least as much one-dimensional content by the preceding
inequality. If there is no pair both fibres are empty.
The slice formula gives
  V(a C_j(X)+b C_j(Y)) <= V(aX+bY).

Compression erases reflection of its own fibre and commutes
with reflection in any other coordinate (just reindex the
base fibres). Apply all coordinate compressions to X
and -X. At the end they are the same finite box union X',
of content V(X). Thus if a+b=1,
  V(aX-bX) >= V(aX'+bX') >= V(X'),
since aX'+bX' contains X'. This proves reflected content
monotonicity, including a=0 or b=0.

## A single box buffer gives the exact packing bound

In the notation of the signed-cell lemma in Proof.md, let the ideal
centers Z_j=tau_j+a_j H_j-b_j H_j be separated by at least
one across different j, with union diameter <=L. Each
H_j is itself unit-separated and nonempty and the weights
sum to one. Write K for the unit ball.

For any eta>0 choose a finite box union Q with
  K subset Q subset (1+eta)K,   0<V(Q)<infty.
For example choose an axis grid of side h>0 with
h*sum_i||e_i||<=eta in the fixed coordinates, and take all
closed grid boxes meeting K. There are only finitely many
by the coordinate bound on K. Every point of each chosen
box differs from some point of K by norm <=eta; Q covers
K and contains at least one box of positive side length.
No assertion about the content or measure of K itself is
needed.

Put sigma=1/[2(1+eta)^2], so 2*sigma*(1+eta)<1. Define
  U_j=H_j+sigma Q,  V_j=tau_j+a_j U_j-b_j U_j.
The translates in U_j are disjoint by unit separation, so
V(U_j)=|H_j|*sigma^d*V(Q). Reflected monotonicity and
translation invariance give V(V_j)>=V(U_j). Also
V_j subset Z_j+sigma*(1+eta)K because K is symmetric
convex and the weights sum to one. Thus the V_j are
disjoint across j. Their union W is a finite box union
with diameter <=L+2*sigma*(1+eta). Write
R=L/2+sigma*(1+eta). Its midpoint reflected sum obeys
  (W-W)/2 subset R K subset R Q.
Apply reflected monotonicity to W with weights 1/2,1/2.
The two bounds are
  (sum_j |H_j|)*sigma^d*V(Q) <= V(W) <= R^d*V(Q).
Cancel the strictly positive common box content. The radius
ratio obeys
  R/sigma=L*(1+eta)^2+(1+eta)<=(L+1)*(1+eta)^2.
This proves H=sum_j |H_j| <= (L+1)^d*(1+eta)^(2d) for
each eta>0. Exact removal of eta needs no limiting volume:
if H>(L+1)^d, choose
  0<eta<min(1, [H/(L+1)^d-1]/[2d*2^(2d-1)]).
The difference-of-powers identity gives
(1+eta)^(2d)-1<=2d*2^(2d-1)*eta, a contradiction.
The empty case or dimension zero is immediate. This finishes
the identical signed-cell bound for arbitrary real weights,
stable under arbitrary real translations.

## Angular terminal step for every strict top ratio

Use the terminal pentad of [Proof.md](Proof.md), with apex marks \(U,D\),
base representatives \(P_1,P_2,P_3\), unit top distance, and group
diameters at most \(t<1/2\). Write \(v=U-D\). The following replaces
only the terminal step. The outer profile and fixed-relation argument
for six or more groups are unchanged.

### Local chords

Consider an actual within-group chord \(e=x-y\) with own representative
\(P\). For each foreign source \(A\), shift the two normers at \(A-x,A-y\)
to take value one at \(A\) and zero at their respective endpoint.
They have opposite weak signs on \(e\); their mixture \(g_A\) kills
\(e\), takes source values in \([0,1]\), and gives \(g_A(P)\le t\).
It is a nonzero support at \(A\) in the quotient along \(e\).

Suppose the image of \(P\) were in the convex hull of the foreign
images. In the quotient plane choose a convex expression with at most
three sources by removing affine dependencies. Evaluating \(g_A\) at
each used source's own row shows that each coefficient is at most
\(t<1/2\). Thus exactly three positive coefficients \(u_i\) are used.
With \(P_*=\sum_i u_i A_i\), write \(P_*-P=\tau e\). A normer at
\(P-A_i\) for a largest coefficient gives
\(|\tau|\|e\|=\|P_*-P\|\ge 1/3\).

Set \(s_i=t-u_i\), and \(M=(g_{A_i}(A_j))_{ij}=I+E\). Here \(E\) is
nonnegative with zero diagonal and \(\sum_{j\ne i} E_{ij}u_j\le s_i\).
Its column sums are at most
\((\sum_{i\ne j}s_i)/u_j=(2t-1+u_j)/u_j<1\).
Hence \(I+E\) is injective by the \(\ell_1\) norm inequality, so the
three source images are affinely independent and their affine coordinates
\(a\) for projected \(x\) obey \(\sum a_i=1\). The nonnegative vector
\(g=(g_{A_i}(x))_i\) equals \(Ma\). In negative rows of \(a\), the total
positive influx from \(Ea\) is at least the total negative mass of \(a\)
since \(g\ge0\). The total negative influx over all rows is at most that
mass times the largest column sum of \(E\), less than one. Thus
\(\sum_i g_i\ge\sum_i a_i=1\).

For either primary normer \(f\) at \(A_i-x\) or \(A_i-y\), evaluating
\(\tau e\) gives \(\tau f(e)\ge -s_i\). If \(\tau>0\), use the first
normer (the one vanishing at \(x\)); if \(\tau<0\), use the second.
The mixture killing \(e\) then gives
\(g_{A_i}(x)\le s_i/|\tau|\). Summing yields
\[
1\le \sum_i g_{A_i}(x)\le 3t(3t-1)<1,
\]
a contradiction. The image of \(P\) is strictly outside the foreign
hull. The local direction inequalities of the main proof now apply
for every \(t<1/2\).

### Three contiguous colors

Along any segment from \(P_i\) to a same-color mark \(x\), the lift
at fraction \(u\) has height at most \(u\|x-P_i\|\) in absolute value,
by the local height bound. For two different colors \(i,j\), if the
projected segments \(P_i x,P_j y\) crossed at fractions \(u,w\), the
lift difference would be vertical. Comparing the nonrepresentative
endpoints through the two lifts gives
\[
1=\|x-y\|\le (1-u)\|x-P_i\| + u\|x-P_i\|
   +w\|y-P_j\| +(1-w)\|y-P_j\|\le 2t,
\]
which is impossible.

In the cyclic order restricted to two colors, cut at their two fixed
representatives \(P_i,P_j\). If the colors interleave, on one of the
two intervening arcs a mark of the closing color precedes a mark of
the opening color, so it supplies an alternating pair of chords
through \(P_i,P_j\). This has just been excluded. If a color still
occupies separate blocks in the order of all three colors, select
one of its endpoints in each of two blocks. Foreign colors occur on both
arcs. If one foreign color appears on both arcs, it interleaves.
Otherwise one of the two foreign colors is entirely on each arc, so
the chord between their fixed representatives crosses the selected
within-color chord. The crossing lift of the latter has distance at
most \(t\) from its representative, but its horizontal barycentric
mass relative to that representative is one. The main proof's
universal \(M/2\) bound gives distance at least \(1/2\). This too is
impossible. Hence there are precisely three cross edges.

### Uniform angular count

Use \(\epsilon_*=11/70\). The main proof's large-weight variation
estimate gives half-turn variation at most
\(5+70/11+22/59=7617/649<47/4\) for \(\epsilon\ge\epsilon_*\).
Thus a full cycle has fewer than 47 gaps of cost at least \(1/2\).

For \(\epsilon\le\epsilon_*\), use the main proof's tail notation
\(p=3/16,T=35/32,d=29/32,R_0=\ell/A\ge1-2\epsilon\) and
\(H=1225/768\ge T/R_0\). A tail direction is \(h+\tau w_0+s v\).
The two diagonal witnesses of the main proof also give the weighted
lower bound
\[
 n\ge |s|+d-\epsilon\max(T/R_0,|s|).
\]
In fact the two witness budgets, after division by their respective
apex weights and averaging with those same weights, give a witness
with \(R_0(1-F(h))+(1-F(\operatorname{sgn}(s)v))\le\epsilon\).
The evaluation is at least \(T F(h)-p+|s|F(\operatorname{sgn}(s)v)\)
by \(|F(w_0)|\le1-|F(h)|/2\). The loss is at most
\(\epsilon\max(T/R_0,|s|)\), as stated.

Local slopes satisfy \(|s|\le T/R_0\). For a cross chord with lower
endpoint \(x\) and higher endpoint \(y\) of colors \(i,j\), use the
normers at \(x-D,y-U\). They take values at their own representatives
at least \(1-t\) after shifting the respective apex to zero, and
nonnegative values at all source marks. Their respective evaluations
on \(v,-v\) are at least \((1-t)\lambda_i/\beta\) and
\((1-t)\lambda_j/\alpha\) by the pentad balance. Each supports its
own endpoint; thus the physical height difference times the larger
of these bounds is at most the horizontal norm. The maximum of the
two weight ratios is at least \(R_0\). In normalized tail coordinates
\(|s|\le T/[R_0(1-t)]<2H\), throughout \(t<1/2\).

If a tail run has at least two edges, each cross edge in it has
an adjacent edge of no greater physical length in that tail. The
admissible tilts \(\pm\delta w_0\), \(\delta=\epsilon/A\), imply
\(|\Delta s|\le|\Delta\tau|/\delta\). The longer-step rule then
bounds the cross edge's normalized norm by
\(n\le2p(1+A/\epsilon)\le3p+p/\epsilon\). When \(|s|>T/R_0\),
combine this with the weighted witness and \(4p\le d\) to get
\(\epsilon |s|\le p\). For the remaining edges
\(\epsilon |s|\le\epsilon T/R_0\). A normalized forward chord is a
convex average of the successive normalized slopes, so all such
chords satisfy \(\epsilon |s|\le385/1536\) and \(n-|s|\ge1007/1536\).

The main proof's shifted two-color rule, now with shift \(1/10\),
applies with horizontal lower bound \(16813/44544\).
Its two possible opposite-axial losses are at most \(245/768\)
and \(3695/10384\); apply the unweighted diagonal witness for the
second loss after the first wrong-sign bound puts \(|s|<T\).
Both losses are below the horizontal bound: the respective differences
are 2603/44544 and 624757/28909056. These are paper comparisons for
this alternative. The formal tail uses a 3/20 shift and a 27/80 lower
bound instead; see [TailSupport.lean](TailSupport.lean). Thus each
alternative tail has at most three edges, also when the run had fewer
than two to start.

For the four central sectors the main proof's comparison works with
\(m=24/59,J(x)=\min(2x-1,81/22)\). After five weak gaps,
\(u=x+1/2\ge660371/410758>16076/10000\). Give remaining weak gaps
one credit and local-local gaps two credits. The respective updates
are bounded below by \((71/59)u\) and
\(\min(1+(107/59)(u-1),u+972/649)\).
The thresholds for credits 0 through 8 have numerators
\(16076,19345,21019,25294,29983,36081,43419,51057,58395\) over 10000.
At credit eight the final \(u\) would exceed \(35/6\), the sector
endpoint. This shared central recurrence is checked in
[AngularArithmetic.lean](AngularArithmetic.lean). If there
are at least ten local edges in a sector, before discarding the five
initial gaps the credit is at least 18: with \(L\) local and \(C\)
cross edges, there are \(L+C-1\) gaps and at most \(2C\) of them
are not local-local. At most ten credits are discarded. The
contradiction limits the sector to nine local edges.

The full small-weight cycle has at most \(4\cdot9+2\cdot3+3=45\)
edges. Both weight regimes exclude at least 47 targets, including
the 48 in the terminal profile. No new packing step in the
terminal ratio case is needed.
