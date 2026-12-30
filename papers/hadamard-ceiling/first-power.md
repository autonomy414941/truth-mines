# First powers and the unit star inequality

This is the proof of the [formal wire theorem](../../TruthMines/Results/HadamardCeiling/README.md).
It is an alternative to the [full-field construction](geometry.md).
It works with binary affine directions, uses only the midpoint
characterization of Hadamard spaces, and gives simple simultaneous
couplings for the two direction coordinates.

## 1. Statement and normalization

For $N\ge2$ there is a graph of maximum degree three on
$O(N\sqrt{\log N})$ edges with $N$ distinguished leaves. It satisfies
$$
  \min_{z\text{ a vertex}} \sum_{x\text{ distinguished}} d(f_x,f_z)
  \le \sum_{xy\text{ edge}}d(f_x,f_y)                                  \tag{1}
$$
for all placements $f$ into all complete metric spaces satisfying CN.
The graph works simultaneously with any subset of its exterior
stalks deleted. We count edges with multiplicity. We may also
subdivide each edge by a different new vertex for a simple graph
with at most twice the number of edges, by triangle. The inequality
itself implies that the distinguished leaves are in the same
connected component, by testing constant values on components.
Unneeded components can be dropped. In the construction all vertices
are connected, since each belongs to a path through a root and (1)
is available with all roots selected.

CN says that for every $a,b$ there is $z$ such that for all $x$
$$
 d(x,z)^2 \le [d(x,a)^2+d(x,b)^2]/2 - d(a,b)^2/4.
$$
This holds at the midpoint by CAT(0). The formal proof needs the
displayed property and completeness. It requires neither a reference
to an external geometric theorem nor a supply of barycenters.

Write $V(f)$ and $P(f)$ for the first and second moments of the
distance between two independent uniform entries of $f$. Thus $V^2\le P$.
Write $D(f,g)=\mathbb E_x d(f_x,g_x)$. The triangle inequality gives
$V(f)\le V(g)+2D(f,g)$.

### The geometric tools

CN and triangle at $a,b$ give both midpoint distances $d(a,b)/2$.
Using CN with another midpoint as the test point gives uniqueness.
Twice applying CN shows that midpoints with a common endpoint are
half as far apart at most as the remaining endpoints. Triangle gives
$$
 d(\mathrm{mid}(a,b),\mathrm{mid}(c,d'))
 \le [d(a,c)+d(b,d')]/2.
$$
CN also implies the [quadrilateral inequality](quadrilateral.md) by
testing a midpoint of one diagonal against both remaining points.

For any closed ball, the nearest point projection $Q$ exists.
A minimizing sequence is Cauchy by applying CN to two members, since
the ball contains their midpoint. Its limit realizes the minimum.
For $p=Qx$ and all $y$ in the ball,
$$
 d(x,p)^2+c d(p,y)^2\le d(x,y)^2
$$
holds first at $c=0$. Applying this at the midpoint of $p,y$ and
using CN improves $c$ to $(c+1)/2$, hence $c=1$ works. Apply this
twice to the projections of $x,x'$. The quadrilateral with vertices
$x,Qx,Qx',x'$ in that order now gives $d(Qx,Qx')\le d(x,x')$.

For each finite elementary abelian 2-group $B$ we use a mean $\mu$
of $B$-indexed lists, fixing constants and satisfying, for **all** $t$,
$$
 d(\mu f,\mu g)\le\mathbb E_z d(f_z,g_{z+t}).                       \tag{2}
$$
Process all $u\in B$ in a fixed order. Simultaneously replace every
current entry at $z$ by its midpoint with the entry at $z+u$. This
preserves all earlier translation invariances and adds invariance
under $u$. Each mean distance on the right of (2) cannot increase
by the midpoint inequality. At the end each list is constant. This
proves (2), including when $t$ is chosen separately for each comparison.

## 2. Mixing on a binary matrix

Use $U=\mathbb F_2^m$, $W=\mathbb F_2^n$, $A=W\times W^m$. Put
$$
 \Delta_u(v)=(v,(u_iv)_i),\qquad
 \rho(b,\eta,a)=(\eta b,(a_i b)_i),\qquad
 \lambda(b,a)=(0,(a_i b)_i).
$$
Letters $b,v$ are uniform in $W$, $u,a$ in $U$, $\eta$ in $\mathbb F_2$.
The original edge cost is $e(f)=\mathbb E_{x,u,v}d(f_x,f_{x+\Delta_u(v)})$.
The mean movement in a uniform $\rho$ or $\lambda$ step is at most $2e(f)$
since $\lambda(b,a)=\Delta_u(b)+\Delta_{u+a}(b)$ for any $u$. Average
over $u$ and use translation invariance for the second summand.

Let $T$ average a scalar function over $\rho$ steps from the given point.
Then
$$
 \mathbb E(Tg)^2\le [\mathbb E g^2+(\mathbb E g)^2]/2.              \tag{3}
$$
Induct on the number of rows, starting at zero rows. Split $g$ into
its mean over the first row and the residual $h$ with zero mean in
that row. The splitting is orthogonal and commutes with $T$. The
first summand obeys (3) by induction. For the other, average over the
top mask bit first. Square and apply Jensen only to the remaining
averages. In the uniform base average the common shift of the bottom
rows drops out. What remains is
$\mathbb E_{y,x,b}[(h(x,y)+h(x+b,y))/2]^2=\mathbb E h^2/2$,
where $y$ denotes the bottom rows and $x$ is the first row.
This proves (3).

### Clipping an arbitrary map

Assume $V=V(f)>0$ and pick $o$ among its entries with
$\mathbb E r(x)\le V$ for $r(x)=d(f_x,o)$. Set
$g(x)=\sqrt{(r(x)-2V)_+}$. Its support has mass at most $1/2$, so
$(\mathbb E g)^2\le \mathbb E g^2/2$. By (3),
$\mathbb E(Tg)^2\le 3\mathbb E g^2/4$. Now
$$
 \mathbb E g^2/56\le
 \mathbb E[g^2/8-(Tg)^2/7]\le
 \mathbb E(g-Tg)^2\le \mathbb E_{x,\rho} d(f_x,f_{x+\rho}).
$$
The middle inequality follows by squaring $7g-8Tg$. The last
uses Jensen and $(g(x)-g(y))^2\le |r(x)-r(y)|$. Project to the ball
of radius $4V$ around $o$. The new map $b_0$ has diameter at most
$8V$ and all distances can only decrease. The distance moved is zero
inside and at most $r(x)\le2g(x)^2$ outside. Thus
$D(f,b_0)\le224 e(f)$.

### Smoothing lengths and changing directions

Write $S_G f(x)=\mu_w f(x+G(w))$, for $G=\rho$ or $\lambda$,
using the list indexed by its parameters. The mean distance moved
is at most the mean $G$-step length. The mean length in **each**
fixed displacement cannot increase, by (2) with shift zero. In
particular each operation moves the current map by at most $2e(f)$.

Track each profile $h_d(x)=d(f_x,f_{x+d})$ by a pointwise upper
bound $c_d+w_d(x)$ with $\mathbb E w_d=0$ and $\mathbb E w_d^2\le v$.
For $b_0$ use the profile itself with $c_d$ its mean and $v=(8V)^2$.
A zero-shift coupling for $S_\rho$ keeps $c_d$ and replaces $w_d$
by $T w_d$, halving the variance bound by (3). Do this $t$ times.

For the next step, compare at $x$ and $x+d$ using any shift $s$ of
the list in (2). The displacement inside the average is now
$d'=d+G(w+s)-G(w)$ at base $x+G(w)$. The profile is dominated by
the average of the corresponding bounds. Its new comparison mean is
$\mathbb E_w c_{d'}$. The residual has mean zero and second moment
at most $v$ by Jensen and uniformity of $x+G(w)$ for every $w$.
There is no independence assumption between displacement and shift.

For $d=\Delta_u(v)$ use two steps.

1. In $S_\rho$ shift $(b,\eta,a)$ by $(0,1,u)$. This gives
   $d'=\Delta_u(v+b)$. The comparison means now depend only on $u$.
2. In $S_\lambda$ shift $(b,a)$ by $(v,0)$. This gives
   $d'=\Delta_{u+a}(v)$. The comparison means are now all $e(b_0)$.

For the final map $h$ we have
$$
 D(f,h)\le (228+2t)e(f),\qquad
 \mathbb E_x d(h_x,h_{x+\Delta_u(v)})^2\le e(f)^2+(8V)^2/2^t.
$$
Apply the [translated simplex inequality](quadrilateral.md#1-an-affine-rank-one-step)
$P(h)\le(m+1)\mathbb E_{x,u,v}d(h_x,h_{x+\Delta_u(v)})^2$.
For $b=\sqrt{m+1}$ and $2^t\ge256b^4$ this gives
$V(h)\le be(f)+V/(2b)$. Since $V\le V(h)+2D(f,h)$ and $b\ge1$,
$$
 V(f)\le A_{m,t}\, e(f),\qquad A_{m,t}=\sqrt{m+1}+913+8t.         \tag{4}
$$
The zero-spread case is immediate.

The small examples in [wire_check.py](wire_check.py) explain why the
first-power assertion needs separate work. On one lower row bit take
the scalar function equal to that bit. For $m,n\ge1$, $V=1/2$ and
$e=1/4$. Thus the coefficient $\sqrt{m+1}$ alone fails at $m=1,2$.

## 3. A bounded-degree recursive diagram

Keep the first row and any $\ell\le mn$ bottom bits. Uniformity under
this projection transfers (4) by pullback. Append a tag in $U$ to the
new space. Use two partitions. For small fibres fix the projected
matrix and vary the tag. For large fibres fix the tag $u$ and a coset
of the projected $\Delta_u(W)$. Every large fibre has $2^n$ elements
because the top row remains intact. Denote by $L,H$ the mean distance
on resampling within a uniform small or large fibre respectively.

Freeze both tags at a common fresh tag, an average cost at most $2L$.
Apply (4) and restore the actual direction as the tag at both ends
of the step, at cost at most $2L$ inside (4). Thus
$$
 V\le A_{m,t} H+(2+2 A_{m,t})L.                                  \tag{5}
$$

A length-$s$ diagram on the $2^k$ labels consists of permutations $p_i$
and has cost $C$ if all placements obey
$$
 V(f_0)\le C E,\qquad
 E=\sum_{i<s}\mathbb E_x
 [d(f_i(x),f_i(p_i x))+d(f_i(x),f_{i+1}(x))].
$$
A single cycle gives length one and cost $2\cdot2^k$ by triangle.
Write $(s_m,C_m),(s_n,C_n)$ for existing diagrams on small and large fibres.
Use $r$ consecutive copies on the large fibres, followed by one on
the small ones. This gives length $w=rs_n+s_m$. Travel along each
vertical path from the start to any prescribed time costs at most
$E$ in expectation. A cheapest large interval uses at most $E/r$.
Using its start in (5), and the small interval's start, gives cost
$$
 C_k=A_{m,t}(C_n/r+2)+(2+2A_{m,t})(C_m+2).                        \tag{6}
$$
The end of one interval is the start of the next. There is only one
permutation per time below $w$.

### All sizes and rounding

At index $i\ge0$ put $z=2^i$. For $1\le k\le z^{64}$ we claim
there are diagrams with $1\le s\le z^3$, $C\ge1$ and
$$
 Cs\le(2-1/z)M\sqrt k
$$
for one absolute $M\ge1$. It suffices to take $M$ large enough for
the cycles through index 8. If $k$ is already in the previous window,
reuse its diagram. Otherwise $i\ge9$ and we have $k> (z/2)^{64}$.
Use
$$
 m=z^{16}-1,\quad n=\lfloor k/z^{16}\rfloor,\quad
 \ell=k-m-n,\quad t=8+32i.
$$
Here $0\le\ell\le mn$, $z^{16}n\le k$ and $z^{56}\le k$. The small
child fits at index $\lfloor i/3\rfloor$ and the large child at
$i-1$, hence $s_m\le z$, $s_n\le z^3/8$. Use
$r=\lfloor z^3/(4s_n)\rfloor+1$. We get
$z^3/4\le rs_n$, $w\le z^3$ and $w\le(1+4/z^2)rs_n$.

Set $M'=(2-2/z)M$. Then $A_{m,t}\le (1+1/z^2)z^8$.
The contribution $A_{m,t} C_n w/r$ in (6) times length is at most
$$
 (1+1/z^2)(1+4/z^2)M'z^8\sqrt n\le(1+9/z^2)M'\sqrt k.
$$
The remaining terms times length are at most $22 M' z^{19}$
since $C_m\le M'z^8$. This is at most $M'\sqrt{k}/z^2$.
Finally $(1+10/z^2)(2-2/z)\le 2-1/z$. This proves the claim.
In particular there is an absolute $M_*$ with $Cs\le M_*\sqrt k$ for
every $k\ge1$. The constants are chosen for an asymptotic proof,
without any attempt to optimize them at finite sizes.

## 4. Unit coefficient at the exterior

Choose $k=\lceil\log_2 N\rceil$, $R=\lceil2C\rceil$, $L=Rs$.
Repeat the diagram $R$ times, denoting the resulting sequence by
$P_i=p_{i\bmod s}$. Use one root per label and two identical branches.
A branch connects each root to its own copy of the label at time 0.
For each $i<L$ it has the following three matchings.

* Identity and $P_i$ from time $2i$ to $2i+1$.
* Identity from time $2i+1$ to $2i+2$.

All degrees are at most three, even after adding one exterior stalk
to every root in any selected subset. There are $2^k$ labels with
$N\le2^k\le2N$. Each branch has $(1+3L)2^k$ edges and
$L\le3Cs=O(\sqrt{\log N})$.

Write $D$ for one branch's total length divided by $2^k$.
At the even layers the repeated diagram has energy at most $2D$.
Indeed each horizontal movement can follow a permutation edge and
an identity edge backwards, and each vertical movement can follow
two identity edges forwards. Each edge is used at most twice.
A cheapest repeat therefore has initial spread at most $2CD/R\le D$.
Averaging gives some vertex on that layer whose mean distance from
the layer is at most $D$. From the roots, the vertical paths to the
layer also cost at most $D$ on average. Use the cheaper of the two
branches. The sum over all roots of the distances to this hub is at
most the **total** length of both branches. Drop the unselected roots
and add the selected exterior stalks by triangle. This proves (1).

[The finite checks](wire_check.py) minimize over all internal binary
placements for every prescribed terminal cut of small cycle diagrams.
For eight labels and one time step, one branch fails 56 of 256 cuts,
including the cut of a four-label interval (cost two versus four).
Two branches pass all those cuts. This example does not assert that
two branches are necessary for every design or length. The formal
argument treats arbitrary CN targets and all lengths.

The [wire price consequences](README.md#2-the-exact-scope-of-the-obstruction)
use further spectral results. Only the metric statement (1), with
the displayed graph and a uniform bound on $L$, is asserted by the
formal wire theorem.
