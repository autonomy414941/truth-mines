# A sharp first-moment inequality on matrices and its reduction to bounded degree

Let $V(f)=\mathbb E\,d(f(x),f(y))$ for independent uniform arguments. A
Hadamard space is a complete geodesic CAT(0) space. We will use only
the following finite consequences of triangle comparison.

* Closed balls admit nonexpansive radial clipping. Compare the triangle
  from the center to the two points with its Euclidean triangle, then
  use Euclidean ball projection. The displacement of a point of radius
  $r$ under clipping at $a$ is $(r-a)_+$.
* Given a fixed finite probability list, there is a mean $B$ of lists of
  points with the same weights such that $B(x,\ldots,x)=x$ and
  $d(B(x_i),B(y_i))\le\mathbb E_i d(x_i,y_i)$. Indeed, insert the points
  in a fixed order by geodesic interpolation in proportion to their
  accumulated weights, omitting zeros. The distance between corresponding
  interpolates is bounded by the linear interpolation of the two endpoint
  distances. This follows by inserting the interpolant with one endpoint
  changed, then applying triangle comparison twice. No permutation
  invariance of the mean is needed.
* For any quadrilateral the sum of squared diagonals is at most the sum
  of squared sides. For a midpoint of one diagonal, apply the CAT(0)
  squared midpoint inequality to each of the other corners and the
  triangle inequality through the midpoint to the other diagonal.

These properties are also enough without completeness. In particular
all the upper bounds below work in arbitrary geodesic CAT(0) spaces.
The matrix and graph arguments use no tensor comparison theorem.

## 1. Rank-one steps

Fix $Q=2^a$, $a\ge1$, and $m,n\ge2$. Write $F=\mathbb F_Q$,
$A=F^{m\times n}$. All finite averages below are uniform and independent
unless specified. Use the **oriented** step space
$$
\Omega=A\times(F^m\setminus\{0\})\times(F^n\setminus\{0\}).
$$
An element $(X,p,q)$ goes from $X$ to $X+p q^t$. Repeated
representations of a rank-one matrix have equal multiplicity. For a map
$f$ from $A$, write $h_f$ for the step length on $\Omega$, $e(f)$ for
its mean, and $e_2(f)$ for its root mean square. We use $V_2$ for
the root mean square over independent vertices. When subscripts are
omitted the distances are to the **first** power.

**Matrix theorem.** Simultaneously for all such $f$ into Hadamard spaces,
$$
 V_2(f)\le\sqrt m\,e_2(f),\qquad
 V(f)\le\alpha_m e(f),\qquad
 \alpha_m=(1+1/m)(\sqrt m+4+10t_m),\quad
 t_m=\lceil 2\log_2 m\rceil+4.                      \tag{1}
$$
The coefficient of $\sqrt m$ tends to one uniformly in $n,Q$.
Swapping dimensions is allowed. Constant-factor moment extrapolation
in (1) would lose a new constant at each step of the graph recursion.

### Squared distances

For a fixed increment $C$, set $D(C)=\mathbb E_X d(f(X),f(X+C))^2$.
Apply the quadrilateral inequality in order around
$X,X+U,X+U+W,X+W$. The two diagonal expectations are equal since
$-U=U$. Thus
$$
 2D(U+W)\le 2D(U)+2D(W).
$$
Choose a uniform ordered basis $u_1,\ldots,u_m$ of $F^m$ and independent
unrestricted uniform $v_i\in F^n$. Conditional on the basis,
$\sum_i u_i v_i^t$ is uniform on $A$. Each $u_i$ is uniform nonzero by
linear change of basis. Averaging subadditivity gives
$V_2(f)^2\le m(1-Q^{-n})e_2(f)^2$.

### A scalar estimate and clipping

Let $P$ add $b c^t$ with both vectors unrestricted, so the step may
hold. This convolution contracts mean-zero real functions in $L_2(A)$
by $1/Q$. Indeed the characters
$$
 (-1)^{\operatorname{Tr}_{F/\mathbb F_2}\sum_{ij} H_{ij}X_{ij}}
$$
are an orthonormal basis by nondegeneracy of the finite-field trace
pairing. The eigenvalue at $H$ equals $\Pr[Hc=0]=Q^{-\operatorname{rank}H}$
by averaging over $b$. In particular, for a cut indicator $r$ the mean
squared change under $P$ is at least $1-1/Q$ times that for an independent
pair, by subtracting the constant mean. Squared and absolute changes
coincide for these indicators. Integrating their thresholds gives for
every real function $r$
$$
 \mathbb E_{X,Y}|r(X)-r(Y)|\le 2\,\mathbb E_{X,b,c}|r(X)-r(X+bc^t)|.
$$
This integration can equally be a finite sum over successive distinct
values of $r$.

Abbreviate $V=V(f)$ and $e=e(f)$. Choose a value $o$ of $f$ with
$\mathbb E r\le V$ for $r(X)=d(o,f(X))$. Clip $f$ to the ball of radius
$V$ about $o$, obtaining $g_0$. Its mean displacement is at most
$\mathbb E|r(X)-r(Y)|\le2e$ by the scalar estimate and the reverse
triangle inequality. Consequently
$$
 V(g_0)\ge V-4e,\qquad e(g_0)\le e,\qquad 0\le h_{g_0}\le2V.    \tag{2}
$$

### Cheap changes of coordinates that mix the steps

In dimension $s\in\{m,n\}$ choose $u$ uniform nonzero and $v$ uniform
among the linear forms with $1+v(u)\ne0$. Use the invertible map
$Lx=x+u v(x)$. Its action on nonzero vectors has uniform stationary
measure and transition kernel at least $(1-1/Q)\Pi$, where $\Pi$ refreshes
from the uniform law. To see this, fix $x\ne0$.

* If $y$ is not proportional to $x$, the $Q-1$ choices of $u$ along
  $y-x$ give conditional probability $1/Q$ each. The condition on
  $v(u)$ does not affect $v(x)$.
* For a nonzero $y$ on the line of $x$, the $Q-1$ choices of $u$ on
  that line give conditional probability $1/(Q-1)$ each. Additional
  choices can only help at $y=x$.

Subtracting the uniform component leaves $1/Q$ times a doubly stochastic
kernel. Thus the centered $L_2$ norm contracts by at least a factor of
two. Over $F_2$ the map is an involution, with the identity allowed.

Choose independent such $L,R$ in the two dimensions, and independent
unrestricted $b,c$ as for $P$. The affine bijection
$$
 \Phi(X)=LXR^t+bc^t
$$
acts by a permutation of $\Omega$ sending $(X,p,q)$ to
$(\Phi(X),Lp,Rq)$. Write $T$ for averaging these permutations on
functions, $(Th)(X,p,q)=\mathbb E_\Phi h(\Phi(X),Lp,Rq)$. Then
$$
 \|Th-\mathbb Eh\|_2\le \tfrac12\|h-\mathbb Eh\|_2.          \tag{3}
$$
Indeed, decompose a function orthogonally into its mean over $X$ at
each direction pair and a remainder with each such mean zero. Both
subspaces are invariant. On the first the operator is the tensor product
of the two direction kernels. Decomposing each factor into constants and
their orthogonal complement gives the bound off the joint constants. On
the second, the independent translation averages the function by $P$ on
each slice **before** evaluation at the linearly transformed arguments.
This costs at most $1/Q$ in norm, and an average of permutations is
nonexpansive in $L_2$.

For any map $g$ into any metric space we also have
$$
 \mathbb E_{X,\Phi} d(g(X),g(\Phi X))\le 5e(g).               \tag{4}
$$
For fixed $u,v$ the operation $X\mapsto LX$ permutes each coset of
$\{u w^t:w\in F^n\}$. Interpose a fresh uniform point in the same coset.
The starting point and its image are each uniform conditional on that
coset, independent of the fresh point. Averaging over $u$ bounds each
of the two distances by $e(g)$, since $w$ may be zero. The right
multiplication costs at most another $2e(g)$ by transposing. The final
translation costs at most $e(g)$. Each transformation starts at a
uniform point independent of its fresh randomness.

### Smoothing

Inductively set $g_{j+1}(X)=B_\Phi(g_j(\Phi X))$, using the very same
list and order at every vertex. Applying the coupling bound for $B$ at
both ends of an edge gives $h_{g_{j+1}}\le Th_{g_j}$ pointwise.
Consequently $e(g_j)\le e$ and $h_{g_t}\le T^t h_{g_0}$.
By (4) and comparison to a constant list, each smoothing round moves a
uniform vertex by at most $5e$ on average. Equations (2) and (3) now give
$$
 V(g_t)\ge V-(4+10t)e,\qquad
 e_2(g_t)\le\|T^t h_{g_0}\|_2\le e + 2^{1-t} V.
$$
In the second bound we centered the **initial** length profile, whose
standard deviation is at most $2V$. We never subtract the mean in a
pointwise comparison between two different profiles.

By Cauchy–Schwarz and the squared estimate for $g_t$,
$$
 V\le (4+10t)e+\sqrt m(e+2^{1-t}V).
$$
For $t=t_m$ we have $2^{1-t}\sqrt m\le1/(m+1)$, proving (1) also if
$V=0$. To see tightness of the leading term, place $X$ at the graph of
the linear map $X$ in the vector building, scaled so the distance
between $X,Y$ is $\sqrt{\operatorname{rank}(X-Y)}$
([Tomar, Theorem D](https://hexagonmath.org/pdf/2612.00227v6)).
Step lengths are one. For $n\ge2m$ the probability of rank less than $m$
is at most $(Q^m-1)Q^{-n}$ by a union bound over nonzero left null vectors.

Two features of this proof matter. The squared comparison uses a
parallelogram with random increments. It does not alone give a first
moment comparison with a square root. On the binary $m$-cube a single
coordinate cut has pair mean $1/2$ and step mean $1/m$ for single-bit
flips, at *every* positive power. The large neighbourhoods in (1)
allow cheap mixing of **directions and base points together**. Uniform
translation of a matrix from the whole space could cost $V$ per round.

## 2. An asymmetric recursion

A bundle of weight $w$ is $w$ parallel undirected edges. Count
multiplicity in degrees and total edge length $D_G(f)$. The symbol $Q$
will still be a power of two. It is a construction parameter, unrelated
to any later tensor field.

**Terminal theorem.** For each $b\ge1$ put $M=2^b$ and $k=\lceil b/a\rceil$.
There is a graph with $M$ labelled terminals, each incident to just one
$Q$-bundle, with the following properties for absolute constants $C,C_0$.

1. Its maximum degree is at most $C_0 Q$. Its vertices can be partitioned
   into $M$ clusters of at most $C\sqrt k$ vertices, one per terminal.
   Each cluster is connected using bundles of weight at least $Q$.
2. For **every** placement into a Hadamard space,
   $$
     V(f|_{\rm terminals})\le \frac{2}{QM}\, D_G(f).             \tag{5}
   $$

In particular it is connected. Each vertex has a path to a terminal,
and placing two components at different real values contradicts (5).

**Base.** For $k\le64$, factor the labels into $k$ coordinates of
sizes $Q_i$ that are powers of two at most $Q$. Use one interior vertex
per label, joined to its terminal by a $Q$-bundle. On each coordinate
line put a clique with multiplicity $Q/Q_i$. Each interior degree is at
most $65Q$. Refresh coordinates of a uniform label in order. The triangle
inequality bounds the pair mean on interior vertices by the sum over
coordinates of the corresponding refresh means. Each unordered pair on
a line contributes $2/(M Q_i)$ at that coordinate, precisely the charge
on the right of (5). Moving both endpoints to the interiors uses the
terminal bundles.

**Splitting the label.** Suppose $k>64$. Take
$$
 m=\lceil k^{1/3}\rceil,\qquad n=\lceil(k-m)/m\rceil.
$$
The $M$ labels are pairs $(x,u)$ with $x$ a $(b-am)$-bit word and
$u\in F^m$, **including zero**. Write $\pi:A\to\mathbb F_2^{b-am}$ for
projection in a binary basis of $F$, dropping fewer than $am$ bits, all
from the last column. This is possible since
$n=\lceil(b-am)/(am)\rceil$. For each $u\ne0$ the subspace
$$
 W_u=\{\pi(uv^t):v\in F^n\}
$$
has binary dimension $b_u$ in $[a(n-1),an]$, since the first $n-1$
columns survive untouched. A uniform $v$ gives a uniform point of
$W_u$.

For an arbitrary placement $y$ of the labels define
$$
 L=\mathbb E_{x,u,z}\,d(y(x,u),y(x,z)),\qquad
 H=\mathbb E_{x,\,u\ne0,\,v}\, d(y(x,u),y(x+\pi(uv^t),u)).
$$
Here $z$ is a uniform independent label in $F^m$ and $v$ is unrestricted.
Put $c_j=(1-Q^{-j})^{-1}$. Then
$$
 V(y)\le \alpha_m c_n H+(2+2\alpha_m c_m)L.                    \tag{6}
$$
Indeed, move both endpoint labels to a common independent anchor $z$,
at average expense $2L$. For each fixed $z$ use (1) on the lift
$X\mapsto y(\pi X,z)$, which has precisely the pair law at that anchor.
On its rank-one step move both second coordinates to the actual
direction $u\ne0$. Averaged over $z$, each change costs at most $c_m L$
because the base point at either end is uniform even conditional on the
directions. The remaining step contributes $c_n H$ because adding zero
has length zero. This proves (6). In particular the two endpoint
changes do **not** multiply the term $H$.

**One copy of the labels.** Install new vertices $y(x,u)$. At fixed
$x$ install four copies of the graph for $am$ bits on the $u$ labels.
For each $u\ne0$ install a copy of the graph for $b_u$ bits on each
coset of $W_u$ at that $u$. For every installation identify its
terminals with the indicated $y$ vertices, using fresh interiors. Write
$D_L,D_H$ for the respective total edge lengths. From (5) at the
smaller sizes,
$$
 L\le\frac{2D_L}{4QM},\qquad H\le\frac{2c_m D_H}{QM}.
$$
The extra factor $c_m$ accounts for omitting the zero direction in
the number of labels carrying the latter graphs. Define
$$
 R=\left\lceil(\alpha_m+1)c_m c_n\right\rceil.
$$
Thus $\alpha_m c_m c_n\le R$ and $(2+2\alpha_m c_m)/4\le R$.
Equation (6) gives $V(y)\le 2R(D_H+D_L)/(QM)$.

**Sharing a terminal across copies.** Take $R$ disjoint such copies.
For each label use a tree with these $R$ representatives as its leaves
and attach the actual terminal to its root by a stalk. All tree edges
including the stalk are $Q$-bundles, and every branching has two
children. Compare the two true terminals of a pair by first moving
both to their representatives in the *same* uniform copy. On averaging
over the two labels and the copy, each tree edge is used at most
$2/M$ times in expectation. This costs at most $2D_{\rm trees}/(QM)$.
The mean of the $R$ representative pair costs contributes at most
$2\sum_r(D_{H,r}+D_{L,r})/(QM)$. This is (5). The degree at a
representative is at most $6Q$, and the degree at other new vertices
is at most $3Q$. The bound $C_0=65$ works throughout.

**Size.** Assign each child cluster to the label of its terminal,
together with the vertices of the connecting tree at that label.
These clusters have the stated connectivity. An upper bound $S_k$
on the size of any one cluster can be taken to satisfy
$$
 S_k=R(\max(S_n,S_{n-1})+4S_m+3),\qquad S_j=2\quad(1\le j\le64). \tag{7}
$$
For a bound independent of $Q$ one may replace $c_m,c_n$ in $R$ by
their values at $Q=2$. Indeed $\lceil b_u/a\rceil\in\{n-1,n\}$,
and the connecting tree uses at most $R+1$ additional vertices per
label. Missing graphs at $u=0$ only reduce the count.

For clarity, (7) gives $S_k=O(\sqrt k)$ with **no** iterated logarithmic
factor. Divide by $\sqrt k$, bounding all child quotients $S_j/\sqrt j$
and one by their maximum. Its multiplier is at most
$$
 \frac{R}{\sqrt k}(\sqrt n+4\sqrt m+3)
 \le 1+C_1 k^{-1/6}\log k.                                    \tag{8}
$$
Indeed $mn\le k$, $m=O(k^{1/3})$, and
$R=\sqrt m+O(\log m)$ uniformly. Above an absolute threshold all
children are at most $k^{3/4}$. Follow a chain realizing the successive
maxima. The product of (8) on this chain is bounded, since for large
$k$, $k^{-1/6}\log k\le C_2/\log k$ and the reciprocal logarithms
decrease at least geometrically when going *up* the chain. The
finitely many remaining indices have uniformly bounded quotients by
(7). This proves the terminal theorem.

The size argument explains the asymmetry. An extra fixed loss on the
large subproblem of width $n$ would compound. The small one of width
$m$ can afford four repetitions. The estimate $m/\sqrt k=O(k^{-1/6})$
makes their total relative cost summable.

## 3. Passing to all vertices

**All-vertex lemma.** For every $Q=2^a$ and $s\ge2$ there is an
undirected multigraph $B$ on exactly $s$ vertices with maximum degree at
most $C_3Q$ such that
$$
 V(f)\le\frac{C_4\sqrt{1+\log_Q s}}{Qs}D_B(f)                   \tag{9}
$$
for every Hadamard placement. Here and below the $C_i$ are absolute.

Choose $C\ge2$ in the cluster bound, uniformly in $Q$. Take the
largest $b\ge1$ with
$2^b\lceil C\sqrt{\lceil b/a\rceil}\rceil\le s$. If none exists,
$s$ is bounded by an absolute constant, so use a path with $Q$-bundles
and enlarge the constant. Otherwise write $M=2^b$, $k=\lceil b/a\rceil$.
Pad each cluster by a path at its terminal, using $Q$-bundles, so the
cluster sizes are either $\lfloor s/M\rfloor$ or $\lceil s/M\rceil$.
They are at most $C_5\sqrt k$ by maximality of $b$. A uniform vertex
chooses each representative terminal with probability at most $2/M$.
Move a vertex to its representative by a simple path inside the cluster.
Its expected cost is at most $2 D_B(f)/(QM)$ because each bundle on
these paths belongs to a single cluster. For two independent
representatives their distance has expectation at most four times the
uniform terminal pair mean. Adding the two motions and (5) gives a
bound $12D_B(f)/(QM)$, proving (9).

For $Q=2$ remove loops, turn parallel edges into simple edges and
regularize or add a scalar expander if desired. Each such operation
costs at most an absolute factor provided the final degree stays
bounded. The [degree and moment theorem](degree.md) gives the details
uniformly in the degree. The [circuit application](README.md) uses
(5) directly and needs no scalar expander.
