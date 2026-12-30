# The optimal degree and moment dependence

Let $n>d\ge3$ with $nd$ even, $1\le p<\infty$, and let $G$ be a
simple $d$-regular graph on $n$ vertices. Write
$$
 \Gamma_p(G,X)=\sup_f\frac{(\mathbb E_{x,y}d_X(f_x,f_y)^p)^{1/p}}
 {(\mathbb E_{x\sim y}d_X(f_x,f_y)^p)^{1/p}},\qquad
 k=\frac{\log n}{\log d},\qquad
 A_p=\sqrt k+\frac{\min(p,\log n)}{\log d}.
$$
Use uniform independent vertices in the numerator and a uniform directed
edge in the denominator. Omit constant maps and use infinity for
disconnected graphs with nontrivial target. In the usual convention for
the squared Poincaré constant, $\gamma(G,X)=\Gamma_2(G,X)^2$.
Logarithms in this file are natural except where indicated.

**Theorem.** There are absolute constants $c,C>0$ such that

* for every admissible $(n,d)$ there is a single simple $d$-regular graph
  $G$ with $\Gamma_p(G,X)\le C A_p$ for **all** $p$ and all geodesic
  CAT(0) spaces $X$. It also satisfies $\Gamma_2(G,\mathbb R)\le C$.
* There is one separable Hadamard space $Y$ such that for every such
  graph, including every other choice of $G$, and every $p$,
  $\Gamma_p(G,Y)\ge c A_p$.

In particular the least possible worst squared Poincaré constant is
of order $\log n/\log d$. The first part gives a positive answer to
the general existence question in [Tomar, Question 8.1, v2](https://hexagonmath.org/pdf/2612.08893v2),
which asks for bounded-degree expanders with $\gamma_{\rm Had}=O(\log n)$.
The order for the specific symmetric-group generators in the first
part of that question is left open. The same applies to Questions
8.2 and 8.3. Here we can choose the graph.

The upper bound is independent of the recent lower-bound manuscripts.
The lower bound uses [Wang–Wu, Theorem 1.1](https://hexagonmath.org/pdf/2612.02768v1)
and [HC, Corollary 5.2](README.md#sources). For $p=2$ the lower order
already follows from Wang–Wu alone.

## 1. Upper bound for multigraphs

Use symmetric integer adjacency and allow holding arcs on the diagonal.
A regular graph of degree $D$ defines the stochastic kernel obtained
by dividing by $D$. Norms on vertices are normalized to probability.
For a placement $f$ write $V_p(f)$ for the numerator defining $\Gamma_p$
and $E_p(f)$ for the denominator. Multiplying a comparison of $p$-th
moments by an absolute factor $C_0\ge1$ costs at most $C_0$ on taking
$p$-th roots. We will use this observation throughout.

We first construct graphs on $s\ge2$ vertices of degrees comparable
to $Q$, a power of two, with
$$
 \Gamma_p\le C_1\left(\sqrt{1+\log_Q s}
                +\frac{\min(p,\log s)}{\log Q}\right),\qquad
 \Gamma_2(\cdot,\mathbb R)\le C_1.                              \tag{10}
$$
Take the graph of the [all-vertex lemma](geometry.md#3-passing-to-all-vertices).
Pad by holding arcs to degree $C_2 Q$ with $C_2$ an absolute integer.
Add a scalar expander layer of degree comparable to $Q$ as follows.

**Scalar layer.** There exists a fixed integer $D_0$ and for every $s$
a symmetric regular walk of degree $D_0$ with centered $L_2$ norm at
most some fixed $\lambda<1$. Here are details for existence. Sample
20 independent uniform permutations of $s$ points. For a set of size
$j\le s/2$, the probability that at least $18j$ of the $20j$ images
fall in the set is at most
$\binom{20j}{2j}(j/s)^{18j}$. This uses sampling without replacement
within each permutation. Multiplying by the number of sets bounds the
failure probability at size $j$ by
$[e(10e)^2(j/s)^{17}]^j$. The sum over all $j$ is less than one.
Symmetrize by adding the inverse permutations and add 40 holding arcs
per vertex. This gives $D_0=80$, nonnegative spectrum and a fixed
positive directed boundary fraction on sets of measure at most half.
The upper spectral gap is bounded below by Cheeger's inequality. For
the latter step, if $h$ is the boundary fraction, integrate cuts of
$g^2$ for nonnegative $g$ supported on at most half the vertices.
Then $2h\mathbb E g^2\le\mathbb E_{\rm step}|g(x)^2-g(y)^2|$.
Cauchy–Schwarz and stationarity give
$\mathbb E_{\rm step}|g(x)-g(y)|^2\ge h^2\mathbb E g^2$.
Apply this to both parts about a median. Their squared step changes
sum to at most the original squared step change. This implies the
claim by the Rayleigh quotient.

Take the power $\ell=\max(1,\lfloor\log_{D_0} Q\rfloor)$. Repeat this
multigraph $\max(1,\lfloor Q/D_0^\ell\rfloor)$ times. Its degree is
between $Q/2$ and $D_0 Q$. The resulting kernel $P$ has centered
$L_2$ norm $\rho\le\lambda^\ell\le Q^{-c_0}$ for some absolute $c_0>0$.
Let $B$ be the union of this layer and the padded graph. Its degree
is between $Q$ and $A Q$ for a fixed integer $A$. It has bounded scalar
$\Gamma_2$ by the layer's positive fraction of the total degree.
By (9) it satisfies $V_1(f)\le C_3\sqrt{1+\log_Q s}\,E_1(f)$ for
every CAT(0) placement.

**Higher moments.** Choose an image point $o$ for which
$r_x=d(f_x,o)$ has mean at most $V_1(f)$. We record the scalar estimate
$$
 \|r-\bar r\|_p\le C_4\left(1+\frac{\min(p,\log s)}{\log Q}\right)
           \|r_x-r_y\|_{L_p(x,y\ {\rm step\ of}\ P)}.           \tag{11}
$$
For $1\le p\le2$, the boundary fraction is bounded below by an absolute
constant by testing the spectral gap on indicators. Apply the cut
argument above to $g^p$ for each one-sided part $g$ about a median.
Use $|u^p-v^p|\le p |u-v|(u^{p-1}+v^{p-1})$ for nonnegative arguments
and Hölder's inequality to obtain $\|g\|_p\le(p/h)\|\Delta g\|_p$
(with $p=1$ directly by coarea). Passing from the median to the mean
costs at most a factor two.

For $p\ge2$ the centered operator $P^t-\Pi$, where $\Pi$ averages
over vertices, has $L_2$ norm at most $\rho^t$ and $L_\infty$ norm at
most $\min(2,\sqrt s\,\rho^t)$. By interpolation its $L_p$ norm is at
most $1/2$ for some positive integer
$t\le C_5(1+\min(p,\log s)/\log Q)$. Indeed, use either
$2\rho^{2t/p}$ or $\sqrt s\,\rho^t$. Apply this to $r-\bar r$.
Stationarity, Jensen and telescoping now give
$$
 \|r-\bar r\|_p\le 2\|r-P^t r\|_p\le 2t\|\Delta r\|_{L_p(P)}.
$$
This proves (11). Finally $V_p(f)\le2\|r\|_p$ by the triangle
inequality. Bound the mean using $E_1(f)\le E_p(f)$ and the centered
term using (11), the reverse triangle inequality and the bounded
relative degree of the two layers. This proves (10) for $B$.

## 2. Simple graphs of prescribed order and degree

Only the multigraph case at fixed degree is needed for the wire
application. We include the reduction to simple graphs to specify the
quantifiers in the extremal statement.

We use a fact about a cycle on $r$ points containing all offsets
$\pm1,\ldots,\pm h$ with $1\le h<r/2$ and $r/h$ bounded. The
$p$-mean over independent points is bounded by an absolute constant
(depending only on that bound) times the $p$-mean over those offsets,
for every metric target and every $p\ge1$. Indeed sample a uniform
start and a uniform nonnegative offset $j<r$. Write $j$ as a sum of
$t=\lceil r/h\rceil$ integers differing by at most one in a fixed
order. Each summand is at most $h$, and each nonzero value has
probability at most $2t/r$ in any position. The start of each step
is uniform conditional on $j$. Use Minkowski for the $t$ steps, with
zero summands contributing zero.

**Large degrees.** Take $d\ge 4000A$, increasing $A$ to an absolute
integer at least one as necessary. Let $Q$ be the largest power of two
at most $d/(1000A)$, so $Q\asymp d$, $\log Q\asymp\log d$. If $n<8d$,
use the circulant graph with offsets $\pm1$ through
$\pm\lfloor d/2\rfloor$, including also the antipodal matching for odd
$d$. The cycle fact applies with $h=\lfloor d/2\rfloor$.
Otherwise take $s=\lfloor n/(4d)\rfloor$ and split $n$ into $s$ cluster
sizes $r_i$ between $4d$ and $8d$, all even if $d$ is odd. For example,
put all excess, which is then even, in the first cluster. Start each
cluster with that same $d$-regular circulant on $r_i$ vertices.

Use $B$ from (10) on the $s$ clusters. Ignore its loops. In each
cluster let $u=\lfloor d/32\rfloor$ and take two intervals of length
$u$ starting at $0$ and $\lfloor d/3\rfloor$. They span all edges
of a $K_{u,u}$, disjoint from offsets up to $\lfloor d/8\rfloor$.
It has $u$ edge-disjoint perfect matchings by cyclic shifts. Assign
a different matching to each incident nonloop edge of $B$, counting
multiplicity. This is possible since the degree is at most $d/1000$.
For an edge $ij$, delete the assigned matchings in both clusters and
join their exposed sets of $2u$ vertices by a perfect matching. Use
different cyclic shifts for parallel edges of $B$. The result is simple,
exactly $d$-regular and still contains all the short offsets. Every
nonloop edge of $B$ is represented by $\asymp d$ distinct cross edges.

**Bounded degrees.** For the remaining $3\le d<4000A$ take $Q=2$,
and fix one even integer $R$ larger than $10(4000A+2A+1)$.
For $n<2R$ use the full circulant as before, with an absolute bound
on the ratio $n/\lfloor d/2\rfloor$. For larger $n$ take
$s=\lfloor n/R\rfloor$ and cluster sizes between $R$ and $2R$ as above.
Preserve the cycle and expose one disjoint internal edge per nonloop
incidence at each cluster. For odd $d$, take them from the antipodal
matching. For even $d\ge4$, the offset-two edges form cycles with a
matching of size at least $r_i/3$ in total. Replace the two exposed
edges of each macro edge by two cross edges. Simplicity and regularity
follow since the exposed endpoints in each cluster are disjoint.
The same comparisons hold with larger absolute constants, since all
cluster sizes and degrees in this case are bounded.

**Transfer estimate.** In both constructions write $G$ for the resulting
simple graph, $D$ for the degree of $B$. We have $D\asymp d$,
$r_i\asymp d$, and $\log Q\asymp\log d$ with absolute constants.
For a placement of $G$ write $U_i^p$ for the mean $p$-th power of the
distance within cluster $i$, and $E=E_p(f)$ on $G$. The cycle fact on
the preserved offsets and uniform sampling of the clusters give
$$
  \frac{1}{s}\sum_i U_i^p \le C_6^p E^p.                        \tag{12}
$$
Here the short offsets are a positive fraction of $d$, and the sizes
are comparable. Choose independent uniform representatives $Z_i$ from
the clusters. For any nonloop edge $e=ij$ of $B$, compare $Z_i,Z_j$
via a uniform cross edge of its matching. Each endpoint of this edge
has density bounded by an absolute constant with respect to the
uniform law in its cluster. Thus the expected $p$-th power of this
comparison is at most $C_7^p$ times $U_i^p+U_j^p$ plus $C_7^p$ times
the matching mean of the $p$-th powers. On averaging over the $sD$
directed arcs, the first two terms are controlled by (12). The last
one is controlled by $C_8^p E^p$ since the disjoint matchings have
sizes $\gtrsim d$ and $sDd\asymp nd$. Loops contribute zero to the
representative step. Apply (10) for each choice of representatives and
take expectation. Independent vertices in different clusters now have
the required law up to bounded density, and pairs in the same cluster
are covered by (12). This proves the claimed bound since $s\le n$.
Using just the scalar estimate of (10) gives uniform scalar expansion
also for the simple graphs.

## 3. A simultaneous edge and demand witness

A class of Hadamard spaces has **ports** if there is a sequence of
regular multigraphs of unbounded order and bounded degree with uniformly
bounded squared Poincaré constants throughout the class. Wang–Wu's
Theorem 1.1 implies that the class of all Hadamard spaces has no ports.

We give the argument for an arbitrary class without ports that is
closed under positive rescaling and finite Euclidean products. For the
application to all Hadamard spaces these closure properties are
immediate. The external entropy comparison used below is [HC, Corollary
5.2](README.md#sources). The minimax argument combines the edge
constraints of HC Lemma 7.3 with the demand trimming of [MM, Lemma
4.1](README.md#sources).

Consider a connected graph of maximum degree $\Delta\ge2$ with $M\ge2$
distinguished vertices. Let $\mu$ pick an independent uniform ordered pair
of them. Put $k_0=\log M/\log(2\Delta)$. When $k_0$ exceeds an absolute
constant, there is a placement in the class with **each** edge of length
at most one and **at least half** the ordered distinguished pairs at
distance at least $c_1\sqrt{k_0}$.

Take the closure $K$ of the squared distance tables of placements with
all edge lengths at most one. It is compact by connectivity and convex
by the rescaling and product assumptions. Let $\alpha$ vary over laws
on oriented edges, and $\nu$ over pair laws dominated by $2\mu$.
For each such choice,
$$
 H_\nu(Y\mid X)\ge \log(M^2/2)-\log M=\log(M/2).
$$
HC gives the implication
$$
 \left(\forall f,\ \mathbb E_\nu d_f^2
       \le\beta\,\mathbb E_\alpha d_f^2\right)
 \ \Longrightarrow\
 H_\nu(Y\mid X)\le C_9(1+\beta)\log(2\Delta).
$$
Choose $\beta=c_2 k_0$ with $c_2$ small and $k_0$ sufficiently large.
The implication's premise must fail for every $(\nu,\alpha)$.
Scale a violating placement to have maximum edge length one. Thus
the maximum over $D\in K$ of
$\mathbb E_\nu D-\beta\mathbb E_\alpha D$ is positive. This maximum
is continuous in $(\nu,\alpha)$ on a compact convex set, so its
minimum is positive too. Bilinear minimax gives a single table with
strictly positive minimum. By the strict margin, an actual placement
suffices even if we used closure. Normalize its maximum edge length to
one. Testing $\alpha$ on a longest edge gives $\mathbb E_\nu D>\beta$
for every allowed $\nu$. If at least half the pairs had squared
distance below $\beta$, conditioning $\mu$ on them would contradict
this. This proves the witness assertion.

## 4. Lower bounds for all moments

Apply the last assertion to all vertices, with $\Delta=d$. It yields
$\Gamma_p\gtrsim\sqrt k$ simultaneously for every $p\ge1$. For bounded
$k$ use a regular simplex in a Hilbert space. For the additional term
in $A_p$ a real-valued function suffices. Write $w=\min(p,\log n)$.
If $w/\log d$ is bounded we are done. Otherwise take the positive
integer $r=\lfloor w/(4\log d)\rfloor$ and a set $S$ of
$\lfloor n/(4d^r)\rfloor$ vertices. The union of radius $r$ balls
around them has size at most $2d^r|S|\le n/2$. The distance to $S$
is one-Lipschitz on edges, and it changes by at least $r$ on a
fraction $\ge 1/(16d^r)$ of ordered pairs. The $p$-th root of this
fraction is bounded below by an absolute constant since $r\log d\le p/4$.
Taking the larger of the two bounds proves the claim.

There are only countably many finite graphs to consider. The closed
convex hull of a finite configuration in a Hadamard space is separable,
as is seen by iterating rational geodesic interpolation and taking the
closure. Take the pointed $\ell_2$ product of these hulls, a line and
the Hilbert space for the simplices. It is separable and Hadamard by
coordinatewise interpolation and summing the squared midpoint
inequalities. Each configuration embeds by fixing other coordinates.
This gives the single target $Y$ in the theorem.
