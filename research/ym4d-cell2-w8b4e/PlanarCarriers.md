# Planar unit transports of length almost \(b^{4/3}\)

30 December 2026 · w-8b4e · Cell 2 · Paper lemma for review

Use [EndpointBridges.md](EndpointBridges.md) including the notation
\(\prec\). Work on a homogeneous periodic Wilson four-torus with
even sides, each at least \(b^{5/3}\), as \(b\to\infty\).
A gate below is a test at one configuration, with complement
of probability at most \(C_q b^{-q}\) at any desired fixed
\(q\). The test and the polynomial can depend on this power
and on any prescribed small losses, but the exact transport
is independent of them.

**Lemma.** For \(0<\kappa<1/12\) put \(a=4/3-\kappa\). From
one site to another \(n\) steps away along \(i\), for
\(1\le n\le b^a\), there is a unit quaternion transport \(C_n\)
using only links in a specified \(i,j\) plane. Its support stays
in the closed axial interval and a transverse strip of width
\(O(n+1)\). It transforms by the gauge changes at the two
sites. It has the signs of the direct path under any flat
center change. It can be reflected along with its support.
It admits a polynomial approximation with value error
\(O(b^{-P})\) for any prescribed \(P\) and
\[
                    {\cal N}_{b/l}^2\le C_l b^{-1+\zeta}          \tag{1}
\]
on the gate, for every fixed rescaling \(l\ge1\) and every
chosen \(\zeta>0\), for sufficiently large \(b\). All these
tests use links in the stated support only. We also have
\[
                    |C_n - V_{i;j}^{[n]}|\prec b^{-c_\kappa}      \tag{2}
\]
for some \(c_\kappa>0\), where \(V\) is the elementary row rule
of EndpointBridges. The width of that row is
\(r=2^{\lfloor(\log_2 b)/3\rfloor}\). In (2) use fixed positive
axes for the row prescription, or reflect consistently.

The powers in this note will also apply with finitely many
constant factors on the lengths by slightly reducing \(\kappa\).
Only the final rule \(C_n\) needs the planar support in the
statement. Intermediate estimates use all four dimensions.

## 1. Two normal directions with square frames

Use an \(i,j\) plane and two normals \(k,t\). At each of any
two designated sites of the plane choose the same translated
square prescription of side \(s=2^{\lfloor(\log_2 b)/2\rfloor}\).
We can also use different orientations of the squares. Both
squares lie in the plane. Use the unit column \(x\) of a single
bottom square in VerticalChannels §1, with the corner chosen
at the designated site. Its elementary links \(U\) in either
normal direction are the phases of the column overlaps, with
the actual link diagonals between the two layers. Use the
physical corner link at a zero. The two squares may overlap
or even be equal.

Let \(f\) be a covariant quaternion between the two sites,
of modulus at most one and supported in the plane within
a polynomial size region. Suppose it admits gated polynomial
approximations in the plane as above, now with
\[
                    {\cal N}_{b/l}^2\le C_l b^\zeta g,\qquad
                    g=b^{-\gamma},\qquad 0<\gamma\le1.           \tag{3}
\]
Use \(\tau_\nu f=U_{1,\nu} f'\bar U_{2,\nu}\) for the translation
with these two connections in direction \(\nu=k,t\). Then for
integer \(1\le h\le b^a\) we have
\[
          |f-\tau_\nu^h f|\prec
                      \sqrt{g}+\sqrt{h\sqrt{g}/b}.                \tag{4}
\]
This also applies for any larger fixed polynomial range of
\(h\) staying inside one period in both directions, provided
the indicated regions can be used without wrapping. We only
need the displayed range.

To prove (4), take the exact mean
\(\Phi_p=p^{-1}\sum_{u=0}^{p-1}\tau_k^u f\) in a single
\(t\)-normal slice. We claim, for \(1\le p\le b\sqrt g\),
\[
           |\Phi_p-\tau_t^h\Phi_p|\prec
                      \sqrt{h(g/p+p/b^2)} .                      \tag{5}
\]
Here are the Taylor estimates justifying the claim. Use
the two outside column projections in EndpointBridges §1.
The matrix for the \(u\)th term is the product up the
first column of elementary factors
\({\rm un}(P_x D P_x')\), one join \(x_1 f x_2^*\) at height
\(u\), and the adjoints of the second column's factors back
to 0. At \(u=0\) it is just the join. All gates internal
to the slice impose the polynomial bounds and value
approximations of the translated \(f\)'s, of the columns
and of the elementary factors, including good comparisons
in direction \(k\). Only at the two outer ends do we need
good \(t\)-comparisons on a pair of gated slices.

On the single-slice gate the elementary factors have
[MatchedProducts.md](MatchedProducts.md) (1) with
\[
          \theta\le b^{-1/2+\xi},\qquad
                         G\le b^{-2+4\xi}                         \tag{6}
\]
for arbitrarily small \(\xi>0\). Indeed use the bottom
case of NestedFlux §2 with \(s^2\asymp b\): the fixed-end
two-dimensional raw path norm is \(O_l(\sqrt{(1+\log b)/b})\),
the normal comparisons have that scale up to small powers
by OffsetBoxes (4), and the diagonal cost is \(O_l(1/(s\sqrt b))\).
Two raw variations or the matching gain on the projector
variation give (6). The raw paths have length \(O(s)\) so
the accuracy gate follows from Rectangle (1) with any fixed
moments. This verification uses just the bottom estimates,
without requiring a larger square of side \(s^2\) or any
slack between \(s^2\) and \(b\). For example in MatchedProducts
take both parameters \(m,B\) equal to \(b^{1-2\xi}\).

The join has nonconstant squared cost \(O_l(b^{4\xi}g)\)
by (3), taking its loss small. There is exactly one join
in each word. In the label bound MatchedProducts (4)–(5)
give a horizontal label this larger weight: a singleton
uses the join norm, a run of length \(l'\ge2\) containing
it costs \(C_l^{l'} b^{4\xi}g (b^{-1+2\xi})^{l'-1}\).
In particular for a run starting with a vertical factor
and containing the join it would be incorrect to charge
just the old vertical weight. Assign such a first run
to the **join label**, using a nonconstant variable of
the join. Summing over its possible starts and lengths
costs at most \(C_l b^{4\xi}g\), by the geometric decay
and at most \(l'\) starts per length. Single vertical
endpoint terms directed toward the join are assigned
as in MatchedProducts. All other first runs use their
old bounds. The full collection cost stays bounded
since \(p\le b,\ g\to0\), choosing \(\xi\) sufficiently
small. This includes the estimate without the outside
matches.

Use a label per exact join height, including its full plane
of allowed inputs, and a label per elementary vertical
step and column, containing its diagonal and both adjacent
squares. Each variable belongs to a bounded number of
labels and to a bounded number of word factors. The squared
probabilities of the join labels sum to \(1/p\), and the
vertical sum is at most \(2p\). Thus (5) of MatchedProducts
bounds the squared Taylor cost after compression by
\(C_l b^{4\xi}(g/p+p/b^2)\) under good outside comparisons.
Use (2) of EndpointBridges, paying also \(O(\theta^4)\)
in the squared cost, and then ThermalTilt (2) with any
fixed moments. The outside links are within \(O(\theta)\)
of the physical ones except on negligible events. This proves
(5). The same proof works after exchanging the two normals.
All approximations can have arbitrarily high inverse-power
accuracy on the gates, since the number of multiplied factors
is polynomial, the undifferentiated norms are at most one
up to these errors and all displayed rescalings are fixed.

For clarity, we give the passage from (5) to (4) also for
the exceptional probabilities. Let \(A\ge4\) be fixed and set
\[
             p(h)=\max(1,\lfloor\min(h,b\sqrt g)/A\rfloor).
\]
The right hand scale of (5) at \(p(h)\) is at most a constant
depending on \(A\) times
\(S(h)=\sqrt g+\sqrt{h\sqrt g/b}\). Impose (5) with any
chosen small power loss simultaneously in both directions,
at all needed heights and all translates in a polynomial
box around the initial position. This costs an arbitrarily
small inverse-power error probability by a union bound.
Use the triangle inequality between \(f,\Phi_{p(h)}\), their
translates, and the two translated endpoints. A displacement
at length \(h\) is bounded by the error in (5) plus twice
the maximum of displacements at lengths \(u<p(h)\) in
the other normal, at the starting and ending planes.
Unitarity gives this deterministic argument also with
two different connections. The shift of base point at
each descent is at most the current length, with total
at most \(2h\), so the box just mentioned suffices. Since
each positive descendant has length at most \(h/A\), the
total factor is \(O(1+h^{\log_A 2})\) on the nondecreasing
scale \(S(h)\). Choose \(A\) large for any desired loss.
This proves (4) without paying a moment factor for every
edge of a recursion tree. No commutation of \(k,t\) is used.

## 2. Spreading a long row string sideways

We first compare a row to the square of side \(s\) of §1,
at a common corner with the row direction in the square.
For a string in direction \(i\), with \(j\) its row and
\(j,k\) the square plane, we have
\[
           |V_{i;j}^{[n]}-U_{i;jk}^{[n]}|
                   \prec b^{-1/4}+\sqrt n\, b^{-2/3}.              \tag{7}
\]
Use EndpointBridges (7) from the row to the square of
side \(r\), then from there to side \(s\). In the latter
comparison \(\sigma\le b^{-1/4}\), the column variation
scale is \(b^{-1/2}\), and the squared path load is
at most \(C/r\). Hence the three costs inside the parentheses
in that estimate are bounded by \(C b^{-2/3}\) up to
arbitrarily small losses. This refines the second bound
of (1) there at this particular width.

Fix \(\epsilon=\kappa/16\) and let \(W=\lfloor b^{1-\epsilon}\rfloor\).
For each integer displacement \(0\le z<W\) along \(j\), write
\(V_z^{[n]}\) for the parallel string starting at the shifted
site. At both ends of the original string use a planar unit
connection \(A_z\) to the shifted site. Take the normalized
fixed-end fan of VerticalChannels §1 with axis \(j\) and
transverse direction \(i\), with the straight fallback
also for lengths below four. For \(z=0\) take 1. Denoting
the ends by 0 and \(n\),
\[
 \left|V_0^{[n]}- A_z(0)V_z^{[n]}\overline{A_z(n)}\right|
                     \prec b^{-\epsilon/2} ,
                     \qquad 1\le n\le b^a.                        \tag{8}
\]
To prove this, first use an auxiliary \(A_z^\perp\) with
transverse direction \(k\) in the \(j,k\) plane. It has
squared Taylor cost \(b^{-1}\) up to small powers, by
the load bound and polynomial normalization of VerticalChannels
§§1,3. Applying (4) with this \(f\), the two translated
squares in \(j,k\), and the normals \(i,t\), costs at most
\(b^{-1/2}+\sqrt n\,b^{-3/4}\) in the notation \(\prec\).
Restore the rows by (7) at both ends. Finally \(A_z\) and
\(A_z^\perp\) are both within scale \(b^{-\epsilon/2}\)
of the straight \(j\)-transport by Rectangle (1), sorting
coordinate runs as in EndpointBridges §3. This proves (8).
In particular the auxiliary caps, needed to compare in
direction \(i\), disappear from the actual planar rule.

Take \(D=\lfloor W/r\rfloor\) shifts \(z=0,r,\ldots,(D-1)r\)
and the quaternion of modulus at most one
\[
                  f_n=\frac1D\sum_z
                       A_z(0)V_z^{[n]}\overline{A_z(n)} .
\]
It uses the \(i,j\) plane and differs from \(V_0^{[n]}\)
at the scale in (8). It satisfies (3) with
\[
                       g=b^{a-2+\epsilon}.                        \tag{9}
\]
Indeed the squared nonconstant cost, allowing arbitrarily
small powers, is at most
\[
          C\left(b^{-1}+\frac{b^{-2/3}+n b^{-4/3}}{D}\right)
                                                    \le C' g .
\]
The terms containing either cap's nonconstant increment
use the triangle inequality over all shifts with the cap's
norm \(b^{-1/2}\) up to small powers. The other factors'
full norms are bounded at fixed rescalings by EndpointBridges
(9) and \(n\le b^a\). For terms with both caps held constant,
the nonconstant row polynomials have disjoint link sets
across shifts, so the **squared** cost is divided by \(D\).
Here \(D\asymp b^{2/3-\epsilon}\). Even on overlapping
cap and row supports the multiplication uses only a fixed
number of Taylor factors after estimating a row string
as a whole. There is no independence assumption on the
values of the different rows.

## 3. Rectangles made from the row rules

For any coordinate plane, take the two elementary row rules
there, using the other coordinate of the plane as the row.
For any \(1\le n,h\le b^a\), let \(W_{n,h}^V\) be their
rectangle holonomy. Then uniformly
\[
                           |W_{n,h}^V-1|\prec b^{-\epsilon/2}.    \tag{10}
\]
To see this for a rectangle in \(i,k\), start with \(f_n\)
in \(i,j\) and apply (4) with (9) and normals \(k,t\),
taking the square endpoints in \(i,j\). Its squared scale
is at most
\[
                C\big(b^{a-2+\epsilon}
                          + b^{3a/2-2+\epsilon/2}\big),
\]
which decays faster than \(b^{-\epsilon}\).
Replace \(f_n\) by \(V_{i;j}^{[n]}\) at each height by (8).
Replace this row by \(V_{i;k}^{[n]}\) by the first part of
EndpointBridges (1). Replace the two square connections
in direction \(k\) by \(V_{k;i}^{[h]}\) using (7).
The last two costs have scale at most \(C b^{-\kappa/2}\).
This proves (10) by multiplication with unit quaternions.
Signs of path traversal can be changed by taking adjoints
and choosing a different initial vertex. Keep the row
prescription on the whole positive grid fixed when doing
so. No negative step changes the location of the row
of its corresponding positive edge.

## 4. A planar rule on coarse paths

First let \(n=Nr\), \(N\ge4\). On the integer grid with
mesh \(r\) in \(i,j\), take the two-lead paths of RetainedLines
§1 from \((0,0)\) to \((N,0)\) in grid units. Explicitly put
\(w=2^{\lfloor\log_2 N\rfloor}\), choose a uniform transverse
middle height in \(0,\ldots,w-1\), and use the dyadic leads
of length \(w/2\) with independently uniform turns at the
stated integer vertices of each stage. Use the reflected
lead from the other end. For \(N\) an exact power of two
the leads meet without a middle run. There are \(O(1+\log N)\)
straight runs, \(O(N)\) edges on a path, no turns at the
two exterior planes and no repeated edges. The squared
edge loads sum to \(O(1+\log N)\) by the same calculation.

An \(i\)-edge of the grid uses the unit quaternion
\[
                \bar z(\mathrm{left}) V_{i;j}^{[r]}
                                              z(\mathrm{right})
\]
of EndpointBridges (9), second line. Now \(z\) denotes
the row-to-point cap of that note. Fix its transverse
orientation along positive \(i\) except at axial position
\(Nr\), where it points inward. At a \(j\)-edge use
the exchanged rule with the row extending in positive
\(i\) and cap in positive \(j\). A negative traversal
takes the adjoint of its fixed edge. The \(i\)-edge caps
reach less than \(r\) from their vertex in the chosen
direction. A \(j\)-edge has axial grid coordinate from
1 to \(N-1\), so even its full row stays within the slab.
Every coarse edge uses only a box within one extra mesh
of that edge in either coordinate. Fix transversely
reflected conventions by whole-path reflection if desired.

Let \(M_n\) be the mean path product in these rules. Set
\(C_n={\rm phase}(M_n)\) with the direct path at a zero.
On each straight run, the intermediate caps cancel exactly
and the two remaining caps are within scale \(b^{-1/3}\)
of one by EndpointBridges §4. Sort the runs by axes, at
cost \(O((1+\log N)^2)\) applications of (10), then cancel
the backtracking on the transverse line. Indeed one can
commute every axial run to the left across the earlier
transverse runs, with no need to merge any of the runs
until the end. All moves use rectangles with sides at
most \(Nr\). All relevant positions, caps and rectangles
are in a polynomial box with polynomially many choices,
even if there are more paths. Thus **every** path and
the mean differ from \(V_{i;j}^{[n]}\) at the scale
\(b^{-\epsilon/2}\). In particular \(1-|M_n|^2\prec
b^{-\epsilon}\), by averaging squared deviations. This
proves (2) for these lengths.

Each coarse edge has squared Taylor cost \(b^{-1}\)
up to arbitrarily small powers by EndpointBridges (9)
with \(n=r\). For the mean use MatchedProducts §2 with
horizontal factors only, labeling by the coarse edge.
A microscopic link occurs in at most a constant number
of labels because of the mesh-sized support. A path uses
each edge at most once, and \(N=O(b^{1-\kappa})\). Take
\(m=B=b^{1-\xi}\) for small \(\xi<\kappa\), making the
sum of word weights bounded. No projections are needed
in this scalar case. The nonconstant squared cost of
the mean is at most
\[
                  C_l(1+\log N)b^{-1+\xi}
\]
by the squared loads. On a gate testing the individual
edge approximations and \(1-|M_n|^2\le b^{-\epsilon/2}\),
the normalized mean has (1) by VerticalChannels (7).
Use arbitrarily high fixed truncation order as necessary,
and take \(\xi<\zeta\). The gate is confined to the
specified plane and slab: (10) and the comparisons in
other planes prove the rarity of failure, and are not
tests added to the gate.

For a general \(n\) first take \(N=\lfloor n/r\rfloor\).
When \(N\ge4\) append the remaining \(n-Nr<r\) steps
as one normalized fixed-end fan along \(i\) inside its own
closed axial interval. When \(N<4\) use that construction
directly on all of \(n\). These short pieces have (1)
by VerticalChannels §1. To compare them to the corresponding
row product, use the straight axial line. The planar short
fan differs from it at scale \(b^{-1/3}\) by the rectangle
input. The row rule differs from a physical link at scale
\(b^{-1/3}\) by the one-step comparison of its column,
hence on lengths below \(4r\) at scale \(b^{-1/6}\) by
ReversibleChains (2). This proves (2) in all cases.
A constant number of factors preserves (1). Gauge covariance
is exact also for the fallback choices. A flat center change
is a gauge on the contractible support box, which gives the
center sign assertion. This completes the proof.

**Diagnostics.** Run `check_carriers.py`, `check_lifts.py` and the
scripts cited in EndpointBridges. The new tests include
11,840 aspect comparisons, 343,088 individual coarse steps
in slab geometry, and 1,200 noncommuting path tests with
gauge and cut changes. At exact exponent \(4/3\) the two
terms of (5) need not give any power saving. With common
row variables the squared cost of a mean can be the entire
single-row cost, and a turn on every step can accumulate
order-one cap error. These are algebraic and geometric tests,
not numerical estimates of an asymptotic Wilson probability.
