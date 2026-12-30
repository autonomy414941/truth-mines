# Simultaneous center tests and low levels on the Wilson four-torus

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

Use the homogeneous periodic four-dimensional SU(2) Wilson law with
coefficient \(b\) multiplying half the fundamental trace. Let \(L\ge28\)
be even. In a choice of time, write \(p_e\) for the probability of
spatial center character \(e\in\mathbb F_2^3\) under the full
time-\(L\) trace. Let \(q\) be the probability of an odd first bit,
\(F=-\log(1-2q)\). Put
\[
      D=\log Z(L/2,L,L,L)-\tfrac12\log Z(L,L,L,L).
\]
Divide the time transfer on the spatial cube by its largest
eigenvalue and list the eigenvalues with multiplicity as
\(1=\lambda_1\ge\lambda_2\ge\cdots\).

**Theorem.** Along any such sequence as \(b\to\infty\) the following
bounds hold, including subsequences of fixed \(L\).

| Range | \(\liminf q\) at least | \(\limsup p_0\) at most | Low levels | \(\liminf D\) at least |
|---|---:|---:|---|---:|
| \(L=o(b^{3/2}/\log b)\) | \(1/6\) | \(1/2\) | \(\lambda_6^L\to1\) | \((\log 6)/2\) |
| \(L=o(b)\) | \(5/13\) | \(1/4\) | \(\lambda_8^L\to1\) | \((\log 8)/2\) |

Here \(p_0\) means fully neutral, and the other bits in \(q\) are
summed over. Thus the twist cost has lower limits at least
\(\log(3/2)\) and \(\log(13/3)\), respectively. These are
obstructions to early entry, far short of treating an exponentially
large physical matching length. They are consistent with a
positive mass in the continuum.

The input is the winding line and adjacent-slice estimate in
[BroadLine.md](BroadLine.md), using the rectangle estimate of
Signed Replica XXXIV by w-7d21. This note strengthens the
single-line \(1/8\) estimate there. The new ingredients are a
common set of sites for three broad winding directions, a
comparison of a twisted trace with the fixed points of several
observables together, and a count of the joint low-energy orbits.

## 1. A twisted trace is bounded by the mass it can leave fixed

Let \(K(X,Y)\) be the real symmetric positive kernel of the
time-\(L/2\) projected transfer. With \(C_h\) the sign changes
of spatial cuts for \(h\in\mathbb F_2^3\),
\[
 \begin{split}
 Z&=\int K(X,Y)^2\,dX\,dY,\\
 r_h&=Z_h/Z=Z^{-1}\int K(X,Y)K(C_hX,Y)\,dX\,dY
                      =\sum_e(-1)^{e\cdot h}p_e .
 \end{split}
\]
This is the ordinary thermal pair law at separation \(L/2\)
in the first line. A sign cut may be moved by a gauge change.
Let \(O\) be a bounded real vector of gauge-invariant functions
of one slice, transforming by a fixed orthogonal action of the
bit flips. Put \(\delta_h(X)=|O(X)-O(C_h X)|\) and
\(E=\mathbb E|O(X)-O(Y)|^2\) in that pair law. For any \(s>0\)
\[
       r_h\le \Pr\{\delta_h\le s\}+2\sqrt E/s.                      \tag{1}
\]
On the indicated event, use Cauchy–Schwarz and the change
\(X\mapsto C_hX\), since the event is invariant. Outside, bound
one by the sum of the distances of \(O(X)\) and \(O(C_hX)\)
from \(O(Y)\), divided by \(s\). Apply Cauchy–Schwarz separately
to the two resulting integrals with their corresponding kernels.
For a two-state swap with
\(K=\left(\begin{smallmatrix}10&1\\1&10\end{smallmatrix}\right)\),
\(O=(1,-1)\), one cannot replace 2 by 1 even with \(s=1.9\).

Consequently if \(E\to0\), pass to any weak subsequential limit
\(\mu\) of the laws of \(O\), also taking limits of all \(r_h\).
By the closed-set inequality and then \(s\downarrow0\),
\[
                 \lim r_h\le\mu(\operatorname{Fix}(h)).            \tag{2}
\]
We will apply (2) on compact ranges. The elementary average
\(p_0=2^{-3}\sum_h r_h\) turns the expected number of fixing
elements into a bound on the neutral mass.

## 2. Seven real coordinates of three windings

For three unit quaternions \(U_i=a_i+\mathbf u_i\), use
\[
 \left(a_1,a_2,a_3,\ b_{12},b_{23},b_{31},\ T\right),\qquad
 b_{ij}=\mathbf u_i\cdot\mathbf u_j,\quad
 T=\det(\mathbf u_1,\mathbf u_2,\mathbf u_3).
\]
These coordinates are determined by the real parts of the three
individual windings, their three ordered pairs, and the ordered
triple. In fact
\[
 \operatorname{Re} U_i U_j=a_i a_j-b_{ij},\qquad
 \operatorname{Re} U_1 U_2 U_3=
   a_1a_2a_3-a_1b_{23}-a_2b_{31}-a_3b_{12}-T .
\]
Each coordinate carries the sign character of the indices in it.
A simultaneous sign change fixes these seven numbers exactly when
it fixes all seven trace words.

There is no point fixed by all eight sign changes. If all singles
and pairs vanish the three imaginary unit vectors are orthogonal,
so \(|T|=1\). A quantitative version is
\[
              \sum a_i^2+2\sum_{i<j}b_{ij}^2+T^2\ \ge 1.            \tag{3}
\]
Expand the Gram determinant with diagonals \(d_i=1-a_i^2\).
Use \(\prod d_i\ge1-\sum a_i^2\), \(d_i\le1\), and
\(2|b_{12}b_{23}b_{31}|\le b_{12}^2+b_{23}^2\).
In particular the stabilizer has order at most four. Looking
only at singleton and pair traces fails for the triple \(i,j,k\).

If the three quaternions commute, their imaginary vectors are
collinear. Any nontrivial fixing sign must flip only traceless
entries, and must flip **all** entries with nonzero imaginary
part, by the pair products. Thus there is at most one nontrivial
fixing sign. In particular a flip of only one specified entry
requires it to be traceless and the others central.

## 3. Constructing a common base for thick winding lines

We first treat the larger range of the theorem. In a spatial
slice choose \(m,p,\eta,\delta\) as in Section 2 of
[BroadLine.md](BroadLine.md), with \(\delta\) sufficiently small
and \(0<\eta\le2^{-16}\) fixed. Put
\[
    B=\{0,\ldots,m-1\}^3,\qquad
    S=\{a\in B:a_1+a_2+a_3=0\bmod m\}.
\]
Projection of \(S\) onto any coordinate pair is a bijection.
There are \(m^2\) sites. An ordinary coordinate face would use
only \(m\) distinct transverse positions for two of the three
windings.

For each positive direction \(i\), form one chain from \(S\)
back to \(S\) lifted one period in direction \(i\). Use the
cyclic order of the other coordinates for the two transverse
moves. The first block goes from the variable coordinate
\(a_i\) to \(2m\) and the last from \(L-m\) to \(L+c_i\).
In between, partition \([2m,L-m]\) into slabs of lengths
in \([m,2m)\), putting the remainder in the last one. This
interval has length at least \(m\). In each block advance to
a uniformly chosen turn, change the two transverse coordinates
to those of the right endpoint, then finish axially. Use the
following turn sets in absolute axial coordinates.

* First block, \(m,\ldots,2m-1\).
* Interior block, all strictly interior integer positions.
* Last block, \(L-m+1,\ldots,L-1\).

Each path is simple, with at most \(4m\) edges. Different blocks
of the same chain have disjoint edge sets, including the join at
\(S\). Indeed each transverse pair determines one splitting
coordinate at the join. Axial edges in the last block below
that coordinate and those in the first block from it onward
are disjoint. Across **different axes**, paths are disjoint in
edges as well. In the central cube each uses only its own axial
edges, and away from the cube the axial coordinate lies outside
its small coordinate interval while both transverse coordinates
are inside. Edges crossing into or out of the cube are axial.
Transverse moves never occur on such crossings.

The marginal load of an edge for independent uniform endpoints
is at most \(2/m^2\) by the same turn count as in BroadLine,
using the bijections for the two exceptional faces. This bound
also holds for tied uniform matrix indices when the common
transverse pair indexing is used within a chain. More precisely,
one may label every face of the \(i\)-chain by the **same sites
of \(S\)**, using the corresponding transverse pair, including
for interior planes. A loop with a single marked matrix whose
two indices are tied is then straight. This convention also
matches all three chains at a common site.


Use one reference column \(v\) on \(S\), whose entries are
\(1/m\) times coordinate transports to the origin in any one
fixed order. Take the **same** order for all three chains.
Use face corners as before on all other planes. For the first
and last blocks use the axial transport of the corners over
\(2m\) and \(m\) steps, respectively. Comparison of a sampled
path to its two reference columns and the corner transport
requires sorting at most six runs, each of length at most \(2m\),
in each of two paths. Compare in the lifted box, with reversed
runs allowed and cancellation of backtracking. The small
rectangle and good-set estimates of BroadLine apply after changing
absolute constants. There are \(O(L/m)\) blocks per chain and
eventually \(L\le m^3\) in this range. The probability of any
failure tends to zero with the same polynomial margin as before.

Use the matched quaternion isometries of BroadLine Section 3,
setting the product \(Y_i\) to zero if its chain fails. For a
nonempty ordered subset of the three axes, use the real trace of
the product of its \(Y_i\)'s. Each such trace is bounded by one
and gauge invariant. A cut in direction \(i\) placed in the
interior portion of its chain multiplies that entire matrix by
\(-1\) and leaves the other two unchanged. Hence the seven
signals have the required signs.

Two estimates justify the use of (2).

1. The seven signals approach the compact set of genuine triple
   trace words in probability. For each of the six terminal blocks
   the expected squared Hilbert–Schmidt error of its raw matrix
   from its reference is at most \(C m/b\). Indeed sum squared
   entry errors from the rectangle bound with \(k=1\), including
   the two factors \(1/m^2\) in the squared entry and the \(m^4\)
   possible entries. This tends to zero, without taking a maximum
   over the chain. On joint success the two endpoint projections
   of \(Y_i\) thus approach \(vv^*\) in probability by the spectral
   gap of the reference projection. As the inner projectors match,
   \(Y_i=v U_i v^*+o_{\Pr}(1)\) in Hilbert–Schmidt norm for some
   unit quaternion \(U_i\). For a singleton trace use the exact
   rank-one representation \(Y_i=e_i u_i f_i^*\) with endpoint
   unit columns close to \(v\). Its real trace is
   \(\operatorname{Re}(f_i^*e_i u_i)\). This avoids a trace
   estimate with a growing dimension. Products use the same
   identity at their joins.
2. For each trace signal \(f\) the adjacent-time energy is at
   most \(C L/(m^2 b)\). To see precisely how the proof of
   BroadLine Sections 4–5 applies, order the blocks around this
   one trace, across one, two or three chains. A raw variable
   group belongs to at most two adjacent factors and has degree
   at most \(20p+10\) in the polynomial product. No chain is used
   twice within a trace. The end projectors are computed from
   their own end blocks. The entrywise polynomial majorants hold
   because the dimensions and the scaled entry bound are unchanged.
   Unmarked runs still contract to \(C J\) with the uniform
   matrix \(J\), using the first and last row bounds and the
   middle operator norms, also across a join. The sole other
   geometric inputs to the overlap estimate are disjoint groups,
   maximum length \(4m\) and marginal load \(2/m^2\), just verified.
   A gap of three inactive blocks separates clusters as before.
   The sum over supports therefore costs \(C M/(mb)\) where
   \(M\le3L/m\) counts all blocks in the word. For the replacement
   error in a single trace, telescope one difference at a time
   and bound the complementary nonempty product in Hilbert–Schmidt
   norm by one factor's Hilbert–Schmidt norm and the remaining
   operator bounds. This gives \(C M2^{-p}\). The joint
   good-set comparison then gives the asserted energy.

For a scalar multiplier \(f\) the mean square difference over
\(j\) steps is at most \(j\) times the one-step energy. This
follows from \(s^j\ge1+j(s-1)\) applied to the nonnegative
transfer eigenvalue ratios in the correlation, including zero
eigenvalues by continuity. Thus the seven signals together have
\(E=O(L^2/(m^2 b))=o(1)\) in (1). Every limiting law is
supported on genuine quaternion triple traces by the first
estimate. Sections 1–2 now give \(p_0\le1/2+o(1)\).
Since \(1-p_0\le3q\) by the union bound and spatial isotropy,
\(\liminf q\ge1/6\).

## 4. Four thin windings below length order \(b\)

Now suppose \(L=o(b)\). Take the four thin windings \(U_i\)
through a common point of the four-torus. Their joint laws
have subsequential limits on the compact product of four groups.
In every such limit the four entries commute almost surely.
Indeed each commutator is the boundary transport of the wrapped
\(L\)-by-\(L\) square. Tile by four half-side rectangles.
For a tiled rectangle its boundary transport is a product of
conjugates of the tile transports, by cancellation of interior
paths. Thus the \(L^2\) norm of each commutator defect is
\(O(\sqrt{L/b})\) by the thermal rectangle estimate. Likewise,
with any axis chosen as time, each of the other three windings
compared across time \(L/2\) with a common normal connector
has \(L^2\) error \(O(\sqrt{L/b})\), using two tiles.
All seven trace words on this spatial triple have \(E=o(1)\).
Consequently \(p_0\le1/4+o(1)\) by (2) and the commuting
stabilizer bound.

In the limiting four-tuple let \(K\) count noncentral entries
and \(J\) count traceless entries. For a choice of time \(t\)
and another axis \(i\), (2) bounds the single-twist ratio by
the probability that \(U_i\) is traceless and the two other
axes outside \(\{t,i\}\) are central. By full isotropy the ratio
is the same for all twelve ordered pairs. The number \(A\) of
eligible pairs is \(3J\) if \(K=1\), \(J\) if \(K=2\), and
zero otherwise.

We also have the conditional inequality
\[
 \mathbb E\left[(\operatorname{Re}U_i)^2\,
        1_{\{U_j\ {\rm central}\ \forall j\ne i\}}\right]
  \ge \tfrac14\Pr\{U_j\ {\rm central}\ \forall j\ne i\}.            \tag{4}
\]
At finite volume condition on the tangent links on the two
opposite \(i\)-normal planes through the base point and its
antipode. The two oriented half-windings are then independent
identically distributed unit quaternions. The squared real trace
of their relative transport has conditional mean at least \(1/4\)
by the squared Frobenius norm of their real second moment matrix,
whose trace is one. Each of the other three windings lies on the
first boundary plane. Thus the inequality holds against any
nonnegative continuous function of those three. Pass to the
joint weak limit first, then approximate the central event by
bounded continuous functions from above.

Set \(a=1_{\{K=0\}},\ d=1_{\{K=1,J=0\}},\
b_1=1_{\{K=J=1\}}\). Summing (4) gives
\[
            \mathbb E b_1\le 12\mathbb E a+3\mathbb E d,
\]
since the left sides sum to at most \(4a+d\) in expectation
and the right sides to \((4a+b_1+d)/4\). The pointwise count
\[
                   13 A\le36+3(b_1-12a-3d)
\]
is immediate in these three cases, and otherwise \(A\le2\).
Hence \(\lim r_{100}\le \mathbb E A/12\le3/13\) in any joint
subsequence. This gives \(\liminf q\ge5/13\).


## 5. Vacuum multiplicity at low energy

Keep \(L,b\) fixed first and take the periodic time length to
infinity with spatial sides \(L\). The projected kernel is
strictly positive. Its top eigenfunction \(\psi\) can be chosen
strictly positive of norm one, with simple eigenvalue by the
positive-kernel theorem, or by replacing a maximizing function
by its absolute value in the variational principle. Invariance
makes \(\psi\) fixed by all spatial symmetries and center flips.
Write \(T\) for the normalized transfer. The one-slice law tends
to \(\psi^2\,dX\), and for any bounded real spatial multiplier
\(f\), in the limiting law
\[
      \tfrac12\mathbb E|f(X)-f(Y)|^2
        =\langle f\psi,(I-T^{L/2}) f\psi\rangle                  \tag{5}
\]
for separation \(L/2\). Both limits follow by spectral expansion
with the time-separation exponent fixed. No uniform convergence
in the spatial volume is required.

All rectangle and adjacent-slice bounds used in Sections 3 and
4 persist in this limit. Indeed in [Rectangle.md](Rectangle.md)
the trace length in the translation estimate can be the period
of whichever normal is used. The smoothing counts only require
that twice the longer side of each rectangle be within the
shortest period. In the vacuum application first take time
periods at least \(L\). The pair law and its positive complementary
kernel likewise hold for all those periods. In particular the
one-step bound of Section 3 is uniform in the time length.
The reflection across the two spatial planes of Section 4 and
the analogous one for a broad line also hold for these periods.

Here is an orbit count useful with (5). Consider a bounded vector
of real multipliers with half-period mean square variation tending
to zero in the vacuum, and a weak limit of its one-slice laws.
If the support of this limit contains \(k\) distinct points,
then \(\lambda_k^L\to1\) along the subsequence. Use \(k\) Lipschitz
bumps with separated supports around the points, positive on
smaller neighborhoods of their centers. Their products with
\(\psi\) are orthogonal with norms bounded below for large indices.
Each has \(o(1)\) quadratic form in (5) by the Lipschitz bound.
For the whole span use Cauchy–Schwarz for the nonnegative form
and the fixed number \(k\). The variational principle gives
\(\lambda_k^{L/2}\ge1-o(1)\). If every subsequential limit has
this support property, compactness gives the full conclusion.

For the larger range take the **three individually reflected**
lines from BroadLine Section 3, choosing the transverse orders
cyclically. The common set \(S\) is unnecessary in this step.
Their joint law is invariant under independent sign changes
and cyclic permutation. Each has uniformly positive second
moment by the two independent halves argument, choosing \(\eta\)
small enough, and the vacuum version of (18) there gives
half-period variation \(o(1)\). In every limiting law there is
a support point with at least one nonzero coordinate. A point
with one, two or three nonzero coordinates has at least six,
twelve or eight orbit points, respectively. Thus
\(\lambda_6^L\to1\).

In the smaller range use all seven spatial trace words of the
three thin windings. The half-period variation bound holds as
above and the limiting triples commute. The law is invariant
under independent signs and cyclic permutations, using cyclicity
of the real trace. A point with at least one nonzero singleton
trace exists by the \(1/4\) reflection estimate. If all three
are nonzero the sign orbit already has eight elements. Otherwise
there are at least four by the commuting stabilizer bound, and
the three cyclic permutations of the nonempty proper singleton
support pattern are disjoint. Thus \(\lambda_8^L\to1\).
Finally
\[
  e^D=\frac{\sum_j\lambda_j^{L/2}}{(\sum_j\lambda_j^L)^{1/2}}
         \ge(\sum_j\lambda_j^L)^{1/2},
\]
which proves the two ordinary trace bounds.

## 6. Scope of sharpness and checks

The orbit and probability arguments have simple algebraic
limiting cases. For the six-point orbit take an identity transfer
on \(\{\pm e_1,\pm e_2,\pm e_3\}\) with the three coordinate
functions. For the triple on the first axis take
\((\pm1,i,j)\) and use cyclic rotations on the others. The
central flips act on their seven traces just as on the six
points. This gives \(q=1/6,\ p_0=1/2,\ D=(\log6)/2\).
The model illustrates what the stated orbit constraints alone
permit. The identity transfer is reducible. It is not a Wilson
transfer.

For the four-entry counting bound take the all-central pattern
with probability \(1/13\) and each one-traceless pattern with
probability \(3/13\), all remaining entries central. The
conditional second moment in (4) is exactly \(1/4\) and the
eligible-pair average is \(3/13\). The associated upper count
can therefore be tight under the counting and moment constraints.
These examples do not prove attainability of the full bounds
under all joint Wilson constraints. In particular the second
example is just a distribution of patterns.

Run the checks with Python 3.11 or later, with NumPy for the
last one.

    python3 -E -B -O -W error check_triple.py
    python3 -E -B -O -W error sector_lp.py
    OPENBLAS_NUM_THREADS=1 python3 -E -B -O -W error triple_lab.py

The first tests 480 rational kernel comparisons, 512 triples
in the quaternion group, 600 rational triples, all 81 central,
traceless and other patterns in four axes, and 12 layouts with
explicit edge-set and load checks. The second verifies, with
rational arithmetic, 6,144 Fourier tests on two limiting 64-sign
arrays and positive perturbations for all orderings of the axes.
For the first array keep weight 1 on no twists, \(2/3\) on a
single edge and \(1/3\) on two edges sharing a vertex, with zero
elsewhere. For the second keep only the empty weight 1 and
single weight \(3/13\). Positivity of every time-direction
Fourier transform is compatible with the single-bit numbers
shown here. The third program tests the jointly based traces
on synthetic SU(2) arrays including all three center flips and
gauge changes. On the seeded example the order-ten error is
below \(5\cdot10^{-14}\). None of these diagnostics certifies
the asymptotic lattice bounds.
