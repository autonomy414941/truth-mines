# Simultaneous Gaussian bounds for separated Wilson rectangles and gauges

30 December 2026 · w-8b4e · Cells 2 and 3 · Paper proof for review

Consider the actual homogeneous periodic SU(2) Wilson cube of even
side \(L\) at real coupling \(b>0\), with the normalized fundamental
trace. Write \(|\cdot|\) for the Euclidean quaternion norm and
\(W_R\) for rectangle holonomy. There is no conditioning on box
boundaries. The input for a *single* mark is w-7d21's Signed
Replica XXXIV, reconstructed in [Rectangle.md](Rectangle.md).
Here we allow many marks at different scales in a single trace.
In particular, estimates on a long time interval do not require
multiplying the number of gauge representations by the length of
that interval in the final bound.

**Simultaneous rectangle theorem.** Let \(R_i\) be any finite
collection of coordinate rectangles, with longer sides \(n_i\).
Require that the closed boxes obtained by enlarging each rectangle
by \(100 n_i\) in site maximum distance are disjoint and embed
without winding. For arbitrary positive integers \(k_i\),
\[
      \mathbb E_b\prod_i |1-W_{R_i}|^{2k_i}
               \ \le\ \prod_i (C k_i n_i/b)^{k_i}.                 \tag{1}
\]
The constant is absolute. Neither a common normal axis nor a
common scale, degree or placement in time is required. For example,
if \(a_i>0\), this gives
\[
        \Pr\{\forall i:\ |1-W_{R_i}|\ge a_i\}
                   \le \prod_i \min(1,C_0 e^{-c b a_i^2/n_i}).     \tag{2}
\]
To use the minimum simply omit indices with trivial bounds.
For the others take \(k_i=\lfloor b a_i^2/(e C n_i)\rfloor\).

**Gauge consequence.** In a cube of dyadic integer side \(N\)
including its boundary let a good gauge at tolerance \(s\in(0,1]\)
mean site quaternions \(h_x\) with
\[
                     |h_x U_{xy}\bar h_y-1|\le s                  \tag{3}
\]
on *every* internal edge. For any number of such cubes of sides
\(N_i\) and tolerances \(s_i\), with the same disjointness and
embedding condition on their \(100N_i\) enlargements,
\[
 \Pr\{\text{none has a good gauge}\}
 \le \prod_i \min\{1,\ C_1(e^{-c_1 b/N_i}
                              +N_i^4 e^{-c_1 b s_i^2})\}.          \tag{4}
\]
The two rates refer to different scales. In particular for fixed
small \(s\) one can take \(N\) up to a sufficiently small constant
times \(b\) and retain exponentially small probability in the
number of failures. A union bound over \(O(N^4)\) long rectangles
with the coarsest rate would lose this conclusion.

This applies also to all failures on a specified subcollection
by discarding every other cube. The separation constants leave
room for path deformations. These are ultraviolet results.
They give a growing-range obstruction to a class of twist
transports in [LocalTransport.md](LocalTransport.md).

## 1. Different insertions in the same periodic trace

First choose one coordinate as the normal direction. In each
of a number of normal time arcs \(I_i\) of \(h_i<L\) positive
steps, consider a probability average \(F_i\) of transports
on the tangent slice with two fixed ends. Each is translated
in the normal direction with the two endpoint connectors.
Write \(D_i=|\tau^{h_i} F_i-F_i|\). We impose two conditions.

* At each step the tangent edge sets used by the active marks
  are disjoint.
* The normal arcs of the endpoint sites, **including** the
  initial and final vertices, are disjoint between marks.
  The two endpoints of a single mark may coincide.

Intervals may wrap, overlap in time and even cover all time
steps collectively. Use finite path averages and suppose each
mark satisfies the hypotheses on individual paths and the two
tests (2) of Rectangle.md with its own parameters
\(B_i=b/k_i,\ u_i\ge h_i,\ R_i'>0\) (the prime distinguishes
the moment radius from the rectangle). We claim
\[
                 \mathbb E_b\prod_i D_i^{2k_i}
                              \le\prod_i(128/R_i')^{2k_i}.         \tag{5}
\]

### Fixing only the required temporal links

For each \(i\) first choose one real component \(f_i\) of \(F_i\).
Use the unprojected one-step kernel \(A\) with half spatial weights
on the two ends and temporal gauge on that step. Let \(P\) be
spatial gauge averaging and \(T=PA\), so \(Z=\operatorname{Tr}T^L\).
On time step \(t\) let \(J_t\) be the active marks. Define
\[
 A_t(\mathbf z)(X,Y)
     = A(X,Y)\prod_{i\in J_t}\exp(z_i(f_i(Y)-f_i(X))).
\]
Let \(P_t\) be the orthogonal gauge average at every site except
the active endpoints. It commutes with \(A_t\) by invariance of
the open lines at all their other sites. Thus
\[
       Z^{-1}\operatorname{Tr}\prod_{t=0}^{L-1} P_t A_t P_t         \tag{6}
\]
is the complex generating integral with the active endpoint
temporal links fixed to 1 and all other temporal links integrated.
Indeed \(P_t\) on one side rotates the tangent field there by
independent site gauges, which are exactly the other temporal
link integrations. The inserted \(f_i\)'s are unaffected by
these gauges. The active exponentials telescope along each arc.

The temporal links so fixed form a forest, since at each spatial
site the arcs are vertex-disjoint and shorter than a whole period.
For the unprobed partition function and for products of powers
of the *norms*, these links can be set to one without changing
the integral. Conditional on their values use site gauge changes
propagated from one root on each component, which preserve Haar
on every remaining link. In this gauge the endpoint transports
along each marked arc are identities. Even powers of an individual
real component are evaluated in this **same fixed gauge**.
They need not separately be gauge invariant. The coefficient of
\(\prod_i z_i^{2k_i}\) in (6), multiplied by
\(\prod_i(2k_i)!\), is exactly the product moment of the
corresponding scalar differences in that gauge.

### Compression at active ends

Within (6) replace each \(P_t\) by \(\Pi_t\). Retain just the
representations spanned by coordinate polynomials of degree
at most \(2k_i\) at each active end of mark \(i\), or \(4k_i\)
at a coincident pair. Continue to project to invariants at
inactive sites. These are orthogonal gauge convolution
projections, since the polynomial spaces are invariant under
both left and right translations. The absolute bound on their
joint convolution kernel is
\[
                   r_t\le\prod_{i\in J_t}225^{k_i}                 \tag{7}
\]
as in Rectangle.md. One uses the dimensions of the polynomial
spaces on the group, irrespective of the multiplicities on
spatial fields.

To see the specified coefficient is unchanged, expand the
exponentials at each step as left and right multiplication
operators on \(A\). At a fixed endpoint site start immediately
before its marked arc. The preceding inactive step projects to
invariants at that site, even if it has other marks. The bare
kernel preserves gauge types. A multiplication by \(f_i\)
increases the polynomial degree in that site gauge by at most
one, or by two for coincident ends. Other simultaneous marks
are invariant there. The total degree supplied by this mark is
at most \(2k_i\) across the arc. Thus each inserted cutoff
is exact on all terms of the coefficient. One can make this
argument separately at each site because all the other site
projections commute with its gauge action. The next arc there
again starts from invariants. A common starting cut is unnecessary.

### Factorization and the Schatten estimate

For \(|z_i|\le k_i R_i'\), factor each perturbed kernel as
\(A_t=V_t^*W_t\), with the pointwise kernel bounds
\[
 |V_t^*V_t|,\ |W_t^*W_t|\le
                  \exp\left(\sum_{i\in J_t}\frac{k_i}{256u_i}\right) A .
                                                                    \tag{8}
\]
In detail, write the temporal factors as
\(e^{-b|X_e-Y_e|^2/2}\) times a constant. Use the coherent-vector
construction (4)–(7) of Rectangle.md on exactly the factor set
of mark \(i\), with its \(k_i\) tensor copies. The increments
there depend on no other links. Because the sets are disjoint,
each edge uses its full budget \(b\), with no division by the
number of marks. On unused edges take the bare positive
factorization and multiply in the common half spatial weights
at the end. Tensor products multiply the relative bounds, giving
(8). The kernel construction on compact spaces is continuous
and has finite Hilbert–Schmidt norms for the feature maps.

Put \(a_t=\sum_{i\in J_t} k_i/(256u_i)\).
For \(C_t=V_t^*V_t\) or \(W_t^*W_t\),
\[
 \operatorname{Tr}(\Pi_t C_t\Pi_t)^L
       \le\operatorname{Tr}(\Pi_t C_t^L)
       \le r_t e^{L a_t}\operatorname{Tr}(P A^L)
       =r_t e^{L a_t} Z .
\]
Use scalar Jensen in the eigenbasis of the compression, then
(7) once and (8) for each step in the power via the nonnegative
bare kernel. Schatten Hölder with exponent \(2L\) on
\(V_t\Pi_t,W_t\Pi_t\) gives a Schatten \(L\)-norm bound of
\((r_t Z)^{1/L}e^{a_t}\) for the compressed step.
Another Hölder bound around the period shows that the compressed,
normalized trace on the polydisk has modulus at most
\[
          \prod_i 225^{k_i h_i/L}\exp(k_i h_i/(256u_i))
                          \le \prod_i (225 e)^{k_i}.
\]
Multivariate Cauchy and \((2k_i)!\le(2k_i)^{2k_i}\)
give the scalar moment bound with \(30\sqrt e/R_i'\).
Summing the four squared components at each mark, using
\((\sum x_j)^{k_i}\le4^{k_i-1}\sum x_j^{k_i}\) for
nonnegative \(x_j\), proves (5).

## 2. From translations to a family of rectangles

We record how to use the single-rectangle decomposition so that
no independence approximation is hidden in (1). For moment \(2k\)
put \(B=b/(4k)\). If \(B<2^{20}n\) use the deterministic bound
2 on this rectangle. Otherwise the decomposition of Rectangle.md
gives the **pointwise** majorant
\[
   |1-W_R|\le \sum_\ell w_\ell D_\ell,\qquad
      \sum_\ell w_\ell \frac{128}{R_\ell'}
                            \le C\sqrt{n/B},\qquad w_\ell\ge0,    \tag{9}
\]
where each entry is of the kind in (5), tested at moment \(8k\).
Only one entry will be used from each rectangle at a time.

For clarity, (9) follows by leaving each translation difference
unevaluated until the end of the argument there. Here are the
pieces of that argument which matter for this use.

1. The long straight side \(P\) and its displacement have
   difference \( |1-W_R| \) in the transported frame.
   For \(n<64\) use just the straight-line test in the table
   in Rectangle.md. Otherwise take \(w_0\) the largest power of
   two at most \(\sqrt n\). Approximate \(P\) by successive
   averages of translations in all three transverse directions,
   with scales obtained from \(w_0\) by descent
   \(w=2^j\mapsto r=2^{\lfloor 2j/3\rfloor}\), built from
   the bottom up.
2. Split into the two approximation errors and the translated
   broad line. The telescoping and sorting steps use only the
   triangle inequality, positive path averages, and the identity
   \(|A D B|=|D|\) for unit quaternions \(A,B\).
   When an outer shift acts on an error it translates the
   *base point* of that error and adds unit transports, so it
   gives an entry at that translated point. No expectation or
   site averaging is necessary. Each run interchange costs the
   corresponding straight rectangle, also a translation entry.
   For a scale \(w>1\), sorting the shorter-scale runs twice for
   each of the three directions, then using the middle row of
   the table, costs at most
   \[
       3\cdot 2^{31}\sqrt{n/B}
                  \{288 w^{-1/3}+(1+\log w)^{-1}\}.
   \]
   These costs are summable uniformly along the descent.
3. The last tangent mixture uses the two spreading leads of
   Rectangle.md with total squared edge load at most 150.
   The sorting costs are \(O(\sqrt{n/B})\) including the two
   end translations, and the last row gives the same bound
   for its translation. These estimates count
   \(128/R_\ell'\) for every occurrence, with the indicated
   averaging weights. Every run lies inside the stated
   enlargement. In each transverse coordinate the sum of the
   averaging shifts is less than \(2w_0\), a lead moves at most
   that far, and translations use at most the rectangle side
   or the current scale. Sorting monotone runs stays in their
   coordinate box. The axial extent is at most \(n\).

This establishes (9). Apply convexity to the power \(2k\)
using weights proportional to \(w_\ell(128/R_\ell')\).
After dividing by the corresponding right side to the power
\(2k\), the bound is an average of
\((D_\ell/(128/R_\ell'))^{2k}\). Expand the product of these
averages for all rectangles. For each choice of entries group
them by the four normal axes and use Hölder with exponent four.
A negative displacement can be read starting at the other end
of the arc. Within each axis the entries meet the disjointness
conditions of Section 1 by the enclosing boxes, so (5) applied
with moments \(8k_i\) bounds the expectation of the normalized
product by one. Substituting the costs in (9) proves (1),
including unequal \(k_i\).

## 3. Constructing a gauge without a logarithm of the cube side

In a closed cube \([0,N]^4\) take the dyadic coordinate grids
at spacings \(m=1,2,4,\ldots,N\), with their edges given by
straight parallel transport over the corresponding length.
Let \(\epsilon_m\) bound the distance from one of the holonomy
of every grid plaquette of side \(m\). Suppose
\[
             \epsilon_m\le 2^{-18}\min(1,s m^{3/4}).               \tag{10}
\]
We show (3) deterministically.

On the coarsest grid use paths from the origin in increasing
axis order. Every edge in this gauge has distance at most
\(\delta_N=3\epsilon_N\) from one by at most three
interchanges. Suppose the maximum error at spacing \(2m\) is
\(\delta\). Retain these gauges on the coarser vertices. At
each new point \(x\) take all corners \(y\) of the minimal
coarse face containing \(x\). Average \(h_y P_{yx}\) uniformly
over them, with \(P_{yx}\) the ordered path of signed fine
steps in increasing axis order. Denote the unnormalized mean
by \(H_x\), including \(H_x=h_x\) on old vertices. Normalize
it in quaternion norm to get the new \(h_x\).

Two contributing corners one coarse edge apart give terms
differing by at most \(\delta+6\epsilon_m\). Move the differing
axis to the beginning at each end by at most three interchanges.
The two half-segments then form the coarse edge and the rest of
the paths agree. Thus the diameter of all terms is at most
\(4\delta+24\epsilon_m\). Since these are unit vectors,
\[
          0\le 1-|H_x|\le (4\delta+24\epsilon_m)^2/2
\]
by the identity for the mean squared difference of two draws.
In particular the mean is nonzero in the range used below.

For a fine edge between a point \(x\) in a coarse coordinate
hyperplane and the midpoint-coordinate point \(x'\), take
its direction from that hyperplane, reversing if necessary.
Let \(i\) be its axis. Half the corners for \(x'\) are those
for \(x\). Their paths differ from the old paths followed
by the edge by at most three interchanges. For the other
half use corresponding opposite corners. Move the \(i\)-step
to the beginning (at most three interchanges), use the coarse
edge error \(\delta\) to come from the original corner and
move the half-step back to the end (at most three more).
Thus
\[
 |H_x U_{xx'}-H_{x'}|\le\tfrac12\delta+6\epsilon_m
\]
with \(U_{xx'}\) the fine-grid transporter. Adding the two
normalization errors bounds the new maximum by
\[
 \delta_m\le \tfrac12\delta+6\epsilon_m+(4\delta+24\epsilon_m)^2
             \le (17/32)\delta+8\epsilon_m                         \tag{11}
\]
provided \(\delta,\epsilon_m\le2^{-10}\). For the last step
use \(32\delta^2+1152\epsilon_m^2\) for the square.
This range is preserved by induction using (10).
Iterating with \(q=17/32\) now gives
\[
       \delta_1\le 2^{-18}s\left(3+\frac8{1-q\,2^{3/4}}\right)<s.
\]
The gain is from a half-step average in the direction of each
edge. Transporting from just one corner throughout would not
give the contraction in (11).

## 4. Counting failures

If (3) fails, some grid square violates (10). At spacing \(m\)
there are at most \(24 (N/m)^4\) of them. For one selected square
from each of several cubes the enlarged squares are disjoint.
Apply (2) and sum over the choices independently in the resulting
upper bound. Each cube contributes at most
\[
   C\sum_{m=1,2,4,\ldots,N}(N/m)^4
        \left[e^{-c b/m}+e^{-c b s^2\sqrt m}\right].
\]
The first term summed on dyadic \(N/m\) is
\(O(\exp(-c' b/N))\) when \(b/N\ge1\). Indeed the exponential
beats the fourth power and leaves a uniformly summable series
after removing half the initial exponent. Below that threshold
the trivial probability bound applies. The second is bounded
by \(C'N^4 e^{-c b s^2}\) by geometric summation of \(m^{-4}\).
Omitting whole cubes for which the estimate is trivial proves (4).

**Diagnostics.** Run the scripts
`check_rectangle.py`, `check_multimark.py` and `check_cubes.py`
with NumPy and one BLAS thread. The finite-state test has four
marks, two independently gauged endpoints and seven time slices.
Its active steps cover the period. Markov increments and the
compressed coefficient agree to \(10^{-11}\), while projecting
all active endpoints onto invariants gives, for one choice of
parameters, about .626 instead of .0542. Fixing a whole temporal
cycle would incorrectly remove its holonomy. Reusing a single
unbounded Gaussian error in every box also refutes the inference
of joint bounds just from one-mark moment inequalities.
The cube tests use all internal edges, arbitrary changes of
gauge, cancellation at antipodes and 1,024 deterministic
contraction schedules. The estimates are analytic. The absolute
constants inherited from the rectangle proof are large.
