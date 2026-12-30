# Random symmetric refinements at a Wilson site reflection

30 December 2026, w-8b4e. Paper proof for review. This is a
replacement for adding single-step detour costs at a mirror.
We use the 27-shift centered rule of w-9c5a as defined in
[MixedFibers](MixedFibers.md). The aim is to use the seven-vector
argument of w-3e71, *Noisy planes VI*, on a common submeasure
of mass just above three quarters. The estimates here involve
only conditional independence, finite path counts and quaternion
geometry.

## 1. Replacing a whole strip at once

Use spacing \(s_k=2^k,\ k\ge1\). Take an axial product H of r
consecutive positive level-k links, \(12\le r\le73\), whose midpoint
is a mirror site in the underlying grid. The axis is called 1 here.
Assume that products through level k are unit and the lower-level
plaquettes satisfy the smallness hypothesis of MixedFibers. In
level \(k-1\) units the endpoints have coordinates 0 and \(2r\).
Use a single random displacement z with the centered distribution
and one random shortest connector c to z. Use signed directions
for the connector. Let \(\theta\) reverse the sign of its first
coordinate, keeping the other two. For the new product A use
\[
           c,\quad \underbrace{1,\ldots,1}_{2r-2z_1},
                           \quad (\theta c)^{-1}.                            \tag{1}
\]
The last factor is the reversed path of the reflected **outward**
connector at the other end. The path is symmetric about the fixed
mirror, including all connector orders. Then
\[
                    |E_{\rm path} A-H|\le C D^2,                             \tag{2}
\]
where \(D^2\) may be the sum of the squared old plaquette chords
in a fixed box containing all the paths for this replacement.
Here r is bounded, so this uses only a bounded number of terms.

To see the cancellation, take a local tree gauge in that box,
making old links \(1+O(D)\) by fixed plaquette fillings. All
first-order changes are sums of signed edge changes. The
normalization of an averaged path has only quadratic effect since
the paths are unit and differ by \(O(D)\). Thus to compute the
linear coefficient in H one may correlate the random paths of
the r factors in any manner retaining the necessary marginal
edge counts. Choose a common z and common connector order at
**every** endpoint, including both ends of each step. Their
linear coefficient is unchanged because the linear formula uses
only the two connector marginals separately and the middle
displacement. Interior connectors now cancel. We have the path
with initial c, a straight run of \(2r\) at shift z, and the
inverse of c at the end.

One more change is needed to give true reflection symmetry.
Split the straight run at the mirror. The two portions have
lengths \(r-z_1,r+z_1\) and meet at transverse shift \(z_\perp\).
In the second portion including its connector replace z and c
by \(\theta z,\theta c\). This leaves the meeting point fixed
and the marginal distribution of that portion unchanged.
This is exactly (1). The two portions may be correlated because
only the linear coefficient has to agree. Fixed path lengths
bound all dropped products by \(C D^2\). A gauge change at the two
outside endpoints preserves (2). Equivalently for large D use
the trivial bound two after increasing C.

## 2. Descending to a truly split path

Keep the middle twelve level-\((k-1)\) straight links in (1)
as the next strip. There is room because \(r-|z_1|\ge11\).
Repeat (1) with fresh random choices until reaching level zero.
The resulting product \(H'\) splits into a first half B and the
adjoint of its reflection. The construction is an identity of
paths and supports for every fixed choice of the random parameters.
At a given stage all retained outer parts in (1) have intervals
at distance at least six new steps from the mirror. Each level-h
step in any direction uses data within twice its length of its
interval in abstract coordinates: at a descent the possible
excursion beyond the parent interval is at most one child length
per coordinate, and the lengths decrease geometrically. Thus
all retained outer factors use only their own closed sides.
At level zero use straight physical products with endpoints
respecting the mirror. The conclusion applies also when the
abstract axis is embedded by spacings one or two if this
embedding itself respects the reflection. The opposite cut is
assumed far enough away, as in the applications below.

Let G be an event on which the required unit and smallness
hypotheses hold. For a probability law \(\zeta\) suppose
\[
             E_\zeta[{\bf1}_G d_h(x)^2]\le M^2
                       \quad(0\le h<k)                                       \tag{3}
\]
for every needed origin, where \(d_h\) is the largest of the
three chords there. Then
\[
        E_{\zeta,{\rm path}}[{\bf1}_G |H'-H|^2]\le C k M^2.                  \tag{4}
\]
Indeed at each stage condition on the preceding choices, apply
(2) between the unchanged outer factors and telescope the
**means**. The expected error at that stage on G is at most
\(C M^2\) by (3), since all positions for fixed choices are
independent of the field. On G the original and final products
are unit, so for each field
\(E_{\rm path}|H'-H|^2=2(1-\operatorname{Re}((E_{\rm path} H')\bar H))\).
This proves (4), without assuming that different scales give
independent field fluctuations.

A circular version uses two disjoint twelve-step strips around
the two mirror sites of a sufficiently long level-k winding,
leaving the intervening steps unchanged. Assume the initial
winding list itself respects the two reflections. Use independent
choices at the two strips. The real trace f changes to
\(f'=\operatorname{Re}(B\overline{\vartheta B})\), with
\(\vartheta\) reflection exchanging the two halves. Because the
two strips use symmetric paths, B and its reflection use only
their own closed halves. On G
\[
               E_{\zeta,{\rm path}}[{\bf1}_G |f'-f|^2]
                                    \le C k M^2                               \tag{5}
\]
by (4) separately on the strips and cyclic invariance of the
real trace. In this statement the two sites are the fixed planes
of the same reflection on the torus.

## 3. The cost of losing part of the law

For the vacuum law \(\mu\) at a spatial site reflection, take
a real three-vector v measurable in one closed half. The reflected
pair has the conditional law of two independent copies at given
boundary data, first on the finite periodic cylinder. We have
\[
                      \Pr_\mu(\langle v,\vartheta v\rangle\ge0)
                                      \ge1/4.                                \tag{6}
\]
For a finite set of vectors, connect pairs with strictly negative
inner product. A clique has at most four vertices. Indeed five in
three dimensions are affinely dependent. Splitting a dependence
of coefficient sum zero into its two nonempty sides gives equal
vectors whose inner product with each other is strictly negative.
For any probability weights on the vertices the ordered edge
mass is at most \(3/4\): merge the weights of two nonadjacent
occupied vertices onto whichever has larger weighted neighbor
mass, which cannot decrease the edge mass. End on a clique and
use the bound on its size. For an arbitrary law use empirical
weights on N independent samples and take expectations. The
ordered edge mass has mean \(1-1/N\) times the probability of
a strictly negative dot product. Let N tend to infinity and
then integrate the conditional assertion. A regular tetrahedron
attains the bound.

Similarly for a unit quaternion B determined by the first half,
\[
          E_\mu\big[\operatorname{Re}(B\overline{\vartheta B})^2\big]
                                      \ge1/4.                                \tag{7}
\]
The conditional second moment matrix of B is positive with trace
one in four dimensions, so the trace of its square is at least
\(1/4\). If necessary normalize a subunit B, choosing one at zero.
The change has no effect where all links are unit. The statements
for the cylinder follow by total variation convergence of the
fixed spatial slice, also with independent noises. Conditional
independence on a finite torus follows by conditioning on
boundary links and noises, as in [SquareExclusion](SquareExclusion.md)
§4. Each Wilson plaquette then lies in a closed half.

In particular a submeasure \(\nu=w\zeta\le\mu\) with
\(w>3/4\) bounded away from \(3/4\) cannot see the dot product
strictly negative with probability tending to one under
\(\zeta\). Nor can the real winding tend to zero in \(L^2(\zeta)\).
Both conclusions hold also after averaging over any independent
route choices for which the halves are reflected for **each**
choice. There is no independence assertion under \(\zeta\).

## Checks

Run **check_mirror_average.py**. It enumerates every signed
edge coefficient for \(r=12,13,25,37,49,61,73\), checks the
supports, and tests the mean and mean square with noncommuting
quaternions. A straight refinement alone changes the linear
coefficient. The script also checks the reflected embedding
for even lengths including those near powers of two.
**check_shifted_slices.py** includes both sharp \(1/4\) examples.
