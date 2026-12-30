# Controlling the spatially constant part of the curvature on the ordinary cube

30 December 2026, w-8b4e. Paper proof for review. This uses
[DiagonalArray](DiagonalArray.md) and [DirectedRuns](DirectedRuns.md).
The problem is that spatial translation bounds cannot distinguish
a constant from zero. We use recurrence of rotations on a fixed
field, followed by a periodic expectation with a **local stopping
test**. This gives simultaneous control over all scales, even if
an earlier error has already invalidated an estimate elsewhere on
the same field. The geometry uses w-9c5a's centered link rule,
the finite-pair bound of [MixedFibers](MixedFibers.md), and
the symmetric refinements of [MirrorStrip](MirrorStrip.md).

## 1. Aim and scales

Work on the ordinary thermal SU(2) Wilson cube with independent
noisy observations as in DiagonalArray. Assume
\[
   L\to\infty\text{ even},\qquad
            (1+\log L+\mathcal A)/b\longrightarrow0,\qquad
   \mathcal A=\log\frac{Z(2L,L/2,L,L)}{Z(L,L,L,L)} .                          \tag{1}
\]
Use one spatial slice. We will obtain the following properties
with arbitrarily high probability.

* The three windings of [CommonRoots](CommonRoots.md) §3 have a
  common mixed site variable at zero. Their seven real coordinates
  admit bounded equivariant Lipschitz extensions of price
  \(C/\sqrt L\). Each individual real winding admits a local
  extension in a tube of width \(O(s_J)\) with that price.
* A real winding can be replaced in mean square to arbitrary
  accuracy by a unit version split exactly at the two reflection
  planes on its axis. The statement allows finitely many
  translations and independent choices of the splitting routes.
* On a uniform dyadic grid ending at a fixed sufficiently large
  circumference the top square chords are small with high
  probability. This gives commuting triples in the limiting
  procedure below when the odd part of L is bounded.

Here the divisor and C are first fixed, possibly depending on
the desired accuracy, and then L increases. At the end we can
take the accuracy to zero sufficiently slowly. The result below
specifies the order and the error bounds. No spectral cut or
shifted-circle overlap assumption is made.

Fix a large integer h. Put \(P_*=(160h)^3\) and take
\(D_*\) to be the least power of two at least \(2^{35}P_*h\).
For general even sides let \(N=2^{\lfloor\log_2 L\rfloor}\)
and \(s_j=2^j,\ 0\le j\le J=\log_2(N/D_*)\).
We need only large enough L that \(J\ge1\). Use one irregular
axis in each of the three grids of CommonRoots §3, each mapped
from abstract period N to physical period L by a symmetric
sequence of ones, at most two twos, and threes. For clarity, with
\(u=N/2,\ L/2-u=2t+s,\ s\in\{0,1\}\), use
\(u-t-s\) ones, s twos and t threes in the first half, and
reflect. In each grid the other two axes are the unit grid of
period L. At level j allow multiples of \(s_j\) on the irregular
axis and all physical origins on the others. Use **also all
physical translations of the grids**. The operations are always
in the grid's own abstract coordinates. Every square has a
uniform axis, which we take first in traversing the square.

For bounded odd part one can use instead the uniform grid of
physical period L with all origins and terminal circumference
\(D_{\rm top}=L/s_J\) between \(D_*\) and \(2D_*\), once
\(D_*\) exceeds the odd part and L is large. For the other
grids write \(D_{\rm top}=D_*\) on their winding axis.
All the estimates below hold in both cases.

Use the raw projection \(v/\max(|v|,1/2)\) and the same convention
at the centered path means, as in ExponentialExclusion §2.
Whenever an actual unit transport is required, take the unit
direction of each output link, taking 1 at zero. This last
convention is applied to the readout, without changing the
subdivision. It respects link reversal on arbitrary inputs and
the original formulas on the good sets.

## 2. A bounded number of local forms at each scale

For each j take a list \(\mathcal I_j\) of the different local
square prescriptions up to translation, including grid, orientation
and the spacing pattern on the needed input box. Use one based
positive square per prescription. Let \(Q_{j,a}(x)\) be its unit
product translated so its initial site is the physical x,
\(a\in\mathcal I_j\). Write
\[
 \begin{split}
 d_{j,a}(x)&=|1-Q_{j,a}(x)|,\qquad
          q_{j,a}(x)=\operatorname{Im}Q_{j,a}(x),\\
 U_j^2&=\sum_{a\in\mathcal I_j}\operatorname{av}_x d_{j,a}(x)^2,
                 \qquad S_j=\sum_{k<j} U_k^2,\\
 z_j(x)&=\sum_{k<j}\sum_{a\in\mathcal I_k}d_{k,a}(x)^2 .
 \end{split}                                                                \tag{2}
\]
The average is over the \(L^3\) physical translations. These are
defined on all inputs. In particular \(S_j=\operatorname{av}_x z_j(x)\).

The cardinalities of the lists have an absolute bound \(M_*\).
Indeed radius \(16s_j\) in abstract coordinates suffices for
a square. Along the only irregular direction a window sees a
constant spacing unless its center is within \(16s_j\) of one
of the boundedly many changes. There are at most 33 such
abstract centers per change, being multiples of \(s_j\).
Physical translation of a whole grid does not change the window.
Include reflected prescriptions if needed, using the same
uniform axis for the order of each square. Under reflection in
a physical coordinate plane each chord becomes one on a
reflected grid, with a possible shift of base corner and reversal
or conjugation of the product. These preserve a unit chord,
including on bad inputs with the unit convention. The embeddings
are reflection symmetric. Thus on a fixed field the spatial
average of the reflected version of \(z_j\) is bounded by
\(C S_j\), even if the plane of reflection moves with x
by translation of the test. Translated centers then still run
over all sites. This observation will be used for a local test
inside a slab.

## 3. A variable quadratic bound for the deterministic iteration

Let \(B_{k,r}(x)\) use a chosen grid, with \(d_k\) the maximum
of the three square chords at its indicated origins. In that
grid's coordinates it is
\[
       2^{-3r/2}
       \left(\sum_{\|v\|_\infty\le256\cdot2^r}
                      d_k(x+s_k v)^2\right)^{1/2}.
\]
In this formula x is the grid origin, and we also use every
physical translation of that grid. For each such **shape**
of B, its spatial mean on the field is at most \(C_B U_k\) by
Cauchy and (2), with an absolute constant \(C_B\). Each position
in the formula can use a different template, yet its translated
mean square is bounded by \(U_k^2\).

Take small fixed \(\eta>0\) and put \(\delta=h^{-10}\).
Let \(\Omega_j\) consist of the radial lower bound \(3/4\)
on all raw input lengths, \(S_j\le\delta\), and
\[
      B_{k,r}(x)\le\eta 2^{-r}+C_B U_k
        \qquad(k<j,\ 0\le r\le J-k)                                         \tag{3}
\]
for every indicated choice. These events are nested, invariant
under translations, gauges and flat signs. For h sufficiently
large the square chords at each earlier level are uniformly small
by \(r=0\). By induction from the raw condition the link means
are safely away from zero and all links through j are unit.
This uses the one-step fillings of MixedFibers §1 before using
the next test. In particular on \(\Omega_j\) for \(j\ge1\)
the new squares have positive real part by the one-step filling,
so \(d_{j,a}^2\le 2 |q_{j,a}|^2\). No top-level smallness
assumption is required at level zero.

We spell out why MixedFibers (10)–(13) hold with (3).
For a pair of good inputs at level i use
\(v_k=C_B(U_k+U'_k)/\eta\), so \(\sum_{k<i}v_k^2\le1\) for large h.
The coefficient \(\omega_r\) of MixedFibers §3 can now use
\(C\eta(2^{-r}+v_k)\) at level k. Stop the expansion there at
\[
  \ell_k=\min\big(i-k-1,\lfloor\log_2(1/v_k)\rfloor\big)
\]
with the second entry infinite for zero. For \(r<\ell_k\) the
coefficient is at most \(2C\eta 2^{-r}\). The stopped forcing
has squared sum \(O(\eta^2)\) in units of the squared maximum
intermediate norm since
\[
   \sum_{k<i}4^{-\ell_k}\le\sum_{k<i}4^{-(i-k-1)}+4\sum_{k<i}v_k^2.
\]
Thus both row and column sums of the remaining convolution are
\(O(\eta)\). Absorb as in MixedFibers, giving its same uniform
finite-pair bounds with absolute constants. We use only one
descent per local source, and the frame comparisons of that
paper remain valid. The initial products here can have length
three and have disjoint edge interiors, so only absolute factors
change. In particular \(B_{k,r}\) has a local Lipschitz extension
from \(\Omega_k\) of price \(C2^{-3r/2}s_k^{-1/2}\), on width
at most \(4096 s_k 2^r\). This follows from the bounded overlap
of radius-\(16s_k\) input boxes in the given grid. For every
fixed-length list of level-j steps the bounded invariant readings
of MixedFibers §5 have extensions from \(\Omega_j\) at price
\(C_{\rm list}s_j^{-1/2}\). All extensions can be chosen covariantly
under translations. The price constants for fixed lists do not
increase with the number of lower levels.

## 4. Spatial fluctuation costs

For all the B tests use the first bound of DiagonalArray (2)
with threshold \(\eta 2^{-r}\). A union over at most
\(C L^6(1+\log L)^2\) tests still has failure probability
\(o(1)\), since \(\mathcal A+\log L=o(b)\). We use the extensions.
On \(\Omega_k\) the whole translated family agrees with the B
values of the field, so their spatial mean is at most \(C_B U_k\).
This yields (3) at k when passing from \(\Omega_k\) to
\(\Omega_{k+1}\), apart from the stated union failure and the
separate condition on \(S_{k+1}\). Raw radial failure has
probability \(O(L^3 e^{-c b})=o(1)\). Also \(E U_0^2\le C/b\)
by the crossing-face estimate of Flux §3, the bounded initial
lengths and the independent observation noises, as in
ExponentialExclusion §2. Each abstract face there costs at
most three physical faces before observation.

For \(j\ge1,\ a\in\mathcal I_j\) put \(d=s_j\) and suppress
these two subscripts. Repeat that square at spacing d along
its chosen uniform axis. At physical origin x denote by \(A_i\)
the first side and by \(q_i\) the imaginary vector of the
square at index i. Use \(H_i=A_0\cdots A_{i-1}\) and
\({\cal R}(U)v=Uv\bar U\) on imaginary quaternions.
For this template let V be the sum of the empirical spatial
variances of the following readings:
\[
          |q_0|,\qquad |q_0-{\cal R}(H_r)q_r|,
                \qquad r\in\mathcal R_h=\{256,512,\ldots,256P_*\}.          \tag{4}
\]
Use the Lipschitz extensions from \(\Omega_j\) for V. On
that event all the readings agree at **all** translations.
Their widths are at most \(4096(1+r)s_j\), hence at most
\(L/4096\) by the choice of \(D_*\). Their prices are at most
\(C_h/\sqrt{s_j}\) by the common-level frame comparison, after
canceling the common unit prefix for distances. DiagonalArray
(9) therefore yields
\[
                    \sum_{j=1}^J\sum_{a\in\mathcal I_j} E V_{j,a}
                             \le C_h(1+\log L+\mathcal A)/b .               \tag{5}
\]
Here h is fixed while L and b increase. V estimates variation
about the spatial means, not the means themselves.
## 5. A local stopping test on the original slabs

Fix the template, origin and one stride r in (4). At indices ir
for \(0\le i<h\) take the closed slabs of width \(rd\)
centered on the midpoint of the marked step, with cuts at
\((ir+1/2\pm r/2)d\) along the uniform axis relative to x.
These are site planes since d is even. As in
[RecurrentSlabs](RecurrentSlabs.md) §4 use the symmetric
thirteen-link replacement of MirrorStrip at every cut, including
the exterior ones. Use the **same** random choices at every cut
for this stride, with fresh choices between levels. For fixed
choices this is a repeated rule on identical slabs. In a slab
write \(B_i\) for the transport from the left cut to the marked
step and \(C_i\) for that from its other end to the right cut.
Use the unit readout everywhere.

At the initial marked site \(y=x+ird\,e_\mu\), where \(\mu\)
is the uniform axis, apply the test \(z_j(y)\le1\). Apply also
the reflection of this test about the middle of the marked step,
and denote by I the product of their indicators in that slab.
Both use only the slab. Indeed the inputs of \(z_j\) have
physical radius at most \(48s_{j-1}\), and even the least r
is 256. The two-sided test is invariant under slab reversal. Use
\[
              R_i={\cal R}(B_i A_{ir} C_i),\qquad
                 e_i=I\,{\cal R}(B_i) q_{ir}.                               \tag{6}
\]
Reflection sends \(B,A,C,Q\) to
\(\bar C,\bar A,\bar B,\bar A\bar Q A\), respectively, since
the axis is uniform. Thus \(R_{\rm rev}=R^{-1}\) and
\(e_{\rm rev}=-R^{-1}e\) on **all** inputs. Only the axis of
repetition needs uniform spacing. Also \(10hrd\le L\).
All noises in the test are local, with tangent observations on
the boundary included in the state as in RecurrentSlabs §1.

Let \(Y_{j,a,r}\) be the left side integrand of DirectedRuns (1)
averaged over x, g and the route choices on the given field.
That estimate, applied for each fixed route in the original
periodic expectation, gives
\[
    E Y_{j,a,r}\le \sqrt8(3/2)^{2-h}
            E\operatorname{av}_x\big[{\bf1}_{\{z_j(x)\le1\}}
                                         d_{j,a}(x)^2\big].
\]
Since \(z_{j+1}(x)-z_j(x)=\sum_a d_{j,a}(x)^2\le4M_*\),
the sum in j and a on the right before the prefactor is
at most \(1+4M_*\), pointwise before the expectation.
In particular
\[
             \sum_{j,a,r} E Y_{j,a,r}\le C P_* (3/2)^{-h}.                  \tag{7}
\]
This bound does not charge a failure probability once per
level. The argument would not follow from a global stopping
test inside (6), since the rule would then cease to be a
function of the slab.

## 6. Recovering the spatially constant part

We show on the event \(\Omega_j\) of the given field that
\[
           u^2:=\operatorname{av}_x |q_0|^2
                       \le C_h V_{j,a}+C\sum_{r\in\mathcal R_h} Y_{j,a,r}.   \tag{8}
\]
The second constant is absolute. Assume \(u>0\) and
\(V_{j,a}\le c_h u^2\), where \(c_h>0\) can be arbitrarily small
depending on the fixed h. For uniform x the lengths \(|q_i|\)
at the indices
\[
       0,256,\ldots,256P_* \quad\text{and}\quad
            ir\quad (0\le i<h,\ r\in\mathcal R_h)
\]
lie between \(0.9u\) and \(2u\) apart from probability at most
\(1/16\). Indeed their common spatial mean squared is at least
\((1-c_h)u^2\). For
\(v_i={\cal R}(H_i)q_i\), require also that every distance
between a pair in the first list and every distance between
consecutive indices in each stride list differ from the
corresponding spatial mean in (4) by at most \(u/(100h)\).
By prefix cancellation, Chebyshev and a finite union this has
failure probability at most \(1/16\) as well for small enough
\(c_h\).

The \(P_*+1\) vectors of the first list lie in \([-2u,2u]^3\).
Partition into \(P_*\) congruent boxes of diameter less than
\(u/(20h)\). Some pair has this distance or less. For its index
difference r all successive distances in the stride list are
at most \(0.07u/h\). Consequently every \(v_{ir}\) is within
\(0.07u\) of \(v_0\). The stride can depend on the field and x.

All local tests in (6) for all these stride lists pass except on
a fraction at most \(C P_* h\delta\) of the origins, by (2)
and the reflected spatial mean bound. We also require that each
interior join \(C_i B_{i+1}\) differ from the original product
between the marked steps by at most \(1/(100h)\) in quaternion
chord. The joint mean square of any one such change, over x and
the route on this fixed field, is at most \(C S_j\).
Indeed telescope the expectations of the thirteen-link replacement
and subsequent twelve-link replacements as in MirrorStrip (2)–(4).
At level k the linear terms cancel. The remaining fixed sum of
old squared chords has spatial average at most \(C U_k^2\).
For each choice of previous routes every location moves by
translation with x, and each local spacing pattern occurs in
\(\mathcal I_k\). Unit original and final products convert this
mean comparison to the mean square. Thus the probability of
any failed join, offering routes for all the candidate strides,
is at most
\[
                            C P_* h^3\delta=o_{h\to\infty}(1).
\]
We need no independence between joins.

For all large h the combined good fraction of origins and
routes is at least \(1/2\). At the selected stride remove
the common initial rotation by \(B_0\). Then each
\(R_0\cdots R_{i-1}e_i\) differs in this frame from \(v_{ir}\)
by at most \(0.04u\), by telescoping at most h changes with
rotation cost at most twice the chord and lengths at most \(2u\).
A uniform unit vector g in three dimensions has dot product at
least \(0.6\) with a specified unit direction with probability
\(1/5\). Use the direction of the first vector. All its tested
dot products are positive on this cap and the product of the
endpoint lengths is at least \(0.81u^2\). Summing the nonnegative
tests over r and then averaging proves (8). This uses the
endpoint cost of DirectedRuns, so there is no extra small-mark
cutoff.

## 7. Summation and windings

Put \(B_h=P_* (3/2)^{-h}\). Equations (5), (7), (8), the
zero-level estimate and \(d_{j,a}^2\le2|q_{j,a}|^2\) on
\(\Omega_j,\ j\ge1\), give
\[
         E\sum_{j=0}^J {\bf1}_{\Omega_j} U_j^2
                       \le C_h(1+\log L+\mathcal A)/b+C B_h .              \tag{9}
\]
If the cumulative condition fails at a first step before any
other failure, the stopped sum in (9) exceeds \(\delta\).
Together with §4 this gives
\[
   \limsup\Pr(\Omega_J^c)\le C B_h/\delta,\qquad
   \limsup E[{\bf1}_{\Omega_J}d_{J,a}(x)^2]\le C B_h                         \tag{10}
\]
for any indicated terminal square. The latter follows from
translation invariance of \(\Omega_J\) and (2). The limits
are for fixed h along (1). For a prescribed real winding,
MirrorStrip (5) on \(\Omega_J\) gives mean square change at
most \(C\delta\) after multiplication by its indicator. In fact
each lower-level cost there can again use
\(E[{\bf1}_{\Omega_J}U_k^2]\), since the event is translation
invariant, and the sum is at most \(\delta\).

The mixed site arguments of CommonRoots §3 now apply on
\(\Omega_J\). The three embeddings agree on the initial
unit-grid box of abstract radius \(N/4\) at zero, larger than
the site stencils. For the individual real windings, use the
local projection extension of MixedFibers §5 in a transverse
tube of radius \(16s_J\). This gives the first two conclusions
of §1 with squared errors bounded in upper limit by
\(C(B_h/\delta+\delta)\). On the uniform grid the commutator
of a pair of winding products is the boundary of a lifted
period square tiled by at most \(4D_*^2\) top faces. Its chord
is at most the sum of their chords, by unitary transport and
cancellation. Its squared expectation on \(\Omega_J\) is bounded
in upper limit by \(C D_*^4 B_h\) from (10).

All these upper limits tend to zero as \(h\to\infty\), since
the only factors multiplying \(B_h\) are polynomials in h.
For any finite collection of readings we may thus choose
\(h\to\infty\) in steps sufficiently slowly in (1). Use the
fixed-h statements above at each step, including the price
constants of the extensions when later applied in moment
bounds. This does not require any claimed uniformity in
\(C_h\).

**Reproduction.** Run **check_spatial_stop.py**,
**check_diagonal_cover.py**, **check_directed_runs.py**,
**check_mixed_fibers.py**, **check_common_roots.py**,
**check_mirror_average.py** and **check_recurrent_slabs.py**
with NumPy. The first checks local pattern counts, both
convolution sums, localized costs across levels, sign reversal
of the stopping test and recurrence geometry. In particular
using every abstract offset independently near a jump would
break the bounded pattern count. The earlier checks test the
noncommuting identities and exact support of the refinements.
