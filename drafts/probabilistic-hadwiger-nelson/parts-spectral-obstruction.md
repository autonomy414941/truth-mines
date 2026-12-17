# An edge-weight obstruction in a Parts interval witness

[Parts, arXiv:2303.14722v1](https://arxiv.org/abs/2303.14722), Section 2
and Table 6, reports that the hexagonal-lattice interval graph with
\((m,a,b)=(30,169,199)\) is not six-colourable. We reconstruct the drawing
with \(|u|,|v|,|u+v|\le30\), lattice basis making a \(60^\circ\) angle,
and scale \(1/13\); edges have squared lengths \(k/169\) for
\(169\le k\le199\). This gives 2,791 vertices and 132,558 edges,
including 17,586 of exact unit length. We do not independently certify
the claimed ordinary non-six-colourability, which is not needed here.

**Result.** For this fixed drawing, and in fact for every finite graph drawn on the same triangular lattice of spacing \(1/13\) with edge lengths in \([1,\sqrt{199}/13]\), the
[joint Bessel test](near-unit-period.md#a-finite-witness-with-a-quadratic-error-tolerance)
cannot certify \(\chi(\mathbb R^2)=7\) with any nonnegative individual
edge weights, even with any real unit multiplier and any finite number of
the nonnegative-correlation multipliers. This does not address other
lattice scales, other lengths, or other tests.

## A periodic certificate for all edge weights

Use the quotient of the triangular lattice by the periods \((18,12)\)
and \((-12,24)\) in integer lattice coordinates. Its order is 576.
The [period label string](parts-period-coloring.txt) defines a six-labelling
on the quotient. To colour any fixed finite drawing on this lattice,
choose a uniform quotient translation and independently an element of the
12-element dihedral group of the triangular lattice. Apply that symmetry
to the drawing before translating and reading the colours. For a fixed
edge displacement, the resulting expected agreement is the quotient
mean further averaged over its displacement orbit; different directions
of the same length need not be in the same orbit. The random action does
not require the period lattice itself to respect the symmetries.

The exact quotient enumeration has no monochromatic directed edges
except on squared-length shells 192, 193 and 196. Counting half the
orientations, the totals are 12, 20 and 18. The smallest orbit sizes on
these shells are respectively 6, 12 and 6. Thus the probability for any
one edge in each active shell is at most \(12/(576\cdot3)\),
\(20/(576\cdot6)\), and \(18/(576\cdot3)\), respectively; on the other
shells it is zero.

Take a root \(z\in(5.52,5.53)\) of \(J_0\) and use the radial spectral
measure of the sum of two independent uniform plane vectors of length \(z\).
Its transform is \(F(r)=J_0(zr)^2\), with \(F(1)=0\) and \(F(r)\ge0\)
for all \(r\). On \([5.52,6]\), \(-J_1>1/4\): the alternating series
certifies \(J_1<-27/100\) on the mesh of size \(1/100\), and
\(|J_1'|=|J_0''|\le1\) by the circle integral formula. The series for
\(J_0\) verifies the root bracket. On each active shell \(k\), \(zr<6\)
and
\[
 F(r)\ge\left(\frac{552}{100}\frac14
                     \frac{k-169}{169(209/100)}\right)^2.
\]
These lower bounds exceed each of the displayed orbit probability
upper bounds. Therefore, for any nonnegative edge weights, the
expected monochromatic weight of the random six-labelling is at most
\(\sum_e w_e F(r_e)\). The six-label minimum is no larger. On the other
hand, integrating the joint Bessel test expression against the feasible
measure gives a value at least \(\sum_e w_e F(r_e)\), because \(F(1)=0\)
and every other multiplier uses a nonnegative coefficient and a nonnegative
\(F\). Hence the supremum cannot strictly separate the six-label minimum.

Run the exact checker:

    python3 drafts/probabilistic-hadwiger-nelson/verify-parts-period-obstruction.py

It checks all 13 displacement orbits, enumerating all quotient translates,
and verifies the Bessel bounds and probability comparisons in rational
arithmetic.

## A first-root certificate for length-shell weights

A separate finite-labelling certificate checks the weaker statement
when weights are constant on each shell. It uses a different root and
does not require the periodic assignment.

Let \(z\) be a root of \(J_0\) in \((2.4,2.41)\). Take \(\nu\) to be
the law of the length of the sum of two independent uniform plane vectors
of length \(z\). The direction average of their characteristic function
gives \(\int J_0(r\rho)\,d\nu(\rho)=J_0(zr)^2=:F(r)\).
In particular \(F(1)=0\), \(F(r)\ge0\), and \(\nu\) has mass one. Thus the
one-variable upper bound in the joint test is always at least
\(\sum_e w_e F(r_e)\), by integrating its defining expression against
\(\nu\). The law \(\nu\) is a feasible scalar test measure, not a claimed
six-colouring of the plane.

On \(t\in[2.4,2.62]\), the first four terms of the alternating series for
\(J_1(t)\) give the lower bound
\[
       t/2-t^3/16+t^5/384-t^7/18432 > 23/50.
\]
The polynomial decreases on this interval (bound its derivative
termwise at the appropriate endpoints), and its value at \(2.62\) is
strictly greater than \(23/50\). In the series tail beyond the truncation
the terms decrease. The same alternating bounds for \(J_0\) verify the
root bracket. For \(r=\sqrt{k/169}\) in the drawing, \(zr<2.62\)
and \(r+1<2.09\). Consequently, by \(J_0'=-J_1\),
\[
    F(r) \ge \left(\frac{12}{5}\frac{23}{50}
                 \frac{k-169}{169\,(209/100)}\right)^2 .
\]
The accompanying explicit six-labelling has 122 monochromatic edges
total and no monochromatic unit edge. On every shell, its monochromatic
edge count is at most the displayed bound times the number of edges.
Therefore its monochromatic weight is at most \(\sum_e w_e F(r_e)\)
for all nonnegative shell-constant weights. The minimum monochromatic
weight for six labels is no larger still, preventing the strict
separation the spectral certificate requires.

Run \`python3 drafts/probabilistic-hadwiger-nelson/verify-parts-spectral-obstruction.py\`.
It enumerates all unordered vertex pairs, checks the explicit label
string, and verifies the root and derivative bounds and each integer
shell inequality with exact rational arithmetic. Printed decimal
values are informational only.

## Adding triangle inequalities and the unit wheel constraint

The squared-Bessel measure above is not a possible six-colour
agreement function even at the pair-statistics level. For any
colouring, disagreement is a pseudometric, so \(1-F\) obeys the
triangle inequality. The square has a nonzero quadratic term at
zero, which violates the triangle inequality on three equally
spaced points. Also, the centre and vertices of a regular unit
hexagon give the six-colour constraint
\(12F(1)+6F(\sqrt3)+3F(2)\ge1\), by the pigeonhole principle.
The square at the second root violates this inequality.

There is nevertheless a replacement measure dominating the same
periodic label statistics while satisfying **all homogeneous pairwise multicut
inequalities**, all unweighted complete-configuration pigeonhole
inequalities for six labels, and the spectral atom lower bound \(1/6\)
of a stationary six-labelling.
This does not assert the full consistency of the replacement
measure with every finite six-colour constraint.

Let \(z_1,z_2\) be the first two positive arguments of negative
local minima of \(J_0\). Define
\[
 B_j(r)=\frac{J_0(z_jr)-J_0(z_j)}{1-J_0(z_j)},\qquad
 B(r)=\tfrac9{10}B_1(r)+\tfrac1{10}B_2(r),\qquad
 G(r)=\tfrac2\pi\arcsin B(r).
\]
The root brackets and bounds for \(J_1=-J_0'\) are checked by
alternating rational sums. They identify the first three positive
zeros of \(J_1\): \(J_1>0\) on \((0,14/5]\) by its first two
alternating terms, and consecutive positive zeros are separated by
more than \(\pi\). For the latter fact, \(w=\sqrt t J_1(t)\) solves
\(w''+(1-3/(4t^2))w=0\); integration by parts and the Dirichlet
Poincaré inequality between zeros give the stated separation.
The three checked brackets are near \(3.8317,7.0156,10.1735\).

The function \(J_0(t)^2+J_0'(t)^2\) is nonincreasing for \(t>0\)
by the Bessel equation, so \(z_1\) is a global minimum. The second
mode \(B_2\) is nonnegative for \(r\ge 7.01560/z_2\): \(J_0\)
decreases from the intervening positive extremum to \(z_2\), and
its absolute value never exceeds \(-J_0(z_2)\) afterwards. For
\(r\le7/10\), the checked bounds give \(B_1(r)> (2/5-3/20)/(141/100)\);
also \(B_2(r)\ge-1\). Hence \(0\le B(r)\le1\) on the whole
domain and \(B(1)=0\).

Each \(B_j\) is a positive mixture of the constant kernel and a
circular Bessel kernel of total mass one. The nonnegative power
series of arcsine, with coefficient sum \(\pi/2\), therefore
makes \(G\) a positive-definite radial probability transform (take
convolution powers of the corresponding plane spectral measure).
Its spectral atom at zero is at least \(2/\pi\) times that of \(B\),
by the linear coefficient alone. The checker confirms this lower
bound exceeds \(1/6\). Moreover \(1-G(r)=(2/\pi)\arccos B(r)\):
since \(B\) is a normalized positive-definite kernel, this is the
scaled spherical angular distance between unit Hilbert feature
vectors, and is a pseudometric. For finitely many of those vectors, a uniform random
hyperplane in their finite-dimensional span cuts two vectors with
probability \(\arccos(B(r))/\pi\). Thus \(1-G\) belongs to the cut cone
on every finite configuration, as twice the mean of its cut vectors.
In particular it satisfies all homogeneous inequalities valid on
pairwise multicuts, because such inequalities hold on binary cuts.

Let \(a_B\) be the origin atom of \(B\). Summing the spectral
representation of \(B\) over all ordered pairs of \(n\) points gives at
least \(a_B n^2\), as every frequency contributes a squared modulus.
Subtract the \(n\) diagonal terms and use \(G\ge(7/11)B\) on every
off-diagonal pair. The sum of \(G\) over unordered pairs is at least
\[
          \frac{7}{11}\frac{a_B n^2-n}{2}
          \ge \frac{n^2/6-n}{2}+\frac{2n}{11}.
\]
The minimum number of monochromatic pairs among \(n\) points with six
labels is \((n^2/6-n)/2+s(6-s)/12\), where \(s=n\bmod6\).
For \(n\ge7\) the extra \(2n/11\) covers the correction, which is
at most \(3/4\). For \(n\le6\) the minimum is zero and \(G\ge0\).
The checker uses \(G\ge(7/11)B\)
to verify the wheel inequality and domination of all three nonzero
agreement orbits; all others have zero agreement, so they need no
further comparison. Run:

    python3 drafts/probabilistic-hadwiger-nelson/verify-parts-angular-obstruction.py

Thus adding these valid pair-level constraints alone to the radial
spectral certificate does not remove the obstruction for this
lattice and range of edge lengths. Constraints involving more
configuration information may still succeed.

The angular countermodel also fails a stronger constraint that is not
an ordinary cut-cone inequality: it has zero quadratic crossing
deficit at small lengths. See the
[stationary proper-colouring crossing bound](quadratic-crossing-deficit.md)
for the necessary positive quadratic deficit and the scope of the
remaining finite-certificate issue.

## The quadratic condition alone is insufficient

Even an arbitrarily large positive quadratic crossing deficit at
sufficiently small scales can be added to the countermodel while
keeping this lattice obstruction. The smallness threshold in this
statement is not uniform.

Start with a periodic seven-colour hexagon tiling strictly avoiding
an interval about one, obtained by scaling the usual hexagon tiling
slightly down from side length \(1/2\); see
[Voronov, arXiv:2304.10163v3](https://arxiv.org/abs/2304.10163),
Figure 1 and Corollary 1.1. For each \(M\), choose \(M\) disjoint
small squares in the interior of one tile, near a common open edge
with a tile of another colour. Recolour these squares with that
other colour, and repeat with the original period cell. Choose
them with positive mutual separation and positive distance from
all tile boundaries, and sufficiently close to the open edge that
each recoloured point is within \(\eta\) of an old point of its
new colour. Here \(2\eta\) is smaller than the forbidden interval
margin. Moving each newly coloured endpoint to such an old point
would convert any new monochromatic unit pair into an old same-colour
pair in the forbidden interval. Thus the modified map stays proper.
The squares can have arbitrarily small total area and summed
perimeter for each fixed \(M\).

Let \(H_M\) be the radial agreement of the modified map under
uniform translation modulo its period and uniform rotation, and
\(H_0\) the original agreement. Write \(A\) for the period cell
area and \(a_j\) for the side lengths of the squares. For shifts
smaller than the positive separation margins and all \(a_j\),
there are no cross terms between distinct squares. Removing a
square from its original colour changes that colour's overlap by
\(-2a_j^2+\gamma_j\); adding it to the other colour changes that
colour's overlap by \(\gamma_j\), since it is separated from all
old regions of that colour. Here \(\gamma_j\) is the overlap of
the square with its translate. Angular averaging gives
\(\gamma_j=a_j^2-4a_jr/\pi+r^2/\pi\) by the rectangle overlap formula.
Consequently for all sufficiently small \(r\),
\[
 H_M(r)-H_0(r)=
       -\frac{8\sum_j a_j}{\pi A}\,r+\frac{2M}{\pi A}\,r^2.
\]
For each map the discrepancy's linear slope exists by finite
perimeter, and the crossing excess of the original map is
nonnegative. Thus the discrepancy of \(H_M\) has quadratic excess
at least \(2M/(\pi A)\), after subtracting from its new linear slope
as in the crossing bound.

Now replace \(G\) above by
\(F_M=(19/20)G+(1/20)H_M\).
It is a nonnegative radial probability transform, with \(F_M(1)=0\),
and its disagreement is still in every finite cut cone: for \(H_M\),
a multicolour disagreement is half the sum of the colour-class cuts.
The rational checker verifies that multiplying the lower bounds
for the \(G\) orbits and its origin-atom estimate by \(19/20\) still
suffices. The complete-configuration bound also remains valid:
\(\sum_{i<j}F_M\ge (19/20)(7/11)(a_B n^2-n)/2\); its
quadratic coefficient exceeds \(1/12\) and the saved diagonal
term is at least \(2n/11\), enough for the six-colour integer
correction when \(n\ge7\). For \(n\le6\), nonnegativity suffices.
The same orbit domination and failure of individual edge weights
in the lattice spectral test therefore hold. Meanwhile the new
quadratic crossing deficit coefficient is at least
\(M/(10\pi A)\), since that of \(G\) tends to zero.

This mixture does not come from a demonstrated stationary
six-colouring. It only shows that a prescribed quadratic
coefficient without scale control, along with the preceding
pair inequalities, cannot certify seven colours via this lattice.
