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
