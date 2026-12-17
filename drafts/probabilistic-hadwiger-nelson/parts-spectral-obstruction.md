# A shell-weight obstruction in a Parts interval witness

[Parts, arXiv:2303.14722v1](https://arxiv.org/abs/2303.14722), Section 2
and Table 6, reports that the hexagonal-lattice interval graph with
\((m,a,b)=(30,169,199)\) is not six-colourable. We reconstruct the drawing
with \(|u|,|v|,|u+v|\le30\), lattice basis making a \(60^\circ\) angle,
and scale \(1/13\); edges have squared lengths \(k/169\) for
\(169\le k\le199\). This gives 2,791 vertices and 132,558 edges,
including 17,586 of exact unit length. We do not independently certify
the claimed ordinary non-six-colourability, which is not needed here.

**Result.** For this fixed drawing, the
[joint Bessel test](near-unit-period.md#a-finite-witness-with-a-quadratic-error-tolerance)
cannot certify \(\chi(\mathbb R^2)=7\) with nonnegative weights constant
on each length shell, even with any real unit multiplier and any finite
number of the nonnegative-correlation multipliers. This does not address
arbitrary individual edge weights, other drawings, or other tests.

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
