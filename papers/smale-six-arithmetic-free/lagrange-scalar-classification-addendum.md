# Classification of scalar restricted Hessians on the Lagrange primary branch

For three positive masses at equilateral primaries, a noncolliding
restricted equilibrium has equal Hessian eigenvalues only at the
following primary mass ratios, up to permutation and common scaling:
\((1,1,1),(1,1,c_1),(1,1,c_2)\). Here \(c_1,c_2\) are the
algebraic ratios isolated in the existing reflection-axis certificate,
approximately \(3.575296474654\) and \(11.123992988303\).
All three are attained. This classifies repeated eigenvalues, not
zeros of the Hessian determinant.

Combined with the Euler addendum and the separate treatments of the
three scalar cases, it makes the small-light finiteness candidate
applicable to each fixed positive primary triple for which every
equilateral restricted equilibrium is nonsingular. No additional
scalar-Hessian mass exclusion is needed. This implication still
depends on review of the small-light compactness and continuation
arguments. The remaining determinant-zero family is different and
the full six-body problem is not claimed.

## From scalar Hessian to one symmetric polynomial

Take the equilateral side length to be one. Write \(z=\sum_i x_i P_i\)
for the test point in affine barycentric coordinates, \(\sum_i x_i=1\),
and put
\[
U=\sum_i x_i^2,\quad B=(3U-1)/2,\quad
v_i=P_i-z,\quad R_i=|v_i|^2=(1+U)/2-x_i,\quad
q_i=m_i/R_i^{5/2}.
\]
The central multiplier of the primaries is \(M=\sum m_i\), and
\(W=\sum m_i/R_i^{3/2}\). The test force equation is equivalent
by affine independence to
\[
(M-W)x_i=m_i(1-R_i^{-3/2})=q_iR_i(R_i^{3/2}-1).
\]
If \(x_i=0\), this forces \(R_i=1\). The opposite side line
intersects the circle of radius one about \(P_i\) only at its
two primary endpoints, contrary to noncollision. Thus every
\(x_i\) is nonzero.

The Hessian is \((M-W)I+3\sum_i q_i v_i v_i^\mathsf{T}\).
If it is scalar then \(\sum_i q_i v_i v_i^\mathsf{T}=kI\)
with \(k>0\). Contract this identity with the perpendiculars of
\(v_j\) and \(v_\ell\), where \(i,j,\ell\) are distinct.
Only the \(i\)-th term survives. The product of the two oriented
minors is \(-3x_jx_\ell/4\), while
\(v_j\cdot v_\ell=(R_j+R_\ell-1)/2=(B-R_i)/2\).
It follows that
\[
q_i=\frac{2k}{3x_1x_2x_3}x_i(R_i-B).
\]
Substitution and cancellation of \(x_i\) show that all three
values \(R_i(R_i-B)(1-R_i^{3/2})\) are equal; call the
common value \(F\).

If all \(R_i\) are distinct, each is a root of the monic cubic
\[
p(T)=T^3-(B+1)T^2+(B^2+B+1)T/3-D,\qquad D=R_1R_2R_3 .
\]
The coefficient identities follow by substituting the barycentric
formula for \(R_i\), using \(\sum x_i=1\). Each root must also
annihilate
\[
H(T)=(T(T-B)-F)^2-T^5(T-B)^2.
\]
Since the roots are distinct, \(p\) divides \(H\). The quadratic
coefficient of the remainder determines \(F\) as a polynomial
in \(B,D\). Substitute it into the constant and linear
coefficients and take their resultant in \(D\). Apart from a
nonzero scalar the result is
\[
(B-1)^8(B+2)^4\bigl(
B^8+4B^7-26B^6-308B^5+1459B^4-1028B^3-3662B^2+6232B-2591
\bigr).
\]

## Physical root exclusions and completeness

Here \(B\ge0\). At \(B=1\) the remainder forces \(D=0\),
a collision. The octic has exactly four real roots, one negative.
At the largest positive root the squared-distance cubic has negative
discriminant, contrary to real distances. At each of the two smaller
positive roots the first subresultant, or ordinary cancellation of the
quadratic terms, gives a rational formula for \(D\) in \(B\).
The resulting distance cubic has a real root \(R\) with \(0<R<B\)
and \(F<R(R-B)\). This contradicts the unsquared equation, which
requires \(F-R(R-B)=-R^{5/2}(R-B)>0\). In particular merely
squaring and counting the octic roots would not be sound.

Thus two \(R_i\) coincide. The corresponding \(x_i\), \(q_i\),
and \(m_i\) coincide by the displayed identities, and the test
position lies on their reflection axis. The previously established
complete positive-axis replay isolates precisely the three cited
ratios, retains the required distance signs and excludes the
other side of the apex. The equal-primary solution is the
equilateral center. The two unequal ratios are the separate
regular scalar sites analyzed in the angular addendum.
In fact the Hessian trace is \(2M+W>0\), so scalarity and
singularity cannot hold at the same site.

## Replay and prior art

Run verify-lagrange-scalar-classification.py for the resultant,
exact real root isolation, interval discriminant and unsquared
sign checks; run verify-symmetric-axis-events.py for the
reflection-axis specialization. The new replay uses only rational
intervals after polynomial elimination. No mass box or genericity
assumption is used in this classification.

[Figueras–Tucker–Zgliczyński, Theorem 6 and Sections 2.1 and 6.5](https://doi.org/10.1007/s10884-022-10230-6)
give the global eight/nine/ten equilibrium count and analyze the
singular-Hessian bifurcations, following the count by Barros and
Leandro. A positive scalar Hessian is not a bifurcation in that
sense, and the count does not classify its occurrences.
[Álvarez-Ramírez–Vidal](https://doi.org/10.1155/2009/181360)
study the symmetric-primary subfamily. Neither comparison is a
claim of priority.
