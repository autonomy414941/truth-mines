# Mask 799: author checkpoint, incomplete

The H7 witness a is present and cannot be the exact center
at multiplicity seven. Descending through H11,...,H7
shows that the least positive valuation among the noncenter
unit-side roots is at least 1/7: at a smaller scale all
low coefficients would have valuation >=1+(5-j)rho and
could not balance X^12. Newton polygon then gives rho=1/7.
At that scale, Q is the length-12 outer residual polynomial.

If a is outer, orient a=1. Writing q1,...,q5 for the positive
low coefficients, H7 gives K=7q1+16q2+5q3+6q4+12q5,
and q0=-K-sum(q1,...,q5). The author checks now cover the
case of at most two additional outer low witnesses. For one
additional witness, the two apparent rank failures are both
the H8-only additional configuration and the integer
resultants exclude them. For two additional witnesses,
the bivariate projection and exact normalized lifts handle
the ordinary cases. Four zero-constant exceptions require
actual center versus a residual-zero noncenter root to be
distinguished, plus partitions at repeated nonzero roots.
Those tests have 168 leading and 216 full-rank subsequent
rejections.

If a is inner, q0=q1=0 in outer residue: subtract the
E(a)=0 condition from the H7 condition and divide by the
actual nonzero a. With exactly one other low outer witness,
b alone contradicts q1=0. A lone c or d gives exactly two
or three strictly inner roots, respectively, and the weighted
inner degree-two or degree-three Hasse systems are empty.
A lone e gives four inner roots. The degree-four profile
has three layouts. Its quartics are simple and have
nonzero constants. r=e is a true outer alias; u is
inner since the alternative outer residue 2e is not a
root. The first H1 valuation forces u!=d and s=2/7.
Ten rational/extension layouts then reject at the first digit.

If all low witnesses are inner, the weighted inner quintic
has nine actual residue profiles. For four or five distinct
nonzero labels, the quintic factors by the known labelled
roots, and its x^4 coefficient eliminates the spare root
or one label; this avoids a large unsplit Groebner job.
Two profiles have a=0 in the inner scale but the residual
zero root is simple; the exact H7/E difference at nonzero
a would require a double residual zero, so they fail.
Six squarefree nonzero-constant profiles require only
s=1/3 or s=1/2 with r=e, s=1 with r!=e, or the mixed
s=2/7 case with u outer. There is no distinct-residue
reflected u in the H1 quadratic zero locus. The 246
exact regular layouts reject. In the mixed case a first
linear H1 term at the inner scale balances the sole outer
quadratic. The e=1 computation uses p itself as the
uniformizer and puts K into the normalized witnesses,
so no large coefficient modulus is passed to the native
int wrapper.

The last quintic profile has a=1, c=0 and b,d,e at the
double residue 14. Introduce both roots x,y of its local
quadratic; a divided difference is necessary even when
the actual roots coincide. After normalizing by the
actual nonzero a, the Jacobian in x,y has full rank. The
first two deformation sources of the normalized quintic
are t P6 and (t^7/19) X^12/16. The low-coefficient change
from the unit of the X^5 coefficient only multiplies
the leading equations, so does not change these first
projected sources. The two possible cokernel coefficients
are (14,3) and (13,9); both are nonzero, forcing s=1/6 and
K=t^6/19=14 or 17. The same full-rank shape gives all
normalized root corrections of order at least t. Thus
u cannot be outer, because r-e is then of valuation at
least 2s>2/7. Of the 48 lifts, 20 fail at leading order
and 28 fail at the first exact digit. The latter need the
normalized-by-the-actual-a argument: in the less constrained
fixed-uniformizer system the leading Jacobian keeps a radial
kernel. A change of the unit K beyond its residue only
changes the common normalization at that digit, and
cannot enter the first relative-order source. Thus the
fixed-scale first-digit inconsistency is not being used
to reject an unchecked fractional deviation.

Remaining for 799: outer a with three or four other outer
low marks, and inner a with at least two outer low marks.
In the latter, if b is inner then q2=0 (otherwise the
inner quadratic is impossible); if c is also inner and
two marks are outer, q3=0 as well. The b-inner outer
profiles reduce to (c,d,e)=(1,0,13) and (1,1,7).
The case (1,1,7) has simple d,e and no reflected u root,
so the H1 cubic of the true grouped aliases is nonzero.
The (1,0,13) profile and the outer-b branches need more work.

This is not a complete mask elimination, independent
certificate, Lean proof or Ready submission.
