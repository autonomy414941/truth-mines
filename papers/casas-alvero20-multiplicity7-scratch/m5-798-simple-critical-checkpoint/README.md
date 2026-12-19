# Mask 798 critical rho=1/7, simple nonzero-constant chart

This is a partial author-checkpoint, not an independent certificate.
The argument below applies when the marked nonzero residues that
coincide are simple and the normalized constant is nonzero. In
particular the repeated and zero-constant branches remain open.

At rho=1/7 write the leading E form, after scaling by 19 t^5, as
K X^12+psi(X)+q0, with K=t^7/19 modulo the maximal ideal.
The positive coefficients of psi are, in descending order,
-3, -2e, 8d^2+3de, -5c^3-4c^2e-4cd^2+8cde, and
3b^4+7b^3e+(d^2-2de)b^2+(7c^3-2c^2e-2cd^2+4cde)b.
The first H1 root forces the residue of r to equal e; in this
chart it is also an actual alias, including when both are the
exact center. Degree-two H1 at the next weight gives
(u-d)(u+d-2e)=0. Subtracting 14H1 from E(0) cancels the
degree-two coefficients after aliasing, and its cubic term
then gives (c-e)(8c^2+3ce-5d^2-9de+3e^2)=0.

If u=d, those two roots also alias exactly, so H1 degree
three itself vanishes. Combining with the preceding cubic
forces c=d=e: the branch c=e gives 6(d-e)^3, and the conic
branch with e normalized to 1 has Groebner basis
c^2-2c-3d^2+6d-2, (d-1)^3; with e=0 it has
c^2-3d^2, d^3. Thus all the high marks alias, and the
integer resultants in the shallow checkpoint exclude them.

If u+d=2e with u!=d, the cubic gives c-e=eta(d-e),
where eta is zero or eta^2=3. For e=0 orient d=1; its
six finite profiles all reject in digit 1. For e!=0 orient
e=1. If d,u are nonzero, compare the equations at d,u
to eliminate K and q1 with polynomial divided differences
by X-1. With eta=0 the projection resultant in d has
degree 196 for nonzero b, plus a smaller projection for
b=0; the denominator cannot vanish on an admissible d.
For eta^2=3, c distinct and nonzero adds a degree-15
condition in d-1 over the quadratic field, with its norm
used for complete field extraction. This gives no valid
layouts. The c=0 exception is included. The eta=0 atlas
gives 18 profiles, including a degree-124 residue field:
four reject at digit 2, and the remainder at digit 1.
The two charts d=0 and u=0 together give 14 more profiles:
12 reject at digit 1 and two at digit 2. In these checks
the normalized E differences and H1/E combinations have
full column rank, ruling out fractional preceding digits.

The scripts reconstruct the fields and roots from the
projections and normalize the denominators before the
lifting. The optional native ring changes only coefficient
multiplication and was checked against the earlier exact
ring on 30 dense products; it is not an independent proof.

At q0=0, if every mark other than b has residue zero and
b is outer, orient b=1. Then Q(1)=K+3-3 contradicts K!=0.
Thus the all-low-zero branch at q0=0 is genuinely inner;
it cannot be silently identified with actual center aliases.
