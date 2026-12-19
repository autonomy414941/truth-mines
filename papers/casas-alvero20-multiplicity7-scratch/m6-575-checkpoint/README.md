# Mask 575 at multiplicity seven: author checkpoint

Use a,b,c,d,e,f for H7 through H12 and r for H16. The leading
exterior scale is 1/6 and E is K X^12+sum(q_j X^j), q6=-1.
The first H1 equation forces the exterior residues r=f.

If f is nonzero and a simple E root, the residue equality is an
actual equality. Once r=f, the successive H1 leading forms are
-2(e-f)^2, (d-f)^3, 7(c-f)^4, and -5(b-f)^5, with respective
weights 8,9,10,11. Simplicity makes each forced equality actual,
so none is just a congruence. The final weight-12 equation is
1-6K(a-f)^6=0. Normalize f=1 and substitute K from this equation
and q0 from Q(1)=0. Q(a)=0 and H7(a)=0 then have a unit gcd
over F19, even allowing extension residues.

If f=0 and q0 is nonzero, zero angular witnesses are the exact
center. The same cascade applies and forces b=c=d=e=f=r at the
center and a exterior. Normalizing a=1 gives the incompatible
K=16 and K=14.

If f is nonzero repeated, normalize f=1 and impose Q'(1)=0.
The c=d=e=1 residue cluster has unit gcd of the (a,b) resultant
with the b-root condition, so it is empty without assuming
actual equality. For at most two additional exterior low
witnesses (among a,b,c,d,e), the 16 small saturated systems
give one live profile (a,b,c,d,e,f,r)=(4,1,0,0,0,1,1), K=14.
Its angular zero is not an E root and its root at 1 is double.
Because e=0, equality r=f would contradict the H1 quadratic.
Thus b must be one of the two distinct roots f,r. Both
partitions reject at the first digit by full-column-rank
systems using the extra divided difference.

Further repeated-root charts and the all-inner weighted sextic
are not yet covered. The raw inner output is not a list of
distinct admissible profiles: its degenerate collisions and
zero coordinates still need to be removed. The naive job
completed r<=3 but did not finish r>=4 in its budget. The
alternate factorization at r=4 removes the two spare root
coefficients via the first two Viète equations before Gröbner
elimination. Do not treat an incomplete projection as an exclusion.
