# Mask 575: author checkpoint on distinct angular witnesses

Over F19, normalize the repeated nonzero angular H12 witness f=1.
For a≠0,1 let D(a) be the determinant of the two equations Q(a)=H7(a)=0
after eliminating K and q0 with Q(1)=Q'(1)=0. This splits into
a=9,10, one irreducible degree-nine orbit, and the nonsingular chart.
All eliminants express necessary conditions only; the final witness
checks use the actual angular leading polynomials.

For D≠0 and d,e≠1, the four-variable dense projection treats both
marked-root equations and H8/H9 root existence separately. The combined
projection gcd is a positive power of a-d. The four two-variable atlas
modes (d=1, e=1, d=a, e=a respectively) give one common (a,e) in mode 0.
Actual Q/H8/H9 gcds establish a=e, b=d=f=r=1, c=2+10a,
K=8+11a, a²+9a+7=0. The angular multiplicities are (1,2,1) at a,1,c.
The exact first correction in the ramified degree-six ring rejects all
eight permitted alias partitions, with full column rank in each.

The singular linear/d=9, quadratic/d=10, and irreducible degree-nine
calculations are separate. In the two nonconstant coefficient pivots,
the only excluded-denominator root is e=a; e=1 is also treated
separately. The exceptional-point checker reconstructs the cubic in d
in degree 54 or 6, using irreducible X^54+X+18 or X^6+X+3 respectively.
The only free q2 corner (a,e,d)=(9,9,1) rejects by a unit resultant gcd.
The a=10 pivot forces e²−2e−12=0 and gives a unit final gcd.

Use Python/SymPy shape generators and C++20/FLINT projections in source
order, with corresponding logs as inputs. The degree-six lift uses the
earlier shared native exact-ring helpers. This is an author checkpoint,
not an independent certificate. The full mask remains open at the
all-inner angular triple-zero cluster, and mask 895 remains open.
