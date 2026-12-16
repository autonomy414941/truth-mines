# A neighborhood of equal primary masses

**Draft corollary.** Normalize the positive primary masses
A,B,C to sum 3 by common mass scaling. Let v_1=(1,0) and
v_2,v_3=(-1/2, ±sqrt(3)/2). Put V=sum_i (m_i-1) v_i for
m=(A,B,C). For each *fixed* m with max(|V_x|,|V_y|)<=1/128,
the physical planar spectra have finite cardinality modulo
orientation-preserving similarity for all sufficiently small
positive trailing triples, without any ratio or arithmetic
condition. This explicit box contains the ordinary mass box
|m_i-1|<=1/256, sum m_i=3. The trailing-mass threshold is
not computed or asserted uniform over the primary mass box.

The exact result of this addendum is a restricted-Hessian
certificate. For the two-dimensional primary mass box it certifies
regularity and simplicity at every restricted equilibrium of every
primary shape, except at the equal-mass equilateral center itself.
At unequal triples the companion regular-simple Hessian theorem
candidate then applies. At the exception the preceding equal-primary
orthant addendum supplies the candidate. Thus the six-body conclusion
uses those analytic arguments and remains Draft. The purpose here is
to certify the actual input to the analytic result on an explicit set
of unequal fixed primary masses near the symmetric locus.

## Parameterization and exhaustive location certificate

Since sum m_i=3, m_i=1+(2/3)v_i dot V for each i, using
sum_i v_i=0 and sum_i v_i v_i^T=(3/2)I. In particular
|m_i-1|<=1/128 throughout the stated V box, since each
|v_ix|+|v_iy|<=3/2. Conversely the smaller ordinary mass box
maps into the V box, because V_x=(3/2)(A-1) and
V_y=(sqrt(3)/2)(B-C).

For the equilateral configuration take the indicated sites and
multiplier L=1/sqrt(3), with barycenter V/3. For all Euler
orders take the primary sites 0,t,1 and use the uniform bracket
from the companion quarter-Hessian verifier. All orders are
covered by the same independent labeled outer mass intervals
[1-1/128,1+1/128]; the true total is 3 and the barycenter
is computed using that exact value. Both distances and
multipliers satisfy the analytical exclusion bounds in the
earlier certificates (pair distances >1/4, 1/2<=L<20);
sites and barycenters lie in [-1,1]^2. A test point outside
[-4,4]^2 cannot balance its linear term (norm >=3/2)
against the attraction (norm <=4/9). At distance <1/64
from a primary, the primary's individual term is at least
(1/5) 64², greater than the sum of the bounded other
terms (the remaining distances exceed 15/64).
The integer dyadic verifier then checks every box and either
excludes a collision neighborhood, excludes force zero,
certifies invertibility and simplicity of the Hessian, or,
for the equilateral shape only, leaves it to the central
square [-1/28,1/28]^2. On this square the central chart
argument below replaces the simplicity test.

## The central chart and scalar-locus exclusion

Let x be the test position, d_i=x-v_i, r_i=|d_i|, and
F=L(x-V/3)-sum_i m_i d_i/r_i³. The test Hessian is H=D_x F.
On the full central square the subdivision certifies H-I
positive definite throughout the V box. At x=0 the exact
force is F(0)=(1-L/3)V, with norm <2/128. The energy
on the boundary of the central square is larger than its
value at zero: the Hessian lower bound gives
E(x)-E(0)>-||F(0)|| ||x||+||x||²/2 and the boundary
norm is at least 1/28>4/128. Thus there is a unique critical
point x_*(V) in the square, by existence of an interior
minimum and strict convexity. It depends analytically on V.
Moreover ||x_*||<=||F(0)||<2/128 by integrating H along the
segment from 0 to x_*. This sharper location is used in
enclosing the mass derivative.

At x_*(V), compute the derivative of the anisotropy vector
S(V)=(H_xx-H_yy,-2H_xy). In the column for V_j use
dm_i/dV_j=2 v_ij/3 and
x_*'=-H^{-1}[-(L/3)e_j-sum_i (dm_i/dV_j) d_i/r_i³].
Differentiate the trace-free pair
3 sum_i m_i/r_i^5 (d_ix²-d_iy²,-2 d_ix d_iy)
at that point by the same column. These are the derivative
formulae used in the verifier, with every expression
enclosed over the smaller location square and entire V box.
For orientation, at V=0 the derivative is a scalar times
the identity, with scalar
3-(45/2)(1-L/3)/(L+3/2)<0;
the calculation does not rely on a small-parameter truncation.

The checker verifies strictly positive row diagonal-dominance
margins >1 for -D S(V) for the full parameter box. Explicitly,
the negation of each diagonal component of D S exceeds the absolute
value of the off-diagonal component of the same row by >1.
This property is preserved when the matrix is averaged along
any segment in V (triangle inequality for the off-diagonal).
Consequently S is injective there: the difference of its
values equals the averaged Jacobian times the difference of
arguments, and that matrix is nonsingular. By equilateral
symmetry S(0)=0; hence the sole scalar Hessian in the
entire central chart is exactly at V=0, with all three
primary masses equal.

## Replay and limits

Run `python3 verify-near-equal-primary-hessian.py` (standard
library only). Counts (collision exclusion, force exclusion,
both invariants, central square) are (8,1048,182,4) for
equilateral primaries and (12,500,40,0) for the Euler orders;
maximum depths are 20 each. A surviving Hessian box need not
contain a root. The central convexity and derivative checks
are separate 32-by-32 spatial subdivisions and certify the
claimed inequalities for the full parameter box. The method
depends on the same standard three-primary shape classification
and prior restricted-equilibrium context documented in the
preceding addenda. It does not assert a new equilibrium count,
a numerical six-body threshold, a uniform threshold on a box
including the symmetric point, or a machine proof of the
six-body analytic reductions.
