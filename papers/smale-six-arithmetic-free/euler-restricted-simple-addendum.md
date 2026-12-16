# The Euler primary branch has a regular simple restricted Hessian

For any three positive primary masses and any collinear planar central
configuration of the primaries, every physical restricted equilibrium
has invertible Hessian with distinct eigenvalues. Thus the main
manuscript's regular-simple criterion applies to the Euler branch for
arbitrary fixed primary masses. The six-body implication is local to
this heavy limit and depends on the parent small-mass argument. It
does not cover equilateral primary limits or the full mass space.

## Regularity

Write \(X_i\) for the three ordered primary abscissae, \(C\) for their
mass center, and \(\lambda>0\) for their central multiplier. The test
potential is \(\lambda((x-C)^2+h^2)/2+\sum_i m_i((x-X_i)^2+h^2)^{-1/2}\).
Off the axis, the change \((x,h)\mapsto(x,v)=(x,x^2+h^2)\) is
locally invertible. The quadratic term becomes affine; the other terms
are strictly convex functions of the positive affine forms
\(v-2X_ix+X_i^2\), whose gradients span the plane. The Hessian
is therefore positive definite at any nonaxial test equilibrium.

At an axial equilibrium the Hessian is diagonal with entries
\(\lambda+2W,\lambda-W\), where \(W=\sum_i m_i/|x-X_i|^3\).
Insert the zero-mass test into the ordered primary line \(Y\), and let
\(Lz\) have entries \(\sum_{j\ne i}m_j|Y_i-Y_j|^{-3}(z_i-z_j)\),
with coefficients frozen. For successive differences \(\Delta\)
write \(\Delta Lz=B\Delta z\). In row \(i\) the coefficient of gap
\(k<i\) is the difference of sums of inverse-cube mass weights for
\(j\le k\), evaluated at \(Y_{i+1},Y_i\) in that order; it is
strictly negative when that set has positive mass. For \(k>i\)
the coefficient is the negative of the analogous difference for
\(j>k\), again strictly negative when that set has positive mass.
If the test is interior all these off-diagonal coefficients are
negative. The positive gap vector of \(Y\) is a
\(\lambda\)-eigenvector, so Perron–Frobenius on a positive scalar
shift of \(-B\) makes \(\lambda\) simple and strictly less than
every other real eigenvalue. The vector supported at the zero-mass
test is a \(W\)-eigenvector of \(L\) whose gap image changes sign.
Thus \(W>\lambda\). For an exterior test the extreme gap row has
diagonal \(W\) and strictly negative other entries; apply that row
to the positive \(\lambda\)-eigenvector to get the same strict
inequality. The two axial Hessian eigenvalues are therefore distinct
and nonzero.

## No scalar nonaxial Hessian

Translate the test abscissa to zero and scale its height to one.
Reflect the line if necessary so the ordered primary abscissae are
\(t=(-a,c,b)\) with \(c\ge0\). Normalize all masses and the
multiplier by a common positive scalar so that
\(q_i=m_i(1+t_i^2)^{-5/2}\) sum to one. The vertical test
equation gives \(\lambda=\sum_i q_i(1+t_i^2)\), and the Hessian
at the test is three times the \(q\)-weighted second moment
matrix of the vectors \((-t_i,1)\). Scalarity requires
\(\sum_i q_it_i=0,\ \sum_i q_it_i^2=1\), hence \(\lambda=2\).
Positivity gives \(a,b>0\), and interpolation gives
\[
(q_1,q_2,q_3)=
\left(\frac{1+bc}{(a+c)(a+b)},
\frac{ab-1}{(a+c)(b-c)},
\frac{1-ac}{(a+b)(b-c)}\right).
\]
Thus \(ab>1\) and \(0\le ac<1\). The horizontal test equation
says that \(p_i=q_i(1+t_i^2)/2\) and the actual mass weights
\(m_i=q_i(1+t_i^2)^{5/2}\) have the same barycenter, not that
either barycenter must be the test abscissa.

If \(a<1\), then \(b>1>a\). For \(M_j=\sum_i q_it_i^j\),
the covariance \(\operatorname{Cov}_p(t,t^2)\) is
\((2M_5+M_3(1-M_4))/4\). The monic cubic with roots \(t_i\)
computes these moments by recurrence. Substituting
\(X=a^2,Y=ac,Z=1/(ab)\) and multiplying the numerator by
\((aZ)^3\) gives polynomial \(g\) in the replay. It is strictly
positive when \(0<X,Z<1,\ 0\le Y<1\).

In the pairwise covariance sum of \(t\) with \(t^2\), the only
potentially negative term comes from \((-a,c)\) with \(c<a\).
For the covariance of \(t\) with \(f(t^2)\), where
\(f(s)=(1+s)^{3/2}\), each term is multiplied by the positive
divided difference of \(f\) on the two squared coordinates.
The positive pairs involving \(b\) have divided differences
at least the divided difference on \([c^2,a^2]\) by convexity,
since their squared intervals end at \(b^2>a^2\) and start at
either \(c^2\) or \(a^2\). This yields
\(\operatorname{Cov}_p(t,f(t^2))>0\), also when there was no
negative pair. Reweighting by \(f(t^2)\) gives the actual masses
and strictly increases the barycenter, a contradiction.

If \(a\ge1\), set \(d=a+c,e=b-c,s=a+b\). Subtraction of the
left and middle Euler equations and division by their gap yields
\[
\lambda=(m_1+m_2)/d^3-m_3(2b+a-c)/(e^2s^2).
\]
Apply \(\sqrt{1+a^2}\le a+1/(2a)\),
\(\sqrt{1+c^2}\le1+c^2/2\), and
\(\sqrt{1+b^2}\ge b\), the last in the negative term.
With \(X=a^{-2},Y=ac,Z=1/(ab)\), put
\(D=1+XY,E=1-YZ,T=Z+X\). The resulting upper bound is
\(A+X^{3/2}J-K\le A+XJ-K\), where
\[
\begin{aligned}
 A&=(Z+XY)(1+X)^2(2+X)/(2D^4T),\\
 J&=(1-Z)(1+XY^2)^2(2+XY^2)/(2D^4E),\\
 K&=(1-Y)(Z^2+X)^2(2X+Z(1-XY))/(T^3E^3).
\end{aligned}
\]
The polynomial \(2D^4E^3T^3(2-A-XJ+K)\) is strictly positive
on \(0<X\le1,\ 0\le Y<1,\ 0<Z<1\), so \(\lambda<2\).
This is again impossible.

## Exact replay and comparison

Run verify-euler-restricted-simple.py with Python and SymPy
without optimization. It checks the algebraic identities and
nonnegativity of every integer coefficient after substitution on
each of eight half-cubes. The substitutions are \(u/(2+2u)\)
or \(1-u/(2+2u)\) in each variable; clearing denominators gives
homogeneous Bernstein coordinates. The nonvanishing monomials
are constant on each product of open half-intervals and endpoints,
so strict positivity follows from one exact rational evaluation
per admissible stratum. This includes the seams, not just a grid.

Theorems 8 and 11 of [Moczurad–Zgliczyński](https://arxiv.org/abs/2109.09110)
give the many-light-body limiting equations and a continuation
theorem under nondegeneracy hypotheses, not this all-positive-mass
eigenvalue separation for the Euler primary branch. Equilateral
primary limits can have actual scalar sites, including for equal
primaries. No priority claim is made.
