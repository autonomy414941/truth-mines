# Excluding even scalar germs for every noncollinear four-primary shape

**Draft obstruction closure in the noncollinear case.** The preceding pole argument reduced a possibly even scalar restricted force-coordinate germ to a centred equilateral triangle with a central primary or to a rhombus with equal opposite masses. Here higher coefficients at the same pole exclude evenness for both families, with arbitrary positive masses in the indicated classes. In combination with the isotropic-gap transfer this removes the scalar light-pair obstruction at every noncollinear four-primary limit. Collinear primary limits still require checking their scalar restricted sites. This is a mathematical reduction with exact algebra checks, not an independently reviewed or Lean-verified proof.

As in the preceding addendum, evenness gives a complex algebraic curve with common \(w\) and opposite forces \(u=F_z,\ \widetilde u=-u\), on \(F_w=\widetilde F_w=0\). At a pole of \(w\) both points approach primaries. Put \(\epsilon=w^{-1/2}\) using a common local determination; this is available on a finite cover if necessary. When \(z\to z_i\), the previous expansion gives \(z=z_i+A\epsilon^2+O(\epsilon^4)\), where \(A^3=m_i^2/\lambda^2>0\). The source of the other point is antipodal, and if it is not central, comparison of the \(\epsilon^4\) coefficient forces its leading gap coefficient to be the same \(A\).

## The centred equilateral triangle

Let the centre be zero and the three outer sources be on radius \(R\). The antipodal condition on the limiting sources forces both points to approach the central source. Write \(D_j\) for the leading \(\epsilon^3\) coefficient of \(c_j=m_j/r_j^3\) at each outer source, and \(D=\sum D_j,\ E=\sum z_jD_j\). Since these three primaries have equal masses and their isotropic positions differ by cube roots of unity, \(D_j\) have a common nonzero value up to sign. Thus \(D\ne0\), for every branch. The central \(c_0\) is \(\lambda-D\epsilon^3+O(\epsilon^5)\) by the \(F_w=0\) equation, so the pole expansion is
\[
 z=A\epsilon^2+\frac{2AD}{3\lambda}\epsilon^5+O(\epsilon^7).
\]
The exact eliminated field identity for a central source is \(u=\sum_{j\ne0}c_j(z_j-z w_j/w)\). Expanding each outer coefficient in \(\epsilon^2\) and \(z\), and using \(z_jw_j=R^2\), gives the three relevant coefficients
\[
 [\epsilon^3]u=E,\qquad
 [\epsilon^5]u=\tfrac32(AD+R^2 E),\qquad
 [\epsilon^8]u=AD^2/\lambda .
\]
For the last coefficient, the only odd correction through order five in the normalized outer factor \(c_j/\epsilon^3\) comes from the \(\epsilon^5\) term of \(z\); the term \(z w_j/w\) first contributes at order four and has no order-five term. In the sum of the two opposite forces, these identities imply \(E'=-E\), \(A'D'=-AD\), and \(A'D'^2=-AD^2\). Since \(AD\ne0\), the latter two imply \(D'=D\) and \(A'=-A\). This contradicts \(A'^3=A^3=m_0^2/\lambda^2>0\).

## The rhombus

Rotate so the chosen pole source is \(z_i=a>0\) and the other three primaries are \(-a,\ ib,\ -ib\), \(a,b>0\). The masses at \(\pm a\) are \(m\), and those at \(\pm ib\) are \(n\). Set \(R=\sqrt{a^2+b^2}\), \(\rho=b/a\), \(\theta=\tfrac12\arctan\rho\), \(c=\cos 2\theta=a/R\), \(\alpha=m/\sqrt{2a}\), and \(\beta=n/\sqrt R\). Primary centrality implies
\[
 m\left(\tfrac14-\frac{2}{(1+\rho^2)^{3/2}}\right)
 =n\left(\frac1{4\rho^3}-\frac{2}{(1+\rho^2)^{3/2}}\right).
\]
In particular \(m/n\le1\) when \(\rho\le1\): both brackets are negative in that range for a positive solution, and the right one is at least the left one.

Label the three other sources by \(-a,ib,-ib\). For each define \(e_j=(z_j-a)[\epsilon^3]c_j\). They independently have signs on the template
\[
 (\alpha,\ \beta e^{i\theta},\ \beta e^{-i\theta}).
\]
The paired pole is at \(-a\). Identify the three other sources of that pole by central inversion of these labels; its three coefficients have template \(i\tilde e_j\) where \(\tilde e_j\) independently has the same signed template. The square-root sign makes either orientation of this factor \(i\) equivalent. Define \(C_j=w_j+A/(z_j-a)\) using the original labels. At the paired pole both \(w_j\) and the corresponding \(z_j-a\) change sign, and \(A\) stays the same, so the second coefficient test is
\[
 \sum_j(e_j+i\tilde e_j)=0,\qquad
 \sum_j(e_j-i\tilde e_j) C_j=0.
\]
Indeed these are the \(\epsilon^3,\epsilon^5\) tests, using \([\epsilon^5]c_j=(3/2)[\epsilon^3]c_j(w_j-A/(a-z_j))\) and the exact eliminated field identity. The \(\epsilon^4\) test has already identified \(A\) on the two branches.

If the two side signs in either triple agree, its sum is real. If the side signs disagree, its sum has nonzero real and imaginary parts, namely signed \(\alpha\) and signed \(2\beta\sin\theta\). Thus the first test forces either two zero real sums, or two mixed sums with \(\alpha=2\beta\sin\theta\); one of each cannot cancel.

In the zero-real case \(\alpha=2\beta\cos\theta\), and both triples agree up to overall signs with \((-\alpha,\beta e^{i\theta},\beta e^{-i\theta})\). The second test therefore gives \(\sum e_j C_j=0\) on that template. Its constant term is \(\alpha a+2\beta b\sin\theta>0\), and the coefficient of \(A\) is
\[
 \frac{\alpha}{2a}-\frac{2\beta}{R}\cos3\theta
 =\frac{\beta\cos\theta}{R}(1/c-4c+2)>0.
\]
For the last inequality, \(\alpha=2\beta\cos\theta\) entails \(m/n=2\sqrt{c(1+c)}\), impossible when \(\rho\le1\) by the previous mass-ratio inequality, since then \(c\ge1/\sqrt2\). Hence \(c<1/\sqrt2\), and the displayed scalar expression is positive. The second test forces \(A\) negative real, inconsistent with its positive real cube.

In the mixed case take \(e=(\alpha,\beta e^{i\theta},-\beta e^{-i\theta})\) and \(\tilde e=(-\alpha,\beta e^{i\theta},-\beta e^{-i\theta})\). These are all the possibilities up to common sign and conjugation (absorb the sign change of \(i\) under conjugation into \(\tilde e\)). The second test becomes, after dividing by \(1+i\),
\[
 -\alpha a-2\beta b\cos\theta
 -A\left(\frac{\alpha}{2a}+\frac{2\beta}{R}\sin3\theta\right)=0 .
\]
Here \(0<\theta<\pi/4\), so both quantities force \(A\) negative real, again impossible. The conjugate case gives the same contradiction. This closes the second noncollinear shape without a scalar-site count or Hessian threshold computation.
