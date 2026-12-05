# Automatic surjectivity for the Komálovics–Molnár distances

Let \(\mathcal P_n\) be the positive definite complex Hermitian matrices, with ordinary trace. Give \(\mathcal P_n\) the discrepancy
\[
 d_p(A,B)^2=\tfrac12\operatorname{tr}(A+B)-K_p(A,B),\qquad
 K_p(A,B)=
 \begin{cases}
 \operatorname{tr}\big[(A^{p/4}B^{p/2}A^{p/4})^{1/p}\big],&p>0,\\
 \operatorname{tr}\exp((\log A+\log B)/2),&p=0.
 \end{cases}
\]

**Theorem.** Let \(n\ge2\) and \(0\le p<\infty\), \(p\ne1\). Every map \(\phi:\mathcal P_n\to\mathcal P_n\) preserving \(d_p\) on all pairs is surjective. Thus there is a unitary \(U\) such that either \(\phi(A)=UAU^*\) for every \(A\), or \(\phi(A)=UA^{\mathsf T}U^*\) for every \(A\).

This proves the matrix-cone conjecture following Proposition 10 of Komálovics and Molnár in all nonscalar dimensions. Their Proposition 10 classifies bijective preservers for every nonnegative real \(p\), including zero. They establish point separation in the unnumbered paragraph immediately after Problem 1 on p. 15, before Proposition 8. We also prove point separation below. The proof uses the second differential of the squared discrepancy and applies even for parameters where the triangle inequality fails. [Komálovics and Molnár, *J. Math. Anal. Appl.* 529 (2024), 127226, pp. 15, 20–21](https://doi.org/10.1016/j.jmaa.2023.127226) · [Open text, p. 15](https://publicatio.bibl.u-szeged.hu/37355/1/OnaparametricfamilyofdistancemeasuresthatincludestheHellingerandtheBuresdistances_ML.pdf#page=15)

The Bures case \(p=2\) has a prior public Lean proof by Leosneo (September 27, 2026). Its geometric notes propose identifying the radial direction from Bures curvature and record the covariant derivative of the Euler field. We instead derive uniqueness of this field from the angular coefficient and conjugation symmetry. The new parameter range here is \([0,\infty)\setminus\{1,2\}\). The argument below includes the Bures case and the logarithmic endpoint in a single proof. Zhang studies the trace inequality behind the definition, and Vuong and Osaka study metricity. [Leosneo, Bures automatic surjectivity](https://github.com/Leosneo/bures-automatic-surjectivity-lean) · [Bures geometric notes](https://github.com/Leosneo/bures-automatic-surjectivity-lean/blob/main/GEOMETRIC_AUDIT_20260927.md) · [Zhang](https://arxiv.org/abs/2602.11922) · [Vuong and Osaka](https://arxiv.org/abs/2610.11021)

Both restrictions in the theorem are sharp. At \(p=1\) the square-root coordinates \(X=\sqrt A\) turn \(\sqrt2 d_1\) into the Frobenius distance. Komálovics and Molnár show that every preserver then has the form \(X\mapsto UXU^*+C\) or \(X\mapsto UX^{\mathsf T}U^*+C\) in these coordinates, with fixed \(C\ge0\). Each nonzero \(C\) gives a proper image. For \(n=1\), every parameter gives \(\sqrt2 d_p(a,b)=|\sqrt a-\sqrt b|\). A half-line isometry is a translation or a reflection followed by translation, since distances to two distinct points determine a real number. Only the translations \(x\mapsto x+c,\ c\ge0\), take the entire positive half-line into itself. [Komálovics and Molnár, pp. 20–21](https://publicatio.bibl.u-szeged.hu/37355/1/OnaparametricfamilyofdistancemeasuresthatincludestheHellingerandtheBuresdistances_ML.pdf#page=20)

## The metric in square-root coordinates

Put \(S(X,Y)=2d_p(X^2,Y^2)^2\) and set \(g_X(V,V)=[t^2]S(X,X+tV)\) on the real space of Hermitian matrices. Symmetry of \(S\) for \(p>0\) follows by interchanging \(T^*T\) and \(TT^*\) with \(T=Y^{p/2}X^{p/2}\). The endpoint formula is symmetric as well. The holomorphic functional calculus for the power and logarithm on the positive axis makes \(S\) real analytic on the open cone, including matrices with repeated eigenvalues.

In an eigenbasis of \(X\), write \(x_i\) for its eigenvalues. We claim that
\[
 g_X(V,V)=\sum_i V_{ii}^2+2\sum_{i<j}h_p(x_i,x_j)|V_{ij}|^2,\qquad
 h_p(x,y)=\frac{x+y}{x-y}
 \begin{cases}
 \dfrac{x^p-y^p}{p(x^p+y^p)},&p>0,\\[3pt]
 \tfrac12\log(x/y),&p=0,
 \end{cases}                                                    \tag{1}
\]
with \(h_p(x,x)=1\). On commuting pairs \(S(X,Y)=\operatorname{tr}(X-Y)^2\), giving the diagonal quadratic form. Conjugations by diagonal unitaries act on each complex off-diagonal coordinate by its own character. Averaging over the torus eliminates all cross terms and leaves a multiple of \(|V_{ij}|^2\) on each such plane.

For distinct eigenvalues \(x,y\), rotate \(\operatorname{diag}(x,y)\) through angle \(t\) to form the corresponding block of \(Y\). The tangent has off-diagonal entry of modulus \(|x-y|\). Since \(S(X,\cdot)\) has a minimum at \(X\) by point separation and nonnegativity (also proved below), the coefficient of \(t^2\) along this curve depends only on its tangent. For \(p>0\) the sandwich \(X^{p/2}Y^pX^{p/2}\) has block determinant \((xy)^{2p}\) and block trace
\[
 T(t)=x^{2p}+y^{2p}-(x^p-y^p)^2\sin^2 t .
\]
At fixed determinant the two eigenvalues \(\lambda,\mu\) have derivatives \(\lambda/(\lambda-\mu),-\mu/(\lambda-\mu)\) with respect to \(T\). The derivative of \(\lambda^{1/p}+\mu^{1/p}\) at \(t=0\) is therefore \((x^2-y^2)/(p(x^{2p}-y^{2p}))\) **with respect to \(T\)**. Multiplying by \([t^2]T(t)\) and by \(-2\) gives \([t^2]S\). Dividing by \(2(x-y)^2\) gives \(h_p(x,y)\) in (1). At \(p=0\), the matrix logarithm series near the identity gives an analytic extension of \(p^{-1}\log(X^{p/2}Y^pX^{p/2})\) with value \(\log X+\log Y\), locally jointly in \(p,X,Y\). Thus the \(t^2\) coefficient passes to the limit. Divided differences give \(h_p(x,x)=1\) and continuity gives (1) at repeated eigenvalues. Positivity of each factor shows that \(g\) is a Riemannian metric.

## Regularity of a preserver

The discrepancy determines the ordinary topology at each positive definite point. To see this for \(p>0\), let \(x_i,y_i\) be the decreasing eigenvalues of \(X,Y\) and \(s_i\) the decreasing singular values of \(Y^{p/2}X^{p/2}\). Taking operator norms on the \(k\)th exterior power gives
\[
 \prod_{i\le k}s_i\le\prod_{i\le k}(x_i y_i)^{p/2}
\]
with equality at \(k=n\) by the determinant. Majorization of the logarithms and strict convexity of \(u\mapsto e^{2u/p}\) give \(K_p(X^2,Y^2)=\sum_i s_i^{2/p}\le \sum_i x_i y_i\), hence \(S(X,Y)\ge\sum_i(x_i-y_i)^2\). If \(S=0\), the spectra coincide and equality in strict convex majorization forces \(s_i=x_i^p\). Then \(\operatorname{tr}(X^pY^p)=\sum_i s_i^2=\sum_i x_i^{2p}\) forces \(\|X^p-Y^p\|_F^2=0\). For \(p=0\), Golden–Thompson gives \(K_0(X^2,Y^2)\le\operatorname{tr}(XY)\), so \(S(X,Y)\ge\|X-Y\|_F^2\). These estimates give point separation at every order and imply \(X_j\to Y\) whenever \(S(X_j,Y)\to0\) at \(p=0\). For \(p>0\), if \(S(X_j,Y)\to0\), all eigenvalues of \(X_j\) eventually lie in a compact subinterval of \((0,\infty)\). Every subsequential limit of a convergent subsequence equals \(Y\) by continuity and separation. Compactness now gives \(X_j\to Y\).

It follows that \(F(X)=\sqrt{\phi(X^2)}\) is continuous and injective. Invariance of domain gives an open image. Fix \(Z=F(X)\), choose a real tangent basis \(e_1,\ldots,e_{n^2}\), and take landmarks \(Z_i=Z+t e_i\) in the image for small \(t>0\). The differentials of \(S(\cdot,Z_i)\) at \(Z\) are \(-2t g_Z(\cdot,e_i)+O(t^2)\). Indeed \(D_1 S(Z,Z)=0\), and differentiating this identity along the diagonal gives \(D_{12}S=-D_{11}S=-2g_Z\) there. The inverse function theorem provides local coordinates near \(Z\) consisting of these discrepancies. Their pullbacks by \(F\) are \(S(\cdot,F^{-1}(Z_i))\), which are smooth. Thus \(F\) is smooth, and extracting its second-order discrepancy at any point shows that \(F^*g=g\). Equal dimensions make \(F\) a local Riemannian isometry.

## The radial field and parallel fields

The field \(E_X=X\) satisfies \(\nabla_V E=V\) for the Levi-Civita connection of \(g\). In fact (1) gives
\[
  g(E,\cdot)=d(\operatorname{tr}X^2/2).
\]
Thus \(V\mapsto\nabla_V E\) is self-adjoint. Dilation by \(s>0\) multiplies \(g\) by \(s^2\) under pullback, because \(h_p(sx,sy)=h_p(x,y)\). Differentiating at flow time zero for \(s=e^t\) gives \(\mathcal L_E g=2g\), so the symmetric part of \(\nabla E\) is the identity.

We show that \(g\) admits no nonzero global parallel vector field when \(p\ne1\) and \(n\ge2\). The values at \(I\) of all parallel fields form a real linear subspace \(P\) invariant under unitary conjugation. A parallel field on the connected cone is uniquely determined by its value at \(I\). If a member of \(P\) has nonzero trace, averaging its unitary conjugates shows \(I\in P\). Otherwise, if \(P\ne0\), it must be the entire traceless subspace. Indeed diagonalize a nonzero traceless member, then subtract its conjugate by a transposition of unequal diagonal entries. This gives a multiple of \(E_{ii}-E_{jj}\). Permutations span the traceless diagonal subspace this way, and unitary diagonalization gives every traceless Hermitian matrix.

In this latter case a basis of \(P\) extends to global parallel fields spanning a parallel subbundle of real codimension one. The orthogonal line bundle is parallel by metric compatibility. Its unit vectors form a double cover of the cone, trivial since the cone is convex and simply connected. A smooth global unit section of this line is parallel, since its covariant derivative lies in the line and is orthogonal to the unit section. At \(I\), (1) is the Frobenius metric, so rescaling the section yields a parallel field of value \(I\). Thus existence of any nonzero parallel field would give one, say \(V\), with \(V_I=I\).

Every unitary conjugation preserves this \(V\) by uniqueness. On the diagonal cone, invariance under the diagonal unitaries makes \(V\) tangent. This cone is totally geodesic as the common fixed set of those isometries (geodesic uniqueness), and its metric in the diagonal entries of \(X\) is Euclidean by (1). Hence \(V=I\) on that cone. Equivariance extends \(V_X=I\) to every \(X\). A parallel vector field is Killing, so its local translations \(X\mapsto X+sI\) would preserve \(g\). For any fixed positive \(\delta\), (1) would then make \(h_p(y+\delta,y)\) locally constant for every \(y>0\), and hence constant. Its limit at infinity is 1. Its limit at zero is \(1/p\) for \(p>0\), and \(+\infty\) for \(p=0\). This excludes every \(p\ne1\).

Since a local isometry preserves the Levi-Civita connection, \(X\mapsto(dF_X)^{-1}E_{F(X)}-E_X\) is a global parallel field on the source. It vanishes. Taking squared norms in \(dF_X(E_X)=E_{F(X)}\) gives \(\operatorname{tr}\phi(A)=\operatorname{tr}A\). In particular, preservation of \(d_p\) now gives preservation of \(K_p\).

## Recovering a bound on the minimum eigenvalue

For every \(A>0\),
\[
 \inf_{\substack{B>0\\ \operatorname{tr} B=1}}K_p(A,B)=\sqrt{\lambda_{\min}(A)}.       \tag{2}
\]
Put \(a=\lambda_{\min}(A)\). For \(p>0\), the two sandwiches in \(K_p(A,B)\) and \(K_p(B,A)\) have the same spectrum, and
\[
 B^{p/4}A^{p/2}B^{p/4}\ \ge\ a^{p/2}B^{p/2}.
\]
Eigenvalue monotonicity and the scalar power \(1/p\) imply \(K_p(A,B)\ge\sqrt a\operatorname{tr}\sqrt B\). At \(p=0\), use \(\log A\ge(\log a)I\), add \(\log B\), and apply eigenvalue monotonicity followed by the scalar exponential to obtain the same estimate. Since \(\operatorname{tr}B=1\), \(\operatorname{tr}\sqrt B\ge1\). For the reverse inequality take \(B=(1-\varepsilon)uu^*+\varepsilon I/n\) with \(u\) a unit minimum-eigenvalue eigenvector of \(A\), and let \(\varepsilon\downarrow0\). All these test matrices commute with \(A\), so their overlaps approach \(\sqrt a\) for every \(p\).

The image of the trace-one slice lies in that slice. Taking the infimum over all test matrices and then over the smaller set of image test matrices gives
\[
 \sqrt{\lambda_{\min}(\phi(A))}
 \ \le\ \inf_{\operatorname{tr}B=1,\,B>0} K_p(\phi(A),\phi(B))
 \ =\ \sqrt{\lambda_{\min}(A)}.                                  \tag{3}
\]
If \(\phi(A_j)\to Y>0\), (3) bounds \(\lambda_{\min}(A_j)\) away from zero, while trace preservation bounds \(\lambda_{\max}(A_j)\) from above. Some subsequence converges to a positive definite \(A\), and continuity gives \(\phi(A)=Y\). The image is closed in the cone. It is also nonempty and open, so connectedness gives surjectivity. Proposition 10 yields the stated two forms. ∎

## Reproduction

Run both scripts from this directory with the standard Python interpreter.

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~

Both scripts signal failures with exceptions. The checks exercise finite identities and exceptional cases used in the proof. The theorem for arbitrary dimension and real order follows from the argument above.
