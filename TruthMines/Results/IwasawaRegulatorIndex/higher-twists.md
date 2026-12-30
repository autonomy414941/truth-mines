# Bloch–Kato lattices and symmetric powers of a cusp form

## When ordinary degree one gives the Bloch–Kato lattice

Suppose \(V=T\otimes\mathbf Q_p\) is unramified outside \(S\), de Rham at the primes above \(p\), and pure of weight \(w\) at all good finite places. Use arithmetic Frobenius of absolute value \((Nv)^{-w/2}\) on \(V\), and Hodge–Tate weight \(-1\) on \(\chi\). Write the integral Bloch–Kato group as the preimage of the rational finite local conditions.

There exists \(n_0\) independent of the finite extension \(E/K\) such that for every \(n\ge n_0\)
\[
     H^1_f(E,T(n))=H^1(G_{E,S_E},T(n))
\]
under inflation. Here are the local details.

* Above \(p\), take \(n\) so all Hodge–Tate weights of \(V(n)\) are at most \(-2\). This remains true after restriction. At a finite extension \(D/\mathbf Q_p\) the finite local dimension for a de Rham \(W\) is
\(\dim H^0(D,W)+\dim_{\mathbf Q_p} D_{\rm dR}(W)/\mathrm{Fil}^0\) by the Bloch–Kato fundamental exact sequence. The second term is the full \([D:\mathbf Q_p]\dim W\) here. Moreover \(H^0(D,W^*(1))=0\), by the weights. Local duality and the Euler characteristic therefore give \(H^1_f=H^1\).
* At a finite place away from \(p\), the unramified local space has dimension \(\dim H^0(D,W)\). The excess of the full local dimension is \(\dim H^0(D,W^*(1))\). At good places this vanishes for \(n>1+w/2\) by purity, also on all finite extensions. At each of the finitely many bad places choose a lift of arithmetic Frobenius of the original local field. Any fixed vector over a finite extension is fixed by some positive power of this lift. Thus some eigenvalue on \(V^*\), times \((Nv)^{1-n}\), would have to be a root of unity. Each eigenvalue admits at most one such integer \(n\). Discarding finitely many \(n\) works uniformly. Real and complex places have no rational degree-one term.
* Outside \(S_E\) the inertia action on \(T(n)\) is trivial. Restricting an integral class to inertia gives a homomorphism into a torsion-free module. Rational unramifiedness implies it is zero. The class thus inflates from \(G_{E,S_E}\). Conversely classes there satisfy the finite rational conditions just checked.

Consequently Theorem A computes degrees for the genuine torsion-free **étale targets** of higher-twist regulators under its three residual hypotheses. If a motivic source is known to have full integral image, the formulas apply to its regulator image. Without such a comparison they concern the target only.

## A non-Artin application at eleven

Let \(\rho_\Delta\) be the 11-adic representation of the level-one normalized cusp form \(\Delta\), in the convention
\[
 \det(1-X\rho_\Delta(\operatorname{Frob}_q))
                =1-\tau(q)X+q^{11}X^2\quad(q\ne11)
\]
for arithmetic Frobenius. Choose a stable lattice. For \(m=3,5,7,9\) let \(T_m\) be the \(m\)-th symmetric power of its dual, so \(d=m+1\), weight \(11m\), with Tate twist \(n\ge11m+2\). We use the usual purity, determinant \(\chi^{11}\), unramifiedness and Hodge–Tate weights of Deligne's representation attached to the cusp form. The dual has Hodge–Tate weights \(0,11\). These inputs suffice, without a large-image assumption.

Here is a two-prime proof of the required image. At two, the discriminant \((-24)^2-4\cdot2^{11}\) is a nonsquare modulo eleven. At three the discriminant \(252^2-4\cdot3^{11}\) has valuation one. Hence the first residual matrix has no invariant line over \(\mathbf F_{11}\) and the second has a repeated root but is nonscalar. A scalar reduction would give discriminant divisible by \(11^2\) by the two-by-two discriminant identity. A power of the second matrix is a nontrivial transvection. Conjugating it by the first gives one fixing a distinct line. In the two fixed lines as coordinate axes, their powers give both full elementary root subgroups, hence \(\mathrm{SL}_2(\mathbf F_{11})\).

This perfect group lies in the image of \(\ker\chi\) by taking commutators. Each of the indicated symmetric powers is absolutely simple for it. For example, on homogeneous polynomials of degree \(m<11\), interpolate the two shear actions at the elements of \(\mathbf F_{11}\). A stable nonzero subspace over the algebraic closure contains a pure power by taking the highest shear coefficient of a nonzero polynomial. The opposite shear generates all monomials since the binomial coefficients are nonzero. The dual satisfies the same assertion.

Choose an element of \(\ker\chi\) reducing to \(-I\) in the original rank two. Its \(11^k\)-th powers tend to \(-I\) on that lattice. Compactness gives an actual element with simultaneous images \((-I,1)\). For odd \(m\) it acts centrally by \(-1\) on the symmetric power at all twists. A central element acting by \(-1\) kills \(H^1\) with these residual coefficients, since its action on cohomology is also the identity and two is invertible. Thus all three hypotheses of [Theorem A](README.md) hold with \(S=\{11,\infty\}\).

In particular every finite extension over which the integral Bloch–Kato classes for **all** these higher twists of a fixed \(T_m\) become divisible by \(11^a\) modulo torsion has degree divisible by
\[
                            11^{5(m+1)^2 C_{11}(a)} .                 \tag{11}
\]
Indeed each branch has generic rank \(r_\epsilon\ge(m+1)/2\). Complex conjugation has equally many plus and minus eigenvalues on odd symmetric powers, and the global Euler characteristic gives \(h_1-h_2=(m+1)/2\) in the minimal complex. Thus \(r_\epsilon\ge h_1-h_2\), and there are ten branches. Apply the lower bound in (1). At \(m=3\), even precision one already forces the factor \(11^{80}\).

For one higher twist whose integral group has rank \(b\), the exact minimum for full loss is \(11^{(m+1)ba}\) by (4) and (6) in [the degree proof](degree.md). More generally for any choice of \(k\le b\) members of a basis, the sharp degree for those directions alone is \(11^{(m+1)ka}\). In particular two prescribed members at \(m=3\) have sharp degree \(11^{8a}\). Formula (11) is an unconditional lower bound for the all-twists minimum. Equality in that numerical bound would additionally require the generic rank minima and the absence of both correction terms. No vanishing assertion about those Iwasawa groups is needed here.
