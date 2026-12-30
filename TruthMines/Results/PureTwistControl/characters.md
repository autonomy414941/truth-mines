# Characterwise saturation can lose the entire conductor in actual higher twists

Use the quintic \(L=\mathbf Q(\theta)\), \(\theta^5-\theta-1=0\), and its rank-four trace-zero lattice \(T\) at three. Let \(h\ge0\), \(q=3^h\), \(\Gamma_h=C_q=\langle\gamma\rangle\), \(S_h=\mathbf Z_3[\Gamma_h]\). Let \(G_{\mathbf Q}\) act on the regular coefficient by multiplication by \(\gamma^{\ell(\chi)}\), with \(\ell(u)=\log\langle u\rangle/\log4\). For each \(0\le i\le h\) put \(\zeta_i=\zeta_{3^i}\), \(\zeta_0=1\), \(\mathcal O_i=\mathbf Z_3[\zeta_i]\), \(e_i=\varphi(3^i)\). Replacing the regular coefficient by \(\mathcal O_i\) evaluated at \(\gamma=\zeta_i\) gives the character coefficient. This includes every character up to conjugacy. Put \(\widetilde S_h=\prod_{i=0}^h\mathcal O_i\), using the ordinary Fourier inclusion of \(S_h\).

All comparisons concern \(T(n)\) tensored with the indicated coefficient, **at every \(n\ge2\)**. For each finite \(E/\mathbf Q\) take integral degree-one cohomology modulo torsion, as in (1). These are the Bloch–Kato lattices in these twists. By Shapiro the regular coefficient at the base is the trace-zero regulator lattice over \(\mathbf Q_h=\mathbf Q(\mu_{3^{h+1}})^+\) for \(L\mathbf Q_h/\mathbf Q_h\). On further extension use the factors of the corresponding tensor products. In particular the regular lattice is a genuine higher \(K\)-theory étale regulator image.

## Exact comparison

Write \(C_b(t)=\sum_{j\ge0}(t-bj-v_3(j!))_+\), zero at \(t\le0\). For \(a\ge1\), the least degrees enforcing full loss of \(3^a\) in all higher twists are
\[
\begin{array}{ll}
 \text{regular coefficient}&
         3^{\,16q C_{h+1}(a)},\\[1mm]
 \text{all character coefficients together}&
         3^{\,16\sum_{i=0}^h e_i C_{h+1}((a-h+i)_+)} .
\end{array}                                                         \tag{12}
\]
Each degree divides every corresponding admissible degree, and each minimum is unique up to conjugacy. The second minimum can be attained over a field \(B\) disjoint from the splitting field of \(L\) times the full 3-power cyclotomic extension.

For every \(n\ge2\), at \(B\) and also at its normal closure:

* Each character lattice has both elementary divisors equal to \(3^a\) over \(\mathcal O_i\).
* The regular restriction has the following elementary divisors over \(\mathbf Z_3\), including multiplicities:
\[
        \boxed{\quad 3^{(a-h+i)_+}\quad
                    \text{with multiplicity } 2e_i,\qquad 0\le i\le h .\quad}       \tag{13}
\]

In particular if \(1\le a\le h\), some regular directions remain primitive despite **every** character test seeing full divisibility by \(3^a\). The discrepancy in the smallest exponent is \(\min(a,h)\), sharp even allowing other finite base extensions. For \(a=1,\ h\ge1\) the two minimum exponents of three in (12) are \(16q\) and \(16\varphi(q)\), respectively. The tests use one extension simultaneously at all twists.

## Integral input from the quintic

In the notation of [the first quintic interpolation proof](../QuinticRegulatorDescent/arithmetic.md), let \(F\) be the normal closure of \(L\), \(H=S_5\times\mathbf Z_3^\times\) and \(N=G_{F(\mu_{3^\infty})}\). There are two integral cocycles in each parity over \(\Lambda=\mathbf Z_3[[X]]\), with scalar action \(\chi^\epsilon(1+X)^{\ell(\chi)}\), whose joint image on \(N\) is all of \(\bigoplus_\epsilon (T\otimes\Lambda)^2\). They specialize by
\[
           1+X\longmapsto u_n\gamma,\qquad
           u_n=4^{n-\epsilon},\qquad n\equiv\epsilon\bmod2              \tag{14}
\]
or by \(1+X\mapsto u_n\zeta_i\).

We justify that the specializations are full integral bases over \(S_h\) and \(\mathcal O_i\), without commuting a nonflat scalar change with cohomology. For the regular coefficient the maximal ideal is \((3,\gamma-1)\), and the residue at it is the same as for the original cocycles. On the scalar fields \(L,\mathbf Q\) allow ramification only at three and infinity. Their scalar residual \(H^2\)'s vanish in both parities by the cited arithmetic proof. A filtration by residue modules shows the same vanishing for every finite-length coefficient under (14). All residual scalar classes lift through successive finite quotients. More explicitly, any scalar cocycle over the complete local coefficient ring can be approximated by a combination of a lifted residual basis modulo coboundaries. Subtract a matching combination and coboundary at residue precision. At each higher layer the difference cocycle has values in a sum of copies of the residual module, so repeat with coefficients and cochains in that layer. The convergent sums give generation over the complete ring. Take the two lifted classes over \(L\) used in the projection construction and the pullback of a lift over \(\mathbf Q\). Projection kills the scalar pullback. The unramified-outside-three condition on scalar classes holds also for the finite character actions, since at any other place the Frobenius eigenvalues after the inertia twist differ from one for \(n\ge2\). Consequently the two projected classes generate after either specialization.

In the regular case the free \(\mathbf Z_3\)-rank is \(2q\) by Shapiro and the Borel ranks for \(L\mathbf Q_h\) and \(\mathbf Q_h\). The field \(L\mathbf Q_h\) has \(q\) real embeddings and \(2q\) complex pairs. Thus generation gives an isomorphism \(S_h^2\to H^1\). For each character the rational projection from the regular representation gives rank two over \(\operatorname{Frac}(\mathcal O_i)\), and the same argument gives a basis over \(\mathcal O_i\). There is no residual augmentation invariant, so no torsion at the base. This also proves that the Fourier maps on the source lattices really are the stated coefficient changes.

## The regular count

In either parity the \(u_n\) are dense in \(1+3\mathbf Z_3\). Put \(Y=(1+X)^q-1\). Every \(f\in\Lambda\) is uniquely
\[
                f(X)=\sum_{t=0}^{q-1}(1+X)^t f_t(Y),
                 \qquad f_t\in\mathbf Z_3[[Y]] .
\]
For example apply distinguished polynomial division to \((1+X)^q-(1+Y)\) over \(\mathbf Z_3[[Y]]\) and pass from powers of \(X\) to those of \(1+X\) by the triangular change of basis. Under (14), \(Y=u_n^q-1\) ranges densely over \(3^{h+1}\mathbf Z_3\). In regular coordinates the evaluations are \(u_n^t f_t(u_n^q-1)\). These unit scalings give \(q\) independent scalar counts \(C_{h+1}(a)\) by [the disk calculation](disks.md).

For any of the evaluation conditions, write \(J\subset\Lambda\) for the common kernel of evaluations modulo \(3^a\) on the specified lattice. It is open, since the finite coefficient rings modulo \(3^a\) have nilpotent maximal ideals and (14) sends \(X\) into them. The degree is exactly \(|\Lambda/J|^{16}\). Indeed two parities, two cocycles and four augmentation coordinates have the full joint translation image. The kernel lower bound and the zero-translation stabilizer give equality by [the exact degree argument](../QuinticRegulatorDescent/descent.md), since the coefficient classes specialize to bases. That argument also gives conjugacy, disjointness and the same translation image on the part of \(N\) over the minimum field or its normal closure. This proves the first count.

## The character count and its integral change of basis

Identify \(S_h\) with the coefficient vectors of the basis \(\gamma^t\). Define \(D_u\) by \(v_t\mapsto u^t v_t\) for \(u\in1+3\mathbf Z_3\). This linear transformation preserves both \(S_h\) and \(\widetilde S_h\), even though it need not be multiplicative. Indeed on the split Fourier coordinates its entries are of the form
\[
                 q^{-1}\sum_{t=0}^{q-1}(u\zeta/\eta)^t,
                      \qquad \zeta^q=\eta^q=1 .
\]
For \(u\ne1\), the numerator in the geometric sum has valuation \(h+v_3(u-1)\). The denominator has valuation \(v_3(u-1)\) if \(\zeta=\eta\), and at most \(1/2\) otherwise. The entries are integral after division by \(q\), and the same argument applies to the inverse \(D_{u^{-1}}\). The case \(u=1\) is the identity. Galois equivariance identifies the integral split vectors over the rational group algebra with \(\widetilde S_h\). This proves preservation. In particular the condition that the character values are divisible by \(3^a\) is exactly
\[
          (f_t(y))_{0\le t<q}\ \in K_a=S_h\cap3^a\widetilde S_h
          \qquad (y\in 3^{h+1}\mathbf Z_3).                           \tag{15}
\]

For completeness the Smith factors of \(S_h\hookrightarrow\widetilde S_h\) are \(3^{h-i}\) with multiplicities \(e_i\). Use polynomial coordinates \(U\) of degree less than \(q\). Take the integral basis
\[
       U^t\prod_{k=i+1}^h\Phi_{3^k}(U),\qquad 0\le t<e_i,\quad 0\le i\le h .
\]
They have distinct consecutive degrees and are monic. Evaluation at \(\zeta_j\) gives zero for \(j>i\), and \(3^{h-i}\zeta_j^t\) for \(j\le i\). After removing the column factors \(3^{h-i}\) the block triangular matrix has invertible diagonal blocks, by the integral power bases of \(\mathcal O_i\). Thus the exponents of \(K_a\subset S_h\) are \((a-h+i)_+\) with multiplicities \(e_i\). Apply this fixed integral change of basis to the independent functions \(f_t\) in (15) and count the scalar images. This gives the second formula in (12).

## Reading the elementary divisors at the minimum

At each **fixed** \(n\), evaluating the character kernel \(J\) in \(S_h\) gives exactly \(K_a\). Inclusion follows from (15). For surjectivity take a constant vector in \(K_a\) of coefficients \(f_t\), using \(D_{u_n}^{-1}\) on the desired output. The same polynomial works for the simultaneous conditions because every \(D_u\) preserves \(K_a\).

Use \(B\) from the stabilizer construction. The restriction of the two base cocycles to \(G_B\) has entries in \(K_a\) after regular evaluation. On \(N\cap G_B\) the four independent augmentation coordinates in each row fill \(K_a\) jointly. Therefore a base combination \(v=(v_1,v_2)\in S_h^2\) is divisible after restriction by \(3^s\) in the free quotient precisely when
\[
                         v_k K_a\subseteq3^s S_h\qquad(k=1,2).
\]
Necessity is restriction to \(N\), killing torsion and coboundaries. Sufficiency is pointwise division. Since \(K_a\) is an ideal, the inclusion is equivalent to testing the coefficient of the identity against all of \(K_a\), using all translates. The resulting pairing on \(S_h\) is unimodular, so the elementary divisors are precisely two copies of those of \(K_a\subset S_h\). This proves (13). The same argument on each character gives exactly \(3^a\), since the constant \(3^a\) already occurs in \(J\). Both calculations persist in the normal closure by the same intersection with \(N\).

Finally \(3^h\widetilde S_h\subset S_h\). If every character restriction over any field is divisible by \(3^a\) modulo torsion, then every regular restriction is divisible by \(3^{a-h}\) for \(a>h\). To see this on the target cohomology, use the coefficient map \(\widetilde S_h\to S_h\) given by multiplication by \(3^h\) after rational identification. Its composite with Fourier inclusion is multiplication by \(3^h\), and it preserves torsion. Divide the resulting inclusion in the torsion-free quotient. Formula (13) attains this bound and attains zero smallest exponent for \(a\le h\).

This is an obstruction to integral descent by characters for actual higher-twist restriction lattices. It concerns the same rational representation equipped with two different integral orders. It does not assert that the global leading element lies outside its predicted determinant lattice.
