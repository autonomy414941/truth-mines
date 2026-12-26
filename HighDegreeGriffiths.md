# High-degree sections of arbitrary smooth projective varieties and the Griffiths restriction theorem

## Result

Let \(X\) be smooth connected projective of dimension \(N\ge 2\) over an algebraically closed field of characteristic \(p>0\). Fix a very ample line bundle \(H\), and set \(s=N-1\), \(v=\int_X H^N\). For every sufficiently large integer d there is a dense open of smooth sections \(Y\in |dH|\) with the following properties. All etale cohomology without other coefficients indicated is geometric with \(\mathbf Q_\ell\) coefficients, for any \(\ell\ne p\).

1. The dimension of the stable image of absolute Frobenius on \(H^s(Y,\mathcal O_Y)\) is \(v d^N/N!+O(d^{N-1})\). When X, H and Y as above are defined over a finite field, the number of p-adic unit eigenvalues of geometric Frobenius, counted with multiplicities on the variable cohomology \(E=H^s(Y)/H^s(X)\), has the same asymptotic. The constants are uniform on the open for fixed \(X,H\).
2. The codimension in E of the projection of \(N^1 H^s(Y)\) is at least \(v d^N/N!-O(d^{N-1})\). Here coniveau is in the correspondence convention of SGA 7 II, XX, 2.0.6. In particular the vanishing cohomology has full level in the sense of XX, Remark 4.3.

Suppose now \(N=2m\ge 4\). Take any genuine Lefschetz pencil for this embedding meeting that open, with its smooth transverse axis, and write \(Y_{\bar\eta}\) for its geometric generic section. Then
\[
 {\rm pr}_E N^1 H^s(Y_{\bar\eta})=0,\qquad
 Z|_{Y_{\bar\eta}}\sim_{\rm alg}0\quad\Longrightarrow\quad
 {\rm cl}_\ell(Z)=0\quad (Z\in{\rm CH}^m(X)_{\mathbf Q}).
\]
This applies to a general pencil for every sufficiently large d in every positive characteristic. It uses no algebraic retraction or standard conjecture. The symbol \(N^1\) in the first formula refers to correspondences over the geometric generic field.

In particular every cycle representing a nonzero primitive middle cohomology class restricts to a nonzero element of the rational Griffiths group. More precisely restriction induces an injection from the space of rational algebraic primitive cohomology classes to that Griffiths group **modulo the restrictions of homologically trivial ambient cycles**. No choice of representatives is implicit in this last map.

## 1. The Koblitz estimate

This is the leading-order estimate of N. Koblitz, *p-adic variation of the zeta-function over families of varieties defined over finite fields*, Compositio Math. 31 (1975), I §§4–5, Lemma 7 and Theorems 1–2, pp. 136–141. We include the normal crossings argument for clarity. Ambient hypersurfaces give the complete system for large d by Serre vanishing on the ideal sheaf.

Put \(r(Z)=\dim \bigcap_{a\ge 0} {\rm im}(F^a:H^s(Z,\mathcal O_Z)\to H^s(Z,\mathcal O_Z))\) over a perfect field. For d sufficiently large Serre vanishing and duality give \(H^i(X,\mathcal O_X(-dH))=0\) for \(i<N\). Thus the cohomology dimensions for sections are constant, even for singular sections: below s they are those of X, and in degree s use the Euler characteristic and the dimension bound. In degree s the dimension is \(v d^N/N!+O(d^{N-1})\) by the Hilbert polynomial. The cohomology bundles commute with base change. Stable rank is lower semicontinuous, since it is the rank of the linearization of a fixed iterate of relative Frobenius (the common dimension suffices).

Specialize the section to the union of d general hyperplanes in the embedding by H. They meet with simple normal crossings, with no \(N+1\) meeting, and every N of them cut out v distinct points. Use the alternating resolution of the structure sheaf by those of the intersections. Exactness is local in normal-crossing coordinates, by the inclusion-exclusion complex on each monomial. Its spectral sequence is
\[
 E_1^{a,b}=\bigoplus_{|I|=a+1} H^b(H_I,\mathcal O_{H_I})\ \Longrightarrow\ H^{a+b}(Y_0,\mathcal O_{Y_0}).
\]
This is compatible with absolute Frobenius, including when \(p=2\). At \((s,0)\) one starts with \(v\binom dN\) copies of the ground field with bijective Frobenius. There is no outgoing differential. The sources of all incoming differentials, on pages \(j=1,\ldots,s\), have combined dimension at most
\[
 \sum_{j=1}^s \binom d{N-j} M_j=O(d^{N-1}),
\]
where \(M_j\) bounds \(h^{j-1}(\mathcal O)\) of intersections of \(N-j\) hyperplanes, fixed independently of d by taking the finitely many subtuples general in each parameter space. The finitely many open conditions on subtuples have dense intersection in the irreducible product of the hyperplane parameter spaces. Each quotient still has bijective Frobenius since a stable subspace has bijective restricted semilinear action by finite dimension over a perfect field. The surviving term is a subspace of the abutment, the last filtration step. This proves the first stable-rank estimate by semicontinuity. Smooth sections meet the resulting open by Bertini.

## 2. Counting units without a torsion-freeness hypothesis

Suppose first X, H and Y are defined over a finite field of size q. For a smooth proper Z write \(P_i(Z)\) for the characteristic factor \(\det(1-t\,{\rm Frob}_q\mid H^i(Z))\) and \(C_i(Z)\) for the corresponding determinant of the q-power operation on coherent cohomology of the structure sheaf. Let \(P_E\) be the variable factor. Choose a place over p for reduction, indicated by a bar. Then
\[
 \overline P_E\,\overline P_N(X)=
 \frac{C_s(Y)}{C_s(X)}\, C_N(X).
\]
Indeed divide the zeta functions of Y and X and apply both the etale formula and the coherent congruence of Katz, SGA 7 II, XXII, Theorem 3.1. Factors below s cancel by weak Lefschetz and the vanishing in Section 1 respectively. Above the middle dimension all etale factors reduce to 1 by SGA 7 II, XXI, Theorem 2.1. The exponents for the variable factor and the removed degree N of X are the same, so invert the entire equality if needed. The coherent quotient is polynomial by injectivity in degree s. This uses a congruence of determinants, not just traces in characteristic p.

The degree of each reduced etale polynomial counts unit eigenvalues and the degree of each coherent determinant is the corresponding stable rank. Hence the unit count on E differs from \(r(Y)\) by at most \(b_N(X)+h^N(\mathcal O_X)+h^s(\mathcal O_X)\). By XXI, Corollary 2.2 the eigenvalues on coniveau one are divisible by q as algebraic integers. This proves the codimension bound over finite fields and their algebraic closures.

For a general ground field choose finitely many smooth proper sources and correspondences spanning the projected coniveau subspace for the given section, as in XX, §2. Spread these data and the polarized pair over a smooth integral affine base of finite type over the prime field. Enlarge the field of definition and shrink the base to keep H relatively very ample, all families smooth proper, the divisor relatively smooth and prime correspondence components flat with geometrically integral fibers of the prescribed dimension. Their relative cycle classes act on lisse sheaves compatibly with specialization (SGA 4½, Cycle, 2.3.8). Only the chosen images have constant combined rank, and coniveau itself can jump. The rank of their combined image in the quotient by ambient cohomology is constant. The Betti numbers are constant by smooth proper base change and independent of the prime by the Weil conjectures on a closed fiber. Impose the coherent ranks used above by shrinking, including the lower bound on the stable rank, and preserve the coherent vanishings and dimensions of X. A closed finite-field point then gives the same bound for that image. The bounds used to select the open on the original X are independent of the prime l. The finite list used to test an image can depend on l.

## 3. From level to restriction without condition B

Now let N be even as stated. Smooth-axis Lefschetz pencils exist for high powers by SGA 7 II, XVII (high powers separate second jets and simultaneous first jets, and in even ambient dimension a nondegenerate quadratic Hessian exists even in characteristic two). The geometric generic member lies in the open whenever the line meets it, and meeting the open above is an open dense condition. Write \(K=k(\mathbf P^1)\), \(p_M:M={\rm Bl}_B X\to\mathbf P^1\) and \(q_X:M\to X\), where B is the axis. Let j denote inclusion of the geometric generic fiber in X after extension. Weak and hard Lefschetz (Deligne, Weil II, 4.1.1) identify E with the orthogonal complement of \(j^*H^s(X)\), the kernel of Gysin. By XVIII, Theorem 6.6 and Corollary 6.7.2, using hard Lefschetz in even ambient dimension, E is absolutely irreducible under geometric pencil monodromy and the vanishing vectors span it and are conjugate up to sign. The projected coniveau space is Galois stable. It is proper by Section 2 and hence zero. E is nonzero, so every local vanishing vector is nonzero. The odd-dimensional ordinary quadratic vanishing-cycle sequence therefore gives injective specialization in degree N at every singular fiber: its preceding map is the pairing onto the one-dimensional local group. This includes characteristic two in the genuine Lefschetz setting.

Let \(z={\rm cl}_\ell(Z)\) and assume the algebraic triviality in the statement. Then \(j^*z=0\) and \(hz=0\), with \(h=dH\). Suppress twists. Over a nonempty affine open U of smooth fibers the class \(q_X^*z\) determines an edge class
\[
 \tau\in H^1(U,R^s p_{M*}\mathbf Q_\ell).
\]
Indeed on a smooth affine curve over an algebraically closed field the higher base columns vanish, and the restriction in the degree-zero column is zero. This edge class belongs to \(H^1(U,E)\). Push by \((q_X,p_M)\) to \(X\times U\): the class is the restriction of the product of z with the incidence divisor \(h+[{\rm point}]\), hence zero. The induced edge map is fiber Gysin, an isomorphism on the constant summand.

After a finite extension of K, the restricted Chow class is a sum of correspondences from smooth projective curves acting on degree-zero divisors. Spread the curves, divisors, correspondences and the rational equivalence over the normalized base after shrinking U. By naturality of Leray, the pulled-back edge class lies in the sum of the images on base degree one of the fiber maps from \(H^1\) of these curves. Indeed the divisors have zero cohomology class on each fiber, so their classes are in filtration one. In pullback, cup with the relative cycle and pushforward only its fiber class contributes on this graded piece. These fiber maps land in coniveau at least \(m-1\ge1\), hence entirely in the constant summand by the preceding paragraph. The pulled-back class is therefore zero. Pullback on base degree one is injective: shrink to a finite etale cover followed, as necessary, by a purely inseparable step, and use trace and topological invariance. Thus \(q_X^*z\) vanishes over the shrunken U.

By localization this class is supported in finitely many fibers. The image of degree-N cohomology with support on any fiber is the annihilator in \(H^N(M)\) of the kernel of restriction to it by proper duality, using the dualizing complex of that fiber. The restriction kernel is the same for all fibers by smooth proper base change on the smooth locus and injective specialization at the nodes. On a smooth fiber purity and weak Lefschetz identify the support image with \(F q_X^*H^{N-2}(X)\), for F the fiber divisor. Therefore \(q_X^*z=F q_X^*u\) for some u. Pushing to X gives \(z=hu\), so \(h^2u=0\), hence \(u=0\) by hard Lefschetz. This argument uses no algebraic inverse.

Finally \(hz=0\) implies \(j^*z=0\) by dual weak Lefschetz in degree N on the section. Subtracting any homologically trivial ambient representative changes its restriction only by the indicated subgroup of the Griffiths group. If the quotient image vanishes, apply the just-proved implication to the difference. This proves the claimed injection.

## Prior statements and scope

Compare SGA 7 II, XX, Proposition 3.2, Theorem 4.1 and Remark 4.3, XXI, Theorems 1.4 and 4.2, and XXII, Theorem 3.1. XXI 1.4 supplies non-nilpotence on a coherent quotient. A single surviving coherent direction need not dominate the ambient degree-N term in the determinant identity. The leading-order estimate of Koblitz does so. We claim no novelty for this estimate or its degeneration proof. XX 4.1 assumes an algebraic left inverse to restriction in degree \(N-1\). The affine edge argument bypasses that assumption. Compare also XVIII 5.8.4 and 5.8.7 on the primitive edge map after finite extension and XX 1.4 on functoriality. The implication appears close to a direct combination of those results. Independent priority is not asserted. The result addresses the full-level expectation in XX 4.3 and the high-degree Griffiths implication. It does not prove an intersection sign on the resulting Griffiths classes.
