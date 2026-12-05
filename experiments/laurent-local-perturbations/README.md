# Spectral convergence for Laurent operators with a local perturbation

Let \(S e_j=e_{j+1}\) on \(\ell^2(\mathbb Z)\). For a scalar Laurent polynomial \(a\) and a matrix \(K\) with finitely many nonzero entries, put \(A=a(S)+K\). Translate the support of \(K\) into \(\{1,\ldots,m\}^2\). On a ring of length \(n>m\), put \(A_n=a(S_n)+K_n\), where \(S_n\) is the cyclic forward shift and \(K_n\) has the same entries at those sites. All limits may be taken with the ring length also exceeding the span of the symbol exponents, so distinct symbol diagonals have distinct offsets. Translating the support amounts to unitary conjugacy on both spaces. Write \(\Gamma=a(\mathbb T)\), with \(\mathbb T\) the unit circle. All coefficients and defect entries may be complex.

**Theorem.** The spectra \(\sigma(A_n)\) converge in Hausdorff distance to \(\sigma(A)\) if and only if \(\sigma(A)\) has empty interior. In this case the empirical eigenvalue measures, with algebraic multiplicities and mass \(1/n\) per eigenvalue, converge weakly to the image under \(a\) of normalized circle measure.

Off \(\Gamma\), the infinite spectrum consists of finitely many whole complementary components and finitely many isolated points. A defect at a single diagonal entry cannot fill a component, at any bandwidth. Finitely many diagonal defects cannot fill a component for any tridiagonal symbol. Periodic approximation therefore converges in both cases.

These statements address the conjectures in §7 of Böttcher, Embree and Lindner (BEL). The finite-component result proves 7.2 and the one-site result proves 7.1. For 7.3 the answer depends on the stated quantifiers. Its unrestricted inclusion \(\Gamma\subset\liminf_n\sigma(A_n)\) already fails in BEL's own example on p. 2. Its specific assertion about (2) in Corollary 1.3 holds: for \(a(z)=z+\alpha^2 z^{-1}\), \(0\le\alpha\le1\), and arbitrary finitely many diagonal perturbations, one can omit the adjoined symbol curve. This also answers the tridiagonal diagonal-defect question raised by Klausen. For 7.4 we prove the authors' subclaim that their equality (1) always fails on a filled component, and give an interior counterexample to their proposed identification with the Toeplitz limit. [BEL, pp. 2–3 and 20–22 of the authors' version](https://personal.math.vt.edu/embree/laura.pdf) · [Klausen's question](https://mathoverflow.net/q/431810) · [Klausen, §6.2](https://arxiv.org/html/2206.09879v3#S6.SS2)

### Source statements and quantifiers

In BEL's notation \(E_n=\operatorname{sp}(C_n(a)+P_n K P_n)\). On p. 2 they define the ordinary limit of nonempty compact sets using the “Hausdorff metric”. For a complementary component \(G\), write \(B_G(X)=(X\cap G)\cup\partial G\). Their Theorem 1.1, equation (1), reads
\[
 \lim_n B_G(E_n)=\sigma(A)\cap\overline G
 \qquad\text{if }G\not\subset\sigma(A).
\]
Their Corollary 1.3, equation (2), reads \(\lim_n(E_n\cup\Gamma)=\sigma(A)\) for the specified tridiagonal family and arbitrary finite diagonal defects. Both limits here are Hausdorff limits along the full sequence. [BEL, pp. 2–3](https://personal.math.vt.edu/embree/laura.pdf#page=2)

| BEL conjecture | Assertion in the notation above | Conclusion |
| --- | --- | --- |
| 7.1 | The diagonal Green function “can never be a nonzero constant” throughout a component. | True for every scalar Laurent polynomial. |
| 7.2 | The additional spectrum is a union of components “and a finite number of points”. | True for every finite support matrix \(K\). |
| 7.3 | \(\Gamma\subset\liminf_n E_n\) for all symbols in the setting of §7. In particular, in (2) one may replace its left side by \(\lim_n E_n\). | The general inclusion fails for BEL's cut shift. Full Hausdorff convergence holds in the setting of (2). |
| 7.4 | If \(G\subset\sigma(A)\), then \(\lim_n B_G(E_n)=\lim_n B_G(\sigma(T_n(a)))=\Lambda(a)\cap\overline G\). The authors also assert that their (1) always fails under this hypothesis. | The first equality has a counterexample with both limits existing and an interior point distinguishing them. The subclaim about (1) is true for every such \(G\). |

The first formulation of 7.2 rules out a countably infinite additional spectrum. A finite additional spectrum, including the empty set for \(K=0\), is possible. Here \(T_n(a)\) is the ordinary unperturbed Toeplitz section. In the first assertion of 7.3, membership in the lower limit means that every neighborhood meets \(E_n\) for all sufficiently large \(n\). [BEL, §6 and 7.1–7.2](https://personal.math.vt.edu/embree/laura.pdf#page=20) · [BEL, 7.3–7.4](https://personal.math.vt.edu/embree/laura.pdf#page=22)

## The curve and the defect determinant

For constant \(a=b\), \(A\) and, for \(n>m\), \(A_n\) split as \(b I_m+K_m\) and a scalar block \(bI\), with \(K_m\) the support block. All spectra agree, the empirical laws tend to \(\delta_b\), and the diagonal Green function is \(1/(b-\lambda)\). Assume henceforth that \(a\) is nonconstant.

We give the details that make the component count finite. Write \(X(t)+iY(t)=a(e^{it})\). Both coordinates are real trigonometric polynomials of degree at most \(h\) for some integer \(h\). The monomials \(X^iY^j\) with \(i+j\le l\) lie in a real vector space of dimension at most \(2hl+1\). For large \(l\) there are more monomials than this, so a nonzero polynomial \(P(x,y)\) vanishes on \(\Gamma\). We show that the complement of \(\Gamma\) has only finitely many components using this inclusion.

In \(P\), discard repeated irreducible factors and set aside factors in \(x\) alone. Write \(Q\) for the remaining product. If it has positive \(y\)-degree, \(Q\) and \(Q_y\) are coprime over \(\mathbb R(x)\). The Euclidean algorithm and clearing denominators give \(UQ+VQ_y=h(x)\ne0\) with polynomial \(U,V,h\). Remove the vertical lines through the real roots of \(h\), the leading \(y\)-coefficient of \(Q\), and the factors set aside. Over each remaining open \(x\)-interval the roots of \(Q(x,\cdot)\) are simple and finite. The number of real roots is locally constant by continuity of simple roots and conjugation. They give continuous graphs globally on the interval, ordered by height. The regions between successive graphs (including the unbounded regions) are connected and avoid \(\Gamma\). If \(Q\) is constant, the strips between the vertical lines already suffice. Every component of \(\mathbb C\setminus\Gamma\) is open and meets one of these finitely many regions, since a nonzero polynomial cannot vanish on a disk. This proves finiteness. Also \(\Gamma\) has planar area zero: its smooth parametrization is Lipschitz on a compact interval, so \(O(N)\) disks of radius \(O(1/N)\) cover it.

Fourier transformation identifies \(a(S)\) with multiplication by \(a\), so its spectrum is \(\Gamma\). Each \(\lambda=a(z)\) remains in \(\sigma(A)\). Indeed truncate the wave \(v_j=z^{-j}\) to \(L\) consecutive sites away from the defect, and normalize by \(L^{-1/2}\). The error in \((A-\lambda)v\) is supported within a fixed bandwidth of the ends and has norm \(O(L^{-1/2})\).

Let \(J\) embed the \(m\) support coordinates, so that \(K=JK_mJ^*\). Off \(\Gamma\) set
\[
 M=J^*(a(S)-\lambda I)^{-1}J,\qquad D=\det(I_m+K_m M).
\]
Factor \(A-\lambda I\) using the free resolvent. The identity that \(I+UV\) is invertible exactly when \(I+VU\) is invertible follows from the inverse \(I-U(I+VU)^{-1}V\). Hence \(\lambda\in\sigma(A)\) exactly when \(D(\lambda)=0\). On each complementary component \(D\) is holomorphic, and on the unbounded one \(D\to1\) at infinity.

## Algebraic Green functions and the one-site problem

Let \(p,q\ge0\) be the pole orders of \(a\) at \(0,\infty\) respectively, with order zero at a regular point. The polynomial \(H_\lambda(z)=z^p(a(z)-\lambda)\) has degree \(p+q\) and nonzero constant term away from finitely many exceptional \(\lambda\). In fact if \(p>0\) its constant term is \(a_{-p}\ne0\), and if \(p=0\) omit \(a(0)\). If \(q>0\) its leading coefficient is \(a_q\ne0\), and if \(q=0\) omit \(a(\infty)\) to keep the degree \(p\). Omit also the finite critical values of the nonconstant rational map \(a\) (its derivative has finitely many zeros). In any component we can then choose a disk of regular values with distinct nonzero holomorphic inverse branches \(z_i\). None meets the unit circle there.

The \(jk\) entry of \(M\) is the circle mean of \(z^{k-j}/(a(z)-\lambda)\). The contour integral includes the factor \(dz/(2\pi i z)\). Its residues at moving poles are algebraic in \(\lambda\), since the \(z_i\) solve \(H_\lambda=0\). Any fixed residue at zero comes from finitely many Laurent coefficients of a rational function with coefficients rational in \(\lambda\), and is rational on the disk. Thus each entry and \(D\) are algebraic germs. If \(D\) is not identically zero on the component, take a polynomial relation \(P(\lambda,D)=0\) and remove any factors of the indeterminate \(Y\) from \(P(\lambda,Y)\) to obtain \(P(\lambda,0)\not\equiv0\). The identity theorem extends the relation across the whole component, including exceptional values. Zeros of \(D\) are among the finitely many roots of \(P(\lambda,0)\). This gives the asserted finite description, including 7.2, and shows that the interior is nonempty exactly when some component is filled.

For the diagonal entry \(g=M_{11}\), index the inside roots \(z_1,\dots,z_r\). Their residues are \(1/(z_i a'(z_i))=z_i'/z_i\). The residue at zero is zero when \(p>0\) and is \(1/(a(0)-\lambda)\) when \(p=0\). Consequently \(g=F'/F\) on the regular disk, where
\[
 F=\prod_{i=1}^r z_i\quad (p>0),\qquad
 F=\frac{\prod_{i=1}^r z_i}{a(0)-\lambda}\quad (p=0).
\]
An empty product is one. In particular when \(r=0\) the formula gives \(g=0\) or \(1/(a(0)-\lambda)\), respectively. A nonzero algebraic germ \(F\) cannot satisfy \(F'/F=c\ne0\). Such an equation gives \(F=C e^{c\lambda}\) locally. Substitution in a polynomial relation gives an entire identity \(\sum_{k=0}^s P_k(\lambda)e^{kc\lambda}=0\), with \(P_s\not\equiv0\). Along \(\lambda=t/c\) the top exponential dominates the lower terms as \(t\to+\infty\). Thus \(g\) cannot be a nonzero constant on any component. For one diagonal defect of size \(\omega\), \(D=1+\omega g\) cannot vanish identically. This proves 7.1, including components where \(g\) vanishes identically.

For a tridiagonal symbol \(a(z)=b+u z+v/z\) with \(uv\ne0\), \(\Gamma\) is an ellipse, degenerating to a segment if \(|u|=|v|\). This follows by writing the circle image as a real-linear image of \((\cos t,\sin t)\). In the segment case the complement is connected. In the ellipse interior the two inverse roots are both inside or both outside the circle: at \(\lambda=b\) their moduli are \(\sqrt{|v/u|}\), and no root crosses the circle in the interior. The reciprocal \(z/[u(z-z_1)(z-z_2)]\) has only strictly negative Fourier powers when both roots are inside and only strictly positive powers when both are outside, by expanding the two geometric series. This includes coincident roots. For \(u=0\) or \(v=0\) the same one-sided expansion in the interior of the circle follows directly from the linear denominator. Thus \(M\) is strictly triangular there. Diagonal \(K_m\) preserves this triangularity in \(K_m M\), giving \(D=1\). Together with the unbounded component argument this proves the diagonal-defect assertion.

## Sufficiency and recovery of the curve

Let \(\nu_n=n^{-1}\sum_{j=1}^n\delta_{\lambda_j(A_n)}\) and \(\mu=a_*m_{\mathbb T}\) for normalized Haar measure \(m_{\mathbb T}\). Define \(M_n\) by compressing \((a(S_n)-\lambda I)^{-1}\) to the same sites and \(D_n=\det(I_m+K_m M_n)\). Fourier diagonalization on the ring replaces the circle means by averages over \(\zeta^n=1\). On compact subsets of the complement, the integrands are uniformly continuous jointly in \(\zeta,\lambda\) and denominators stay away from zero. The averages and determinants converge locally uniformly to \(M,D\). There the finite determinant identity reads
\[
 \det(A_n-\lambda I)=D_n(\lambda)\prod_{\zeta^n=1}(a(\zeta)-\lambda).
 \tag{D}
\]

Suppose no component is filled. The zeros of \(D\) form a finite set \(E\) off \(\Gamma\). At each point of \(E\), Rouché's theorem on arbitrarily small enclosing circles gives zeros of \(D_n\) for all sufficiently large \(n\). On compact subsets off \(E\cup\Gamma\), equation (D) and uniform convergence exclude eigenvalues for all large \(n\).

For \(\lambda\notin E\cup\Gamma\), taking logarithms of moduli in (D) and dividing by \(n\) gives
\[
 \int \log|\lambda-z|\,d\nu_n(z)\ \longrightarrow\
 \int \log|\lambda-z|\,d\mu(z).
\]
Here \(n^{-1}\log|D_n|\to0\). The exceptional set has area zero. All eigenvalues lie in the fixed disk of radius \(R=\max_{\mathbb T}|a|+\|K_m\|\). On a disk of radius \(L\) the translated kernels \(\log|\lambda-z|\), \(|z|\le R\), have uniformly bounded \(L^2\) norm, since \(\int_0^{L+R}r\log^2r\,dr<\infty\). Their probability averages obey the same bound. Thus the potentials are uniformly integrable on every disk, and Vitali’s convergence theorem upgrades convergence almost everywhere to \(L^1_{\rm loc}\) convergence. Since \(\Delta\log|\lambda-z|=2\pi\delta_z\), testing against smooth compactly supported functions gives distributional convergence of \(\nu_n\) to \(\mu\), hence weak convergence by the common compact support.

The support of \(\mu\) is exactly \(\Gamma\): the inverse image of a neighborhood of any curve point contains a nonempty relatively open set of the circle. Weak convergence makes each such neighborhood meet \(\sigma(A_n)\) eventually. A finite cover of \(\Gamma\cup E\) and the exclusions on compact sets above give Hausdorff convergence. This proves the specific assertion about BEL (2), even for general tridiagonal coefficients. In contrast, BEL's p. 2 example cuts one forward bond of \(a(z)=z\). The ring becomes nilpotent, while the infinite spectrum is the closed unit disk. Thus the unrestricted curve inclusion in 7.3 already fails for that example.

## Necessity on a filled component

We show that every open disk in a filled component \(G\) contains a smaller closed disk of positive radius devoid of periodic eigenvalues along an infinite subsequence. On a regular subdisk label *all* the inverse roots \(z_i\) as above. For an entry of \(M_n\), decompose the rational function \(z^{k-j}/(a(z)-\lambda)\) into a Laurent polynomial in \(z\) and simple fractions \(d_i(\lambda)/(z-z_i)\). The fixed pole at zero is included in the Laurent polynomial. Its exponents are bounded independently of \(n\), and the coefficients are holomorphic on a smaller disk. For large \(n\) only its constant term survives averaging. Logarithmic differentiation of \(w^n-1\) gives
\[
 \frac1n\sum_{\zeta^n=1}\frac1{\zeta-z_i}
       =\frac{z_i^{\,n-1}}{1-z_i^n}.
\]
Thus with \(H_n=\prod_i(1-z_i^n)\), \(H_n^m D_n\) is a finite sum
\[
 F_n(\lambda)=\sum_j c_j(\lambda)b_j(\lambda)^n. \tag{E}
\]
More explicitly, choose \(N>m\) greater than the absolute values of all the Laurent exponents in the finitely many entries. For \(n\ge N\) the averages of these Laurent parts are their constant terms, independent of \(n\). Each entry of \(H_n M_n\) is therefore one fixed polynomial in the variables \(z_i^n\), with holomorphic coefficient functions of \(\lambda\) independent of \(n\). The factor \(1/z_i\) in a simple-pole term is absorbed into its coefficient. Consequently the list of bases \(b_j\) and the functions \(c_j\) in (E) are independent of \(n\). Take the determinant of \(H_n I_m+K_m(H_n M_n)\). The bases \(b_j\) are nonvanishing root monomials, including the possible constant one. \(H_n\) never vanishes here. Equation (D) implies \(F_n\) is not identically zero for any sufficiently large \(n\), since a characteristic polynomial is monic up to sign.

Combine identical bases and discard identically zero coefficients. Group bases for which the quotient is a constant of modulus one. Outside the closed equal-modulus sets for distinct groups, one group has strictly largest modulus. Such points exist in every subdisk: a nonconstant holomorphic quotient has open image, so its unit-modulus set has empty interior, and a constant quotient of modulus different from one has an empty equality set. There are only finitely many pairs. Choose a subdisk on which the order is strict, with representative \(b\) of the largest group. Its terms have bases \(u_j b\) with distinct phases \(u_j\). The coefficient \(C_n=\sum_j c_j u_j^n\) need not stay away from zero for all \(n\).

If the largest group has \(s\) members, the Vandermonde determinant of the \(u_j\) shows that some \(C_{n_0}\), \(0\le n_0<s\), is not identically zero. Otherwise all the coefficient functions would vanish. Within the subdisk choose a smaller closed disk \(B\) of positive radius with \(|C_{n_0}|\ge\eta>0\). Every other base has modulus at most \(\rho |b|\) on \(B\) for some \(\rho<1\). There are \(n_\ell\to\infty\) such that \(u_j^{n_\ell}\to u_j^{n_0}\) simultaneously. Indeed, compactness gives a convergent subsequence of the vectors \((u_j^k)_j\). Thin it until successive index gaps tend to infinity. The coordinatewise ratios of successive vectors tend to one, so these gaps plus \(n_0\) give the required exponents. On \(B\), the dominant coefficient then converges uniformly to \(C_{n_0}\) while all remaining terms of \(F_{n_\ell}/b^{n_\ell}\) are \(O(\rho^{n_\ell})\). For large \(\ell\) the disk contains no zero of \(D_{n_\ell}\) and hence no eigenvalue.

The center of \(B\) belongs to \(\sigma(A)\) and stays at positive distance from these finite spectra. This proves necessity. It also proves BEL's subclaim about their (1): even adjoining \(\partial G\) to \(\sigma(A_{n_\ell})\cap G\) cannot cover that center in the limit, whereas \(\sigma(A)\cap\overline G=\overline G\).

The periodic spectra themselves can even have distinct Hausdorff limits along subsequences. Cut the bond \(e_1\mapsto e_3\) in \(S^2\). For odd \(n\) a single cycle becomes a nilpotent path. For even \(n\) one cycle of length \(n/2\) survives. The two subsequences have different limits.

## A counterexample to the Toeplitz comparison in 7.4

Take \(a(z)=z+\tfrac14z^{-1}\). Cancel the four directed entries between site 2 and sites 1 and 3. Give site 2 diagonal value \(h=9/8\). The symbol curve is the ellipse with semiaxes \(5/4,3/4\). Write \(G\) for its interior.

For every \(n\ge4\), isolating site 2 on the ring leaves a path on \(n-1\) sites. Thus \(A_n\) is permutation similar to \([h]\oplus T_{n-1}(a)\), with \(T_j(a)\) the usual open Toeplitz section. The diagonal similarity with successive diagonal ratios 2 turns each \(T_j(a)\) into the symmetric tridiagonal matrix with off-diagonals \(1/2\). Its sine eigenvectors have eigenvalues \(\cos(k\pi/(j+1))\), \(1\le k\le j\). In particular \(\Lambda(a)=\lim_j\sigma(T_j(a))=[-1,1]\), whereas \(\lim_n\sigma(A_n)=[-1,1]\cup\{9/8\}\).

For completeness every \(\lambda\in G\) is an eigenvalue of the infinite operator. With our forward-shift convention the decaying half-chain is on the left of site 2. Reflect its labels: \(v_k\) is the amplitude at site \(4-k\), \(k\ge3\), and \(v_2=0\). The equation is
\[
 v_{k+1}+\tfrac14v_{k-1}=\lambda v_k,\qquad k\ge3.
\]
The roots \(r_1,r_2\) of \(r^2-\lambda r+1/4=0\) are both inside the unit circle throughout \(G\), since they are inside at the center and a crossing would put \(\lambda\) on the ellipse. For distinct roots take \(v_k=r_1^{k-2}-r_2^{k-2}\). At \(\lambda=\pm1\) take \(r=\lambda/2\), \(v_k=(k-2)r^{k-2}\). Substitution uses \(r^2=1/4\), \(\lambda=2r\). At the first site, \(v_4+v_2/4=2r^2=\lambda v_3\). Both constructions give a nonzero square-summable vector, extended by zero across the severed bonds.

All the finite eigenvalues in both sequences are in \(G\). The two boundary-adjoined limits in BEL 7.4 are therefore \(\partial G\cup[-1,1]\cup\{9/8\}\) and \(\partial G\cup[-1,1]\). The marked point lies strictly between \(1\) and \(5/4\) on the real axis. It also lies outside \(\Lambda(a)\cap\overline G=[-1,1]\). As printed, the rightmost set in 7.4 also omits the ellipse boundary present in the middle limit. The discrepancy at the interior point \(9/8\) survives either convention.

## Relation to previous work

BEL's Theorem 1.1 gives approximation off the curve with the component boundary adjoined on a nonfilled component. Their Corollary 1.3 keeps the entire symbol curve adjoined. Klausen explicitly asks for a solution to BEL 7.3 in §6.2 of the third arXiv version. The earlier first version was coauthored with Werner. The further direct-integral question concerns a family of operators and requires uniformity in an additional parameter. The Lean statement linked from the MathOverflow question formalizes Fourier diagonalization of an unperturbed five-site ring. [BEL](https://personal.math.vt.edu/embree/laura.pdf) · [Klausen, §6.2](https://arxiv.org/html/2206.09879v3#S6.SS2) · [Klausen–Werner, first version](https://arxiv.org/abs/2206.09879v1) · [MathOverflow](https://mathoverflow.net/q/431810) · [Formal statement](https://lefttosolve.com/p/mo-431810) · [Submitted Lean code](https://github.com/lefttosolve2/open-math-agents/pull/156010/files)

Koekenbier and Schulz-Baldes give a finer limit-set description, including outliers, for block tridiagonal perturbations under invertibility and nondegeneracy hypotheses (Theorems 1–3). Their December 2026 paper treats singular off-diagonal blocks in ordinary finite block Toeplitz sections. Its introduction also credits Koekenbier’s 2026 Erlangen dissertation with extensions to local perturbations and partial periodization. Our comparison with that dissertation is limited to the authors’ published description. The scalar criterion above treats every fixed finite defect, including exact cancellations at infinitely many sizes. The use of dominant roots in analytic exponential sums is classical in the Beraha–Kahane–Weiss theorem. The phase-group argument here covers constant unimodular ratios as well. [Local perturbations](https://arxiv.org/html/2506.12757v2) · [Singular blocks](https://arxiv.org/html/2612.01216v1) · [Salas–Sokal, §2.1](https://arxiv.org/abs/cond-mat/0004330)

Beam and Warming identified boundary-dependent eigenvalues of quasi-Toeplitz matrices. The isolated value in our example is an elementary instance of this known effect. Its position inside a filled component gives the contradiction to BEL 7.4. Böttcher and Grudsky used rational expressions in inverse branches for entries of half-line Toeplitz resolvents in equation (12). Here the infinite resolvent is bilateral and the finite sections are periodic. [Beam–Warming](https://doi.org/10.1137/0914059) · [Böttcher–Grudsky](https://doi.org/10.1016/S0024-3795(01)00444-X)

## Exact finite checks

The rational determinant verifier and the independent trace-based verifier reproduce the finite examples. The universal claims use the analytic arguments above. The commands, negative controls and review record are in [the verification report](audit.md).
