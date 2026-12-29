# Broad Wilson probes II. Curls, the Bianchi equation and the five twenty-eighths scale

We work under the **actual** four-dimensional periodic Wilson law of SU(2) (also U(1)) at \(b\to\infty\). This is an application of I. We compare normalized, spatially and temporally broad **linear** readings in a shared local frame. The next paper takes color scalars with separated supports.

## 1. Conclusion

Write \(\epsilon=b^{-1/2}\). Take \(h=\lfloor c(b/\log b)^{1/4}\rfloor\) as in I with all periods at least \(4h\), and \(H=\lfloor h/100\rfloor\). Use a coordinate tree ordered time first from 0 on a box of radius \(3H\) about 0. Paths in each coordinate may have either sign. Gauge the faces in this tree, preserving the invariant global frame, and let \(F_p=\epsilon^{-1}\operatorname{Im}U_p\) for \(i<j\) at the lower corner. Let R be an integer, \(R\to\infty\), with
\[
                         R=o((b/\log b)^{5/28}).
\]
Take finitely many fixed compactly supported smooth real 2-forms on \(\mathbb R^4\), also allowing color coefficients, each of the form
\(\phi=(1-\tau_{e_0})^8\psi\) with smooth compactly supported \(\psi\), where \(\tau_y\) translates a test by y and 0 labels time. Put \(f(x)=R^{-2}\phi(x/R)\) on the lattice, and \(X_f=\langle f,F\rangle\), with counting measure. Then the joint law of these readings converges to the centered Gaussian with covariance
\[
                \langle\phi,\Pi_{\mathbb R^4}\phi'\rangle ,
\]
the continuum \(L^2\) projection onto exact forms, diagonal in color. All estimates are uniform in the periods above. The eighth difference is for quantitative removal of the exterior. No averaging over different Wilson couplings enters.

Here and below d is the ordinary forward lattice exterior derivative on positive cells, \(\delta=d^*\), \(L=d\delta+\delta d\) the scalar positive nearest-neighbor Laplacian on each component. Write \(\Pi=d\delta L^{-1}\) on the infinite lattice. For
\(e=\sqrt{\log b/h}\) we obtain a characteristic-function error on fixed bounded sets of arguments, against the lattice Gaussian, at most a constant times
\[
 \mathcal E=R^2(R/H)^8+\epsilon\left(R^{3/2}+R^{7/2} e+R^4 e^2+R^2\right)
                    +\epsilon^2 R^5 .                                         \tag{1}
\]
This holds also for \(R\le (b/\log b)^{5/28}\). Only the mixed term \(\epsilon R^{7/2}e\) need not tend to zero at equality.

## 2. Deterministic inversion

Start with \(a=\delta L^{-1} f,\ c_f=d L^{-1} f\), multiplying both by a fixed smooth cutoff at H, 1 inside \(H/2\), zero outside H. For constants depending on the fixed test,
\[
 |a(x)|+|c_f(x)|\le C R^{-1}(1+|x|/R)^{-11},\qquad
 \|f-d a-\delta c_f\|_{\ell^1}\le C R^2(R/H)^8 .                               \tag{2}
\]
In fact the order-k unit differences of the Green kernel are bounded by \(C_k(1+|x|)^{-2-k}\). For a proof partition its Fourier multiplier smoothly into shells at radii \(u=2^{-j}\) near zero plus the smooth complement. After k differences each shell integral is bounded by \(C_{k,N}u^{2+k}(1+u|x|)^{-N}\) by integration by parts after rescaling, using the symbol \(4\sum\sin^2(\xi_i/2)\). Sum with \(N>2+k\). On \(|x|\le C_0 R\) sum the first-difference bound against \(O(R^{-2})\). Beyond that radius move the eight differences of length R to the kernel and telescope each into R unit differences. This gives (2), since only cutoff differences of size \(O(1/H)\) on \(O(H^4)\) terms remain in the inversion. Also \(d a=\Pi f\) on any of the fixed supports for large b.

## 3. A divergence-free derivative of the original links

Let \(P_x\) be the ordered **ungauged** tree product from the root to x. Vary a positive link \(l=(x,i)\) by infinitesimal left multiplication with
\(\epsilon\operatorname{Ad}_{P_x^{-1}}a_i(x)\). Write \(D_a\) for the resulting directional derivative on the full product Haar space. Its divergence is zero. Indeed either the path excludes the link, or its final step traverses that link backwards, in which case the variation is right multiplication by a generator independent of the link. This uses a rooted tree with no revisits. Thus for smooth tests B
\[
                         \mathbb E D_a B=\mathbb E B D_a S .
\]
After changing to tree coordinates \(U_i(x)\), the exact derivative of the action \(S=\epsilon^{-2}\sum_p(1-\operatorname{Re}U_p)\) is the sum against \(F_{ij}(x)\) of
\[
 a_i(x)+\operatorname{Ad}_{U_i(x)}a_j(x+e_i)
       -\operatorname{Ad}_{U_j(x)}a_i(x+e_j)-a_j(x), \quad i<j .                \tag{3}
\]
This follows by cycling each of the four insertions to the plaquette start. There is no gauge-fixing density in this formula.

For the derivative of a reading itself,
\[
           \|D_a X_{f'}-\langle f',\Pi f\rangle\|_1\le C\epsilon R^2.            \tag{4}
\]
Indeed the four raw link derivatives of \(\epsilon^{-1}\operatorname{Im}U_p\) in the frame at the current configuration give \(d a\) at identity links. In a ball of radius \(C_0 R\) each tree link has chord norm \(O_q(\epsilon R)\) for every fixed moment by the elementary strip formula of I. This formula from a central root also follows by decrementing the higher coordinates towards 0, using reversed faces when required. Each link insertion has \(|a|\le C/R\), so the error in the raw derivative is \(O_{L^1}(\epsilon)\) per face by telescoping unitary products. Differentiating the frame itself costs at most \(C\epsilon |F_p|\) since the tree path contains \(O(R)\) edges. Sum using \(\|f'\|_{\ell^1}=O(R^2)\).

## 4. The structure of both defects

On the ball of radius \(C r\) for \(R\le r\le C H\) in the comparison box, write \(A_l=\epsilon^{-1}\operatorname{Im} U_l\). Here and below \(O_q\) refers to the probability \(L^q\) norm. We use
\[
 \begin{split}
 A_l &=\sum_{p\in I(l)}s_{lp}F_p+O_q(\epsilon r^2),\\
 (\operatorname{Ad}_{U_l}-1)F_y
     &=2\epsilon A_l\times F_y+O_q(\epsilon^2 r^2) .                            \tag{5}
 \end{split}
\]
There are \(O(r)\) faces with signs in each strip union \(I(l)\), of bounded multiplicity. These formulas follow from the strip product by pairwise chord errors as in I and from the quaternion rotation formula. All fixed moments of \(\epsilon^{-1}|U_p-1|\) are bounded. In the circle case set all cross products to zero.

Thus (3) differs from \(\langle d a,F\rangle\) by terms of first order in \(\epsilon\) that are **cross products of two fields**, one local and one from at most \(O(r)\) strip faces, plus \(O_q(\epsilon^2 r^2)\) per site times the local size of a. The Bianchi equation gives the same structure for \(dF\). To verify the latter let \(q_i=U_{jk}(x)\) for cyclic i,j,k, and \(q'_i\) the parallel transport of \(U_{jk}(x+e_i)\) back by \(U_i(x)\). Use
\[
                       q_i\overline{q'_k}q_j=q'_j\overline{q_k}q'_i .
\]
It follows by canceling oriented edges. Write each unit quaternion as \(1+\epsilon v+O_q(\epsilon^2)\) with v imaginary, the remainder purely real and equal to minus half the squared chord. For the imaginary part of a triple divided by \(\epsilon\) the linear terms are the three signed v's, the next terms are \(\epsilon\) times the pairwise cross products in word order, and the remaining terms are \(O_q(\epsilon^2)\). Moving the linear terms to one side gives the signed sum of transported differences, up to an overall sign. Remove transports by (5) in the linear terms and at cost \(O_q(\epsilon r)\) in each quadratic product. This proves the asserted expansion for \(dF\), including local-local terms and remainder \(O_q(\epsilon^2 r^2)\). For U(1) the scalar real parts and imaginary cubic remainder obey the same bounds.

## 5. Summing without independence of the coupling errors

Use (2) to write \(X_f-D_a S\) as the two preceding defects paired against a and \(c_f\), and a leftover of \(L^1\) size \(O(R^2(R/H)^8)\). Split into the ball of radius \(C_0 R\) and dyadic shells of radii r up to H, with \(r=R\) for the first piece. Write \(B_r=C R^{-1}(r/R)^{-11}\). Each first-order sum after removing \(\epsilon\) is a bounded number of terms of the form
\[
                    \sum_{p,y} N_{py}\,(F_p\times F_y)_k .
\]
Here y is a local face, shifted from the summation site by one of boundedly many offsets, and p runs through its strips or local faces. Thus the matrix is supported on at most \(C r^4\) rows and columns each, with
\(\|N\|_{\rm HS}^2\le C B_r^2 r^5,\ \sum_{p,y}|N_{py}|\le C B_r r^5\).
No bound on how often a strip **row** occurs is assumed.

Use the joint coupling of I on the whole comparison box and put \(F=Y+E\), \(\sup_p\|E_p\|_2\le C e\). The YY term has \(L^2\) norm at most \(C\|N\|_{\rm HS}\) by independence of different Gaussian colors and the projection norm, with zero trace because the colors in each product differ. Either mixed term has \(L^1\) norm at most \(C r^2 e\|N\|_{\rm HS}\), since \(\mathbb E\|N Y\|^2\le\|N\|_{\rm HS}^2\) per color, also for the transpose. This is just Cauchy on the sites of E and in probability. For EE use \(C e^2\sum|N_{py}|\). Adding the remainder gives the bound per shell
\[
       C B_r\left[\epsilon(r^{5/2}+r^{9/2} e+r^5 e^2)+\epsilon^2 r^6\right].
\]
These sum geometrically. Equations (2)–(5) now give
\[
        \|X_f-D_a S\|_1+\|D_a X_f-\langle f,\Pi f\rangle\|_1\le C\mathcal E .    \tag{6}
\]

## 6. Limit

For any fixed real linear combination of the tests use the corresponding f. With \(\chi(t)=\mathbb E e^{it X_f}\), integration by parts gives
\[
     |\chi'(t)+t\langle f,\Pi f\rangle\chi(t)|\le C(1+|t|)\mathcal E .
\]
Solve from 0 on bounded intervals. Constants are bounded for coefficients in compact sets. The lattice covariance converges to the stated continuum one by rescaling Fourier variables by R. Indeed the projection symbol converges off zero, is uniformly bounded, and the normalized transforms of sampled smooth compact tests have arbitrarily fast decay in the rescaled fundamental zone by summation by parts. In (1) the mixed term is \(O((R/(b/\log b)^{5/28})^{7/2})\), and all other terms vanish even at the upper endpoint. This proves the claim.

The script checks the noncommutative identities as reduced free words, the eight moment cancellations and the exponent arithmetic. It does not check the probabilistic argument by simulation.
