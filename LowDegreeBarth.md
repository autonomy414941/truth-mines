# Low-degree Barth–Lefschetz for a product of projective spaces

Paper proof, over every algebraically closed field. Use geometric rational etale cohomology at any invertible prime. When working geometrically we suppress Tate twists. The arguments apply to rational cohomology over the complex numbers by comparison.

## 1. Statement

Let \(W^n\subset P=\prod_{\nu=1}^b\mathbf P^{a_\nu}\) be a smooth integral closed subvariety, \(a_\nu>0\), \(N=\sum a_\nu,\ s=2n-N\). For nonempty coordinate sets J write
\[
        P_J=\prod_{\nu\in J}\mathbf P^{a_\nu},\qquad
        N_J=\dim P_J,\qquad
        c_J=2n-\dim(W\times_{P_J}W).
\]
**Theorem.** Let \(1\le k\le3\). If
\[
                         2c_J\ge N_J+k\quad\text{for every J},           \tag{1}
\]
then restriction
\[
                       H^j(P)\longrightarrow H^j(W)
\]
is an isomorphism for every \(0\le j\le k\).

Thus the second Betti number and Picard number both equal the number of factors for \(k\ge2\), and \(H^3(W)\) vanishes for \(k=3\). All the Lefschetz inverses through degree k are algebraic. No one-cycle comparison or divisorial Tate theorem is assumed. In particular this can be used with the strict mixed numerical sign theorem in codimension two whenever (1) holds for \(k=2\).

We use two companion arguments:
* *translated-intersections-w-4c91.md*, Theorem A, gives coniveau at least one in these degrees under (1). It implies \(H^1(W)=0\) and, when \(k\ge2\), generation of \(H^2(W)\) by **some** divisors.
* *semiample-lefschetz-w-4c91.md*, Theorem 1, gives the mixed hard Lefschetz isomorphism for a list of free systems whenever each nonempty sublist of length t has c at least the input degree plus t. For a product map g from an m-fold U here \(c=2m-\dim(U\times_g U)\). The proof by an affine cover and decomposition on the smooth incidence works for inseparable systems.

The remaining second-degree argument uses only divisor index forms in addition to these two inputs. It identifies the entire radical of a product of diagonal classes. The third-degree argument uses the unconditional nonnegative primitive sign theorem of *general-numerical-sign-w-4c91.md* as well. The two reweightings are different. For divisors an endpoint and kernel calculation is needed. In odd degree the independent signs of contributions on an inverse correspondence suffice.

## 2. Two weights with identical monomial support

Write \(x_\nu\) for the restricted hyperplanes, \(A_\nu,B_\nu\) for their two pullbacks to \(W^2\), and \(h=\sum x_\nu\). The ambient diagonal restricts to the class
\[
        \prod_\nu h_{a_\nu}(A_\nu,B_\nu),\qquad
                          h_a(A,B)=\sum_{q=0}^a A^q B^{a-q}.             \tag{2}
\]
The reweighted class is \(\prod_\nu (A_\nu+B_\nu)^{a_\nu}\). For degree k with (1), multiplying the latter by an additional \(s-k\) copies of an ample class on \(W^2\) gives a hard Lefschetz operator in degree k. In fact for a sublist using only indices in J, each present, the product map underlying the systems \(A_\nu+B_\nu\) has c equal to \(2c_J\), by the two copies of the projection and the Segre embedding. Its length is at most \(N_J\). A sublist containing an ample class has c equal to \(2n\), and (1) for the full set gives \(s\ge k\). Thus the semiample theorem applies. When k is two, all the second cohomology on the square is algebraic by coniveau and Kunneth, so this final bilinear form on numerical divisors is nondegenerate.

## 3. One diagonal factor on divisors

Take \(k=2\), \(H={\rm pr}_1^* h+{\rm pr}_2^* h\). Keep the common factor \(H^{s-2}\), and let each other coordinate factor still be as in (2) or already replaced by its binomial power. Select a coordinate, abbreviate \(A=A_\nu,B=B_\nu,a=a_\nu\), and let K be the product of all factors except the selected one, **including** \(H^{s-2}\). In this section all products in top degree are integrated on \(W^2\). Define forms on real numerical divisors and scalar coefficients by
\[
      Q_i(D,E)=D E A^i B^{a-i}K\quad(0\le i\le a),\qquad
      b_j=A^j B^{a+2-j}K\quad(0\le j\le a+2).
\]
Each \(Q_i\) has at most one positive direction. Indeed each remaining factor \(h_m(U,V)\) is the pushforward of the \((m+1)\)-st power of the nef tautological quotient class on the projective bundle of the direct sum of the two generated line bundles. Use the fiber product of these bundles, approximate the resulting nef factors by ample ones and apply the divisor index theorem on smooth complete intersection surfaces. Thus \(b_j\ge0\) and \(b_{i+1}^2\ge b_i b_{i+2}\), by restriction to A and B.

We first verify the support facts used below.
1. Some \(b_j>0\). For support questions replace every h factor in K by its binomial power, since coefficients are positive and monomial degrees nonnegative. With these replacements the degree of \((A+B)^{a+2}K\) is positive by the semiample theorem in degree zero. The two extra copies of this index meet the sublist bounds by (1), and the other sublists are unchanged.
2. The positive b's form an interval \([l,u]\) with \(2\le l\le u\le a\). Moreover a nonzero \(Q_i\) has \(l-2\le i\le u\). Here is a direct verification that also covers projections which are not dominant. Replace K as above. A complete mixed degree of free hyperplane systems is positive precisely when the dimension of the image under every subcollection of the distinct maps is at least the number of occurrences from it. This is the multiprojective multidegree criterion, or the general linear-section theorem for products. In brief, for the joint image it follows by selecting algebraically independent coordinate functions with the prescribed numbers from each factor, using the independent-transversal theorem for the algebraic matroid. Using these coordinates, general fibers of the resulting dominant rational projection are zero dimensional on the affine chart. Thus the incidence of linear sections has a quasi-finite point over the parameters. Since the incidence has the expected dimension and is a bundle product over the joint image, it dominates those parameters, hence general linear sections meet. Necessity is by projection. One can first include a very ample embedding to make the joint map an embedding.
   
   Apply this criterion allowing arbitrary counts \(p,q\) for A and B, keeping K fixed and filling any remaining degree with ample hyperplanes. The only restrictions on nonnegative \(p,q\) are upper bounds on \(p,q,p+q\), obtained by grouping the inequalities according to which of the two maps they include. A sublist containing an ample map imposes only the total dimension bound. Some feasible pair has sum \(a+2\) by item 1. Hence feasible p at that sum form an integer interval. The vanishing \(A^{a+1}=B^{a+1}=0\) gives the claimed endpoints. Also every feasible pair with sum a can be enlarged coordinatewise to one of sum \(a+2\). A nonzero \(Q_i\) has \(Q_i(H,H)>0\), since a nef product of zero degree against \(H^2\) pairs to zero with all pairs of divisors by bounding each of them between multiples of H in the nef order. Thus \((i,a-i)\) is feasible, giving the last assertion.

**Replacement lemma.** If D is radical for \(\sum_{i=0}^a Q_i\), there is a scalar t such that \(D-t(A-B)\) is radical for every \(Q_i\). In particular it is radical after replacement of \(h_a(A,B)\) by \((A+B)^a\).

Put \(d_j=D A^j B^{a+1-j}K\). The \(d_j\) can be nonzero only for \(l-1\le j\le u\), by the same feasibility test with one ample filler and the nef order bound. In particular \(d_0=d_{a+1}=0\). The radical hypothesis paired against B gives \(\sum_j d_j=0\). For \(l-2\le i\le u\) put
\[
      M_i=\begin{pmatrix}b_{i+2}&b_{i+1}\\ b_{i+1}&b_i\end{pmatrix},
               \qquad v_i=\binom{d_{i+1}}{d_i}.
\]
Each \(M_i\) has a positive direction. A vector in its kernel represents a combination of A and B isotropic and orthogonal to a positive direction, hence radical for \(Q_i\). Therefore \(M_i w_i=v_i\) is soluble, and orthogonal subtraction gives
\[
                        Q_i(D,D)\le v_i^t w_i .                          \tag{3}
\]
Equality means that subtracting the combination of A,B with coefficients \(w_i\) leaves a vector in the radical of \(Q_i\). The scalar and this equality criterion do not depend on the solution.

Consider the symmetric form F given by summing the right sides of (3), on the space of compatible lists d. Compatibility at the ends is already built into the range of the d's. In the interior, when
\(\Delta_i=b_{i+1}^2-b_i b_{i+2}=0\), it identifies \(d_{i+1}=(b_{i+1}/b_i)d_i\) by a positive factor. Contract those tied neighbors to one variable, keeping positive scales, and retain their order. The end contributions are \(d_{l-1}^2/b_l\) and \(d_u^2/b_u\). Each tied interior edge contributes \(d_i^2/b_i\), a diagonal term in the corresponding contracted variable with its chosen scale. Indeed take \(w_i=(0,d_i/b_i)\) in the order of coordinates giving second diagonal entry \(b_i\), or equivalently use the rank-one matrix and its proportionality condition. At an untied interior edge the contribution is
\[
        \frac{2b_{i+1} d_{i+1} d_i-b_i d_{i+1}^2-b_{i+2}d_i^2}
                 {\Delta_i}.
\]
Thus F in the contracted variables is tridiagonal with **strictly positive** consecutive off-diagonal entries. At least two variables remain, since the first and last of the following kernel vector have opposite signs. In the original variables set
\[
                   g_j=b_{j+1}-b_j,\qquad e_j=b_j .
\]
Both lists are compatible, coming from \(A-B\) and B. Direct bilinear evaluation gives
\[
        F(g,d)=\sum_i(d_{i+1}-d_i)=0,\qquad
        F(e,d)=\sum_j d_j,\qquad F(e,e)>0 .
\]
The list g has exactly one sign change, ignoring zeros, by log concavity and the support interval. This persists after contraction.

Here are details of the inertia argument. The kernel has dimension at most one by the tridiagonal recurrence starting at the first row. If no coordinate of g is zero, the matrix entries \(F_{ij}\) in the contracted variables give
\[
       F(z,z)=-\sum_i F_{i,i+1}g_i g_{i+1}
                   (z_i/g_i-z_{i+1}/g_{i+1})^2 ,
\]
by the kernel equations. There is exactly one positive term. If g has a zero, it is isolated and occurs at the sign change by the recurrence. Deleting that coordinate leaves two blocks each with a constant-sign nonzero kernel vector, so both are negative semidefinite by the same formula. Thus in all cases F has positive index one and radical exactly the span of g. This includes the case \(l=u\), where the two end variables and the single intervening edge remain.

For the given D we have \(F(e,d)=0\), hence
\[
              0=\sum_i Q_i(D,D)\le F(d,d)\le0.
\]
Thus \(d=tg\) for some scalar t, and equality holds in each (3). We may use \(w_i=(t,-t)^t\) in every one of them. This proves the replacement lemma.

## 4. The ambient basis in degree two

For every numerical divisor D on W the class \(D_1-D_2\) is radical for (2) multiplied by \(H^{s-2}\). Indeed the refined pullback of the ambient diagonal is supported on the diagonal of W and this difference restricts to zero there. Apply the replacement lemma factor by factor. At the end the form is nondegenerate by Section 2. Therefore
\[
                      D_1-D_2=\sum_\nu t_\nu(A_\nu-B_\nu)
\]
numerically. Restriction along a slice gives that D is in the span of the \(x_\nu\).

The restricted hyperplanes are independent. A numerical dependence could be chosen rational. No nonempty positive combination can vanish since each factor map has positive-dimensional image by (1). Otherwise write the dependence as equality of two strictly positive combinations on disjoint nonempty supports J and K. Their numerical dimensions and that of their sum agree, by proportionality. For these semiample classes those dimensions are \(d_J,d_K,d_{J\cup K}\) respectively, the dimensions of the projection images. This contradicts
\[
              2c_{J\cup K}\le2d_{J\cup K}
                   \le2\min(N_J,N_K)\le N_{J\cup K}.
\]
Numerical and homological equivalence agree on divisors, and the second cohomology is algebraic by the translated intersection argument. Consequently the restricted hyperplanes form a basis of \(H^2(W)\). This proves the degree-two assertion for an arbitrary number of factors.

## 5. The third-degree inverse from coniveau one

Now suppose (1) holds with \(k=3\). We give details of the known divisorial-support argument needed for the final step. Since \(H^3(W)\) has coniveau one, all of it is the image of algebraic correspondences from a finite direct sum of first cohomologies of smooth projective curves, with a Tate twist. To see this, take a common closed support of positive codimension for a basis. Remove a subset of codimension at least two in W so that the divisorial parts become smooth and disjoint. Restriction in degree three from W remains injective by purity, and localization with purity puts every restricted class in the image of the Gysin map from degree one of the open divisors. Components of higher codimension alone contribute nothing here.

Take smooth projective alterations of the closed divisors, shrinking the open divisors further so the alterations are finite flat there. Pullback followed by pushforward on the open multiplies by the degree, which is invertible in the coefficient field also for inseparable maps. The weight-one part of the first cohomology of each altered open comes from the smooth projective alteration. Hence the indicated pure degree-three image from W is supplied by the projective alterations themselves, using the Gysin twist. More precisely over a finite field the boundary contribution to degree one injects into a sum of copies of the Tate space of weight two by purity in codimension one. The image of \(H^3(W)\) has weight three. In applying the open Gysin thus take just generalized eigenspaces of weight three after twisting. Use proper pushforward on the alterations and injectivity on W to conclude. This also works over any algebraically closed field: spread W, the chosen closed subset, its opens, alterations and maps to an integral model of finite type over \(\mathbf Z[1/\ell]\). After shrinking the base all the specified cohomology maps have locally constant ranks and commute with base change by constructibility and generic base change. The zero restriction to the complement of the support persists, and the required surjectivity of the projective pushforwards can be checked on a geometric fiber over a finite residue field. Finally degree one of each smooth projective alteration is supplied from a curve, for instance by taking a complete intersection curve, its Gysin map and the classical Picard inverse.

Let \(T:\bigoplus H^1(C_j)\to H^3(W)\) be this surjection, suppressing twists and using the degree-one projectors of the curves. Write
\[
                          R={}^tT h^{n-3}T .
\]
This is self-adjoint on the curve side for the direct sum of the alternating polarizations. It is an algebraic endomorphism of the corresponding product of Jacobians up to isogeny, using the divisor description of maps on first cohomology. Its kernel equals that of T by surjectivity and hard Lefschetz. The Rosati involution is positive. In particular the self-adjoint R is semisimple with rational minimal polynomial: use left multiplication on the finite-dimensional rational endomorphism algebra with its positive trace form. Its inverse on its image, extended by zero on the kernel, is a rational polynomial \(R^+\) in R. Then \(T R^+{}^tT\) inverts \(h^{n-3}\) on the required degree, as follows by testing on the image of T. The operator has no other degree support thanks to the curve projectors. This proof does not use positivity of any conjectural polarization on third cohomology.

## 6. Reweighting in degree three

Let \(d=N-n\), use multi-index notation, and write the ambient class as
\[
          [W]=\sum_{|\alpha|=d} m_\alpha x^\alpha,\qquad
                      m_\alpha=\int_W x^{{\bf a}-\alpha}\ge0 ,
\]
with indices bounded componentwise by \({\bf a}=(a_\nu)\). On \(W^2\) use the reweighted product with the extra factors on the **first** copy alone:
\[
                  \Lambda=h_1^{s-3}\prod_\nu(A_\nu+B_\nu)^{a_\nu}.
\]
It is still a hard Lefschetz operator in degree three. For a sublist using the first-side h and coordinate indices J the value of c is \(n+c_J\), using \(c_\emptyset=0\). This is at least \(s+N_J\) since \(c_J\ge n-N_{J^c}\), as every projection fiber has dimension at most \(N_{J^c}\). Thus the largest possible sublist length \(s-3+N_J\) meets the bound. The other sublists were handled in Section 2.

There are only two summands in \(H^3(W^2)\) by \(H^1(W)=0\). They are orthogonal for this form by parity. Hence the form on the first copy alone is nondegenerate. Integrating the second copy identifies its operator on W as
\[
                      P=\sum_\alpha {{\bf a}\choose\alpha}
                           m_\alpha\,h^{s-3}x^\alpha
                       :H^3(W)\xrightarrow{\sim}H^{2n-3}(W).            \tag{7}
\]
Without the binomial weights the corresponding operator
\[
                          P_0=h^{s-3}i^*[W]
\]
is zero there, since \(i^*i_*\) factors through odd cohomology of the ambient product.

By Section 5 the inverse of P is algebraic, supported in that one pair of degrees. Indeed compose (7) with the fixed inverse to \(h^{n-3}\) to obtain an algebraic endomorphism supported in degree three. Its characteristic polynomial on that degree is rational by the supertrace formula and Newton identities. Polynomial inversion gives the assertion. Write u for the inverse tensor, a rational cycle in codimension three on \(W^2\) with cohomology in \(H^3(W)\otimes H^3(W)\). It is symmetric under **geometric** transpose since (7) comes from cup product.

For \(R_\alpha=h^{s-3}x^\alpha\) we have
\[
                 -\int_{W^2}(R_\alpha)_1(R_\beta)_2 u^2\ \ge0           \tag{8}
\]
for every pair. To see this approximate each of the \(2(n-3)\) nef factors on the square by rational ample divisors, adding small multiples of \(h_1+h_2\). Together with one extra ample sum these products kill u cohomologically, since one side gets at least \(n-2\) factors and \(H^{2n-1}(W)=0\). Apply the nonnegative mixed sign in codimension three and take the limit. The mixed sign itself follows by cutting to middle dimension with high multiples of the given ample classes, applying dual weak Lefschetz and the unconditional middle inequality.

Sum (8) with coefficients \(m_\alpha m_\beta\). The sum is zero because \(P_0\) kills \(H^3\). All the summands on this support must vanish. They still vanish with the two additional binomial coefficients, so
\[
                  0=-\int_{W^2} P_1 P_2 u^2=b_3(W).
\]
For the last equality write \(u=\sum_s a_s\otimes b_s\) with both entries of degree three. Multiplying two terms introduces a minus sign when \(b_s\) passes \(a_t\). Put \(F(a,b)=\int_W Pab\), which is alternating. Thus \(\int P_1P_2u^2=-\sum_{s,t}F(a_s,a_t)F(b_s,b_t)\). The inverse tensor is skew under the ordinary flip because F is alternating, so replacing \(a_t\otimes b_t\) by \(-b_t\otimes a_t\) changes the expression into \(-\sum_{s,t}F(b_t,a_s)F(b_s,a_t)=-\operatorname{Tr}((uP)^2)\). The map \(uP\) is the identity in degree three. This proves the theorem.

## 7. Scope and references

The degree-two result uses the divisor index theorem and free semiample Lefschetz with the translated intersection argument. The degree-three result additionally uses the primitive sign proof. Neither uses a Tate theorem for divisors. The dimension conditions incorporate jumps in projection fibers. For the projection image dimensions alone compare Debarre's translated-intersection theorem, arXiv:alg-geom/9503020, Theorem 2.2. For Picard groups in a product of two equal projective spaces compare Arrondo–Caravantes, arXiv:math/0511267, Theorem 3.1 and Remark 3.6, and for a complex Barth–Lefschetz result Bădescu–Repetto, arXiv:math/0701376. In the support calculation one may use the multidegree criterion of Castillo, Cid-Ruiz, Li, Montaño and Zhang, *When are multidegrees positive?* For finite coefficients and one projective space compare Arkhipov–Bondarko, arXiv:2507.06816v2, Theorem 4.6, and for complex products with extra geometric hypotheses Zintl, arXiv:math/0112198, Theorem 16 and Remark 17. The companion *A multiprojective Barth–Lefschetz theorem from dimensions of pairs* now gives the full degree range independently of the sign argument. The use here of a projective bundle to realize each \(h_a\) concerns only the divisor index theorem.

The conclusion is for rational etale cohomology through degree three. It is not an integral Picard-Lefschetz or higher-degree isomorphism theorem. For the embedded fourfold in the product of two three-spaces the total dimension condition allows \(k=2\). It gives no automatic assertion on its third cohomology.
