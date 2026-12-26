# A multiprojective Barth–Lefschetz theorem from dimensions of pairs

## 1. Results for smooth sources

Work over an algebraically closed field of arbitrary characteristic. Write
\[
 P=\prod_{\nu=1}^b\mathbf P(V_\nu),\qquad
 a_\nu=\dim V_\nu-1\ge1,\qquad N_J=\sum_{\nu\in J} a_\nu
\]
and let \(P_J\) denote the subproduct for J. Projective spaces parametrize lines. For a morphism \(f:X\to P\) with X smooth connected projective of dimension n, define
\[
       c_J(X)=2n-\dim(X\times_{P_J} X).
\]
Use every nonempty J, including the full set. Always \(c_J(X)\le\dim f_J(X)\le N_J\) by the general fiber dimension. Equivalently \(n-c_J(X)\) is the defect of semismallness of the projected map. No separability condition is imposed.

Use ordinary geometric etale cohomology. A morphism \(D\to T\) will be called w-connected in cohomology if \(H^i(T,D)=0\) for \(i\le w\), using the cone of restriction shifted by minus one. Equivalently restriction is an isomorphism below w and injective at w. We use coefficients \(\mathbf F_\ell\) for any invertible prime \(\ell\). The smooth-source conclusions also hold with \(\mathbf Z/\ell^u\), \(\mathbf Z_\ell\) and \(\mathbf Q_\ell\) coefficients, and for complex varieties with integral singular cohomology, by Section 6.

**Theorem A.** Suppose \(W\hookrightarrow P\) is a smooth connected closed subvariety. If for some \(k\ge1\)
\[
                       2c_J(W)\ \ge\ N_J+k \quad\text{for all J},        \tag{1}
\]
then \(W\to P\) is \((k+1)\)-connected in cohomology.

In particular **all** cohomology on W through degree k is freely generated additively by the ambient monomials of the appropriate degrees, and odd cohomology there vanishes. For the full index set the inequality gives \(k\le2\dim W-\dim P\). For a singleton it implies \(k\le a_\nu\). In the equidimensional-projection case the other inequalities are simply \(2\dim {\rm pr}_J W\ge N_J+k\). Fiber jumps are allowed in (1).

**Theorem B.** Take maps \(X,Y\to P\) from two smooth connected projective varieties. Let \(D=X\times_P Y\). Suppose \(c_J(X)+c_J(Y)\ge N_J+k\) for every J, with \(k\ge1\).
* If \(X\to P\) is w-connected in cohomology for \(1\le w\le k\), so is \(D\to Y\).
* If \(D\to Y\) is w-connected in cohomology for \(1\le w\le k+1\), so is \(X\to P\).

In particular the diagonal case gives the extra step in Theorem A. There is no generic-position assumption on either map. The fiber products may be singular, nonreduced, or of excess dimension. Section 5 gives versions for local complete intersections.

These results use Deligne's construction as in Fulton–Lazarsfeld and Arkhipov–Bondarko. The key point for a product of targets is to estimate the compactly supported direct images for **each partial product** on a separate open in a single covering. The dimensions of the fibers enter together with the dimensions of their loci. This gives the pair bounds without subtracting twice the largest exceptional fiber dimension. The proof needs neither the decomposition theorem nor a standard conjecture.

## 2. A simultaneous diagonal estimate

We give a more general assertion. Let Z be smooth connected projective of dimension n. For each \(\nu\) take \(q_\nu\ge2\) morphisms of Z to \(\mathbf P(V_\nu)\), with tautological line bundles \(L_{\nu h}\subset V_\nu\otimes\mathcal O_Z\) for \(1\le h\le q_\nu\). Denote their joint map on the indices J by
\[
 z_J: Z\longrightarrow \prod_{\nu\in J}\mathbf P(V_\nu)^{q_\nu},
 \quad c_J(z)=2n-\dim(Z\times_{z_J} Z).
\]
Here a fiber square with subscript \(z_J\) means the fiber square over its target. Let D be the closed equalizer, requiring all \(q_\nu\) points to be equal for each \(\nu\). Put
\[
 e_J=\sum_{\nu\in J}(q_\nu-1),\qquad
 d_J=\sum_{\nu\in J}(q_\nu-1)a_\nu,\qquad e=e_{\{1,\dots,b\}} .
\]
Over Z form
\[
 \bar T=\prod_{\nu,Z}\mathbf P_Z\left(\bigoplus_{h=1}^{q_\nu} L_{\nu h}\right),
                    \qquad j:T\hookrightarrow\bar T
\]
by requiring every component of each projective tuple to be nonzero on T. Thus T is a torus bundle of relative dimension e. The inclusion of D into T sends each common line to its projective diagonal. It is the scheme inverse image of the product of the linear diagonals under
\[
 g:\bar T\longrightarrow\prod_\nu\mathbf P(V_\nu^{\oplus q_\nu}).
\]
In fact equal nonzero representatives are then required with their ratios fixed, and the diagonal avoids the entire omitted boundary.

**Proposition.** For an integer \(k\ge0\), if \(c_J(z)\ge d_J+k\) for every nonempty J, then \(D\to T\) is k-connected in cohomology.

*Proof.* Write \(\Lambda=\mathbf F_\ell,\ t=n+e\) and \(O=\bar T\setminus D\). By properness of \(\bar T\) and the localization triangle,
\[
               R\Gamma(T,D;\Lambda)=R\Gamma_c(O,(Rj_*\Lambda)|_O).
\]
Indeed restriction to D of the direct image on the right before removing D is the constant sheaf, since \(D\subset T\). Verdier duality and smoothness of T identify the dual of the group in degree i with
\[
                           H^{2t-i}(O,(j_!\Lambda)|_O)(t).              \tag{2}
\]
The choice of the two extensions at the boundary is important.

Use \((q_\nu-1)(a_\nu+1)\) linear equations cutting out each of the linear diagonals. The nonvanishing opens of their pullbacks cover O. If an intersection uses r equations from exactly the indices J, then
\[
      r\le d_J+e_J,\qquad
      U=g_J^{-1}(A)
\]
for the projection \(g_J\) to the corresponding subproduct and A affine. In each used projective factor we have imposed the nonvanishing of the product of at least one linear form, and the other factors have been dropped.

Since \(g_J\) is proper, the stalk in degree l of \(Rg_{J*} j_!\Lambda\) is the compactly supported cohomology of the open fiber in T, by proper base change. Consequently
\[
 \dim\operatorname{supp} R^l g_{J*}j_!\Lambda+l
       \ \le\ \dim(T\times_{g_J}T)
       \ =\ 2t-c_J(z)-e_J.                                             \tag{3}
\]
For the inequality, stratify the image of \(g_J|_T\) by fiber dimension f. Cohomology with compact supports is zero above \(2f\). The maximum of the stratum dimension plus \(2f\) is the dimension of the fiber square. For the equality, a point in that square gives two points of Z with precisely the required projected equalities and any additional coincidences allowed. Over each pair in \(Z\times_{z_J}Z\) we have \(2e\) nonzero ratio parameters before identifying the \(e_J\) corresponding ones. Indeed the lines match in the fixed vector spaces over the fiber square, so the identifications are literal. Thus its dimension is \(\dim(Z\times_{z_J}Z)+2e-e_J\).

Artin vanishing over A for constructible sheaves with the dimension of support, followed by Leray, bounds the cohomology on U with the sheaf \(j_!\Lambda\) above by \(2t-c_J(z)-e_J\). In the alternating Cech spectral sequence of this finite open cover, using only distinct indices, the corresponding total degrees are at most
\[
            2t-c_J(z)-e_J+r-1\le 2t-c_J(z)+d_J-1
                                           \le 2t-k-1
\]
since the covering degree is \(r-1\). This proves the required vanishing in (2). \(\square\)

## 3. Removing the torus bundles

We use two elementary facts and include the details.

1. Connectivity through w is equivalent before and after pulling a morphism back along a bundle of nonzero vectors in a line bundle on the target. Indeed for a map \(A\to B\) the Gysin triangles on the two bases give an exact sequence
\[
 \cdots\to H^{i-2}(B,A)(-1)\longrightarrow H^i(B,A)
       \longrightarrow H^i(B',A')\longrightarrow H^{i-1}(B,A)(-1)
       \longrightarrow\cdots ,
\]
where the primes are the total spaces with zero sections removed. This uses the Thom isomorphism for a line bundle, valid on singular bases too by local triviality, and natural for base change. This sequence proves one direction immediately and the other by induction on i. Iterate for any product of these bundles.
2. For \(A\to B\to C\) with the first morphism k-connected, w-connectivity of the second implies that of the composite when \(w\le k\). Conversely w-connectivity of the composite implies that of the second for \(w\le k+1\). Indeed use the exact triangle with terms \(R\Gamma(C,B), R\Gamma(C,A), R\Gamma(B,A)\) in this order.

For \(X,Y\to P\) in Theorem B apply the proposition to \(Z=X\times Y\) and the two maps per index. The equations of D have their prescribed meaning and \(c_J(z)=c_J(X)+c_J(Y)\), by rearranging the factors. Let
\[
   U_P=\prod_\nu(V_\nu\setminus0),\qquad U_X=X\times_P U_P
\]
and likewise for Y and D. Over T specify in addition one nonzero representative for each of its projective tuples. This gives \(U_X\times U_Y\), and over D gives exactly \(U_D=U_X\times_{U_P}U_Y\). Thus by fact 1 the first arrow in
\[
                   U_D\longrightarrow U_X\times U_Y
                            \longrightarrow U_Y                        \tag{4}
\]
is k-connected. The composite has the connectivity of \(D\to Y\) by fact 1 again.

For \(w\le k+1\) the second map in (4) is w-connected if and only if \(X\to P\) is. Indeed by a point of \(U_X\) and Kunneth the projection is w-connected exactly when \(U_X\) has zero reduced cohomology below w. The map \(U_X\to U_P\) satisfies this same criterion. Its target has zero reduced cohomology through \(k+1\) since \(a_\nu\ge k\) and the punctured affine spaces have their first positive-degree cohomology in degree \(2a_\nu+1\). Apply fact 1 on P. Now fact 2 proves both assertions of Theorem B. Take \(X=Y=W\) a closed subvariety for Theorem A. In this case \(D\to Y\) is the identity, proving even the endpoint assertion via the second part of Theorem B.

## 4. Consequences, examples and bounds

**Several intersections.** Suppose \(X_1,\dots,X_q\to P\) are as in Theorem B, \(q\ge2\), and
\[
                 \sum_i c_J(X_i)\ge(q-1)N_J+k
                         \quad\text{for all nonempty J}.
\]
Then for the fiber product D of all of them over P the map from \(U_D\) to \(\prod_i U_{X_i}\) is k-connected. Indeed apply the proposition with source \(\prod_i X_i\) and \(q_\nu=q\), then fact 1. In particular if all \(X_i\to P\) for \(i<q\) are w-connected with \(1\le w\le k\), then \(D\to X_q\) is w-connected. Conversely if this last map is w-connected with \(1\le w\le k+1\), all those \(X_i\to P\) are w-connected, by the same projection argument. For these statements all singleton bounds give \(a_\nu\ge k\).

**Low-degree standard conjectures.** For smooth W in Theorem A, in rational etale cohomology the Lefschetz inverses in every degree \(i\le k\) are algebraic. Indeed \(H^i(W)\) is zero for i odd and otherwise has a basis of restricted monomials. For a rational ample h the matrix \(\int_W x_\alpha x_\beta h^{n-i}\) on that basis is rational and nonsingular by hard Lefschetz. The inverse matrix gives the inverse correspondence by external products. Numerical and homological equivalence agree on cycles of codimension \(r\) and of dimension \(r\) whenever \(2r\le k\), since the upper and lower cohomology groups have rational algebraic bases pairing perfectly. This step uses no Tate theorem.

For the **strict numerical sign** in a further codimension one may invoke Theorem B of *Primitive intersections of algebraic cycles in arbitrary characteristic*. That independent result needs complementary dimensions of the spans of algebraic cycles only in strictly smaller codimensions. Here it gives the strict numerical mixed sign in every codimension \(r\le\min(\lfloor n/2\rfloor,\lfloor k/2\rfloor+1)\). None of the preceding connectivity or equivalence assertions uses that result.

**A fourfold in the product of two projective three-spaces.** If W is smooth of dimension four with both projections dominant, \(k=2\) always works. Indeed for each projection the generic fibers are curves, fibers of dimension two occur over a locus of dimension at most one, and no fiber can have dimension three. For the last assertion, such a fiber would contain a whole \(\mathbf P^3\) as a smooth subscheme F. The normal sequences give
\[
          0\to N_{F/W}\to \mathcal O_F^3\to N_{W/P}|_F\to0,
                     \qquad N_{F/W}=\mathcal O_F(-a).
\]
The rank-two quotient forces \(a^3=0\) from its third Chern class, hence \(a=0\). But its second Chern class is \([W]|_F\) by self-intersection, a positive multiple of the square of the hyperplane class by dominance of the corresponding projection. Thus the pair dimension for one projection is at most \(\max(3+2,1+4)=5\), giving \(c_J\ge3\) there. For both projections it is four. In particular the two restricted hyperplanes form a basis of \(H^2\) even with finite coefficients prime to the characteristic, and \(H^1=0\). As explained below, the intersection inequality uses the independent primitive sign input. The cohomological result here is independent of that calculation.

Write \(x,y\) for these hyperplanes on W and \((\alpha,\beta,\gamma)=(\int_W x^3y,\int_W x^2y^2,\int_W xy^3)\), positive by dominance and log concavity using ample approximation. On the formal list \(x^2,xy,y^2\) use the intersection matrix Q and multiplication by \(x+y\) from the formal list \(x,y\) given by T,
\[
 Q=\begin{pmatrix}0&\alpha&\beta\\\alpha&\beta&\gamma\\\beta&\gamma&0\end{pmatrix},
 \qquad T=\begin{pmatrix}1&0\\1&1\\0&1\end{pmatrix}.
\]
The cross product v of the columns of QT gives a cohomologically primitive cycle because the two hyperplanes span the entire second cohomology. By the nonnegative middle sign of Theorem A of *Primitive intersections of algebraic cycles in arbitrary characteristic*,
\[
              0\le v^t Q v=\det(Q)\det(T^t Q T)
                     =\beta(2\alpha\gamma-\beta^2)\det(T^t Q T).
\]
The cofactor identity holds even when Q is singular. The last determinant is negative by the ample divisor index theorem. Thus \(\beta^2\ge 2\alpha\gamma\). At equality the same primitive theorem gives numerical vanishing of the cycle represented by v. This alone would not imply its homological vanishing.

For an example with jumping fibers take two equations \(\sum_{j=0}^3 X_jY_j=\sum_{j=0}^3\lambda_j X_jY_j=0\), where the four scalars are distinct. A dependence of their differentials on the common zero locus would force both projective points to be supported on the same single coordinate, impossible by the first equation. Each projection has curves for general fibers and planes over the four coordinate points. The largest-fiber bound would use \(4-2=2\) for a singleton and miss (1) at \(k=2\). The pair bound gives 3.

**Mixed dimensions and sharpness.** For products \(W=\prod W_\nu\) of smooth subvarieties \(W_\nu\subset\mathbf P^{a_\nu}\), the quantities \(2c_J-N_J\) are the subset sums of \(2\dim W_\nu-a_\nu\). For instance let one factor be a smooth even-dimensional quadric of dimension \(k+1\) in \(\mathbf P^{k+2}\) for k odd, and all other factors entire projective spaces of dimension at least k. Then the hypotheses hold, but the extra middle class on the quadric prevents surjectivity in degree \(k+1\). For even \(k\ge2\) use a smooth cubic hypersurface of odd dimension \(k+1\) over the complex numbers, whose primitive middle Betti number is positive by the Euler characteristic formula. Thus the upper degree of isomorphism in the criterion cannot be increased in general.

## 5. Singular sources

Here is a useful refinement of the proposition, still with field coefficients. It both treats local complete intersections and keeps track of possible high-dimensional exceptional fibers over the singular strata. For clarity we formulate a version allowing any proper source Z.

Take a finite stratification of Z into smooth pure-dimensional locally closed strata S on which the ordinary cohomology sheaves of the Verdier dual \(\mathbb D_Z\Lambda\) are lisse. Write \(w_S=\dim S\) and
\[
 u_S=-\max\{i:\mathcal H^i(\mathbb D_Z\Lambda)|_S\ne0\}.
\]
Ignore strata with zero restriction. Replace the number \(c_J(z)\) in Section 2 by
\[
                   C_J(z)=\min_S\{u_S-\dim(S\times_{z_J}S)\}.           \tag{5}
\]
For smooth Z with the one-stratum choice this is the previous number. The proposition remains true under \(C_J(z)\ge d_J+k\).

Indeed the dual of the relative group in degree i is
\[
                          H^{-i}(O,j_!\mathbb D_T\Lambda).
\]
On the torus bundle \(T_S\) above S the degrees of \(\mathbb D_T\Lambda\) are at most \(-u_S-2e\) by smooth pullback. For the compact direct image from \(T_S\) to the J factors the same fiber argument as before gives an upper bound on the sum of degree and dimension of support of
\[
  \dim(T_S\times_{g_J}T_S)-u_S-2e
      =\dim(S\times_{z_J}S)-u_S-e_J\ \le\ -C_J(z)-e_J.
\]
In detail, on a fiber of dimension f the compact cohomology of the restricted complex vanishes above \(2f-u_S-2e\) by the ordinary sheaf spectral sequence. The asserted bound follows by stratifying by f. Filter by the strata using the triangles for compact direct image, taking a stratification with the frontier condition. The bound holds for the union because the support of a sheaf in a given degree is contained in the union of the two outer supports in that degree in the cohomology exact sequence. Artin vanishing and the same cover give \(-C_J(z)-e_J+r-1\le-k-1\), as required.

In (5) for a map \(X\to P\) use the ordinary partial projection in place of \(z_J\). The numbers add for products of sources with their separate maps when using product strata. This follows by external duality over a field, and the equality of the fiber square with a product of fiber squares. Consequently Theorems A and B and the multiple intersection assertion hold for proper connected sources with these numbers in the hypotheses. For the singleton bounds observe that on a dense smooth stratum of any irreducible component the contribution is at most the projection image dimension, taking the stratification adapted to the components.

For Z equidimensional of dimension n and locally a complete intersection, \(\Lambda[n]\) is perverse, by the local complete intersection depth theorem. Thus \(\mathbb D_Z\Lambda[-n]\) is perverse, giving \(u_S\ge n+w_S\). In particular the following more geometric replacement suffices:
\[
              \min_S\{n-w_S+c_J(S)\},\qquad
                   c_J(S)=2w_S-\dim(S\times_{z_J}S).
\]
The bound with this minimum must be applied on a stratification already adapted to the dualizing complex. Its individual terms may change under refinement. Over the complex numbers a common algebraic Whitney stratification adapted to the local topological type works for all primes by comparison. For **any** such stratum the expression is at least \(n-\max_y\dim z_J^{-1}(y)\) by projection from the fiber square to S. So the largest-fiber bound also follows. This last estimate is uniform in the coefficients. The sharper smooth bound of Theorem A uses just one stratum.

## 5.1. Saturation of ambient hyperplanes from strict projection dimensions

Let \(W\subset\prod_\nu\mathbf P^{a_\nu}\) be smooth connected projective, \(N_J=\sum_{j\in J}a_j\), and suppose \(2\dim p_J W>N_J\) for every nonempty J. Then for every invertible prime the hyperplanes are independent in \(H^2(W,\mathbf F_\ell(1))\) and span a saturated free submodule of \(H^2(W,\mathbf Z_\ell(1))\).

Here is the short argument. In the notation of Section 2, for two copies of W let T over \(W^2\) be the bundle of nonzero ratios of the two tautological lines for every coordinate. It maps into \(\prod\mathbf P^{2a_\nu+1}\), properly over the open where both components in each pair are nonzero. The inverse image of the product of linear diagonals is W. For every connected finite etale cover \(T'\to T\), the dimension of the projected image at J is \(2\dim p_J W+|J|>N_J+|J|\), strictly greater than the sum of corresponding linear codimensions. Thus Debarre, arXiv:alg-geom/9503020, Theorem 1.4(2a), makes its inverse image of W connected as well. The cover is irreducible by smoothness. And W itself has trivial etale fundamental group by Debarre, Corollary 2.4, under exactly the stated inequalities. Hence T has no nontrivial connected finite etale covers.

The bundle has constant first higher direct image since torus translations act trivially on cohomology. The transgression from degree one of the torus fiber to degree two of \(W^2\) is therefore injective. Its images are the differences of the two pullbacks of each hyperplane class, by the usual Gysin sequence. By pullback to the first factor at a point of the second this gives independence modulo \(\ell\). The same triviality of the fundamental group of W implies \(H^2(W,\mathbf Z_\ell)\) has no torsion, and reduction gives the asserted saturation.

Combining with Theorem D of *Specializing translated intersections in flag varieties*, for **every** smooth connected \(W^n\subset\mathbf P^m\times\mathbf P^m,\ n\ge m+1\), with both projections dominant, the two classes generate integral \(\ell\)-adic degree two and, over the complex numbers, integral cohomology in degree two and the Picard group itself. The case \(m=1\) is immediate. This distinguishes the free rank-two conclusion of Arrondo–Caravantes, arXiv:math/0511267, Theorem 3.1, from their further expectation of generation just after Example 4.3. The complex Picard generation also follows directly by combining the saturation argument with their theorem. For comparison see Bădescu–Repetto, arXiv:math/0701376, on torsion under a different dimension bound. For the fourfold in Section 4 the full integral cohomological result follows already from Theorem A here without any companion theorem. The saturation argument by itself does not identify all degree-two classes with finite coefficients when there might be torsion in integral degree three.

## 6. Coefficients and comparison

First transfer the **unconditional proposition of Section 2** to the desired coefficient rings. The argument over \(\mathbf F_\ell\) works for every invertible prime. For fixed \(\ell\) the short exact coefficient sequences and the relative cohomology sequence give the same vanishing with \(\mathbf Z/\ell^u\) by induction. Then take inverse limits, using finiteness at each level and hence the Mittag–Leffler condition, and invert \(\ell\). Over the complex numbers compare with finite-coefficient singular cohomology. The integral relative groups are finitely generated and their reductions modulo every prime inject into the corresponding relative groups with finite coefficients. Thus the unconditional vanishing holds integrally. For the sharper singular assertion this procedure requires the bound at the prime in question, and for integral singular cohomology it requires it at every prime. A common adapted stratification satisfying the numerical inequalities suffices.

For the conditional assertions of Theorem B and Section 4 repeat the proof of Section 3 **over the desired ring** using this transferred proposition. In particular no change of coefficients in the premise is made. The two exact triangles and the Thom calculation hold with these coefficients. Here are details of the only other step, the projection criterion in (4).

Use derived Kunneth for the constant coefficients in question. For finite coefficients see Arkhipov–Bondarko, Proposition 1.2(6) and Lemma 4.5. In the cases used here one may also deduce the formula directly from proper Kunneth on the bases, applying the Gysin triangles successively to the punctured line bundles on each factor. The external-product maps intertwine the triangles by naturality of cup product and of the Thom classes. Thus the isomorphism before removing one zero section implies it after removal. This applies also to singular proper bases. The integral adic version follows by reduction from bounded complexes with finitely generated cohomology over \(\mathbf Z_\ell\), which are perfect, and derived completeness. For singular cochains use ordinary integral Kunneth on finite CW models.

A point splits the cochain complex for \(U_X\) into the coefficient ring in degree zero and a reduced summand C. Under Kunneth the complementary summand for the projection in (4) is \(C\otimes^{\mathbf L} R\Gamma(U_Y)\). If the cohomology of C is zero below w, so is that of this tensor product. For \(\mathbf Z\) and \(\mathbf Z_\ell\) the only possible Tor term below w comes from degrees w and zero, and the degree-zero cohomology of \(U_Y\) is free. For \(\mathbf Z/\ell^u\) the complexes are perfect by reduction of the integral adic ones. Represent each by a bounded finite free complex with differentials in the maximal ideal, by successively cancelling unit entries. Its lowest nonzero term contributes nonzero cohomology, since the socle in that term is killed by the outgoing differential. Thus the reduced complex starts at or above w and the other complex at or above zero. The tensor product starts at or above w. Over fields the same assertion is immediate. Conversely evaluation at a point of \(U_Y\) makes C a direct summand of the tensor product. The criterion follows in all cases, and iteration handles any finite number of factors.

Deligne's passage to the torus bundle and the linear diagonal underlies Fulton–Lazarsfeld, *Connectivity and its applications in algebraic geometry* (1981), §9, and Arkhipov–Bondarko, *Some Étale Lefschetz and Barth-Type Theorems in Arbitrary Characteristic*, arXiv:2507.06816v2, §§3–5, especially their Proposition 4.1, Lemma 4.2, Proposition 4.4 and Theorem 4.6. Their §2 gives the depth background. For one projective space and an embedding Theorem A is already part of that work. Here the same partial compactification works for different projective factors with separate coincidence conditions, and the compact direct image on each partial product gives the precise defect estimate in (3). Compare also Debarre, *Théorèmes de connexité pour les produits d'espaces projectifs et les grassmanniennes*, arXiv:alg-geom/9503020, Lemma 2.1 and Theorem 2.2, for the simultaneous use of several projective factors and connectedness with image-dimension hypotheses, and Bădescu–Repetto, *A Barth-Lefschetz theorem for submanifolds of a product of projective spaces*, arXiv:math/0701376, for two factors over the complex numbers. The conclusions in this note concern cohomology and do not assert homotopical connectivity.
