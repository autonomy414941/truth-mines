# Integral incidence on algebraic representatives and the radical of curve classes

*Research manuscript. Theorems 1–3 are independent of any proposed sign or Tate theorem. Section 7 identifies the additional input used there for positivity.*

## 1. Results

Work over an algebraically closed field k of arbitrary characteristic. All varieties called smooth projective are of pure dimension. Take smooth projective X and Y and \(1\le r\le\dim X,\ 1\le s\le\dim Y\). Use **integral** Chow groups unless otherwise specified. Write \(A^r(X)\) for the subgroup of algebraically trivial cycles modulo rational equivalence and
\[
                   \phi:A^r(X)\longrightarrow A(k)
\]
for its universal regular homomorphism when it exists. Thus A is the algebraic representative. For a smooth projective connected parameter T, a base point and a family \(Z\in\mathrm{CH}^r(T\times X)\), write \(f_Z:\operatorname{Alb}(T)\to A\) for the homomorphism induced by taking differences of fibers followed by \(\phi\). The map on T is a morphism by regularity. For a pointed smooth projective curve C with Jacobian \(J(C)\), this homomorphism on points is \(\phi Z_*\) on degree-zero divisor classes. Use \(B,\psi,g_W\) similarly in codimension s on Y. Dual abelian varieties and dual morphisms are indicated by a hat.

**Theorem 1 (connected generation).** In characteristic \(p>0\), as C and Z vary the finite group schemes
\[
                        f_Z(J(C)[p]^0)
\]
generate \(A[p]^0\). A finite list suffices. In fact the same list then generates the connected summands at every level \(p^a\). Here generation is by the image of the sum morphism from the product. This asserts nothing about generation of the étale summand by this list.

Let X and Y have dimensions n and m. Given
\[
       D\in\mathrm{CH}^{n+m+1-r-s}(X\times Y),
\]
define \(I_D(Z,W)\) by taking the product of the pullbacks of Z, W and D on \(T\times S\times X\times Y\), pushing to \(T\times S\) and discarding the two axes of the resulting divisor. A mixed divisor is viewed as a homomorphism \(\operatorname{Alb}(T)\to\operatorname{Pic}^0(S)_{\rm red}\) by restricting to a point on T and subtracting the restriction at the base point. This fixes the sign. An integral divisor modulo axes gives an actual homomorphism.

**Theorem 2 (integral incidence).** Whenever both algebraic representatives exist, there is a unique homomorphism of abelian varieties
\[
              Q_D:A\longrightarrow\widehat B,\qquad
              I_D(Z,W)=\widehat g_W Q_D f_Z                         \tag{1}
\]
for all families. There are **no denominators**, including at the characteristic. Transposing D gives the dual homomorphism. For miniversal families on A and B inducing multiplication by a and b the incidence homomorphism is divisible by \(ab\). No condition on the images of Bloch maps, no isomorphism assumption on Tate modules of regular homomorphisms and no universal cycles of degree one are required.

For example in odd dimension \(2r-1\) with \(X=Y\) and \(D=\Delta_X\), whenever the representative exists this supplies the integral symmetric morphism realizing all normalized incidences. Whether it is an isogeny, an isomorphism, or has a prescribed positivity is a separate question. For all \(n\ge3\) apply (1) to \(X=Y,\ r=s=2,\ D=\Delta_*h^{n-3}\), where h is an integral ample class. Murre's representative A exists in codimension two. Write Q for this symmetric morphism and
\[
               K=(\ker Q)^0_{\rm red},\quad A'=A/K.
\]
By symmetry Q descends to a symmetric isogeny \(Q':A'\to\widehat{A'}\). Indeed it kills K and its image lies in the annihilator of K by duality. The quotient has finite kernel for the resulting morphism.

Take an invertible prime \(\ell\). Write \(H^i\) for geometric étale cohomology, indicating coefficients and twists where useful. Let N be the rational \(\ell\)-adic subspace of \(H^3(X,\mathbf Q_\ell(2))\) spanned by images of all
\[
               Z_*:H^1(C,\mathbf Q_\ell(1))\longrightarrow
                               H^3(X,\mathbf Q_\ell(2)).
\]
Let R be the radical of the restriction to N of the alternating form \(\int_X uvh^{n-3}\). Put \(F=N\cap(H^3(X,\mathbf Z_\ell(2))/\mathrm{tors})\) and \(R_0=R\cap F\). For an abstract abelian group M the notation \(T_\ell M\) means the inverse limit of \(M[\ell^a]\) under multiplication by \(\ell\). Write \(V_\ell=T_\ell\otimes\mathbf Q_\ell\).

**Theorem 3 (the two obstructions).** There is a canonical exact sequence of lattices
\[
       0\longrightarrow T_\ell\ker\phi
         \xrightarrow{\,T_\ell\lambda^2\,}R_0
         \longrightarrow T_\ell K\longrightarrow0 .                    \tag{2}
\]
Here \(\lambda^2\) denotes the second Bloch map. The lattice \(F/R_0\) with negative cup pairing identifies with \(T_\ell A'\) with the first Chern form of \(Q'\). In particular its discriminant has \(\ell\)-adic valuation \(v_\ell(\deg Q')\).

For a threefold X the following are equivalent.

1. For every smooth projective connected curve C, numerical triviality implies homological triviality on the mixed part \(H^1(C)\otimes H^3(X)\) of rational codimension-two cycles on \(C\times X\).
2. \(R=0\).
3. The integral incidence morphism Q is an isogeny and \(\phi\) is injective on \(\ell\)-primary torsion.

Thus the full statement \(D^2(C\times X)\) for all C is equivalent to condition 3 together with \(D^2(X)\). The latter concerns one-cycles on X. Neither the equality of the two general equivalence relations nor either vanishing in (2) is assumed. In all dimensions covered by the theorem one has
\[
              \operatorname{rank}(\text{cup on }N)=2\dim A',
\]
independently of \(\ell\). If \(N=H^3(X,\mathbf Q_\ell(2))\), both obstructions vanish. In dimension three and under that spanning assumption this also gives \(\ell\nmid\deg Q\).

## 2. Curves and the connected group scheme

We prove Theorem 1. Recall that the universal regular homomorphism is surjective. In characteristic p let H be the sum in \(A[p]\) of all the indicated connected images and \(A[p]_{\rm red}\). A finite sum attains the sum, since the increasing integer lengths of finite subgroup schemes are bounded. Suppose H is proper. Let
\[
           q:A\longrightarrow A/H,\qquad v:A/H\longrightarrow A,
              \qquad vq=[p]_A .
\]
The isogeny v is radicial since H contains the reduced part. Over k its inverse on points is unique. For every f from a curve family, qf kills the whole \(J(C)[p]\), using the connected-reduced splitting over a perfect field. Consequently \(qf=f'[p]\) for an actual homomorphism \(f':J(C)\to A/H\), so \(vf'=f\).

Consider the group map \(\phi'=v(k)^{-1}\phi\). It is regular on smooth curves since the preceding lift gives it on degree-zero divisors, and families on open curves extend by closure to smooth projective completions. We explain why it is regular in the required sense. On any smooth connected parameter variety T the point map induced by \(\phi'\) is a lift of a morphism \(a:T\to A\). Its restriction to every smooth curve mapping to T is morphic, allowing for a constant translation by the choice of base point. Here one uses pullback of Chow classes between smooth varieties and compatibility of successive pullbacks to points.

Base change v by a and reduce the source. This gives a finite radicial cover \(\pi:T'\to T\) with the same underlying topological space and a morphism \(b:T'\to A/H\). The cover is integral since T is. Locally on T both source and target coordinates of b can be taken on affine opens. A coordinate x of b has \(x^{p^e}\) in the coordinate ring of T for some e, by pure inseparability and normality. If \(e>0\), this function on T has zero differential. In fact every tangent direction at a closed point is tested on a smooth curve by using an étale coordinate chart and a line, and on such a curve the function is a \(p^e\)-th power by the morphic lift. Equality on closed points suffices on the reduced curve. The vanishing of the differential follows by smoothness. Over the perfect base the kernel of the differential on \(k(T)\) is \(k(T)^p\). The root is regular by normality and agrees on the cover with \(x^{p^{e-1}}\). Iteration descends x. Equations and gluing can be checked after pullback. Thus b descends to the desired morphism on T.

Universality now factors \(\phi'\) through a homomorphism \(s:A\to A/H\) with \(vs=1\), by surjectivity on points. A section of an isogeny between abelian varieties of equal dimension would be surjective and make it an isomorphism, a contradiction. This proves generation at level p since the connected subgroup of the sum with the reduced part is the connected sum.

For a finite list generating at level p write f for the sum homomorphism. To lift a section of \(A[p^a]^0\) locally in the faithfully flat topology, first lift its p-multiple by the preceding level, then lift that preimage under multiplication by p on the connected p-divisible group of the product of Jacobians. Correct the difference at level p. This proves generation at every level. The argument includes local-local factors.

The analogue needed on points is the following known statement.
\[
           T_\ell A^r(X)\longrightarrow T_\ell A
                    \quad\hbox{is surjective for all primes }\ell ,
          \qquad \ker\phi\quad\hbox{is divisible}.                    \tag{3}
\]
Use Achter–Casalaina-Martin–Vial [W, Corollary 1.6]. Indeed \(\phi\) cannot lift through a nontrivial étale isogeny by the same universal-property argument. The connected result above uses a different lifting test. Surjectivity in (3) alone, at the characteristic, does not detect any connected kernel.

## 3. Construction and removal of p-denominators

Fixing Z gives a homomorphism
\[
                b_Z:B\longrightarrow\widehat{\operatorname{Alb}(T)}
\]
by applying the D-correspondence and Z to an algebraically trivial cycle on Y, obtaining a divisor class on T. It is regular before factoring through \(\psi\). Indeed on any smooth parameter base this construction is induced by a family of divisor classes by the projection formula and compatibility with restriction to points. It therefore factors by universality. Similarly fixing W gives \(a_W:A\to\widehat{\operatorname{Alb}(S)}\). By restriction of the divisor in the two orders,
\[
             I_D(Z,W)=\widehat{g_W}\,\widehat{b_Z}=a_W f_Z.              \tag{4}
\]
Choose miniversal families U on A and V on B with \(f_U=[a],g_V=[b]\), \(a,b>0\). These exist for every surjective regular homomorphism [B, Section 3.3]. For the moment put
\[
              Q_D=\frac{I_D(U,V)}{ab}
                   \in\operatorname{Hom}(A,\widehat B)\otimes\mathbf Q .
\]
Equation (4) first with one and then both miniversal families gives
\[
         Q_D f_Z=\widehat{b_Z},\qquad
         \widehat{Q_D}\,g_W=\widehat{a_W}.                             \tag{5}
\]
Indeed \(I_D(U,V)=a\,a_V=b\,\widehat{b_U}\) and \(I_D(Z,V)=a_V f_Z=b\,\widehat{b_Z}\), and likewise in the other order. This proves (1) rationally, independence of choices, uniqueness and transpose compatibility. Both composites in (5) are integral.

Suppose the characteristic is positive and M is the least positive integer clearing denominators of \(Q_D\). If \(p\mid M\), (5) and Theorem 1 imply that \(u=MQ_D\) kills \(A[p]^0\) and \(\widehat u\) kills \(B[p]^0\). The restriction of u to \(A[p]\) has étale image by the first vanishing. By Cartier duality on the p-torsion group schemes it has multiplicative image by the second, since it factors into the dual of \(B[p]/B[p]^0\). An étale subgroup of such a diagonalizable p-group is trivial over k. Thus u kills \(A[p]\), and factoring it through \([p]_A\) contradicts minimality. This proves integrality at p.

## 4. Invertible primes and the sign of the pairing

For \(u:A\to\widehat B\) let \(e_\ell(u)\) be the pairing on \(T_\ell A\times T_\ell B\) given by the mixed first Chern class of the pullback of the Poincaré bundle on \(\widehat B\times B\). This is the perfect evaluation pairing applied after u in the first slot, with the sign fixed by this formula. Extend linearly for rational homomorphisms. For \(A=B,\ u=\phi_L\), with \(\phi_L(x)=t_x^*L-L\) and \(t_x(y)=y+x\), it is precisely the alternating form of \(c_{1,\ell}(L)\). Indeed the divisor modulo axes is the addition pullback of L minus its two pullbacks. Its mixed class on the two Tate modules is the alternating form with the first variable from the first copy.

Write \(l_r=T_\ell\lambda^r\) and \(l_s=T_\ell\lambda^s\) for the Bloch maps on Tate modules, taking values in the torsion-free quotients of \(H^{2r-1}(X,\mathbf Z_\ell(r))\) and \(H^{2s-1}(Y,\mathbf Z_\ell(s))\), respectively. Use
\[
  [u,v]_D=\int_{X\times Y}{\rm pr}_X^*u\smile{\rm pr}_Y^*v\smile
                              \operatorname{cl}(D)\in\mathbf Z_\ell(1).
\]
We claim for arbitrary \(x\in T_\ell A^r(X), y\in T_\ell A^s(Y)\)
\[
  e_\ell(Q_D)(T_\ell\phi(x),T_\ell\psi(y))=-[l_rx,l_sy]_D .           \tag{6}
\]
For this calculation we use the correspondence compatibility of the Bloch map, its degree-one Kummer description and Suwa's rational image theorem [B, Proposition 2.1 and Appendix A].

First let x and y be obtained by applying Z and W to Tate elements on two curves. Bloch and Kummer give \(l_rx=Z_*v,\ l_sy=W_*w\), with v and w the degree-one classes on the curves. Formula (1) and the mixed divisor calculation give (6). To see the sign, for terms \(\alpha\otimes u\) and \(\beta\otimes u'\) of the family classes of respective parameter degrees one, the mixed class of the product pushforward is
\(-\alpha\otimes\beta\,[u,u']_D\). The class u of odd degree crosses \(\beta\) once. Evaluation of first cohomology of either curve on its Jacobian Tate module uses Poincaré duality, equivalently Kummer and the Abel map. The conventions for the two contractions are identical, so any common switch of order cancels. Terms of other parameter degrees do not contribute to this mixed class. This computes the full sign with the divisor convention in Section 1.

Next, if \(T_\ell\phi(x)=0\), then \([l_rx,l_sy]_D=0\) for y from any curve family. In fact for a fixed W on a curve S the divisor-valued map on \(A^r(X)\) is \(a_W\phi\). Applying Kummer shows the resulting degree-one class on S is zero. By transposition and correspondence compatibility its pairing with any degree-one class on S is the required vanishing. By Suwa's theorem the image of \(l_s\) **after tensoring with** \(\mathbf Q_\ell\) is spanned by images of curve families. This proves vanishing for every y. The same holds with the roles reversed.

Finally some finite sum of Jacobians maps onto A by curve families. Indeed algebraic equivalence is generated by differences over smooth projective curves, and the finite sums of the corresponding abelian subvarieties attain their maximal dimension. Their sum contains the image of \(\phi\), which is surjective. The resulting abelian variety map has a rational section by complete reducibility. Thus after tensoring with \(\mathbf Q_\ell\) replace x by a sum of elements from curves with the same image under \(V_\ell\phi\), and similarly for y. The two vanishing assertions and the curve calculation prove (6).

Both arguments of the left side in (6) run through the full integral Tate modules by (3). Its right side is integral. Perfect evaluation therefore gives integrality of \(T_\ell Q_D\). If \(\ell\mid M\), this means \(MQ_D\) kills the finite étale scheme \(A[\ell]\). Factor through \([\ell]\) as in Section 3. We conclude \(M=1\), proving Theorem 2. In particular no integral version of Suwa's rational spanning assertion was used.

An integral symmetric morphism to the dual of an abelian variety over k is \(\phi_L\) for an integral Néron–Severi class. Recall that the classical isogeny assertion suffices here. Add a sufficiently large multiple of a fixed polarization to make the symmetric morphism an isogeny, using a nonzero determinant polynomial on a rational Tate module, and then subtract that multiple in the Néron–Severi group. This includes characteristic two [M, Section 20].

## 5. The lattice and its kernel

Now use \(r=s=2\) and \(D=\Delta_*h^{n-3}\). The second Bloch map is injective on prime-to-characteristic torsion by the Merkurjev–Suslin theorem in the standard Bloch-map formulation [B, Appendix A]. Its restriction to \(A^2(X)[\ell^\infty]\) is an injection of a divisible group, since algebraically trivial cycles form a divisible group by generation over curves. Its image is thus a direct summand as an abelian group in \(H^3(X,\mathbf Q_\ell/\mathbf Z_\ell(2))\). The Tate module of the latter group identifies with \(H^3(X,\mathbf Z_\ell(2))/\mathrm{tors}\) by the coefficient exact sequence. Consequently the image of \(l_2\) is saturated in this lattice. Its rational span is N by Suwa. We have an isomorphism
\[
                       T_\ell A^2(X)\xrightarrow{\,l_2\,} F.
\]

Transfer the surjection in (3) to F and then compose with \(T_\ell A\to T_\ell A'\). The latter map is surjective with kernel \(T_\ell K\) by the quotient sequence of abelian varieties. By (6) the negative cup form on F is the pullback of the pairing of \(Q'\). This form on the target is nondegenerate over \(\mathbf Q_\ell\), since \(Q'\) is an isogeny, even when \(\ell\) divides its degree. The combined kernel is exactly \(R_0\). This proves (2) by left exactness of Tate modules and proves the lattice identification in Theorem 3. Perfect evaluation identifies the valuation of the discriminant on the quotient with the length of the cokernel of \(T_\ell Q'\), which is \(v_\ell(\deg Q')\).

If \(N=H^3(X,\mathbf Q_\ell(2))\), hard Lefschetz gives zero radical. For \(n=3\) the full integral cup form modulo torsion is unimodular by duality. For arbitrary n the same conclusion about unimodularity holds at any prime where \(h^{n-3}\) is an isomorphism on the free integral cohomology groups in the two degrees. The rational hard Lefschetz theorem alone would not justify this integral conclusion for \(n>3\).

The group \(\ker\phi\) is divisible by (3), so \(T_\ell\ker\phi=0\) if and only if its \(\ell\)-primary torsion is zero. In fact any nonzero point killed by \(\ell\) can be lifted successively to an infinite compatible sequence. Also \(T_\ell K=0\) if and only if \(K=0\), equivalently Q is an isogeny. This proves the equivalence of conditions 2 and 3 without any hypothesis on X beyond those in the statement.

## 6. The mixed comparison on a threefold

Let \(n=3\). Use the curve projector \(\pi_1=\Delta_C-c\times C-C\times c\) for any point c. A rational codimension-two cycle projected by \(\pi_1\) has class only in \(H^1(C)\otimes H^3(X)\), and identifies with a map \(u:H^1(C)\to H^3(X)\), with twists understood. It is numerically trivial if and only if \({\rm im}(u)\subset R\).

Indeed, if the image lies in R, pair with any complementary cycle on \(C\times X\). Only its mixed part contributes and the pairing vanishes by the definition of R. Conversely, for any other curve E and correspondence with degree-one action v, the projected composition \({}^t v\,u\) is represented by a mixed divisor on \(C\times E\). Numerical triviality of the initial cycle implies numerical triviality of this divisor by composition. Numerical and homological equivalence agree for divisors. Vanishing of all such composites says \({\rm im}(u)\) is orthogonal to N.

There is a point of rationality in deducing condition 2 from condition 1. It is not enough to start from an arbitrary \(\mathbf Q_\ell\)-linear combination of cycles. Choose finitely many curve correspondences with joint map
\[
                 U:\bigoplus H^1(C_j)\twoheadrightarrow N.
\]
Let \(P=\prod J(C_j)\). The pairing pulled back by U is induced up to sign by a rational homomorphism \(P\to\widehat P\), by the mixed divisors or by (1). Its kernel on the rational Tate module equals \(U^{-1}(R)\) and is the rational Tate module of an abelian subvariety of P, after clearing denominators and taking the reduced identity component. By complete reducibility choose a rational idempotent of P projecting onto this subvariety. Its matrix of maps on \(H^1\) is realized by rational divisor correspondences between the curves, by the Poincaré bundle and their principal dualities. Precompose U by this projector. Its image is exactly R. If R is nonzero at least one column gives a rational cycle with nonzero mixed class that is numerically trivial by the preceding paragraph. This proves the advertised equivalence.

For completeness the two remaining curve projectors are transposes of each other. They preserve numerical triviality and identify the other two possible components with classes in \(H^4(X)\) and \(H^2(X)\) coming from codimension two and one on X. Take restriction to the base point or pushforward to X to test their coefficients. The divisor comparison is classical. A failure of \(D^2(X)\) pulls back to a failure on the product since the point section gives a left inverse. This proves the assertion about the whole product.

## 7. Sign and the quotient polarization

This section alone uses the following instance of the proposed Theorem A of *Primitive intersections of algebraic cycles in arbitrary characteristic* [P]. For a rational codimension-two class z on a smooth \((n+1)\)-fold and an ample class L,
\[
               L^{n-2}\operatorname{cl}(z)=0
                     \quad\Longrightarrow\quad\int L^{n-3}z^2\ge0.       \tag{7}
\]
We give all other steps to specify the hypotheses and sign.

**Theorem 4 (using (7)).** Let \(n\ge3\). With Q and K as in Theorem 3, let \(P=\operatorname{Pic}^0(X)_{\rm red}\), and let \(i:P\to A\) be induced by multiplying by h followed by \(\phi\). Put \(U=(\ker(\widehat i Q))^0_{\rm red}\). Then \(i+1_U:P\times U\to A\) is an isogeny. On this product the Néron–Severi class of Q is the orthogonal sum of an anti-ample class on P and the pullback to U of an ample integral class on \(U/K\). In particular if \(b_1(X)=0\), Q on A is nef and the induced \(Q'\) on \(A/K\) is a polarization.

To see the first block, take the normalized divisor family on \(P\times X\) and multiply by h. Its incidence with itself, with the weight \(h^{n-3}\), can be computed using the divisor family alone and weight \(h^{n-1}\). This is the **negative** of a polarization. In detail choose a smooth complete intersection curve of \(n-1\) members of a common high multiple \(d h\), replacing \(h^{n-1}\) by its \(d^{n-1}\)-multiple. The map on Picard varieties to the Jacobian of the curve has finite kernel by weak Lefschetz on first cohomology. The mixed incidence of the Poincaré family on a Jacobian times its curve gives minus the principal polarization with the restriction convention of Section 1. For example pulling back in both variables under the Abel map gives the normalized diagonal, inducing \(x\mapsto[x]-[0]\) for an elliptic curve, whereas \(t_x^*\mathcal O([0])-\mathcal O([0])\) gives \([-x]-[0]\). In general this is the classical sign in Jacobian autoduality, equivalently (6) with the positive cup description of the usual curve polarization. This proves the anti-ample assertion. Thus i has finite kernel, \(\widehat i Q\) is surjective, and the asserted product map with U is an isogeny by the dimension formula and the first block's nondegeneracy.

For the second block take a miniversal family Z of degree a on \(A\times X\), restrict it to \(U\times X\) and pull back by any map of a smooth projective curve C to U. Call the resulting class after applying the curve projector z. Its image on \(H^1(C)\) is orthogonal under the weighted pairing to \(hH^1(X)\): use the mixed incidence with the family defining i and the equality \(\widehat i Q|_U=0\). The degree-one input from P there spans \(H^1(X)(1)\) by Kummer. By duality this orthogonality says exactly that \(h^{n-2}\) kills the image. Consequently \(z\in H^1(C)\otimes H^3(X)\) is cohomologically primitive on \(C\times X\) for \(L=h+h_C\) with \(h_C\) any ample divisor on C. The curve factor kills it under further multiplication by \(h_C\).

Let \(\theta\) be the integral class on A associated to Q. For the tested map \(t:C\to U\subseteq A\),
\[
                 2a^2\deg(t^*\theta)
                       =\int_{C\times X}z^2h^{n-3}
                       =\int_{C\times X}z^2L^{n-3}\ge0 .              \tag{8}
\]
The first equality is restriction of the incidence divisor to the diagonal after removing axes. In cohomology the same crossing of the two odd degrees occurs on either side. The pullback to the diagonal of the mixed divisor of a symmetric class is twice the class, by the addition formula. The inequality is (7). Thus the restriction to U is nef. Its associated homomorphism has reduced connected kernel exactly K. In fact K lies in U, and a point on U annihilating U already annihilates \(iP\), and so A by surjectivity of the product isogeny. The assertion also follows on reduced identity components by dimension. The induced class on \(U/K\) is integral by Theorem 2, symmetry and the integral line bundle statement at the end of Section 4. It is nef by descent under surjective pullback and is nondegenerate. It is ample, since the degree theorem gives positive top self-intersection for a nef nondegenerate class and a big nef class on an abelian variety is ample (subtract a small ample class and use nefness of effective divisors by translation).

Here are two particular consequences with the same sign input.

* For **every** threefold with \(b_1=0\), one obtains an integral polarization on the quotient by the connected incidence kernel. It is on the entire representative if Q is an isogeny, a weaker hypothesis than either a universal cycle or a diagonal decomposition.
* If in addition \(\mathrm{CH}_0(X)_{\mathbf Q}\) is universally supported on a point, the condition \(b_1=0\) is automatic by the diagonal decomposition. The Bloch isomorphism in [BW, (2.4)] and (6) identify \(\theta\) on A with the class specified by [BW, Property 2.4(i)] at every invertible prime. It is ample and integral, of degree one in characteristic zero and of p-power degree in characteristic p. If a decomposition of the diagonal yields a factorization modulo point projectors through curves over \(\mathbf Z_{(p)}\) in both directions as in [D, Theorem 4.2], then Q has p-integral inverse as well, giving a principal polarization. Indeed for a product J of Jacobians let \(f:J\to A,\ b:A\to J\) denote the two maps with \(fb=1_A\). For the transpose pair \(f':A\to J,\ b':J\to A\), one has \(b'f'=1_A\). With \(\lambda\) the principal polarization of J, comparison on rational Tate modules at an invertible prime gives \(Q b'=-\widehat b\lambda\) by (6), transpose compatibility and the curve cup convention. Hence \(Q^{-1}=-f\lambda^{-1}\widehat{b'}\), by dualizing and using \(fb=1_A\). All maps in this formula are integral at p. No such conclusion follows here from rational support alone.

## 8. Scope and sources

The universal property in this argument is essential. For example replacing a universal homomorphism by its postcomposition with multiplication by p invalidates the connected generation assertion. Nor is an integrally defined incidence homomorphism automatically an isomorphism. Compare the characteristic-five example for a generic hyperelliptic Jacobian in hexagon:2612.00003v3, which does not satisfy universal rational support of zero-cycles on a point. For the different setting of [BW] see the proposed examples in *The intermediate Jacobian form need not be principal in odd characteristic*. No example is used here.

Saito's duality for higher Picard varieties concerns the incidence quotient up to isogeny. The present integrality statement takes place on the given algebraic representatives, and (2) retains the two kernels before passing to the incidence quotient. Compare the distinguished homomorphisms of [D, Theorem 12.6]. We do not assert a pairing on geometric \(T_p\)'s dualizing a p-divisible group in characteristic p. The p-primary argument in Section 3 takes place on **group schemes**, and the \(\ell\)-adic formula (6) is for \(\ell\ne p\) only. With the unnegated restriction convention, the positive class in (8) for \(b_1=0\) corresponds to negative cup product under (6). These formulas specify the signs without choosing notation for a signed incidence correspondence.

* [W] J. Achter, S. Casalaina-Martin and C. Vial, *The Walker Abel–Jacobi map descends*, arXiv:2101.07506, Proposition 1.3 and Corollary 1.6.
* [B] The same authors, *On the image of the second l-adic Bloch map*, arXiv:2007.07180v2, Proposition 2.1 (Suwa), Section 3 and Appendix A, in particular Propositions A.23, A.25, A.27, A.30. The rational spanning assertion for invertible primes is due to N. Suwa, *Sur l'image de l'application d'Abel–Jacobi de Bloch*, Proposition 5.2.
* [D] The same three authors as [W], *Decomposition of the diagonal, intermediate Jacobians, and universal codimension-2 cycles in positive characteristic*, Astérisque 455 (2025), Sections 1, 4, 12 and Appendix A.2.
* [BW] O. Benoist and O. Wittenberg, *The Clemens–Griffiths method over non-closed fields*, Algebraic Geometry 7 (2020), 696–721, Section 2.
* [M] D. Mumford, *Abelian varieties*, Sections 17 and 20. We use standard duality, complete reducibility, and the degree and positivity criteria for line bundles.
* H. Saito, *Abelian varieties attached to cycles of intermediate dimension*, Nagoya Math. J. 75 (1979), in particular Section 4. For the classical incidence condition compare A. Beauville, *Variétés de Prym et jacobiennes intermédiaires*, Ann. Sci. ÉNS 10 (1977), Section 3.4.
* [P] *Primitive intersections of algebraic cycles in arbitrary characteristic*, Theorem A. Only Section 7 of the present paper uses that proposed result.
