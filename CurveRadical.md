# The numerical curve summand, real mixed polarizations and the radical in degree three

*Paper proof. The input concerning signs is Theorem A of PrimitiveIntersections, the proposed equality theorem for cohomologically primitive algebraic cycles. This argument grew out of an independent check of the incidence quotient and the primitive projector for odd cohomology. We work with the full curve part before taking primitives.*

## 1. Statements

Let X be a smooth connected projective variety of dimension d over an algebraically closed field of arbitrary characteristic, and let C be a smooth connected projective curve. We use rational algebraic cycles, geometric étale cohomology \(H^j\) at an invertible prime with \(F=\mathbf Q_\ell\), and numerical equivalence tested against all complementary rational cycles. We omit Tate twists except in specifying shifts. Write \(N^r\) for cycles of codimension r modulo numerical equivalence over the rationals. A point on C gives the usual degree-one projector \(\pi_1\), with class the diagonal minus the two axes. Put
\[
            V_C^r=(\pi_1\otimes1)N^r(C\times X),\qquad i=2r-1 .
\]
This mixed summand is independent of the point. Its numerical dual is \(V_C^{d+1-r}\), since \(\pi_1\) is self-transpose. The cohomology of a representative compressed by this projector belongs to \(H^1(C)\otimes H^i(X)\), with total twist r. As a correspondence it acts from \(H^1(C)\) to \(H^i(X)(r-1)\).

**Theorem 1.** Assume \(1\le r\) and \(2r\le d+1\). For \(r\ge3\) assume the standard Lefschetz inverses on X in odd cohomological degrees through \(2r-3\), for one rational ample class. For \(r=1,2\) there is **no assumption on X**. For arbitrary real ample classes \(L_1,\ldots,L_{d+1-2r},M\) on X put \(P=\prod L_j\). Then
\[
 \begin{split}
            P:V_{C,\mathbf R}^r&\xrightarrow{\ \sim\ } V_{C,\mathbf R}^{d+1-r},\\
        (-1)^r\int_{C\times X}Pz^2&>0
            \quad(0\ne z\in V_{C,\mathbf R}^r,\ PMz=0).                \tag{1}
 \end{split}
\]
The unit product is allowed. Primitivity here is **numerical**. The ample divisors all come from X. In particular the assertion in codimension two holds for \(C\times X\) with arbitrary irregularity and dimension of X, without assuming a one-cycle comparison on the product.

To state the consequences, take now \(1\le r\le d\), and let \(U_i\subset H^i(X)\) be the span of the images of all rational correspondences from \(H^1(C)\), allowing C to vary. Write
\[
                R_i=U_i\cap U_{2d-i}^{\perp},                         \tag{2}
\]
using ordinary Poincare duality. Equivalently one pairs against **all** complementary curve correspondences. Let \(\mathcal Z_i\) consist of all rational, numerically zero curve correspondences of codimension r, compressed on the curve.

**Theorem 2.** Without any restriction on i other than the range just specified, \(R_i\) is the sum of the images of \(\mathcal Z_i\). The quotient \(U_i/R_i\) is realized by an abelian variety up to isogeny with the appropriate Tate shift. It is intrinsic, has dimension independent of the coefficient prime, and admits algebraic splittings by correspondences factoring through curves. A single choice of such a splitting works at all invertible primes. The quotient and its identification are canonical in the isogeny category. No canonical lift into \(H^i(X)\) is asserted.

**Theorem 3.** Under the hypotheses of Theorem 1,
\[
               R_i=\operatorname{rad}\left(\int_X Puv
                                                  \ \big|\ U_i\right) \tag{3}
\]
for every rational ample tuple. The same statement holds for real ample tuples after scalar extension as in Section 4. The full curve radical is thus independent of the mixed polarization. In degree three it is simultaneously primitive for **every** such choice including the extra factor. In particular
\[
                D_1\cdots D_{d-3}\,r_0 v
                    \ \text{has degree zero}\qquad
                 (r_0\in R_3,\ v\in U_3)                              \tag{4}
\]
for all rational divisors \(D_j\) on X. Here (4) uses \(r=2,\ d\ge3\), with cup products of cohomology classes. On a fourfold with \(b_2=\rho\),
\[
                      R_3=\{u\in U_3:\ u v=0
                                \text{ in } H^6(X)\ \forall v\in U_3\}. \tag{5}
\]
There is no hypothesis on \(b_1\) in these assertions.

Section 5 gives the formula under reducible ample decompositions, including sources with positive irregularity. Section 6 explains the resulting bound on a missing odd Lefschetz inverse and the role of a noncanonical complement. None of the statements assumes that the radical itself vanishes.

## 2. Proof of the numerical mixed theorem

We use the following input [PI, Theorem A]. For a rational codimension-s cycle y on a smooth projective n-fold, rational ample classes with product D of length \(n-2s\), and an additional ample class H, one has
\[
     DH\,{\rm cl}(y)=0\ \Longrightarrow\ 
        (-1)^s\int D y^2\ge0,\qquad
        \text{equality precisely for a numerical zero}.                \tag{6}
\]
We will apply only this statement, not a mixed sign in an unrestricted numerical ring. On the mixed summand of \(C\times X\), adding a positive ample rational class from C to each rational divisor from X makes it ample on the product, without changing these cohomological tests. Indeed such a class kills \(H^1(C)\).

### 2.1. Rational mixed weights

For \(r=1\) every mixed class is primitive, since multiplying \(H^1(X)\) by d divisor classes gives zero. Apply (6) to rational representatives. For \(r\ge2\) let \(PMz=0\) numerically for a rational z. Put \(j=2r-3\). The mixed hard Lefschetz map \(PM^2\) on \(H^j(X)\) to \(H^{2d-j}(X)\) is an isomorphism by ordinary hard Lefschetz and weak Lefschetz on a smooth partial cut by high multiples of all but one factor. It has a rational algebraic inverse on this degree. Indeed compose with an available inverse for one polarization. The resulting automorphism in degree j has a rational characteristic polynomial. For this last point one need not assume algebraic degree projectors on X. Spread X and the given correspondence to a common smooth projective model after shrinking an integral base of finite type over the prime ring, inverting the coefficient prime and ensuring the cycle classes specialize compatibly. At a finite-field point the degree projectors are algebraic by Katz–Messing. Thus the ordinary traces on the specified degree of all powers are rational by the categorical trace formula with the parity sign. They are unchanged on specialization by proper smooth base change. Newton identities give the assertion. Inverting by a rational polynomial gives the required mixed inverse, denoted by B. Only its action on the specified degree matters. For \(r=2\) the only Lefschetz input is the classical Picard correspondence in degree one.

Choose a rational representative Z compressed by \(\pi_1(C)\), and replace it by
\[
                            Z'=Z-M B\,PM Z,                            \tag{7}
\]
where operations are on the X factor. The difference is a numerical zero since \(PMZ\) is one, and arbitrary compositions preserve numerical triviality. The class \(PMZ'\) vanishes cohomologically since \(PM^2B\) acts as identity on \(H^{2d-j}(X)\). Thus (6) proves the strict sign on the rational numerical primitive space. This correction is important. In higher degrees it would be unjustified to deduce cohomological vanishing of \(PMZ\) merely from its numerical vanishing.

Strictness extends from rational to real vectors for rational weights. The primitive kernel is defined over the rationals and the rational Gram matrix, nonnegative by density, has no nonzero rational null vector, so is nonsingular. A kernel element of P is primitive of zero square. Hence P is injective and then bijective by numerical duality. Numerical spaces have finite rational dimension by the usual rank bound on intersection matrices.

### 2.2. Varying the weights over the reals

Apply the argument of [PI, Section 9.2] to this summand. At \(r=1\) use the sign for every tuple of rational ample classes and write each real ample divisor as a positive combination of rational ample divisors. At \(r>1\) apply the induction hypothesis to \(PM^2\) on \(V_C^{r-1}\). The orthogonal decomposition for the pairing with P into the primitive space and \(M V_C^{r-1}\) exists at all real weights, by the continuous primitive projection
\[
                            z\longmapsto z-M(PM^2)^{-1}PMz.
\]
Consequently the signed primitive form is nonnegative by rational approximation.

Suppose \(Pz=0\). If \(P=L P'\), vary to \(P_t=(L+tD)P'\) using an arbitrary real divisor direction D and choose the extra factor **equal to L**. Then \(L P_t z=0\) for all t by commutativity, so the signed square with \(P_t\) is affine linear, nonnegative around zero and vanishes at zero. It vanishes identically. Thus z pairs to zero on the whole primitive space for each such t by nonnegativity, and on \(L V_C^{r-1}\) by primitivity. Hence \(P_t z=0\) by numerical duality. Replace this factor by any rational ample factor, then repeat for the others. We obtain z zero by the rational result. For empty P the isomorphism is the identity. The now nondegenerate form is an orthogonal direct sum, so its nonnegative signed primitive block is definite. This proves Theorem 1. \(\square\)

## 3. The intrinsic quotient

The following linear argument is useful independently of (6). On a finite sum of curve first cohomologies the algebraic operators are the rational homomorphisms of the corresponding products of Jacobians with the appropriate variance. We use \(H^1(C)(1)=V_\ell J(C)\), a covariant convention on the curve summands. Use the mixed divisor description and the degree-one projectors. A rational homomorphism is determined by its action at any fixed invertible prime. The category of abelian varieties up to isogeny is semisimple by Poincare reducibility. Consequently matrices of these maps admit rational generalized inverses, with image and kernel cut out by rational idempotents, and their ranks on realizations equal twice the dimensions of the respective images. No assertion about arbitrary linear maps on Tate modules is being made.

Take a finite list of all first-side curve maps needed to span \(U_i\), organized as
\[
           U:E\longrightarrow H^i(X),\qquad E=\bigoplus_\alpha H^1(C_\alpha)
\]
with shifts understood. Dually take the transposes of a list spanning \(U_{2d-i}\), organized as \(V:H^i(X)\to E'\) for another finite sum. The composite \(f=VU\) is a matrix of mixed divisor correspondences. It has rank \(\dim U_i-\dim R_i\). This number is the maximum of the ranks of f over **all pairs of finite lists**. That maximum does not involve a prime: each matrix has prime-independent rank, the ranks are bounded at one prime by a Betti number, and an attaining pair exists there. A pair attaining this rank need not exhaust either unquotiented curve span at a second prime, but still induces the whole nondegenerate quotient, since the maximum is the same. This distinction avoids assuming simultaneous spanning before passage to the quotient.

Choose rational maps g in the reverse direction such that \(fgf=f,\ gfg=g\). Then \(UgV\) is an idempotent on cohomology at every prime, induced by algebraic correspondences. With the degree-one projections on the curves, it vanishes outside degree i by the shifts. Its image is isomorphic to the realization of the image abelian variety of f and maps isomorphically to \(U_i/R_i\): indeed \(V\) identifies this image with \(\operatorname{im} f\), while the kernel on \(U_i\) of the chosen V equals \(R_i\) by attainment of the full rank. For another attaining pair \(U',V'\), the map from \(\operatorname{im} f\) to \(\operatorname{im} f'\) is \(V'Ug\) on that image. These are rational abelian morphisms up to isogeny, with inverses and cocycle law checked on the common quotient using faithfulness. The formula is independent of the splitting because it is induced by the identity on that quotient. This gives the asserted canonical abelian variety in the isogeny category, without an assertion of a distinguished polarization or a unique idempotent on X.

For the radical description fix a prime and use genuinely spanning lists there. Take a rational abelian projector e onto \(\ker f\) on the E side. The image of \(Ue\) is \(R_i\). Each component Z of \(Ue\) is numerically zero. Indeed its image pairs to zero against every complementary curve correspondence, and only the degree-one curve summand of a complementary cycle can contribute to the test. Conversely let Z be numerically trivial. Composition with the transpose of any complementary curve map gives a numerically trivial divisor on the product of the two curves. It acts by zero by divisor comparison. Therefore the entire image of Z is in \(R_i\). This proves Theorem 2. \(\square\)

It follows as well that a rational compressed curve correspondence is numerically zero precisely when its image lies in \(R_i\). The equality of numerical and homological equivalence on this summand for all curves is equivalent to \(R_i=0\). Neither direction uses an independence assertion about the dimension of the span before quotienting.

## 4. Independence of the full radical

For a rational P, first \(P U_i\subseteq U_{2d-i}\), so (2) is contained in the radical at P. Conversely any rational curve correspondence Y giving a part of \(U_{2d-i}\), compressed on its source C, is equal modulo numerical equivalence to
\[
                                  P Z
\]
for some rational curve correspondence Z in the lower degree. This is precisely the surjectivity on \(V_C^r\) in Theorem 1. The error has image in \(R_{2d-i}\) by Theorem 2, so contributes zero on pairing with all of \(U_i\). Thus orthogonality against \(P U_i\) already gives orthogonality against \(U_{2d-i}\). This proves (3).

Here and in (3) real weights mean that the cohomology vector spaces are extended from F to the algebra \(F\otimes_{\mathbf Q}\mathbf R\). The radical is taken as the kernel of the extended pairing against the whole extended module. No map from the reals into F or order on F is needed. In particular the kernel of a fixed F-linear pairing extends exactly, by flatness. The preceding argument is unchanged: now Z is a finite real combination of rational curve correspondences and the error belongs to the real extension of the rational numerical kernel, since passage from \(\mathbf Q\) to \(\mathbf R\) is exact. Its image lies in the extension of \(R_{2d-i}\). This proves equality of the two kernels after extension. The same proof shows that P induces an isomorphism of the extended intrinsic quotients. It is surjective by the representation of Y just proved, with kernel given by (3) and nondegeneracy of the complementary quotient pairing.

Equivalently, for a fixed list U spanning \(U_i\), the incidence matrices of all the real tuples have the same kernel in the following sense. The incidence map with form \(\int_X Puv\) is a linear combination of rational homomorphisms of the product of Jacobians, up to the chosen Jacobian polarization. For a rational reference tuple let e project algebraically onto its kernel in the isogeny category. For every real tuple its kernel on the extended realization is exactly the image of e by (3) and surjectivity of U. Since the realization on rational abelian homomorphisms is faithful, this also characterizes the common kernel on the real endomorphism algebra. It gives a common rational abelian subvariety up to isogeny. A real linear combination of homomorphisms need not itself be a morphism of abelian varieties. For \(b_1>0\) the full form in degree three need not be positive semidefinite. Its kernels are constant despite this.

In degree three, \(H^1(X)\) is all generated from curves by the Picard correspondence, and therefore \(MH^1(X)\subseteq U_3\) for any divisor M. By (3) every \(u\in R_3\) satisfies \(PMu=0\) by Poincare duality. For one repeated rational polarization h, the summand \(hH^1(X)\) of \(U_3\) is nondegenerate by hard Lefschetz, with orthogonal complement \(U_3\cap P^3(X,h)\). The primitive projection is algebraic by the degree-one inverse. Concretely subtract \(h\Lambda_1 h^{d-2}\) on degree three, where \(\Lambda_1\) inverts \(h^{d-1}\) on degree one. Thus the radical defined using **only** primitive curve correspondences at h is also \(R_3\). For larger r the full and primitive radicals need not be identified by this argument, since the lower curve summands can themselves have a radical.

Finally (4) follows by multilinearity since rational ample divisors span the rational divisor space. In dimension four the degree-two cohomology is spanned by divisors when \(b_2=\rho\), by the divisor index and comparison theorems. Poincare duality gives one direction of (5). The other follows by pairing with an ample divisor in (3). This proves Theorem 3. \(\square\)

## 5. Pullback to threefolds and a degeneration formula

Let X be a fourfold and let \(\nu_a:Y_a\to X\) be morphisms from smooth projective threefolds, such that
\[
                     H=\sum_a c_a\nu_{a*}[Y_a]
\]
is an ample rational divisor class. It suffices to have this equality numerically since divisor comparison then gives a cohomological equality. The coefficients may have either sign. With preimages taken on the indicated domain,
\[
 R_3(X)=
      \bigcap_a\left(\nu_a^*:U_3(X)\to U_3(Y_a)\right)^{-1}R_3(Y_a).
                                                                         \tag{8}
\]
There is no condition on the first Betti numbers of X or of the threefolds.

Indeed refined pullback on the second factor of a product with a curve sends numerical zeros to numerical zeros by the projection formula and respects the curve projection. By Theorem 2 this gives the pullback containment on both U and R. Conversely if all the pullbacks of u are in the corresponding radicals, for every \(v\in U_3(X)\) the projection formula gives
\[
                    \int_X Huv=\sum_a c_a\int_{Y_a}\nu_a^*u\,\nu_a^*v=0.
\]
Apply Theorem 3. In fact the same proof works for arbitrary \(d\ge i\) under Theorem 1, with a product P of length \(d-i\) represented **numerically** by a rational sum of images of smooth i-folds. The statement about the forward inclusion is functorial in every degree even without the lower hypotheses. Here is why numerical equality suffices even in higher codimension. For any numerical-zero error E and two rational curve correspondences \(Z_1,Z_2\) into degree i, the incidence \({}^t Z_2\circ E\circ Z_1\), with E acting by multiplication, is a numerically trivial divisor on the product of the two curves. It is therefore cohomologically zero. Hence \(\int_X Euv=0\) for all \(u,v\in U_i\), even though neither u nor v need be algebraic.

A related consequence is that a generically finite surjective map \(Y\to X\) between smooth projective varieties sends the radical of X injectively to the radical of Y by pullback. Both the injectivity and its retraction up to the degree follow from the projection formula. In (8) we make no claim that the preimage intersection on all of \(H^3(X)\) lies in the curve span.

## 6. Primitive idempotents and the first missing inverse

We include the link with the odd Lefschetz defect. Fix a rational ample class h, \(i=2r-1\le d\), and write \(W=P^i(X,h)\) for the primitive space with nondegenerate alternating form
\[
                     \Phi(u,v)=(-1)^{r-1}\int_X h^{d-i}uv.
\]
Let T be the span of the images of rational curve correspondences landing in W, and let \(R=T\cap T^{\perp_\Phi}\). In this section T and R refer to the **primitive** version. For \(i=3\) we have proved that R agrees with (2). In general the codimension-r input is required to have primitive image at the prime under consideration.

A rational primitive tensor of codimension i on \(X^2\) acts on W after multiplication on its input by \(h^{d-i}\). Call the resulting rational algebra of operators \(\mathcal B\). It is closed under adjoints by transposition, with geometric interchange acting on two odd factors by the graded negative flip. Its operators from primitive tensors act by zero on the remaining degree-i strings. We consider self-adjoint idempotents in \(\mathcal B\). Any such idempotent A preserves T by composing the curve inputs with its algebraic degree-preserving action. It preserves R by adjointness.

**The list construction.** Any finite list U of primitive curve correspondences gives an orthogonal projector in \(\mathcal B\) of rank \(\operatorname{rank}(\Phi|_{\operatorname{im} U})\), onto a nondegenerate complement of the radical of its own image. Indeed let \(\Omega\) be the direct sum of the unscaled degree-one curve pairings and take \(U^*\) defined by
\[
                         \Omega(U^*x,y)=\Phi(x,Uy).
\]
On W this is induced by the transpose after input multiplication by \(h^{d-i}\) and insertion of \((-1)^{r-1}\), by the projection formula. Then \(f=U^*U\) is a Rosati-symmetric rational endomorphism of a product of Jacobians, given by the weighted mixed incidence divisor. By positive definiteness of the Rosati trace form, f is semisimple, for instance by considering left multiplication in the real endomorphism algebra. Take by rational interpolation a polynomial inverse g on its image and zero on its kernel, with zero constant term. Thus \(gfg=g\). The operator
\[
                                  U g U^*
\]
is self-adjoint and idempotent. Its representative before input multiplication is the rational primitive tensor \((-1)^{r-1}U g\,{}^tU\). The operator acts identically on \(U(\operatorname{im} f)\) since \(gf\) projects to \(\operatorname{im} f\), and has image in this subspace. Its rank is the rank of f since \(\ker U\subseteq\ker f\). This proves the assertion. For the nefness of the incidence form one can apply (6) to pullbacks of the corresponding mixed family along curves of the Jacobian, as in the companion incidence argument. Nefness is not needed for this list construction.

**Proposition 6.1.** Take A of maximal rank among the self-adjoint idempotents just described and put \(\delta=\dim W-\operatorname{rank} A\). Then
\[
       2\dim(1-A)R\ \le\ \delta\ \le\
              \dim W-(\dim T-\dim R)-2\dim AR .                       \tag{9}
\]
This holds for every such choice. No assertion about the containment of a separately chosen complement in \(\operatorname{im} A\) is needed.

Indeed \(T=AT\perp(1-A)T\) and \(R=AR\oplus(1-A)R\). Apply the list construction to the images under \(1-A\) of a spanning list for T. If the form on \((1-A)T\) had positive rank, we would obtain a nonzero orthogonal idempotent killed by A on both sides. Adding it gives an idempotent of larger rank. Thus \((1-A)T=(1-A)R\), a totally isotropic subspace of the nondegenerate image of \(1-A\). This gives the lower bound. Inside the nondegenerate image of A, the subspace AT has radical AR. Consequently
\[
             \operatorname{rank} A\ \ge\ \dim AT+\dim AR
                              =\dim T-\dim R+2\dim AR,
\]
which gives the upper bound. \(\square\)

In the usual first-defect setting with all lower inverses, this \(\delta\) is also the defect defined using arbitrary primitive idempotents. For clarity, in the algebra of primitive tensors take the ideal K given by the trace radical. It is stable under adjoint. The quotient is a finite-dimensional semisimple rational algebra by the elementary trace argument recalled below. Its identity, or zero for the zero algebra, is self-adjoint. Lift by a self-adjoint element b (average with its adjoint), so \(b^2-b\in K\) is nilpotent as an operator. The polynomial idempotent selecting the generalized one-space of b is rational, has no constant term and is self-adjoint. It projects to the identity modulo K. If B is any idempotent, its trace is the trace on this semisimple quotient in the following sense: the operator trace is unchanged by K and defines a functional on the quotient. The complement of its image idempotent in the quotient lifts to another idempotent by the same polynomial argument without averaging. Its trace is nonnegative, so B has at most the rank of the self-adjoint lift.

Here the traces of products are rational by single-degree support and the correspondence trace formula. The rank bound on rational trace matrices gives finite rational dimension of the trace quotient, even if the original rational space has not been shown finite-dimensional. An element of K has zero traces in every power of exponent at least two and so is nilpotent by Vandermonde on distinct nonzero eigenvalues. An element nilpotent modulo K is therefore nilpotent. A nilpotent ideal in the quotient would lift to elements whose products with everything are nilpotent, hence in the trace radical as tested by those products. The ideal is zero. Applying this to the radical of the unitization, which maps to zero in its scalar quotient, gives semisimplicity. This proves the claim without any assumption about a canonical idempotent in the original algebra.

## 7. Scope

Theorem 2 separates a canonical numerical quotient from the stronger assertion of injectivity into it. It does not imply equality of numerical and homological equivalence on all curve correspondences. In Theorem 3 the real result is a statement about kernels and scalar extensions. The polarization of a quotient, when available, generally varies with the tuple. The rank of the pairing on the primitive list in Section 6 is independent of the prime if the admissible rational lists are common to all primes, by the same maximum argument as in Section 3. This applies in degree three by the common Picard projector, and for instance when the lower cohomology in degree \(i-2\) vanishes. We do not infer independence of the very condition of cohomological primitivity for arbitrary higher curve classes from the rank of one list.

The numerical sign input [PI] is *Primitive intersections of algebraic cycles in arbitrary characteristic*, Theorem A and the real variation argument in Section 9.2. The comparison with primitive curve projectors is motivated by *Canonical Polarized Incidence Abelian Varieties in Arbitrary Codimension, Curve-Divisor Rosati Projectors, and the Factor-1 Odd-Degree Lefschetz-Defect Law*. The proof of (9) here uses the same list idea, applied instead to the complementary projector. For the classical inputs see S. Kleiman, *The standard conjectures* (1994), D. Mumford, *Abelian Varieties*, Section 21, N. Katz and W. Messing, *Some consequences of the Riemann hypothesis for varieties over finite fields* (1974), and U. Jannsen, *Motives, numerical equivalence, and semi-simplicity* (1992). Compare also C. Vial, *Niveau and coniveau filtrations on cohomology groups and Chow groups*, for motivic splittings using nondegenerate pairings. Our numerical summand uses just paired curve lists, distinguishing both sides before assuming equality of the two equivalences.
