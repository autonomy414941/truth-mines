# The dimension missed by a Lefschetz inverse, with a normal bundle test

Paper proof. Let X be smooth connected projective of dimension n over an algebraically closed field of arbitrary characteristic. Use geometric etale cohomology at a fixed invertible prime, omitting twists. All correspondences are rational algebraic cycles unless otherwise stated. Fix \(0\le i<n\), a very ample divisor L and \(d=n-i\). Assume the Lefschetz standard conjecture on X in degrees **strictly below** i, for L. In particular the statements for \(i=2\) require no assumption. The low-degree inputs there are the classical degree and Picard inverses. Write \(b_j=\dim H^j(X)\), with \(b_j=0\) for negative j.

## 1. Results

There is a nonnegative integer \(\delta_i(X)\), independent of polarization, with
\[
      \delta_i(X)=0\quad\Longleftrightarrow\quad
       (L^d:H^i(X)\to H^{2n-i}(X))^{-1}\ \text{is algebraic}.              \tag{1}
\]
We give three ways to access this integer.

**A. A sharp intersection criterion.** Take \(u\in{\rm CH}^i(X\times X)_{\mathbf Q}\) whose cohomology belongs to \(P^i\otimes P^i\), where \(P^i=\ker(L^{d+1}|H^i)\). All such tests are obtained by applying a fixed algebraic compression to arbitrary cycles of that codimension. Put
\[
 a(u)=(-1)^i\int_X L^d\Delta^*u,\qquad
 g(u)=(-1)^i\int_{X^2} L_1^d L_2^d u^2,\qquad h_i=b_i-b_{i-2}.
\]
Then \(g\ge0\) and
\[
 h_i-\delta_i(X)
       =\max_u(2a(u)-g(u))
       =\max_{g(u)>0}\frac{a(u)^2}{g(u)},                                \tag{2}
\]
where the empty maximum in the last expression is zero. Thus for \(h_i>0\) one strict inequality \(a(u)^2>(h_i-1)g(u)\) suffices and is necessary for (1) to hold with zero defect. The same test in degree two can be made with all divisor classes removed and \(h_i\) replaced by \(b_2-\rho\), where \(\rho\) is the Picard number.

**B. Functoriality.** A central idempotent in the algebra of degree-preserving numerical correspondences on X admits an algebraic lift supported on \(H^i\) and having rank \(b_i-\delta_i\) there. Its action on numerical cycles with cohomology in a product of low degrees is the identity in the corresponding factor, in the precise sense of Section 4. The integer is monotone for algebraically split injections in degree i, and additive for direct sums realized by correspondences. In particular
\[
 \delta_2(X\times X')=\delta_2(X)+\delta_2(X'),\qquad
 \delta_2(X)\le\delta_2(Y)\quad\text{for a dominant rational map }Y\dashrightarrow X.           \tag{3}
\]
It is a stable birational invariant. These assertions concern the integer, without assuming the existence of a positive value.

**C. A single subvariety and an upper bound.** There is an algebraic i-cycle w on \(A=X^2\) with \(H=L_1+L_2\), numerically zero and cohomologically killed by H, such that
\[
    (-1)^i {2d\choose d}\int_A w (H^{2d})^{-1} w=\delta_i(X).              \tag{4}
\]
The inverse in (4) is only on cohomology. For \(i\ge2\) take a smooth connected i-fold Z with \([Z]=\lambda w+\mu H^{2n-i}\) in rational Chow, \(\lambda\ne0,\ \mu>0\). Cut A through Z by \(r=2d-1\) general equations of class mH with m sufficiently large, obtaining a smooth \((2i+1)\)-fold Y. Write \(h=H|_Y\), \(D=\int_A H^{2n}\), and \(N=N_{Z/Y}\). Then
\[
  (-1)^i\left(m^r\int_Y [Z]h^{-1}[Z]-\mu^2 D\right)
                     =\frac{\lambda^2}{{2d\choose d}}\,\delta_i(X).       \tag{5}
\]
For a geometric generic choice in an r-dimensional linear family the cycle \([Z]\) on Y is numerically proportional to \(h^{i+1}\). Formula (5) itself holds for every smooth such complete intersection with smooth partial sections.

In particular for \(i=2\), let c be any positive real number such that \(c h-E\) is nef on the blowup of Y at Z, where E is the exceptional divisor and the pullback is understood. Then
\[
 0\le\delta_2(X)\le
 \frac{{2d\choose d}}{\lambda^2}
 \left[m^r\int_Z
       \big(c^3 h^2-c^2 h c_1(N)+c\,c_2(N)\big)-\mu^2D\right].             \tag{6}
\]
If the right hand side is less than one, the Lefschetz inverse in degree two exists. An ample \(ch-E\) gives **strict** upper inequality. Thus a particular embedding and normal bundle can certify a Lefschetz inverse, including at a nef boundary. This does not assert that such a small bound is always attainable.

The positive sign input is Theorem A of *Primitive intersections of algebraic cycles in arbitrary characteristic*. It says, for a rational cohomologically primitive algebraic class on any smooth projective variety at a rational polarization, that the signed square is nonnegative with equality exactly at numerical zero. Its proof and that of its non-strict precursor do not use the divisorial Tate conjecture. The proof of (4)–(6) also uses the incidence and inverse estimates described below. The trace algebra is related to the primitive middle algebra arising from the Hodge standard form. Here one must work in all low cohomological degrees, including odd ones, and handle the lack of a unit before passage to numerical equivalence. The fixed-polarization rank, (4) and (5) do not need the sign theorem. It is used for (2) and (11) and hence for functoriality.

## 2. Compression, trace and the unit

Compose correspondences as maps, the rightmost applied first. An element of \(H^a(X)\otimes H^b(Y)\) acts from \(H^{2n-a}(X)\) to \(H^b(Y)\) by integrating the input, multiplied on its right by the first factor, over X. Transpose is the geometric switch, including its Kunneth sign.

Remove the Lefschetz strings starting in degrees \(j<i\) by mutually orthogonal algebraic projectors. Explicitly, having removed the smaller strings, compress a given inverse in degree j on both sides by the remaining projector. The result \(v_j\) acts only from the remaining endpoint to the remaining bottom, by the degree bounds on this summand. It inverts \(L^{n-j}\) there. The projectors
\[
                     L^a v_j L^{n-j-a}\quad (0\le a\le n-j)
\]
select the individual levels. Indeed the right-hand power reaches the highest remaining degree from degree \(j+2a\), killing the shorter strings there. The sum of the displayed projectors subtracts the entire string starting at j. These constructions give the orthogonal decompositions for Poincare duality, with complementary levels transposed to one another. In particular the remaining projector Q after all \(j<i\) is self-transpose, commutes with L, and is supported in degrees \([i,2n-i]\). Thus \(f=L^d Q\) acts only from \(P^i\) to its endpoint, and
\[
                          f=f^t,\qquad Lf=fL=0
\]
in cohomology. Compressing any codimension-i cycle of \(X^2\) by Q on both sides takes its class into \(P^i\otimes P^i\). Every cycle of this type retains its class upon compression.

Let U consist of these primitive rational cycles modulo cohomology, a \(\mathbf Q\)-vector subspace of cohomological correspondences. We do not extend the coefficients of U until explicitly indicated. Use the product \(u*v=u f v\) and involution \(u^*=u^t\). Equivalently U acts faithfully by \(T_u=u L^d\) on \(P^i\). In this description the transpose is the adjoint for the nondegenerate \((-1)^i\)-symmetric form \(\int xy L^d\). The ordinary traces are
\[
 {\rm tr}(T_u)=a(u),\qquad
 {\rm tr}(T_u^*T_v)=(-1)^i\int_{X^2}u v L_1^d L_2^d .                      \tag{7}
\]
Indeed the supertrace of a degree-preserving correspondence is the diagonal intersection. For two composable correspondences it is the intersection with one transpose. Here the composite is supported in degree i, and the adjoint already accounted for that transpose. In particular the product on the right of (7) has **no** further transpose. This checks also the alternating case.

Now \((L_1+L_2)^{2d+1}u=0\) by primitivity on each factor, and in the square with exponent \(2d\) only the term of bidegree \((d,d)\) in divisor powers contributes. The sign input therefore gives
\[
              g(u)\ge0,\qquad g(u)=0\ \Longleftrightarrow\
                                          u\equiv_{\rm num}0 .           \tag{8}
\]
Let J be that numerical kernel. The quotient \(U/J\) is finite dimensional over the rationals by the rational rank bound on intersection matrices. Its trace norm is positive definite. We do not assume that U is finite dimensional over the rationals.

The ideal J is nilpotent. Over the coefficient field take the linear spans of the represented U and J in the endomorphisms of \(P^i\). The second span is an ideal and is orthogonal to the first for the ordinary composition trace, by (7). For every element x of this ideal all traces of \(x^k\) for \(k\ge2\) vanish. Newton identities for \(x^2\) imply nilpotence, so the whole ideal belongs to the radical of the finite-dimensional unitized algebra and is nilpotent. In particular \(a\) kills J.

For the existence of the unit one can avoid any sign theorem. In the rational algebra of all-shift numerical correspondences on X, take a homogeneous inner inverse g of f. This is available by semisimplicity, or the trace proof in *A numerical Lefschetz character and the first missing inverse*, Section 2. Compress by Q, average with its transpose, and then replace g by \(g f g\). We still have \(f g f=f\), and now \(g=g^t\), \(g f g=g\) numerically. A compressed lift belongs to U.

For a lift x of g, \(x*x-x\) belongs to J by construction. In the algebra U iterate \(x\mapsto 3x^2-2x^3\), using the product \(*\) and a self-adjoint initial lift. The idempotence error squares up to a polynomial factor and J is nilpotent. We get a self-adjoint idempotent e of U with \(f e f=f\) numerically. This is an idempotent **in cohomology**, with no Chow idempotence assertion. For any u, \(T_u(1-T_e)\) has trace zero, since
\[
 {\rm tr}(T_u(1-T_e))=(-1)^i\operatorname{tr}_{\rm cat}\big(u(f-fef)\big)=0 .
\]
Moreover \(T_{u-u*e}=T_u(1-T_e)\), hence \(a(v*(u-u*e))=0\) for all v by the same trace calculation with \(v*u\). The corresponding assertion on the other side follows by cyclicity. Thus e is the unit modulo the radical of the trace pairing. Every element of that radical has nilpotent action, by the same power-trace argument as for J. For each idempotent t in U the difference \(t-t*e*t\) lies in this radical. Thus \(T_t T_e T_t\) is invertible on \({\rm im}(T_t)\), proving
\[
                    {\rm rk}(T_t)\le {\rm rk}(T_e).
\]
This describes the largest rank of a single algebraic idempotent, with no assertion about the span of the images of nonidempotent maps. The trace radical equals J by (7)–(8), so e is also the unit of \(U/J\) under the sign theorem.

Put \(s={\rm rk}(T_e)\). In (7) the linear functional a is pairing against e, and \(a(e)=g(e)=s\). Consequently \(2a(u)-g(u)=s-g(u-e)\), and Cauchy–Schwarz gives the ratio assertion, attained at e for \(s>0\). If \(s=0\), the idempotent itself is zero in the faithful realization and the numerical quotient is zero. This proves (2) with \(\delta_i=h_i-s\). The rank equals \(h_i\) exactly when e gives the inverse on the primitive endpoint. Conversely an algebraic inverse, compressed by Q, realizes the actual unit of U and then the lifted idempotent must be that unit since its complement is a nilpotent idempotent. Adding the inverses on all smaller strings proves (1). Empty primitive spaces require no test.

## 3. The residual arrow

On \(X^2\) take
\[
             p=e f,\qquad w=f-f e f=f(1-p).                             \tag{9}
\]
Choose any rational cycle lifts. All idempotences and supports below are in cohomology unless numerical equivalence is specified. In particular \(p\) is an idempotent supported on the primitive summand of degree i. The cycle w is supported from \(P^i\) to its endpoint. It is numerically zero by \(f e f=f\) numerically. Explicitly, for an arbitrary test v of codimension i, compress its transpose by \(u=Qv^tQ\). By cyclicity and support
\[
       \int_{X^2} w v=\operatorname{tr}_{\rm cat}(u w)
                        =(-1)^i{\rm tr}(T_u(1-T_e))=0 .
\] Also \(w=w^t\) and \(Lw=wL=0\).

In cohomology let v be the inverse on the primitive endpoint, extended by zero, with **no** assertion of algebraicity. Put \(v'=v-e\). As a class it is in \(P^i\otimes P^i\) and is symmetric under geometric switch. Then
\[
            w=f v' f=L_1^d L_2^d v',\qquad
            H^{2d} v'={2d\choose d}\,w .
\]
The operator \(v'w\) is the complementary idempotent to \(T_e\) on \(P^i\) and is zero elsewhere. Hence \(\int w v'=(-1)^i\delta_i\) by supertrace, proving (4). In particular the right side is an ordinary integer even though the inverse is initially a cohomological operation. The rank of w as a map in cohomology is precisely \(\delta_i\). In odd degree the complementary form is alternating and nondegenerate, so this integer is even.

Restore the lower levels in degree i. More precisely let
\[
               F=e+\sum_{a\ge1,\ i-2a\ge0} L^a v_{i-2a} L^a,\qquad
               P_X=F L^d .                                               \tag{10}
\]
The sum is supported in \(H^i\otimes H^i\) as is e. Thus \(P_X\) is supported on \(H^i\) and acts by \(p\) on \(P^i\) and by the identity on the indicated lower levels. It is an algebraic idempotent in cohomology of rank \(b_i-\delta_i\).

## 4. A numerical identity for pure tensor degrees

Let the \(X_j\) have dimensions \(n_j\), with \(i_j\le n_j\) and the lower inverses through degree \(i_j-1\) on each. In case \(i_j=n_j\) take the full middle Kunneth projector. This is the sum of the primitive remainder after removing lower strings and the degree-\(n_j\) levels of the removed strings. Suppose a rational algebraic cycle t on the product has cohomology in
\[
                              \bigotimes_j H^{i_j}(X_j).
\]
Then
\[
                   (P_{X_j})_j\, t\equiv_{\rm num}t                     \tag{11}
\]
for each factor, where the subscript on the left means to act in that factor alone. There is no assertion that an arbitrary cycle admits its individual Kunneth components as algebraic cycles.

To prove (11), decompose each of these low degrees into Lefschetz levels by the algebraic projectors of Section 2. Consider the difference \(1-P_{X_j}\) in the chosen factor. It kills all the lower levels in that factor. In the other factors strip any powers of \(L_k\) on the levels by the known string inverses, retaining algebraic classes. We are left with an algebraic class z in a product of primitive bottoms of degrees \(l_k\) with \(l_j=i_j\). Here z has already had \(1-p\) applied in factor j. Put \(a_k=n_k-l_k\) and \(2c'=\sum l_k\). Cohomological primitivity for \(\sum L_k\) follows from
\[
                            (\sum L_k)^{1+\sum a_k} z=0 .
\]
In the signed square the only contributing product of powers is \(\prod L_k^{a_k}\), up to a positive multinomial. This square vanishes: multiplying z in the jth factor by \(L_j^d\), with \(d=n_j-i_j\), has acted on the original primitive component by w of (9), numerically zero. Exterior product with other correspondences and action on cycles preserve numerical zero, by projection formula. By the equality assertion of the primitive sign theorem z is numerically zero. Restoring the stripped powers proves (11).

For a degree-preserving algebraic correspondence \(T:X\to Y\), with the same i in both varieties, the class \(T F_X\) is supported in \(H^i(X)\otimes H^i(Y)\). Thus (11) gives
\[
                 (1-P_Y)T P_X\equiv_{\rm num}0 .                         \tag{12}
\]
The algebra of degree-preserving numerical correspondences of the finite direct sum of these varieties is semisimple, by numerical motive semisimplicity. Alternatively the supertrace pairing on this finite-dimensional algebra is nondegenerate by transposed intersection, and a numerically nilpotent element has zero supertrace by Vandermonde applied to the eventual vanishing of all power supertraces. Testing the radical against the whole algebra then gives zero radical. In any such semisimple algebra \(R\), if \(P=\oplus P_X\) satisfies \((1-P)R P=0\), then \(P R(1-P)=0\) as well since the latter would be a square-zero two-sided ideal. We conclude
\[
                           P_Y T\equiv_{\rm num} T P_X .                \tag{13}
\]
In particular \(P_X\) is central modulo numerical equivalence. Two choices of polarization or of lifts give the same numerical idempotent. Indeed (11) applied to the other F gives \(P_X P'_X=P'_X\) numerically, and conversely, so use centrality. Their supertraces are the same, proving independence of \(\delta_i\). If the lower inverses are initially given at just one very ample polarization, the same conclusion and their existence at other rational ample polarizations follow successively by (1) and this independence starting at degree zero. Positive rescaling is harmless.

For completeness in degree two, use the orthogonal projector D onto the entire divisor subspace of \(H^2\) for \(\int L^{n-2}xy\). It is algebraic, supported in degree two, by the divisor index theorem and independence of a numerical divisor basis in cohomology. Its inverse tensor is a sum of products of divisors using the inverse intersection matrix. Rerun the proof with the divisor levels removed from \(P^2\) as well. Equivalently split off the primitive divisors in the positive trace algebra. Indeed their inverse tensor u gives a self-adjoint idempotent in that algebra, and \(e*u-u,\ u*e-u\) are numerically zero. Hence \(P_X D=D P_X=D\) numerically, and one can choose the lift by taking that divisor idempotent plus a lifted unit in its complementary corner. The orthogonal complement of divisors is contained in \(P^2\). Its dimension is \(b_2-\rho\) and the rank of the complementary unit is \(b_2-\rho-\delta_2\). This proves the asserted version of (2).

## 5. Split injections and the second degree

At fixed i consider algebraic degree-preserving maps \(A:X\to Y,\ B:Y\to X\), allowing finite direct sums, with \(BA=1\) on \(H^i(X)\). Thus \(G=AB\) on \(H^i(Y)\) is idempotent of rank \(b_i(X)\). By cyclicity of supertrace and (13),
\[
        {\rm tr}_{H^i(Y)}(P_Y G)={\rm tr}_{H^i(X)}(P_X)=b_i(X)-\delta_i(X).
\]
In this argument each expression with P is supported in degree i. A degree-preserving map between varieties of different dimensions always means a correspondence whose codimension is the dimension of the source. Although P and G might commute only numerically, \(T=(1-P_Y)G\) on \(H^i(Y)\) has trace between 0 and \(b_i(Y)-{\rm rk}(P_Y)\). Indeed \(T^2-T\) is, on that space, the restriction of a numerically zero expression supported in degree i, namely \(-(1-P_Y)G P_Y G\). Every positive power of the latter has zero trace. Thus \(T^2-T\) is nilpotent, all eigenvalues of T are zero or one, and the multiplicity of one is bounded by \({\rm rk}(1-P_Y)\) there. Subtracting the displayed traces gives \(\delta_i(X)\le\delta_i(Y)\). In both directions this gives additivity for correspondential direct sums. For i equal to the dimension take defect zero as in Section 4.

For a dominant rational map \(Y^m\dashrightarrow X^n\), \(m\ge n\ge2\), let A be its pullback by the graph and B its graph pushforward after multiplication by \(M^{m-n}\), with M very ample on Y. On \(H^2(X)\),
\[
                           BA=c\,1+\text{a map into divisors},\qquad c>0 .
\]
Here c is the degree of \(M^{m-n}\) on a general fiber of the graph over X, counting inseparable multiplicities. The fiber over X is a closed subscheme of Y by the graph embedding, so the restricted M is ample. To check the error, on the closure of the graph compare the two pullbacks of \(Az\) and z, capped with its fundamental class. They agree over the open where the map is a morphism. By localization the difference comes from Borel–Moore homology of degree \(2m-2\) of the boundary of the graph, of dimension at most \(m-1\). It is a combination of fundamental classes of its divisorial components. Multiplication by \(M^{m-n}\) and pushforward give divisor classes on X. This uses no resolution.

Consequently \(1=(1-D)BA/c+D\) on \(H^2(X)\). The projector D factors through a finite sum of copies of \(H^2(\mathbf P^m)\) by degree-preserving correspondences, using the divisor basis and its dual curve classes. Thus \(H^2(X)\) is a split summand of \(H^2(Y)\) plus these zero-defect terms, which proves monotonicity. For dimension at most one set \(\delta_2=0\), since \(H^2\) is entirely generated by divisors or zero.

For products the two external \(H^2\) summands have algebraic inclusions and retractions by pullback and restriction along points. The \(H^1(X)\otimes H^1(X')\) summand has a projector \(P_{11}\) factoring as \(F_{11}(L+L')^{n+n'-2}\), \(F_{11}\) supported in degree two on both sides. Indeed use the exterior product of the two compressed Picard inverses divided by \({n+n'-2\choose n-1}\). Only the divisor exponents \(n-1,n'-1\) can contribute on this summand, and the other summands have wrong parity on the factors. There is no residual sign on \(H^1\otimes H^1\). Both Picard inverses are even as maps, so the exterior correspondence acts by their ordinary tensor product. In kernel notation the sign from interleaving the two odd entries is canceled by moving the second odd input past the first integration factor. By (11) the product's \(P_{X\times X'}\) acts numerically as identity on \(P_{11}\). The traces on the other summands are those from the corresponding factors by (13) applied to their inclusions and retractions. For a curve factor the external \(H^2\) level is entirely a divisor term and contributes its whole dimension as well, by \(P_{X\times X'}D\equiv_{\rm num}D\). Summing proves (3) and stable birational invariance. A point factor is immediate.

## 6. Normal bundle inequality

Use the smooth degeneracy construction in *A single smooth subvariety detects a Lefschetz inverse*, Section 3, on (9). In brief, represent a multiple of w by a virtual bundle with vanishing lower character, embed its negative term into a sum of equal twists and add the quotient to its positive term. After a large positive twist of the resulting bundle, the first dependence locus of general sections in the number giving codimension \(2n-i\) has the required class, is smooth by first jets, and is connected by the Koszul complex on the projective space of relations. Take m large enough that \(\mathcal I_Z((m-1)H)\) is globally generated. First jets away from Z and the conormal calculation there ensure smoothness of general partial intersections. The incidence lemma of that note gives the stated numerical proportionality on the geometric generic section, since w is numerically zero and \(H w=0\) in cohomology.

For every indicated smooth cut \(j:Y\hookrightarrow A\), put \(w_Y=[Z]-\mu h^{i+1}/m^r\). Then \(j_*w_Y=\lambda w\) and
\[
                    h^{-1}w_Y=\frac{\lambda}{m^r}
                                          j^*(H^{2d})^{-1}w .
\]
Indeed multiply by h and apply \(j_*\), injective in degree \(2i+2\) by dual weak Lefschetz. Also \(\int_Y w_Y h^i=0\) by projection. Expansion and (4) now give (5).

For clarity we supply the endpoint argument in (6) for \(i=2\). Write \(z=[Z]\) on the fivefold,
\[
    b=\int_Y z h^{-1}z,\qquad
    C(a)=\int_Z\left(h^2-a h c_1(N)+a^2 c_2(N)\right).
\]
By (5), b is a **positive rational** number. On the blowup \(\pi:\widehat Y\to Y\), let \(h_a=\pi^*h-aE\). We claim
\[
                         C(a)-a^3 b>0                                   \tag{14}
\]
for every real \(a>0\) with \(h_a\) ample. It starts positive. At a first zero \(a_0\) in this interval \(C(a_0)>0\). Near that zero the exceptional elimination of *Primitive intersections of algebraic cycles in arbitrary characteristic*, Section 2.1, has invertible exceptional block and residual base map
\[
                        h-\frac{a^3}{C(a)}\,z\otimes z .
\]
A rational zero contradicts ordinary hard Lefschetz, testing on \(h^{-1}z\) and back-substituting. At an irrational zero approach from below by positive rationals. The segment indexed by \([a_0/2,a_0]\) is compact inside the ample cone since \(h_0\) is nef and \(h_{a_0}\) is ample. Use the proof of Section 2.3 there, which needs no monotonicity here since we approach the **first** zero. More explicitly, for a large fixed integer q take the test \(u=(q\pi^* h-E)^3\). Eliminating its exceptional part gives base input \(u_0=q^3 h^3+\theta(a,q) z\), where \(\theta\) is of degree at most two in q and regular near \(a_0\). The inverse square on u equals terms bounded near \(a_0\) plus
\[
                  \frac{a^3}{C(a)-a^3 b}
                              \left(\int_Y z h^{-1}u_0\right)^2 .
\]
The parenthesis is nonzero at \(a_0\) for q sufficiently large by its leading coefficient \(\int_Z h^2\). The whole inverse square is rational at rational a by rationality of b, algebraic exceptional elimination and \(h^{-1}h^3=h^2\). Taking a very ample multiple of \(q\pi^*h-E\) merely scales this test by a fixed square. Divergence to positive infinity contradicts the unconditional upper bound for powers, Section 2.2 of that note, on this fixed blowup. This proves (14).

At \(a=1/c\) ample, divide (14) by \(a^3\) and substitute (5). If \(c h-E\) is only nef, the smaller positive a are ample by interpolation from sufficiently small positive a, so take the limit. This proves (6), including the endpoint. For computation one may also use
\[
                    c(N)=c(N_{Z/A})(1+m h|_Z)^{-r}
\]
from the normal exact sequence, with \(c(N)\) here denoting the total Chern class. The bound uses the actual normal bundle and a nef threshold. No claim that the integer must vanish follows from positivity of the right side alone.

### 6.1. All dimensions, and the limitation at high degree

The same criterion has an all-dimensional version using the single-center case of *Simultaneous blowups, inverse intersections and normal Chern numbers*, Theorem 1. Its odd-dimensional proof uses only the upper bound for powers and the exceptional block. By (5) the required signed inverse entry is rational. Set
\[
 Q(c)=\int_Z\sum_{j=0}^i (-1)^j c^{i+1-j} h^{i-j}c_j(N).
\]
For \(ch-E\) nef one gets
\[
          \delta_i(X)\ \le\ \frac{\binom{2d}d}{\lambda^2}
                        \big[m^r Q(c)-(-1)^i\mu^2D\big],                 \tag{15}
\]
strict for \(ch-E\) ample. As a check, for a smooth complete intersection Z of \(i+1\) members of \(|kh|\) on Y, \(c=k\) is nef on the blowup since these equations generate the ideal after twisting. Here \(\mu=m^r k^{i+1}\), with no residual cohomology, and \(c_j(N)=\binom{i+1}j k^j h^j\). The bracket is zero, by the alternating binomial sum. This check tests the normalization and does not give a new case of B.

The high-degree restriction is substantial. With \(Z\subset A,\lambda,\mu\) fixed, the right side in (15) tends to positive infinity with m, **uniformly** over all permissible c. Write \(A_0=\int_Z h^i=\mu D>0\), independent of m. Nefness gives
\[
       0\le\int_{\widehat Y}(ch-E)^{i+1}h^i
                    =c^{i+1}m^r D-A_0 .
\]
The mixed terms vanish on pushforward, and the last one contributes minus the center. Therefore \(c\ge(\mu/m^r)^{1/(i+1)}\). By the normal exact sequence, for each \(j\ge1\),
\[
     (-1)^j\int_Z h^{i-j}c_j(N)=
                 \binom{r+j-1}j m^j A_0+O(m^{j-1}).
\]
Every coefficient of \(Q(c)\) is positive for sufficiently large m. Its last term alone bounds \(m^r Q(c)\) below by a positive constant times
\(m^{r+i-r/(i+1)}\). Thus large twists justify the transport construction but cannot force the integer below one with a fixed center. Any such use requires more control of the representatives or of the degree.

## 7. Scope

The exact integer, the mixed tensor identity and the normal bundle bound are statements in all characteristics in their indicated ranges. None upgrades numerical zero to homological zero on its own. The residual cycle w can have zero numerical image even though (4) would detect nonzero cohomology. Its inverse pairing is not a pairing against an algebraic cycle unless that inverse is already available. In particular this is a quantitative criterion for the Lefschetz standard conjecture, not an unconditional assertion of the conjecture.
