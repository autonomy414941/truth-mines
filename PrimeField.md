# Prime-field reduction for Lefschetz inverses and numerical comparison

## Abstract

For smooth projective varieties of arbitrary characteristic, it suffices to prove the Lefschetz standard conjecture over the algebraic closure of the prime field. The same reduction holds for the comparison between numerical and homological equivalence in each fixed **dimension** of cycles. For the first result we give a more precise bound. In a family, a single complementary dimension equality for the spans of algebraic cycles in codimension i on one smooth projective alteration of a compactification of the relative square implies algebraic Lefschetz inverses on the fibers in **all** degrees through i. The equality on the alteration uses the cohomology coefficient field. The resulting correspondences have rational coefficients.

The method gives a variational theorem as well. Under ordinary absolute Lefschetz inverses on one compactified alteration of the family, there are algebraic correspondences between two fibers inducing the canonical transport on the monodromy invariants and zero on the other constituents. This holds also in positive characteristic, for open bases, without assuming a smooth compactification, resolution of singularities or an algebraic decomposition theorem.

The key calculation takes two Laurent coefficients of an ordinary absolute inverse. The first passes through the intersection cohomology of a singular compactification. The second is an explicit inverse on the tensor product of the invariant cohomology of a fiber with the hyperplane string of the base. On a relative square, varying a positive polarization ratio and evaluating the resulting identity at minus one isolates the exact power of the Lefschetz lowering operator.

## 1. Statements

Work over an algebraically closed field k, with geometric rational etale cohomology over \(K=\mathbf Q_\ell\) at an invertible prime. Tate twists are understood. All algebraic cycles and correspondences have rational coefficients, unless a coefficient-field span is explicitly taken. For a smooth connected projective variety V of dimension N put
\[
 C^u(V)=\operatorname{span}_K{\rm cl}({\rm CH}^u(V)_{\mathbf Q}),
 \qquad E_i(V):\quad \dim C^i(V)=\dim C^{N-i}(V).
\]
Let \(B_{\le i}(V)\) mean the existence of rational algebraic inverses to the complementary powers of a polarization through cohomological degree i. We specify the polarization if needed. Write B for the full assertion. We use \(D_i\) for the equality of numerical and homological equivalence on cycles of **dimension** i. For \(2i\le N\), either \(D_i(V)\) or \(B_{\le 2i}(V)\) implies \(E_i(V)\). In the first case the upper-codimension span \(C^{N-i}\) has dimension the numerical rank, by testing a rational numerical basis against a complementary basis. The lower span has dimension at least that rank and injects into the upper span by hard Lefschetz. The second implication follows from the algebraic inverse.

**Theorem A (one equality).** Let \(\mathcal X\to U\) be smooth projective with connected geometric fibers of dimension n, with a relative projective embedding giving L, on a smooth dense open of an integral projective base \(S^b\) over k. Take for A the closure of the relative square in
\[
                       S\times\mathbf P^h\times\mathbf P^h .
\]
Let \(p:T\to A\) be any proper generically finite surjection from an integral smooth projective variety, of dimension \(N=2n+b\). For \(0\le i<n\),
\[
                 E_i(T)\quad\Longrightarrow\quad
          B_{\le i}(X,L)\quad\text{on every geometric fiber X}.          \tag{1}
\]
This includes the geometric generic fiber. No lower equalities on T or lower inverse assumptions on X are required. The map p is not required to be smooth over the family. Alterations as in the statement exist by de Jong's theorem.

**Theorem B (prime-field reduction).** Fix the characteristic, the cohomology prime and an algebraic closure \(k_0\) of the prime field. Each of the following universal assertions is equivalent to its restriction to smooth projective varieties over \(k_0\).

1. The Lefschetz standard conjecture B.
2. \(D_i\) for a fixed cycle dimension i.

More precisely \(E_i\) in ambient dimensions at least \(2i+2\) over \(k_0\) implies \(B_{\le i}\) over every algebraically closed extension on varieties of dimension \(n>i\). In particular a failure of B in degree two on a threefold in positive characteristic forces a failure of complementary equality in codimension two over \(\overline{\mathbf F}_p\). The dimension of the latter variety can be taken to be six plus the transcendence degree of a field of definition of the polarized threefold over \(k_0\). The reduction in assertion 2 preserves the cycle dimension, with an analogous addition of the transcendence degree to the ambient dimension. There is no claim of preserving the ambient dimension in these statements.

**Theorem C (variation).** Let \(\mathcal Y\to U\) be a smooth projective family as above, of relative dimension a. Let \(A\to S\) be a projective integral compactification of the family itself, \(p:T\to A\) as above, and H an ample class on A. Suppose \(B_{\le m}(T)\) for one polarization, \(0\le m\le a\).

For any two geometric fibers over U the maps in degrees \(j\le m\) and \(2a-j\), \(j\le m\), which project to the geometric monodromy invariants and identify their values on the two fibers are rational algebraic. The corresponding inverse Lefschetz maps on the invariants in this range, extended by zero on the nontrivial constituents, are rational algebraic too. In particular if B holds on T and a global section of a cohomology local system is algebraic at one geometric point, it is algebraic at every geometric point, including the geometric generic point. Here algebraicity of a class means equality with the class of a rational cycle. The assertion also holds for a finite-monodromy class after passing to the corresponding finite cover and using the hypothesis on an alteration there.

We mean monodromy on the connected smooth U over the algebraically closed field, using the full geometric fundamental group. Its cohomology representations are semisimple in this situation by the geometric decomposition and semisimplicity theorems. Thus there is a canonical projection to their trivial isotypic summands. A finite cover in the last assertion can be taken finite etale on the open, followed by a projective compactification. For two arbitrary geometric points one works over a common algebraically closed extension, and descends the assertion about individual classes as in Section 7.

### Context

For background on the standard conjectures see Kleiman (1994). In the constant case \(b=0\), compare the usual implication from algebraic Lefschetz surjectivity on a square, Kleiman (1968), Theorem 4-1. Milne (2022), Proposition 2.1, proves a variation result for abelian schemes over complete curves over \(\overline{\mathbf F}_p\) assuming the Lefschetz standard conjecture on their total space, using the splitting by multiplication on the fibers. For the characteristic-zero motivic approach compare André (1996) and de Cataldo–Migliorini (2015). Here the two perverse computations are made at the level of realizations. We extract a rational correspondence only **after** returning to an absolute inverse on a smooth projective variety. Neither an algebraic relative splitting nor semisimplicity of homological motives is presupposed.


## 2. The leading operator for a projective map

Here are conventions and the cohomological calculation used twice below. For a projective map \(g:V^N\to W\) of projective varieties with V integral, normalize \(IC_V\) to be perverse and set
\[
           IH^j(V)=\mathbb H^{j-N}(V,IC_V),\quad
           P_h={}^{p}H^h(Rg_*IC_V),\quad
           G^{h,c}=\mathbb H^c(W,P_h).
\]
Choose a decomposition \(Rg_*IC_V\simeq\bigoplus_h P_h[-h]\) inducing the canonical maps on perverse cohomology. Then
\[
                IH^{N+u}(V)=\bigoplus_{h+c=u} G^{h,c}.
\]
We use the geometric decomposition theorem, semisimplicity with decomposition by strict support, and relative and absolute hard Lefschetz for complexes of geometric origin (Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Chapters 5 and 6). These hold over an algebraically closed field for the indicated etale cohomology. In particular they apply to the intersection complex even when V is singular. All maps here use only the module action of ordinary divisor classes on intersection cohomology.

Let B be the pullback of an ample divisor on W and R an ample divisor on V. For rational divisors clear denominators. Cup product B has bidegree \((0,2)\) in this splitting by naturality of the base action. Cup product R has components \(R_{h'h}\) only when \(h'-h\le2\), by the perverse t-structure applied to \(P_h[-h]\to P_{h'}[2-h']\). Its jump-two part \(R_2\) has bidegree \((2,0)\), is induced by perverse cohomology and commutes with B. By the two Lefschetz theorems each gives centered isomorphisms in its direction. This includes base hard Lefschetz on the perverse cohomology sheaves.

Consequently \(B+R_2\) has hard Lefschetz for total degree. For example, the two string actions extend to commuting \(\mathfrak{sl}_2\)-actions. The lowering in one direction is natural for maps preserving the corresponding grading and raising, by uniqueness on the primitive decomposition. Hence it commutes with the other raising and grading, and then also the other lowering. Restrict to the diagonal \(\mathfrak{sl}_2\).

Set \(z=s^2\) formally and \(D_s|_{G^{h,c}}=s^h\). Then
\[
 D_s^{-1}(B+zR)D_s=B+R_2+
                \sum_{h'-h<2}s^{2-(h'-h)} R_{h'h}.                      \tag{2}
\]
For \(m\le N\) write \(F(z)=(B+zR)^{-(N-m)}\), meaning the inverse of the indicated power from ordinary degree m to \(2N-m\). The inverse is regular in the conjugated bases at \(s=0\), by the isomorphism just proved. Thus the block from index h to index \(h'\) is
\[
       F(s^2)_{h'h}
       =s^{h'-h}\left(\big((B+R_2)^{-(N-m)}\big)_{h'h}+O(s)\right).        \tag{3}
\]
This is a Laurent statement, with \(O(s)\) divisible by s in the power series ring. In particular regularity and constant coefficients do not require a real or a complex topology on K. A block may have zero constant coefficient. We will only use blocks selected by actual restriction and Gysin maps.

## 3. Crossing a singular compactification

Fix \(A^N\) integral projective and \(p:T^N\to A\) as above. Write \(A^o\subset A\) for a smooth dense open, \(T^o=p^{-1}(A^o)\). Let \(j:Y^a\hookrightarrow A^o\) be a closed immersion of a smooth projective variety. We also use \(j_*:H^*(Y)\to IH^{*+2(N-a)}(A)\) given by Gysin with supports in the smooth open and then extension of the supports to A. Its transpose is the ordinary restriction through \(A^o\).

Write \(\Gamma_j:H^k(Y)\to H^{k+2(N-a)}(T)\) for the composite of Gysin into \(H_c^*(A^o)\), pullback by the proper map \(p^o:T^o\to A^o\) and extension to T. This is an algebraic correspondence, with transpose given by restriction to \(T^o\), proper pushforward and restriction to Y. Here is a direct check avoiding any transversality at the fiber. In \(A^o\times T\) take the closed graph of \(p^o\) in this order, the restriction of the transpose of the graph of p. Its ordinary cohomology class acts from \(H^*(T)\) to \(H^*(A^o)\) by restriction and proper pushforward, since the second factor T is proper and the graph projects properly to \(A^o\). Now take its Chow pullback by \(j\times 1\) between smooth varieties. Compatibility with ordinary pullback and integration along a fixed proper factor gives precisely the asserted map out of \(H^*(T)\). Transpose this cycle and use duality on the smooth opens to get \(\Gamma_j\). This uses only the ordinary cycle map on smooth varieties (SGA 4½, *Cycle*) and Chow pullback, which automatically accounts for excess. No expected dimension of the inverse image and no clean intersection are assumed.

For an ample class D on A and an ample class E on T, apply (2)–(3) to p. For a second such inclusion \(j':Y'\hookrightarrow A^o\) of the same dimension, on inputs in \(H^{2a-m}(Y)\) one obtains
\[
 [e^0]\ \Gamma_{j'}^t(p^*D+eE)^{-(N-m)}\Gamma_j
       =(\deg p)\,(j')^*D_{IH(A)}^{-(N-m)}j_* .                          \tag{4}
\]
The left side is regular at zero before taking this coefficient.

To verify this, over \(A^o\) the pullback is the unit
\(\mathbf Q_\ell[N]\to (Rp_*\mathbf Q_\ell[N])|_{A^o}\) and the pushforward is its dual trace. Since the source of the unit is perverse, in the chosen splitting this unit can have components only at \(h\le0\), and the trace sees only \(h'\ge0\). These restrictions still apply after taking compact support for the input and ordinary restriction for the output. Consequently (3) is regular in this composite, and only \(h=h'=0\) can survive. At degree zero the perverse morphisms on \(A^o\) factor through the full-support part, since the constant perverse sheaf there is simple. The corresponding inclusion and trace on that part extend uniquely by intermediate extension, selecting a constant intersection complex with trace times inclusion equal to \(\deg p\). This scalar is the usual degree formula for a proper generically finite map between smooth opens of the same dimension, including the inseparable multiplicity. It can be checked on a smaller finite flat open by pullback and pushforward of the fundamental class.

Since p is generically finite, no nonzero perverse degree has full support. The relative jump-two maps cannot connect the full-support part to any other part, by semisimplicity and strict support. Base cup product preserves the summand. Therefore the constant inverse of (3) there is simply the inverse for D on \(IH(A)\). This proves (4). It also proves that whenever \(j_*x\ne0\) in \(IH(A)\), one has \(\Gamma_j x\ne0\) in \(H^*(T)\), by just taking the degree-zero perverse component of the input and its trace.

These arguments hold also over rational function extensions of K for the divisor parameters whenever the limiting isomorphisms hold generically. Alternatively one can take all other ample parameters positive rational first. An identity of the resulting rational functions holding at these points is an identity over K.


## 4. The fiber calculation

Let \(f:A^N\to S^b\) be projective, smooth over a smooth dense U with connected fibers \(Y^a\), \(N=a+b\). Keep \(p:T\to A\) and use \(A^o=f^{-1}U\). Take M very ample on S, H ample on A, E ample on T and put
\[
                    D(t)=f^*M+tH,\qquad c_M=\int_S M^b .
\]
Let \(j:Y\hookrightarrow A^o,\ j':Y'\hookrightarrow A^o\) be two fiber inclusions. Write W for the graded space of monodromy invariants in fiber cohomology, identified at different points by the sections of the local systems. Let r be multiplication by the restriction of H on W. Put
\[
                  \mathcal V=W\otimes K[y]/(y^{b+1}),\qquad \deg y=2.
\]
The two raising operators r and y give hard Lefschetz centered respectively at fiber degree a and base degree b. Indeed the fiber powers are monodromy-equivariant isomorphisms, so are their inverses. Their sum gives hard Lefschetz centered at total degree N.

For \(0\le m\le a\) and \(\alpha\in H^{2a-m}(Y)\), write \(\alpha_0\) for its canonical invariant part. We claim
\[
 \begin{split}
 &\frac{c_M}{\deg p}\,[t^0]\, t^{a-m}\,[e^0]\,
        \Gamma_{j'}^t\big(p^* D(t)+eE\big)^{-(N-m)}\Gamma_j\alpha\\
 &\hspace{22mm}=[y^0]\,
           (r+y)^{-(N-m)}\big(\alpha_0\, y^b\big)
              \quad\text{in }W^m\subset H^m(Y').                        \tag{5}
 \end{split}
\]
The inverse on the right is between total degrees \(2N-m\) and m in \(\mathcal V\). Write \(S_m(j',j)\) for this map from the input fiber to the output fiber. The coefficient operations on the left are ordered with e first.

### 4.1. The two extreme base degrees

Apply (2)–(3) to \(Rf_*IC_A\). On U its perverse sheaves are the local systems \(R^{a+h}f_*\mathbf Q_\ell\) shifted by b. For a fiber over a point in U, restriction in ordinary degree m sees only \(h=m-a,\ c=-b\). Indeed the stalk of the shifted local system is concentrated in ordinary degree \(-b\) before the additional shift by \(-h\). Gysin in degree \(2a-m\) lands only at \(h=a-m,\ c=b\), by the analogous costalk calculation, which uses smoothness of U. In particular this holds in the chosen derived splitting without any self-duality condition on that splitting. The costalk description coincides with the Gysin map by proper base change with supports, since the fiber is the smooth pullback of a point in U.

Here the base bottom in degree \(-b\) identifies exactly with the geometric invariant sections of the indicated local system. A perverse sheaf of strict support smaller than S contributes nothing in that degree. For intermediate extension of a local system shifted by b, hypercohomology in degree \(-b\) is its space of sections over U. This follows from the lowest ordinary cohomology sheaf of the intermediate extension, or by restriction and the strict bounds on exceptional restriction to the boundary. Dually the base top identifies with the coinvariants, and the Gysin from the point is the quotient to these coinvariants under ordinary fiber duality. More explicitly, nontrivial simple local systems have zero top in degree b by duality. For a constant summand Gysin takes the section value to the class of a point times that value. This last class is \(M^b/c_M\) on the base unit string, by intersecting b general members of M in U or by integration. These descriptions apply to arbitrary geometric points after scalar extension.

It follows also, without a degree inequality, that for every nonzero invariant fiber class \(\alpha\), \(j_*\alpha\ne0\) in \(IH(A)\). Indeed geometric semisimplicity identifies invariants with coinvariants on the trivial summands. Combining with Section 3,
\[
                  0\ne\alpha\text{ invariant}\quad\Longrightarrow\quad
                                 \Gamma_j\alpha\ne0.                     \tag{6}
\]

### 4.2. Leading coefficient

By (4) the first coefficient selects the inverse on \(IH(A)\), times \(\deg p\). For this inverse (3) gives a factor \(s^{2(m-a)}\) with \(s^2=t\), precisely canceled by \(t^{a-m}\). The jump-two relative operator acts on the invariant local systems by r. It preserves the corresponding constant summands of the perverse sheaves since a map of simple summands can only join isomorphic constituents. The base action there is multiplication by M on \(IH(S)\). Thus the sum of the two leading operators preserves the subspace \(\mathcal V\) specified by these constant summands and the single base string \(1,M,\ldots,M^b\). Its power is already an isomorphism on this subspace by the two-string argument. Inverting on the whole graded space therefore gives the same answer here. The input on this subspace is \(\alpha_0 y^b/c_M\). Restriction at the other point extracts \(y^0\). This proves (5), with the indicated constants.

In particular, if \(r\alpha_0=0\), then
\[
                 S_m(j',j)\alpha=
           \binom{N-m}{b}^{-1} r^{-(a-m)}\alpha_0.                         \tag{7}
\]
For the inverse class on the right, one further relative raising kills the image after \(a-m\) powers. Hence exactly the term of exponent b in y survives the binomial expansion of \((r+y)^{N-m}\) applied to that class. Formula (7) can fail on a nonprimitive input, which is why (5) rather than just (7) is used in Section 6.

## 5. What the coefficient operation preserves

### 5.1. One span equality

Suppose \(m=2i\le a\) and \(E_i(T)\) holds. For any positive rational \(t,e\) hard Lefschetz restricts to an injection
\[
            (p^*D(t)+eE)^{N-2i}: C^i(T)\longrightarrow C^{N-i}(T).
\]
The two spaces have equal dimension. Thus the inverse preserves the indicated algebraic spans. If \(\alpha\in C^{a-i}(Y)\), every evaluation in (5) before the coefficient operations belongs to \(C^i(Y')\). So does \(S_m(j',j)\alpha\). Indeed apply any K-linear functional killing this latter subspace. The resulting rational function of e and t vanishes on all positive rational pairs and therefore vanishes identically, hence also after taking Laurent coefficients. This proof uses just the single equality in codimension i.

### 5.2. Rational correspondences

Now assume \(B_{\le m}(T)\) for one ample polarization \(H_*\). All the maps in (5) between the two specified fiber degrees are then induced by rational correspondences after coefficient extraction. We give the rationality detail.

The complementary inverse of \(H_*^{N-m}\) and the source and target degree projectors can be realized on T by rational correspondences supported on those degrees. Remove primitive strings in increasing bottom degree, compressing each available inverse by the projector onto the remainder. With endpoint inverse \(v_j\) in bottom degree j, the summands of
\[
                          \sum_{c=0}^{N-j} H_*^c v_j H_*^{N-j-c}
\]
project to its individual levels. This follows by the shift on the remaining degree interval and the usual hard Lefschetz strings. Thus one has all the required degree projectors, using the final remainder for the exact middle if necessary.

Write R for the supported inverse in degree m. On \(H^m(T)\) the square matrix
\[
                     R(p^*D(t)+eE)^{N-m}
\]
has characteristic polynomial over \(\mathbf Q[t,e]\). Its power traces are rational polynomials because they are \((-1)^m\) times categorical traces of rational correspondences supported on one degree, computed by intersection with the diagonal. Apply Newton identities. The matrix has nonzero determinant at every positive rational pair, and inversion by the characteristic polynomial followed by R realizes the desired inverse by a finite sum of fixed rational correspondences with coefficients in \(\mathbf Q(t,e)\). If \(H^m\) is zero the map is already zero. Each successive Laurent coefficient is therefore a rational linear combination of rational correspondences. This proves that \(S_m(j',j)\) is algebraic in the rational sense and can be supported on the stated cohomological degrees. The support statement uses the two endpoint projectors on T and the fixed shifts of the graphs. It does not require degree projectors on the fibers.


## 6. The polarized diagonal and a single degree

We prove Theorem A. Apply (5) to the relative square, with
\[
             a=2n,\quad m=2i,\quad d=n-i,\qquad
                 W=H^*(X^2)^{\pi_1(U)}
\]
and use the same geometric fiber at input and output. For rational \(\lambda>0\) take H from the two projective spaces with weights \(\lambda,1\) and add the pullback of an ample class of S. The result is ample on A. Its fiber action is
\[
                              r_\lambda=L_2+\lambda L_1 .
\]
Use as input \(\alpha=\Delta_{X,*}L^d\), a rational algebraic invariant class of ordinary degree \(2a-m\). By Section 5.1, for every positive rational \(\lambda\),
\[
           [y^0](r_\lambda+y)^{-(2d+b)}(\alpha y^b)\in C^i(X^2).          \tag{8}
\]
This conclusion does not use primitivity for positive \(\lambda\).

The right-hand family of vectors in (8) is rational in \(\lambda\) and regular at every nonzero \(\lambda\). Indeed after adjoining a square root \(\rho\) of \(\lambda\), degree scaling by \(\rho^j\) on ordinary degree j on the first X conjugates \(r_1+y\) to \(r_\lambda+y\). It preserves W by compatibility of Kunneth components with geometric monodromy, and preserves total degree. Hence the matrix to be inverted is nonsingular at every nonzero \(\lambda\). Annihilating linear functionals as in Section 5.1 give (8) at \(\lambda=-1\). This is an identity on the finite-dimensional model \(\mathcal V\). We have not applied hard Lefschetz to a negative polarization on the total variety.

Identify cohomology on the square with graded endomorphisms by Poincare duality, using pullback, cup product and integration in the first factor. Then \(r_{-1}\) is \({\rm ad}\,L\), since L has even degree. The input \(\alpha\) acts by \(L^d\) and is killed by this commutator. For the canonical cohomological lowering \(\Lambda\) with
\[
       \Lambda L^j x=j(q-j+1)L^{j-1}x
\]
on a primitive string of length \(q+1\), one has
\[
                     ({\rm ad}\,L)^{2d}\Lambda^d=(-1)^d(2d)! L^d .      \tag{9}
\]
Indeed \(({\rm ad}\,L)^2\Lambda=-2L\) and the third derivative vanishes. Each factor in the derivation rule must be differentiated exactly twice. Monodromy commutes with \(\Lambda\) by uniqueness of the Lefschetz decomposition. Applying the primitive binomial calculation of (7) at \(-1\) now shows that (8) is
\[
                \frac{(-1)^d}{(2d)!\binom{2d+b}b}\ \Lambda^d .
\]
Thus \(\Lambda^d\) belongs to the coefficient-field algebraic span on the square.

### 6.1. Descent and recovery of all longer strings

We include the descent in detail since an equality of coefficient-field dimensions was the only algebraicity assumption. Proceed through \(q=n,n-1,\ldots,d\) by induction. Let Q be the rational algebraic projector removing strings of length greater than \(q+1\), initially the identity. Then
\[
                    Q\Lambda^d(L^{d-1}\Lambda^d)^{q-d}Q                 \tag{10}
\]
lies in the algebraic span. Its shift \(-2q\) on the remaining interval \([n-q,n+q]\) leaves just the extreme source and target. Every application of the parenthesis lowers the level by one with a nonzero positive integral coefficient from the top down to level d. The last lowering power goes from there to the bottom. Hence (10) is an isomorphism of those endpoints.

Write (10) using finitely many rational cycles over the coefficient field and compress each by Q. The determinant of their combination on the endpoints is not the zero polynomial. A rational choice of coefficients makes the map v invertible there since \(\mathbf Q\) is infinite. The zero-space case is omitted. Now \(v L^q Q\) is supported on the remaining bottom only. Its characteristic polynomial on that bottom is rational by the ordinary power traces, again by known parity and the categorical trace. A rational polynomial in this operator inverts it on the bottom. Compose with v to obtain the rational endpoint inverse \(v_q^*\). Subtract the corresponding whole-string projector
\[
                           \sum_{c=0}^q L^c v_q^* L^{q-c}
\]
from Q and continue. The level matrix units \(L^c v_q^* L^{q-c'}\) furnish the needed inverses on already removed components. Consequently all complementary inverses through degree i are rational algebraic. This proves (1), subject only to the elementary base extension point in the next section.

## 7. Base fields and numerical comparison

For any constant smooth projective variety over an algebraically closed field, the cycle class images and their coefficient-field spans do not change on passage to a larger algebraically closed field under smooth proper base change. Spread any finite list of cycles on the constant variety over a smooth connected parameter variety, shrinking to arrange flatness. Their fiber classes are sections of a constant cohomology local system and may be evaluated at a rational point of that parameter variety. One may first take the field generated by all finite data over the given algebraically closed, hence perfect, field and use a smooth open model. The same argument or the projection formula for the constant intersection numbers gives stability of numerical vanishing. In (1) in particular the input on T may be over any geometric extension of k.

For assertion 1 of Theorem B, descend a polarized X of dimension n and its projective embedding to a finitely generated field over \(k_0\). Take a smooth integral model of the base on a dense open of a projective variety, spread out and shrink to a smooth projective family. Its relative square has a closure of the required kind. Take a smooth projective alteration over \(k_0\). Under the stated universal B over \(k_0\), all equalities \(E_i(T)\) with \(i<n\) hold. In fact one such equality suffices for the indicated range by Theorem A. Apply that theorem to the geometric generic fiber and extend again to the given field. The formula for the dimension is immediate. Rescaling an ample polarization to a very ample integral one only changes the relevant maps by nonzero rational constants.

For assertion 2, let z be a numerically zero i-cycle on a smooth connected projective X over an algebraically closed extension. Spread the variety and this cycle over a common smooth U as above, using a field of definition of the cycle, not just of the variety. This time take a projective compactification A of the family itself and a smooth projective alteration T of A over \(k_0\). At the geometric generic point the class \(\alpha={\rm cl}(z)\) is invariant by the spread. Use \(j\) over an algebraic closure of the function field, viewing the geometric generic point as a rational point of the extended base. Geometric invariance persists after extension. By (6), if \(\alpha\ne0\), then \(\Gamma_j\alpha\ne0\) on the constant alteration. The correspondence \(\Gamma_j\) takes cycles of dimension i to cycles of dimension i. It takes numerically zero cycles to numerically zero cycles, since testing the pushforward against an arbitrary algebraic test is testing the original cycle against the transpose applied to that test. The asserted \(D_i\) over \(k_0\), unchanged for this constant variety after extension, rules this out. No specialization of numerical equivalence to an arbitrary closed fiber of the nonconstant family has been used.

The converse implications in Theorem B follow by including \(k_0\) in the universal quantifier. If desired all statements about B can also be made simultaneously for all invertible primes using the character comparison for equal Betti numbers, but we do not require that comparison here.

### 7.1. An individual test cycle over the smaller field

The dimension-preserving map also gives a direct way to move a **single** obstruction to the smaller field. This observation uses two independent companion constructions and is not used to prove the theorems above. In the notation of *A numerical Lefschetz character and the first missing inverse*, Theorem 3, for \(2\le i<n\) the rational i-cycle \(w_{n-i}\) on \(X^2\) is numerically zero, and vanishes in cohomology precisely under \(B_{\le i}(X,L)\). Spread the relative square together with this cycle over a common field of definition, allowing a finite extension before taking U. Vertical transport by \(\Gamma_j\) at the geometric generic point gives a numerically trivial i-cycle on T, with exactly the same vanishing criterion by (6). Since T is constant, specialize **that cycle on T** to the smaller algebraically closed field, preserving its cohomology and numerical vanishing. For a chosen very ample class on T, the connected smoothing argument of *A single smooth subvariety detects a Lefschetz inverse*, Section 3, gives a smooth connected i-fold in T numerically proportional to the complementary ample power, and cohomologically proportional exactly under the initial range of inverses on the original X. The dimension here is \(2n+b\) for a base of dimension b. This last construction may involve an extension of the field of definition for the witness cycles, but for fixed X over an algebraic closure of a finitely generated field all cycle data can be specialized back to that closure before the finite extension.

## 8. Proof of the variation theorem

Fix one input and one output fiber. For \(0\le m\le a\) let \(J_m(j',j)\) denote the desired inverse map, from \(H^{2a-m}(Y)\) to \(H^m(Y')\), obtained by canonical projection to invariants, inverse of \(r^{a-m}\) there and identification of the global section at the output point. Under the indicated absolute inverses on T, Section 5.2 gives algebraic maps \(S_j\) through degree m, for every pair including two equal fibers. We recover \(J_m\) by induction. We use r also for actual cup product by the given polarization on either fiber.

For \(m=0,1\), (7) multiplied by \(\binom{N-m}b\) is the required map. In general, given any input \(\alpha\), form on the input fiber
\[
                 u=J_{m-2}(j,j)(r\alpha),\qquad
                 \alpha'=\alpha-r^{a-m+1}u .
\]
The invariant part of \(\alpha'\) is killed by r by construction, since projection to invariants commutes with cup product by r. Indeed \(r^{a-m+2}u=r\alpha_0\). Therefore
\[
          J_m(j',j)\alpha=\binom{N-m}b\, S_m(j',j)\alpha'
                                      +r J_{m-2}(j',j)(r\alpha).       \tag{11}
\]
All operations are rational algebraic by the induction. This proves the inverse statement without requiring a primitive projection on the whole fiber. Composing with \(r^{a-m}\) at input or output supplies the two transport maps in the complementary degrees. These maps are supported on their stated cohomological degree by construction. Thus a global monodromy-invariant class algebraic at one point is algebraic at every other point in the indicated range. Choose a common algebraically closed extension for the two points if needed and descend the individual algebraic class by the constant-variety argument of Section 7.

This proves Theorem C. The numerical comparison reduction needed only (6). The single-equality result needed (5), with no need for the stronger rational-correspondence assertion of Section 5.2.

## 9. Scope and sources

These results reduce universal conjectures and transport classes, without asserting the required complementary equality for every smooth projective alteration over a prime-field closure. In particular no Tate conjecture, Hodge standard conjecture or full comparison of numerical and homological equivalence is used to produce (1).

* S. Kleiman, *Algebraic cycles and the Weil conjectures* (1968), and *The Standard Conjectures* (1994).
* P. Deligne, *La conjecture de Weil II* (1980), and the cycle class and duality formalism of SGA 4 and SGA 4½.
* A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982), especially Chapters 2, 4, 5 and 6.
* A. J. de Jong, *Smoothness, semi-stability and alterations* (1996), Theorem 4.1.
* Y. André, *Pour une théorie inconditionnelle des motifs* (1996).
* M. A. de Cataldo and L. Migliorini, *The projectors of the decomposition theorem are motivic* (2015).
* J. S. Milne, *Grothendieck's standard conjecture of Lefschetz type over finite fields*, arXiv:2011.06563, especially Proposition 2.1. Compare the use of abelian multiplication eigenspaces there with (2)–(5).
