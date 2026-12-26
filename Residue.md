# A single congruence projector on a small system of hypersurfaces detects every Lefschetz inverse

## Abstract

Let X be smooth connected projective of dimension \(n\ge3\) over an algebraically closed field of arbitrary characteristic. We give a criterion for the Lefschetz standard conjecture on X using a geometric generic hypersurface Y of its square. It suffices that the sum of the degree projectors on Y in degrees divisible by four be algebraic. One can take any very ample product polarization and a linear system of projective dimension \(2n-4\) with smooth successive base cuts. If the inverses on X are known strictly below i the parameter count drops to \(2(n-i)\) for the entire remaining problem. There is also a version on a single exchange eigenspace.

In the proof the proportional evaluations in the two-point incidence are killed by a commutator. A primitive intersection sign on the square of Y then turns a skew error into an invertibility statement. We give the precise sign input separately. It is classical in characteristic zero and follows in positive characteristic from the companion paper *Primitive intersections of algebraic cycles in arbitrary characteristic*. No positivity is used in the rank comparison or in an auxiliary calculation splitting the ambient strings up to twice the known range.

## 1. Results and comparison

Use geometric rational etale cohomology with coefficients \(K=\mathbf Q_\ell\), \(\ell\) invertible in the base field k. Suppress Tate twists. Algebraic means induced by a rational algebraic cycle. In characteristic zero one can equally use rational Betti cohomology. Equality of correspondences means equality of actions unless numerical equivalence is indicated. Write \(\pi_j\) for projection on cohomological degree j. Denote by \(B(X,L)\) the algebraicity of all complementary inverses
\[
       (L^{n-j}:H^j(X)\longrightarrow H^{2n-j}(X))^{-1},
                         \qquad 0\le j<n
\]
for the chosen very ample divisor L. There is no restriction in other degrees on an individual inverse.

Set
\[
        A=X^2,\quad N=2n,\quad T=L_1+L_2,\quad m=N-1,\qquad
        \rho(Y)=\sum_{a\equiv0\bmod4}\pi_a(Y).
\]
Choose \(2\le i<n\) and assume the inverses strictly below i on X. In particular i can always be taken equal to 2 by the degree and Picard inverses. Take a linear system of projective dimension
\[
                           2(n-i)\le h\le N-2
\]
in T such that the base is a smooth complete intersection of dimension \(N-h-1\) with smooth successive partial cuts, and the geometric generic member \(Y^m\) is smooth. This uses h independent parameters and \(h+1\) sections.

**Theorem 1.** The following are equivalent.

1. \(B(X,L)\).
2. \(\rho(Y)\) is algebraic.
3. Every smooth member of the complete system of T has all its degree projectors algebraic, including after algebraically closed field extensions.

If the system consists of exchange-invariant sections, an additional equivalent assertion is that
\[
                 e_\mu\rho(Y)\quad\text{is algebraic},\qquad
       e_\mu=(1+\mu\tau^*)/2,\quad \mu=(-1)^{n+1},
\]
where \(\tau\) exchanges the factors. By transposition degree two modulo four also works instead of degree zero modulo four. One can replace L at the outset by any positive multiple. This changes none of the hypotheses on Lefschetz inverses.

For precision, the implication from the single projector to B uses only the following instance of the companion theorem. For every rational cycle z in middle codimension on \(Y^2\) with \((l_1+l_2){\rm cl}(z)=0\), where \(l=T|_Y\), one has
\[
                          (-1)^m\int_{Y^2} z^2\ge0 .                       \tag{1}
\]
In characteristic zero use the Hodge–Riemann bilinear relations and spreading to a finitely generated field. In any characteristic this is exactly Theorem A of *Primitive intersections of algebraic cycles in arbitrary characteristic* with no initial ample factors and one primitive divisor. The proof below also gives an alternative statement independent of that manuscript. If the single projector is algebraic and B fails, the construction produces a specific algebraic primitive middle cycle on \(Y^2\) with **strictly negative** signed square equal to the negative of a positive integer.

The immediate comparison is Hanyong Wang, *The standard sign conjecture and Lefschetz inverses on the square*, DOI 10.5281/zenodo.25234082, Theorem 1.1. Wang works over the complex numbers, with the even projector on a very general high hypersurface for the full system or one exchange eigenspace for the invariant system. We require a finer grading on the even part, use no bound on the multiple and pass to small systems in arbitrary characteristic. The choice of exchange sign and the Jordan rank argument are Wang's. Sections 5–6 give a short trace version of that comparison and spell out rational descent. For a different criterion using critical algebraic classes on the square itself see *The Lefschetz standard conjecture is equivalent to critical surjectivity on algebraic classes of the Segre square*, hexagon:2612.04457v2. The input here is a single projector on a moving hypersurface.

The system hypotheses are nonvacuous also in the invariant version. In the embedding by L use the sections spanned by \(s\otimes t+t\otimes s\) and \(s\otimes s\). Away from the diagonal the map is the restriction of the map sending two linear forms to their product up to scale. Its differential is injective there since the two forms are coprime. On the diagonal evaluation is free, and at a zero the differentials of the sections span all pairs \((\alpha,\alpha)\) on the two tangent spaces. To see both assertions on the diagonal, take s nonzero at the point and let t vanish there with arbitrary differential. For r general sections, common vanishing at a fixed diagonal point imposes r conditions. For \(r\le n\), dependence of the r covectors adds \(n-r+1\) conditions. For \(r>n\) the vanishing alone suffices to avoid the diagonal. Varying the point in dimension n gives the claimed smoothness for general partial cuts, including characteristic two. Off the diagonal the same argument uses \(2n\) independent differential directions. The unrestricted system is covered by ordinary smooth Bertini.

## 2. The commutator on the incidence of two points

Write U and V for restriction and Gysin between A and Y. Thus
\[
              VU=T,\qquad UV=l,\qquad lU=UT,\qquad Vl=TV .
\]
Composition is read from right to left. By weak Lefschetz and its dual, since m is odd, U is onto and V injective **in every even degree**, with the degree shift on V understood. Indeed in degrees below m restriction is an isomorphism, and Gysin is injective there by \(VU=T\) and hard Lefschetz. Above m one argues dually.

Let \(\Pi\) be an algebraic endomorphism on Y of degree zero, invariant in cohomology under the parameter Galois group. An example is a sum of degree projectors composed with a constant symmetry. If \(Z\subset A\) is the base, there is an algebraic correspondence b on A over k of shift \(-2\) such that
\[
                          [l,\Pi-U b V]=\mathcal E ,                    \tag{2}
\]
where \(\mathcal E\) is represented in cohomology by cycles supported on \(Z\times Y\) or \(Y\times Z\).

In fact trace a representative from a finite field of definition, dividing by the degree, and spread it on the two-point incidence over the parameter projective space. Invariance gives the specified class. Purely inseparable extensions cause no change after the same degree normalization. On \(A-Z\) evaluation gives a morphism to the dual parameter space, pulling back its hyperplane line bundle to the given line bundle of class T. On the locus of two independent evaluations the incidence is a projective bundle of relative dimension \(h-2\) over the open of \(A^2\) in question. Its relative hyperplane class is pulled back from the parameter space. By the projective bundle formula a cycle of codimension \(N-1\) there is a sum of powers of this class times pullbacks from the base. Positive powers vanish on the generic fiber. Close the constant coefficient in \(A^2\) to obtain b. Its pullback to \(Y^2\) acts by \(U b V\). This comparison on the open is valid for Chow classes by compatibility of pullback to smooth ambient spaces with restriction to the generic fiber.

By localization the difference off the base is supported on pairs having the same image in the dual parameter space. On this support the two hyperplane line bundles are isomorphic, so the difference of their first Chern classes kills the supported cycle by the projection formula. This difference acts by commutation with l, up to the order of the factors. A final localization gives (2). The argument covers the diagonal, exchanged pairs and any other proportional evaluations, with no separation assumption on the chosen system. If \(\Pi^t=-\Pi\), replace b by \((b-b^t)/2\), since then the transpose of (2) gives the same identity with \(-b^t\).

## 3. Removing the strings that meet one known factor

We work either with \(e=1\) or with \(e=e_\mu\). Assume \(e\rho(Y)\) algebraic. Transposition exchanges the two even residues since \(2m\equiv2\bmod4\). We get the algebraic projector \(e\pi_{\rm ev}(Y)\) and the skew operator
\[
                \Sigma=e\sum_{a\ {\rm even}}(-1)^{a/2}\pi_a(Y).
\]
It anticommutes with l. In particular \(\Sigma^t\Sigma=-e\pi_{\rm ev}(Y)\).

First \(\pi_{\rm ev}(X)\) is algebraic. With \(p:Y\to X\) the first projection, take
\[
                      p_* L_2^{n-1} e\pi_{\rm ev}(Y) p^* .
\]
For \(e=1\) this equals \((\int_XL^n)\pi_{\rm ev}(X)\) by the projection formula. For the exchange version double the displayed correspondence. The additional term on x is
\[
            \mu\left( L\int_X L^{n-1}x+1\int_X L^n x\right)
\]
with degree integrals zero off the top. This is algebraic and already zero on odd degrees. The resulting parity projector on the constant X descends to k. In general a cycle realizing a constant cohomology class on a constant smooth projective product after an algebraically closed extension may be spread over a smooth connected parameter open and specialized to a k-point. Flatness on an open and local constancy of the cycle class give the assertion. This proves the availability of \(e\pi_{\rm ev}(A)\) as well.

Let R be the self-transpose algebraic projector on X removing all strings starting below i. Recall its construction. Having removed the strings strictly below a bottom j, compress the given inverse to the ends of the remainder. The shift leaves only the map from degree \(2n-j\) to j. Calling this map \(v_j\), subtract the whole string projector
\[
                         \sum_{c=0}^{n-j} L^c v_j L^{n-j-c}.
\]
These are the level projectors by the hard Lefschetz decomposition. The full string is orthogonal to the other strings by Poincare duality, and the projector commutes with L. On each removed string all matrix units \(L^a v_j L^{n-j-b}\) from level b to level a are thus algebraic.

Put \(Q_0=R\boxtimes R\). The following observation is useful in the absence of B for the remaining factors.

**Lemma.** On \(1-Q_0\) the operator T has an algebraic inner inverse u of shift \(-2\), compressed to that summand.

**Proof.** Decompose the complement by using all the removed strings and R. On every summand place first a removed string of length a at least the maximum string length on the other factor W. This is possible since all strings of R have length at most \(n-i+1\). If both strings are removed, place the longer one first. Interchanging factors is an algebraic operation, with its usual graded sign. Suppressing the first primitive multiplicity, the operator is
\[
               t+L_W\quad\text{on } W[t]/(t^a),\qquad L_W^a=0.
\]
For \(y=\sum_{j=0}^{a-1}t^j y_j\), define
\[
                u y=\sum_{j=1}^{a-1}\sum_{k=0}^{j-1}
                                  t^{j-1-k}(-L_W)^k y_j .
\]
Only the available matrix units and nonnegative powers on W are used. Multiplication by \(t+L_W\) gives \(y-y(-L_W)\), and evaluation at \(-L_W\) kills every T-image because \(L_W^a=0\). This proves \(T u T=T\) on the summand. Summing proves the lemma. \(\square\)

Average u with its transpose and in the invariant case also with its conjugate under exchange. Write
\[
         E_A=e\pi_{\rm ev}(A),\quad E_Y=e\pi_{\rm ev}(Y),\quad
         Q=E_A Q_0,\qquad q= E_Y-U E_A u E_A V .
\]
The identities \(qU=UQ\) and \(Vq=QV\) follow from \(T u T=T(1-Q_0)\) by injectivity of V and surjectivity of U on even degrees. Both sides vanish on the other summands. Thus q is a self-transpose projector commuting with l. This construction uses no Lefschetz inverse on A beyond those supplied by the division calculation on the complement.

The Q-space starts in degree \(2i\), ends in degree \(2N-2i\) and satisfies \(T^{2(n-i)+1} Q=0\). Consequently q starts in degree \(2i\), and \(l^h q=0\) by \(V l^h q U=T^{h+1}Q\). As \(\dim Z=N-h-1<2i\), restriction from the q-space to Z is zero. Indeed its Gysin back is zero and Gysin is injective in all degrees strictly above the dimension of Z by dual weak Lefschetz. Here Z is itself the complete intersection of h ample divisors on Y, for which weak Lefschetz holds by the smooth successive section case, or by the affine complement cover by h affines. In the latter proof the Cech bound on the complement is \(\dim Y+h-1\), giving the required relative vanishing by duality. By self-transposition q also kills the Gysin image from Z. These two facts and the projection formula give
\[
                               q\mathcal E q=0 .                          \tag{3}
\]

## 4. A skew operator and one primitive square

Apply (2) to \(\Pi=\Sigma\), with b skew. Put
\[
                G=Q b Q,\qquad M=U G V,\qquad S=q\Sigma q-M .
\]
By (3), \([l,S]=0\). In addition \(S^t=-S\), and S commutes with \(\Sigma\) because it preserves every degree and is supported on \(E_Y\). Its positive power traces are rational by the algebraic trace formula, since it acts only in even degrees. Hence the projector F onto the generalized eigenspaces of S for 1 and \(-1\) together is a rational polynomial in \(S^2\), using the factor at 1 in its characteristic polynomial and the complementary coprime factor. It is self-transpose and supported on q.

As \(l\Sigma=-\Sigma l\) and S and F commute with l, the middle cycle
\[
                                z=\Sigma S F
\]
on \(Y^2\) is cohomologically primitive for \(l_1+l_2\). Indeed the two multiplications on cycle classes give right and left composition by l. The trace formula for the intersection of correspondences gives
\[
       (-1)^m\int_{Y^2}z^2
        =-\operatorname{Tr}(z^t z)
        =-\operatorname{Tr}(S^2 F)=-\operatorname{rank}F .              \tag{4}
\]
All actions are on even cohomology, \(m\) is odd, \(S^t=-S\) and \(\Sigma^t\Sigma=-E_Y\). This checks both signs. The generalized eigenspaces require no diagonalizability, since a nilpotent part contributes zero trace.

Thus (1) implies \(F=0\). Conversely everything to this point is independent of (1). If \(F=0\), then \(M=\Sigma-S\) on q is invertible, because \(\Sigma\) has only the values 1 and \(-1\) there and commutes with S. Let P be a rational polynomial giving its inverse on q. Such a polynomial exists by the same trace argument applied to M on q, including the rational trace of q. The zero space is harmless. On A one has
\[
                       T G P(TG) T= V M P(M) U=T Q .                     \tag{5}
\]
This follows term by term using \(VU=T\) and \(U Q=q U\). Restoring the complementary summand by the lemma of Section 3 gives an algebraic inner inverse of T on \(E_A\), of shift \(-2\). In particular this construction takes place over k even though the polynomial was found using Y. In the absence of (1), Sections 5–6 will show that any failure of B forces a nonzero F in (4).

## 5. Rank comparison by products and traces

Here is the needed rank criterion, with the formulation and proof adapted from Wang, §§3–4.

**Proposition 2.** Suppose \(\pi_{\rm ev}(X)\) is algebraic. If T has an algebraic inner inverse on \(e\pi_{\rm ev}(A)\), for either choice of e above, then \(B(X,L)\).

For \(p=0,1\) let W be the parity p part of cohomology of X. It suffices first to work over K. Take the K-algebra \(\mathcal R\) spanned by actions of algebraic correspondences in all shifts on W, compressed by its algebraic projector. Write \(J=\operatorname{rad}\mathcal R\) and \(W_0={\rm gr}_{J^\bullet}W\). We compare
\[
               D=L|W,\qquad D_0=L|W_0,\qquad
               C(D)=D\otimes1+1\otimes D .
\]
For the invariant test the ordinary flip on \(W\otimes W\) has selected eigenvalue \(\eta=\mu(-1)^p\), since the geometric exchange includes the Koszul sign. Let f denote the indicated ordinary flip projector or the identity for the unrestricted test.

We claim
\[
            {\rm rk}(C(D) f)={\rm rk}(C(D_0)f).                          \tag{6}
\]
The given algebraic inner inverse may be compressed to this summand, since its projector is algebraic and commutes with T. Its rank trace \(\operatorname{Tr}(C(D)f b)\) is the left side. No odd signs enter this trace on the product.

The algebra \(\mathcal R/J\) is semisimple and acts faithfully on \(W_0\), since the ideal annihilating the graded maps every filtration step to the next and hence is nilpotent. Its tensor square is semisimple in characteristic zero. Choose there an inner inverse of \(C(D_0)\), average with its conjugate by exchange and lift it to a sum of product correspondences. It gives an inner inverse **numerically** for \(C(D)\). Indeed J is numerically zero on its compressed summand, since multiplying its elements by any algebraic test has zero trace by nilpotence, with fixed parity converting ordinary trace to categorical trace. Exterior product preserves numerical vanishing by the projection formula. Thus the relation in the tensor square of the quotient holds modulo numerical equivalence on A, even against tests which are not products. Compressing by f now supplies a numerical inner inverse \(b'\) for \(C(D)f\).

The trace of an element times an inner inverse is independent of the inner inverse numerically. For \(z=C(D)f\) compare the two expansions of \(\operatorname{Tr}(z b z b')\) by cyclicity and the two inner inverse relations. The trace with \(b'\) can in turn be computed on \(W_0\otimes W_0\) by passing to the tensor product filtration. Exchange preserves this filtration, and that trace equals the right side of (6). This proves the claim.

For clarity we recall the integer calculation of Wang, Lemma 4.1. Put
\[
 \begin{split}
       c_r&={\rm rk}(D^{r-1})-{\rm rk}(D^r),\\
       g_r&={\rm rk}(D^r)-{\rm rk}(D_0^r)\ge0,\qquad g_0=0 .
 \end{split}
\]
Here \(c_r\) counts strings of length at least r, and the rank inequality follows from the invariant filtration. Let \(\Delta\) be the full rank of \(C(D)\) minus that of \(C(D_0)\). A pair of blocks of lengths a,b contributes cokernel dimension \(\min(a,b)\), by quotienting \(K[s,t]/(s^a,t^b)\) by \(s+t\). Thus the full cokernel dimension is \(\sum c_r^2\), and on the graded one replaces \(c_r\) by \(c_r+g_r-g_{r-1}\). Subtraction gives
\[
              \Delta=\sum_{r\ge1}(g_r-g_{r-1})^2+
                     2\sum_{r\ge1}(c_r-c_{r+1})g_r
                     \ \ge\ 2\max_r g_r .                               \tag{7}
\]
For the inequality the squares of integer differences dominate their absolute values, and the sequence begins and ends at zero.

For a flip eigenspace write \(\Delta_\eta\) for the corresponding rank difference. Let \(o,o_0\) be the numbers of odd-length blocks on W and \(W_0\). Distinct ordered pairs of blocks are exchanged. On a block paired with itself the flip on its cokernel sends \(s\mapsto-s\), with trace one for odd length and zero for even length. Hence
\[
                             2\Delta_\eta=\Delta+\eta(o_0-o).            \tag{8}
\]
By hard Lefschetz all actual lengths on W have the parity of \(n+1-p\). For even lengths \(\eta=1\) and \(o=0\). For odd lengths \(\eta=-1\), \(o=c_1\), and \(o_0\le c_1+g_1\). Consequently vanishing in (6), whether for full or selected rank, forces every \(g_r=0\).

## 6. Lifting and rational descent

For \(z=D^r\) lift an inner inverse of its image in \(\mathcal R/J\) to v in \(\mathcal R\). On \(W_0\) the product \(zv\) is an idempotent of rank \({\rm rk}(z)\) by the rank equalities just proved. Its characteristic polynomial does not change on passage to the graded. The generalized one-space of \(zv\) on W thus has dimension \({\rm rk}(z)\) and lies in the image of z. The projector onto it is a polynomial in \(zv\) without constant term, choosing also vanishing at zero if necessary. It has the form \(zv'\) and satisfies \(zv'z=z\). Retain the component of \(v'\) of shift \(-2r\). This is still an inner inverse. For \(r=n-j>0\) we obtain on the complementary degrees the required inverse with coefficients in K.

To descend to rational cycles, proceed in order of increasing j. After the known lower strings have been removed as in Section 3, both the source and target of the compressed inverse are single degrees by the shift. From the finite list of rational correspondences used in the K-linear inverse choose a rational combination w invertible between these compressed endpoints. This uses a nonzero determinant polynomial over K and the Zariski density of rational tuples. Skip a zero-dimensional pair. The operator \(w L^{n-j}\) on the compressed bottom is now invertible and has rational power traces, since it vanishes on every other degree and its supertraces are rational intersections. Its inverse there is a rational polynomial by Newton identities and Cayley–Hamilton. This corrects w to the exact inverse. Restore the other strings by their matrix units. This proves Proposition 2.

To finish Theorem 1, \(B(X,L)\) gives the algebraic lowering of the Lefschetz triple by the same string matrix units. The sum of the lowerings is the lowering on the product for T. It gives algebraic degree projectors by the weight operator and inverses on each string by the usual finite-dimensional \(\mathfrak{sl}_2\) decomposition. Explicitly on a string of length a the lowering at position j has coefficient \(j(a-j)\), so primitive projectors in fixed degree can be obtained by separating the distinct eigenvalues of raising times lowering in that degree. On any smooth section, restriction identifies all degrees below its middle with the ambient ones. The algebraic projectors in those low degrees can be written \(U \pi_j(A) b_j V\), where \(b_j\) is a left inverse of T on the ambient degree j, available from the string matrix units. Duality gives the high projectors and subtraction the middle one. This works after any algebraically closed extension. It proves all remaining implications.

## 7. References and scope

The argument uses hard and weak Lefschetz, the cohomological trace formula, Poincare duality, and the projective bundle, localization and projection formulas of intersection theory. For standard background see S. Kleiman, *The standard conjectures*, in *Motives*, Proc. Symp. Pure Math. 55 (1994), and W. Fulton, *Intersection Theory*. Main comparisons and the exact companion sign input are specified in Section 1.

For \(n=3\) the test is already a net of hypersurfaces in the square, and for the last step \(i=n-1\) it is a net in every dimension. This gives a reduction of B to one algebraicity assertion. The argument does not supply that projector on an arbitrary geometric generic member. In particular even when X is defined over the algebraic closure of a finite field, invoking the finite-field degree projectors on individual closed fibers of the system would leave a gap.
