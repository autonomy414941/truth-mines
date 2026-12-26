# A single middle restriction on the square and the Lefschetz standard conjecture

## Abstract

For a smooth projective n-fold X with algebraic parity projector, the Lefschetz standard conjecture B is equivalent to left invertibility by an algebraic correspondence of one map in one degree of the square,
\[
        L_1+L_2:H^{2n-2}(X^2)\longrightarrow H^{2n}(X^2).
\]
No behavior in other degrees is specified. Even one exchange eigenspace suffices. The proof compares filtrations and uses the tangent map of the graded change-of-basis action. It works in arbitrary characteristic and needs no standard positivity conjecture.

We then detect B for any X by a single ordinary Kunneth projector in degree \(2n-2\) on one geometric generic hypersurface of its square. Parity on X is no longer assumed. Any very ample product polarization works. Only \(2n-4\) parameters are needed, dropping to two when only the last inverse is unknown. We give both the geometric implication using primitive nonnegativity and the precise negative primitive square that any exception would produce independently of that input.

## 1. Statements

Let X be smooth connected projective of dimension n over an algebraically closed field k. Use geometric rational etale cohomology with coefficients \(K=\mathbf Q_\ell\), \(\ell\) invertible in k. Tate twists are suppressed. Algebraic means induced by a rational algebraic cycle. All identities of correspondences are asserted in cohomology unless numerical equivalence is indicated. Write \(\pi_j\) for projection on cohomological degree j and \(\pi_{\rm ev}\) for their sum in even degrees. A correspondence of shift \(2d\) from Z to W is a cycle of codimension \(\dim Z+d\) on \(Z\times W\). We compose from right to left. Take a very ample divisor L. Write \(B(X,L)\) for the algebraicity of the inverses of
\[
              L^{n-j}:H^j(X)\longrightarrow H^{2n-j}(X),
                                          \qquad 0\le j<n .
\]
There is no condition on other degrees in the definition. Put
\[
             A=X^2,\quad N=2n,\quad T=L_1+L_2,\quad m=N-1,
                 \quad\mu=(-1)^{n+1}.
\]
Use e for either the identity or \((1+\mu\tau^*)/2\) on A, where \(\tau\) exchanges factors, and likewise on invariant sections.

**Theorem A.** If \(\pi_{\rm ev}(X)\) is algebraic, the following are equivalent for either choice of e.

1. \(B(X,L)\).
2. There exists an algebraic correspondence c of shift \(-2\) on A such that
\[
                        cT=1\qquad\text{on }e H^{N-2}(A).                \tag{1}
\]

In (1) one can equivalently retract the weak Lefschetz restriction to any one smooth section of T on that space whenever an algebraic left inverse factors through its Gysin map. The forward implication supplies such a factorization for every smooth section. We make no assertion of a Gysin factorization for an arbitrary retraction given abstractly.

**Theorem B.** Suppose \(2\le i<n\) and the inverses on X strictly below i are algebraic. No parity projector is assumed. Take an h-dimensional projective linear system in T, with
\[
                      2(n-i)\le h\le N-2 .
\]
Assume smooth successive base cuts of the expected dimensions and a smooth geometric generic member \(Y^m\). Use \(e=1\), or either choice if the sections are exchange invariant. Then the following are equivalent.

1. \(B(X,L)\).
2. The single projector \(e\pi_{m-1}(Y)\) is algebraic.
3. Every smooth section in the complete system of T has all degree projectors algebraic, including after algebraically closed field extensions.

One can always take \(i=2\) when \(n\ge3\), by the classical degree and Picard inverses. For the last step \(i=n-1\) a net suffices. There is no lower bound on the very ample multiple. The reference for the only positivity input in Theorem B is specified in Section 2. Theorem A is independent of it.

**Comparison.** Hanyong Wang, *The standard sign conjecture and Lefschetz inverses on the square*, DOI 10.5281/zenodo.25234082, Theorem 1.1 and §§3–4, proves an equivalence over the complex numbers using the even projector of a very general high hypersurface for the full or exchange-invariant system. His argument uses an inner inverse on the entire even part or the specified exchange summand, and compares total ranks of tensor sums of nilpotents. We retain the exchange sign and the comparison of correspondence algebras. Here a different argument using the single central degree, dual filtrations and the tangent orbit gives Theorem A. For comparison on algebraic classes of the square, see *The Lefschetz standard conjecture is equivalent to critical surjectivity on algebraic classes of the Segre square*, hexagon:2612.04457v2. That assertion is about a map of algebraic classes by \(T^2\). Our input (1) is a left inverse on a full cohomological degree by a correspondence on \(A^2\).

Theorem B uses the commutator and string removal of *A single congruence projector on a small system of hypersurfaces detects every Lefschetz inverse*, repeated here. A new point is to reconstruct all missing degrees on certain generalized eigenspaces starting only from the central pair. Knowledge of a single ordinary projector and knowledge of a congruence projector are different inputs. The two tests give both conclusions from either input.

## 2. Auxiliary sign, systems and forward implications

For Theorem B use the nonnegative middle sign on \(Y^2\) for \(l=T|_Y\),
\[
       (l_1+l_2){\rm cl}(z)=0,\quad z\in{\rm CH}^m(Y^2)_{\mathbf Q}
               \quad\Longrightarrow\quad (-1)^m\int_{Y^2}z^2\ge0.        \tag{2}
\]
In characteristic zero this is classical Hodge–Riemann, by spreading and comparison. In general it is the case of Theorem A of *Primitive intersections of algebraic cycles in arbitrary characteristic* with no initial ample factors and one primitive divisor. Independently of that manuscript we prove the following unconditional alternative. If the single projector of Theorem B is algebraic and \(B(X,L)\) fails, we construct a specified algebraic class z in (2) with strictly negative signed square equal to the negative of a positive integer.

The system hypotheses are nonvacuous also in the invariant version. In the embedding by L use the sections spanned by \(s\otimes t+t\otimes s\) and \(s\otimes s\). Away from the diagonal the map is the restriction of the map sending two linear forms to their product up to scale. Its differential is injective there since the two forms are coprime. On the diagonal evaluation is free, and at a zero the differentials of the sections span all pairs \((\alpha,\alpha)\) on the two tangent spaces. To see both assertions on the diagonal, take s nonzero at the point and let t vanish there with arbitrary differential. For r general sections, common vanishing at a fixed diagonal point imposes r conditions. For \(r\le n\), dependence of the r covectors adds \(n-r+1\) conditions. For \(r>n\) the vanishing alone suffices to avoid the diagonal. Varying the point in dimension n gives the claimed smoothness for general partial cuts, including characteristic two. Off the diagonal the same argument uses \(2n\) independent differential directions. The unrestricted system is covered by ordinary smooth Bertini.

Assuming B on X, remove strings in order of increasing bottom degree. On the remainder at degree j compress the inverse of \(L^{n-j}\) to the two ends by the remainder projector. The shift leaves only the map \(v_j\) from degree \(2n-j\) to j. Its string projector is
\[
                         \sum_{a=0}^{n-j} L^a v_j L^{n-j-a}.
\]
The summands are the individual level projectors, and \(L^a v_j L^{n-j-b}\) are the matrix units taking level b to level a. This follows from the hard Lefschetz decomposition. Each whole string is self-dual for the Poincare pairing and the projector commutes with L.

These matrix units give the algebraic lowering in the Lefschetz triple, with coefficient \(j(a-j)\) at position j on a string of length a. For T take the sum of the two lowerings. This gives all string projectors for T as well. Indeed the weight operator gives degree projectors and raising times lowering separates the primitive origins in each degree by the distinct coefficients \(j(a-j)\) there. The inverses on the strings are thus algebraic. In particular (1) follows. For a smooth section, with restriction and Gysin denoted by U and V, the degree projectors below its middle are \(U\pi_j(A)c_j V\) with \(c_j\) an algebraic left inverse of T on degree j, by weak Lefschetz. Transpose gives the projectors above the middle and subtraction the middle one. This proves the forward implications including all field extensions.

## 3. Comparison at a single degree

We prove Theorem A. Write \(V_X=H^*(X)\), let \(\mathcal R\subset{\rm End}_K(V_X)\) be the K-algebra of algebraic actions in all shifts with K coefficients and \(J=\operatorname{rad}\mathcal R\). Write \(\mathcal S,I\) for the analogous algebra and radical on A. All these algebras and ideals are graded by shifts, since scaling degrees preserves the algebras, hence also their radicals. The assumed parity projector ensures both radicals are exactly the numerical kernels. Indeed the trace of the product of a radical element with any other element vanishes by nilpotence, with the same assertion for supertrace by the algebraic parity operator. Conversely numerical vanishing gives the ordinary trace radical by the same parity correction. For an element a of that radical, all powers of \(ab\) have zero trace for every b in the algebra, so \(ab\) is nilpotent. This proves the assertion by the radical criterion. The identification between numerical vanishing and the supertrace radical is the intersection formula after transposing one factor and using complementary shifts. It remains valid over K by linearity.

Set
\[
     W={\rm gr}_{J^\bullet} V_X,\qquad
     F={\rm gr}_{I^\bullet} H^*(A),\qquad
     \mathcal D=(\mathcal R/J)\otimes_K(\mathcal R/J).
\]
The original cohomological degree grading remains on these spaces. Exterior products preserve numerical equivalence by the projection formula. Thus the product action gives a map from \(\mathcal D\) to \(\mathcal S/I\), and in particular an action on F. This algebra \(\mathcal D\) is semisimple since K has characteristic zero.

There are two other graded representations of \(\mathcal D\) to consider. One is \(W\otimes W\). The other is \(W\otimes W^\vee\), with the second factor graded by \((W^\vee)^j=(W^{2n-j})^*\). To get it, use the filtration dual to \(J^\bullet V_X\) on the second copy, via the Poincare pairing. More explicitly the successive annihilators of \(J^r V_X\) give an increasing filtration and can be indexed in reverse order. They are stable under the action since geometric transpose preserves \(\mathcal R\) and J. On the graded the second action is the dual of the transposed one. In particular L there is the transpose of \(D=L|W\), as L is self-transpose.

**Trace comparison.** Every homogeneous element of \(\mathcal D\) of shift zero has the same ordinary trace in each original total degree on the three representations. Lift it homogeneously to a sum of product correspondences, acting on the same \(H^*(A)=V_X\otimes V_X\). The three assertions follow by taking respectively the I-filtration and the two tensor product filtrations, all of which are graded by total cohomological degree. Passing to an associated graded preserves the trace of a filtration-preserving endomorphism. For F and \(W\otimes W\) this comparison also holds with the exchange operator inserted, since both filtrations are exchange invariant. The argument does not require preservation of a tensor product filtration by arbitrary correspondences on A.

Write t for \(L\otimes1+1\otimes L\) in \(\mathcal D\). In this semisimple algebra choose an inner inverse u with \(tut=t\). Retain the component of shift \(-2\) and average by exchange. These operations preserve the identity. On each of the three graded modules, the rank of t from a prescribed degree is the trace of the idempotent ut on that degree. On either of the first two modules this is true also on an exchange summand, by inserting e in that trace. This proves degreewise comparison of ranks, and of the dimensions of the indicated summands by the same trace argument for the identity.

Assumption (1) survives passage to F. Consequently on \(W\otimes W\) the operator \(D\otimes1+1\otimes D\) is injective in degree \(2n-2\) on the indicated summand. In the unrestricted case this already gives injectivity in that degree on \(W\otimes W^\vee\).

### 3.1. Why one exchange sign suffices

For the exchange case choose a homogeneous Jordan chain decomposition of D. Such a decomposition is given by the interval decomposition of a finite linearly oriented quiver in each parity, or by choosing homogeneous Jordan generators using the graded kernels of all powers. A kernel on an ordered pair of distinct chains supplies a kernel in **both** exchange signs by adding or subtracting its swapped copy. On one chain tensored with itself let b be its top cohomological degree and a its length. Index its vectors \(v_0,\ldots,v_{a-1}\) from the top, so \(D v_j=v_{j-1}\) for \(j\ge1\), \(D v_0=0\). In degree \(2n-2\) the two indices sum to
\[
                             r=b-n+1 .
\]
If \(0\le r\le a-1\), the kernel is spanned by
\[
                      \sum_{j=0}^r(-1)^j v_j\otimes v_{r-j}.
\]
If \(r<0\) or \(r\ge a\) it is zero. Indeed the kernel equations force successive coefficients to be opposite and an exposed endpoint coefficient to vanish in the latter range. The geometric exchange on the displayed line has sign \((-1)^{b+r}=(-1)^{n+1}\), including the Koszul sign. Thus injectivity on the selected summand implies full injectivity, and the degreewise comparison now gives injectivity also on \(W\otimes W^\vee\).

## 4. The tangent space and rational descent

Under the identification with endomorphisms, t in degree \(2n-2\) on \(W\otimes W^\vee\) is the map
\[
       {\rm End}^{-2}(W)\longrightarrow{\rm End}^{0}(W),\qquad
                               z\longmapsto Dz+zD .
\]
Here superscripts denote shifts. Multiplying z on the right by the diagonal operator \((-1)^{\lfloor j/2\rfloor}\) in degree j gives injectivity also for \(z\mapsto Dz-zD\), since this diagonal operator anticommutes with D. This is a vector-space operation on W, with no algebraicity assumption. Trace duality for rectangular matrices implies that
\[
           {\rm End}^{0}(W)\to{\rm End}^{2}(W),\qquad y\mapsto[y,D]
\]
is onto. After extending scalars to an algebraic closure this is the tangent map of the change-of-basis orbit under \(\prod_j{\rm GL}(W^j)\). Therefore the orbit is open in the affine space of all degree-two operators. Indeed it has full dimension by the differential at the identity, and group orbits are locally closed. Equivalently the orbit map is smooth there by the differential criterion.

The operators satisfying hard Lefschetz form a nonempty open in that affine space. These are the nonvanishing conditions for the complementary determinants. Nonemptiness follows from the graded dimensions of W, the original Betti numbers, and hard Lefschetz on \(V_X\). The orbit meets this open by irreducibility, and hard Lefschetz is invariant under graded basis change. Thus D itself satisfies hard Lefschetz. In particular every rank of \(L^r\) is unchanged by passing to W. Indeed on each graded piece both actions attain the minimum of the two relevant Betti numbers.

For \(z=L^r\) on \(V_X\) lift an inner inverse of its image in \(\mathcal R/J\) to v in \(\mathcal R\). On W the product \(zv\) is an idempotent of rank \({\rm rk}(z)\) by the rank equalities just proved. Its characteristic polynomial does not change on passage to the graded. The generalized one-space of \(zv\) on \(V_X\) thus has dimension \({\rm rk}(z)\) and lies in the image of z. The projector onto it is a polynomial in \(zv\) without constant term, choosing also vanishing at zero if necessary. It has the form \(zv'\) and satisfies \(zv'z=z\). Retain the component of \(v'\) of shift \(-2r\). This is still an inner inverse. For \(r=n-j>0\) we obtain on the complementary degrees the required inverse with coefficients in K.

To descend to rational cycles, proceed in order of increasing j. After the known lower strings have been removed as in Section 2, both the source and target of the compressed inverse are single degrees by the shift. From the finite list of rational correspondences used in the K-linear inverse choose a rational combination w invertible between these compressed endpoints. This uses a nonzero determinant polynomial over K and the Zariski density of rational tuples. Skip a zero-dimensional pair. The operator \(w L^{n-j}\) on the compressed bottom is now invertible and has rational power traces, since it vanishes on every other degree and its supertraces are rational intersections. Its inverse there is a rational polynomial by Newton identities and Cayley–Hamilton. This corrects w to the exact inverse. Restore the other strings by their matrix units. This proves Theorem A.

## 5. The commutator on the incidence of two points

Write U and V for restriction and Gysin between A and Y. Thus
\[
              VU=T,\qquad UV=l,\qquad lU=UT,\qquad Vl=TV .
\]
Composition is read from right to left. By weak Lefschetz and its dual, since m is odd, U is onto and V injective **in every even degree**, with the degree shift on V understood. Indeed in degrees below m restriction is an isomorphism, and Gysin is injective there by \(VU=T\) and hard Lefschetz. Above m one argues dually.

Let \(\Pi\) be an algebraic endomorphism on Y of degree zero, invariant in cohomology under the parameter Galois group. An example is a sum of degree projectors composed with a constant symmetry. If \(Z\subset A\) is the base, there is an algebraic correspondence b on A over k of shift \(-2\) such that
\[
                          [l,\Pi-U b V]=\mathcal E ,                    \tag{3}
\]
where \(\mathcal E\) is represented in cohomology by cycles supported on \(Z\times Y\) or \(Y\times Z\).

In fact trace a representative from a finite field of definition, dividing by the degree, and spread it on the two-point incidence over the parameter projective space. Invariance gives the specified class. Purely inseparable extensions cause no change after the same degree normalization. On \(A-Z\) evaluation gives a morphism to the dual parameter space, pulling back its hyperplane line bundle to the given line bundle of class T. On the locus of two independent evaluations the incidence is a projective bundle of relative dimension \(h-2\) over the open of \(A^2\) in question. Its relative hyperplane class is pulled back from the parameter space. By the projective bundle formula a cycle of codimension \(N-1\) there is a sum of powers of this class times pullbacks from the base. Positive powers vanish on the generic fiber. Close the constant coefficient in \(A^2\) to obtain b. Its pullback to \(Y^2\) acts by \(U b V\). This comparison on the open is valid for Chow classes by compatibility of pullback to smooth ambient spaces with restriction to the generic fiber.

By localization the difference off the base is supported on pairs having the same image in the dual parameter space. On this support the two hyperplane line bundles are isomorphic, so the difference of their first Chern classes kills the supported cycle by the projection formula. This difference acts by commutation with l, up to the order of the factors. A final localization gives (3). The argument covers the diagonal, exchanged pairs and any other proportional evaluations, with no separation assumption on the chosen system. If \(\Pi^t=-\Pi\), replace b by \((b-b^t)/2\), since then the transpose of (3) gives the same identity with \(-b^t\).

## 6. Ambient parity and removal of the known strings

Assume \(e\pi_{m-1}(Y)\) algebraic. Its transpose is \(e\pi_{m+1}(Y)\). First we recover \(\pi_{\rm ev}(X)\), without assuming any other degree projector. Let \(p:Y\to X\) be the first projection, and for even \(0\le j\le2n-2\) put \(a=j/2,\ b=n-1-a\). Consider
\[
                 p_* L_2^a e\pi_{m-1}(Y) L_2^b p^* .
\]
For \(e=1\) this is \((\int_X L^n)\pi_j(X)\) by the projection formula. In the exchange version double the displayed correspondence. The additional term on input x is
\[
                \mu\left(
                 {\bf1}_{j=n} L^{b+1}\int_X L^a x+
                 {\bf1}_{j=n-1}L^b\int_X L^{a+1}x\right).
\]
In fact the input must have degree j, and the two summands of \([Y]=L_1+L_2\) impose precisely the two indicated equalities. Each correction is algebraic. This yields all even projectors on X, using a point for the top. They descend to k since a cycle realizing a constant class on a constant product after field extension can be spread over a smooth connected parameter open and specialized to a k-point by local constancy of cycle classes.

Let R remove from X the entire strings starting below i, as in Section 2. Put \(Q_0=R\boxtimes R\). The following observation is useful in the absence of B for the remaining factors.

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

Average u with its transpose and in the invariant case also with its conjugate under exchange. Set
\[
    E_A=e\pi_{\rm ev}(A),\quad E_Y=e\pi_{\rm ev}(Y),\quad
    Q=E_A Q_0,\qquad q= E_Y-U E_A u E_A V .
\]
The last formula defines q in **cohomology**. We do not yet have algebraicity of \(E_Y\). We have \(qU=UQ\) and \(Vq=QV\) by \(T u T=T(1-Q_0)\), injectivity of V and surjectivity of U on even degrees. Consequently q is a self-transpose projector commuting with l. It preserves degrees. Put
\[
             \Pi=e(\pi_{m-1}(Y)-\pi_{m+1}(Y)).
\]
Then \(q\Pi q\) is algebraic, since the occurrences of \(E_Y\) adjacent to \(\Pi\) can be replaced by the identity.

The Q-space starts in degree \(2i\), ends in degree \(2N-2i\) and satisfies \(T^{2(n-i)+1} Q=0\). Consequently q starts in degree \(2i\), and \(l^h q=0\) by \(V l^h q U=T^{h+1}Q\). As \(\dim Z=N-h-1<2i\), restriction from the q-space to Z is zero. Indeed its Gysin back is zero and Gysin is injective in all degrees strictly above the dimension of Z by dual weak Lefschetz. Here Z is itself the complete intersection of h ample divisors on Y, for which weak Lefschetz holds by the smooth successive section case, or by the affine complement cover by h affines. In the latter proof the Cech bound on the complement is \(\dim Y+h-1\), giving the required relative vanishing by duality. By self-transposition q also kills the Gysin image from Z. These two facts and the projection formula give
\[
                               q\mathcal E q=0 .                          \tag{4}
\]

## 7. Recovery of individual degrees on two generalized eigenspaces

Apply (3) to \(\Pi\), choosing b skew. Set
\[
        B=Q b Q,\quad M=U B V,\qquad S=q\Pi q-M .
\]
By (4) the operator S commutes with l. It is skew for transpose. All three displayed operators are algebraic. The operators M and S are supported on q and commute with \(q\Pi q\), which acts by a scalar in every degree of q. They commute with each other. Their ordinary positive power traces are rational, by the trace formula and support on even cohomology. Thus their characteristic polynomials are rational, including on the whole cohomology with the extra zero eigenvalues.

Let \(F_+,F_-\) be the projectors onto the generalized eigenspaces of S at \(1,-1\) respectively. They are rational polynomials in S by the coprime polynomial decomposition, supported on q. We have \(F_+^t=F_-\), and both commute with l. Although most degree projectors on Y are not yet available, we claim that
\[
                   \pi_j(Y) F_+,\quad\pi_j(Y) F_-
                      \quad\text{are all algebraic}.                    \tag{5}
\]

On the image of \(F_+\) the only generalized eigenvalue of M in degree \(m-1\) is zero if that space is nonzero. In every other degree M is invertible there, with generalized eigenvalue \(-2\) in degree \(m+1\) and \(-1\) elsewhere. Choose a rational polynomial P so that \(K_0=M P(M)\) projects onto the sum of the nonzero generalized eigenspaces of M. This is possible by imposing zero modulo the full zero-primary power of the variable and one modulo the complementary factor, with an additional factor of the variable if the zero space is absent. It commutes with \(F_+\) and satisfies
\[
          K_0=U G V,\qquad G=B P(T B).
\]
This follows term by term from \(VU=T\). Define the algebraic correspondence of shift \(-2\)
\[
                              D=F_+ U G^2 V F_+ .
\]
We now have on the indicated \(F_+\)-spaces
\[
       D l=1\text{ in degrees } j\le m-5,\qquad
       l D=1\text{ in degrees } j\ge m+3.                               \tag{6}
\]

For the first statement take x in degree j there. Both x and \(l x\) are fixed by \(K_0\). Since \(U G V l x=l x=U V x\), injectivity of U in degree \(j+2<m\) gives \(G V l x=V x\). Applying \(F_+ U G\) gives the first identity. For the second statement write \(G V x=V y\) by surjectivity of V from degree \(j-2>m\). Then \(l y=x\). Since \(K_0\) commutes with \(F_+\) and is the identity on its space in degree \(j-2\), we have \(D x=F_+ y\). This proves the second identity. In particular the argument does not require any assertion that \(K_0\) commutes with l on all cohomology.

The high degrees in (5) for \(F_+\) now follow inductively starting with the known \(e\pi_{m+1}(Y)\), by
\[
                 \pi_j F_+=l\pi_{j-2} F_+ D,\qquad j\ge m+3
\]
in even degrees. Subtract all these high projectors and the known \(\pi_{m-1}F_+\) from \(F_+\), leaving the projector \(R'\) in degrees through \(m-3\). The next projector, across the exceptional step not covered by (6), is given by
\[
                      \pi_{m-3} F_+=R'-R' D R' l R' .
\]
In fact \(R'lR'\) kills the top degree of that truncated range and the composite subtracted on the right is the identity in all other degrees there. Descend further by
\[
                    \pi_j F_+= D\pi_{j+2} F_+ l,\qquad j\le m-5.
\]
Odd degrees vanish. Transposition gives (5) for \(F_-\) as well.

## 8. The primitive square and the conclusion

Let \(F=F_++F_-\). On even cohomology of Y let \(\Sigma\) act by \((-1)^{j/2}\) in degree j and take it zero on odd cohomology. We have proved that
\[
                                 z=\Sigma S F
\]
is algebraic. This uses only (5), with no claim of algebraicity of \(\Sigma\) itself. Since \(\Sigma\) anticommutes with l and both S and F commute with l, z is a primitive middle cycle class on \(Y^2\) for \(l_1+l_2\). Indeed multiplying cohomology classes of correspondences by the two divisors acts by composition on the right and on the left. Now \(\Sigma^t\Sigma=-1\) on even cohomology since m is odd. Also \(F^t=F\), \(S^t=-S\), so
\[
           (-1)^m\int_{Y^2}z^2
              =-\operatorname{Tr}(z^t z)
              =-\operatorname{Tr}(S^2 F)=-\operatorname{rank}F .
\]
The trace is ordinary since the support is even. Nilpotent parts give zero trace.

If \(F=0\) then on \(q H^{m-1}(Y)\) we have \(M=1-S\) invertible by a rational polynomial, using that 1 is not an eigenvalue on the whole space for S. Restriction U identifies \(QH^{N-2}(A)\) with this space by weak Lefschetz, and intertwines \(B T\) with M there. Thus an inverse polynomial times B gives a left inverse to T on \(QH^{N-2}(A)\). On the rest of \(e H^{N-2}(A)\) the inner inverse of Section 6 gives a left inverse because T is injective on that entire degree. Adding the two compressed maps gives (1). Theorem A yields \(B(X,L)\).

Consequently failure of B under the projector hypothesis forces \(F\ne0\) and the asserted strictly negative signed square. Using (2) excludes that possibility. Together with Section 2 this proves Theorem B.

## 9. Scope and background

The criterion still requires the projector on the geometric generic member. Its algebraicity over each individual finite closed fiber does not by itself supply a cycle over that generic point. In particular the proof gives no general construction of B in the absence of a test hypothesis. For \(X\) defined over an algebraic closure of a finite field the parity assumption of Theorem A is automatic by the usual polynomial projectors in Frobenius, and the one-step test already lives on a constant variety.

The cohomological inputs include hard and weak Lefschetz, Poincare duality and the trace formula. We use the projective bundle, projection and localization formulas in intersection theory. For general background see Kleiman, *The standard conjectures*, in *Motives*, Proc. Symp. Pure Math. 55 (1994), and Fulton, *Intersection Theory*. The comparisons to the square criteria and the dependence of Theorem B alone on primitive nonnegativity are given in Sections 1–2.
