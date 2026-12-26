# The Lefschetz standard conjecture from one Künneth projector and from low-dimensional systems

Paper proof. We work over an algebraically closed field k of arbitrary characteristic with geometric \(\mathbf Q_\ell\)-cohomology for an invertible prime. Tate twists are understood. Algebraic means induced by a **rational** cycle, not merely a class in the coefficient-field span. Let X be smooth projective connected of dimension \(n\ge 2\), H very ample, \(L=c_1(H)\) acting on cohomology. Write
\[
 A=X\times X,\quad D=2n,\quad m=D-1,\quad
 M=(H\boxtimes H)^N,\quad T=c_1(M)=N(L_1+L_2).
\]
Take N sufficiently large. For a geometric generic member \(j:Y\hookrightarrow A\) of a linear system, denote restriction by U and Gysin by V. Thus \(VU=T\). Write C for algebraicity of all degree projectors and \(C^+\) for the even projector. We write B for the Lefschetz standard conjecture on X.

**Theorem 1 (one projector).** For the full linear system, the following are equivalent:
1. B holds on X.
2. The single projector onto \(H^{2n-2}(Y)\) is algebraic.
3. \(C^+(Y)\) holds.

**Theorem 2 (few parameters).** For a general projective **n-dimensional** linear subsystem, the following are equivalent:
1. B holds on X.
2. C holds on Y.
3. C holds on X and the projector onto \(H^{2n-2}(Y)\) is algebraic.
4. C holds on X and \(C^+(Y)\) holds.

**Degree-sensitive form.** More generally, let \(2\le h\le n\) and assume the complementary-power inverses on X are already algebraic in degrees \(0\le i\le n-h+1\). Then Theorem 2 holds with an h-dimensional system. For \(h=n\) the degree-zero and degree-one inputs are classical. For \(h=3\) only the last degree still needs to be proved under this extra assumption.

Thus when X descends to a finite field, B on X is equivalent to the one-projector test, or to the sign projector test, over the algebraic closure of a rational function field of transcendence degree only n over \(\overline{\mathbf F}_p\), by Katz–Messing on X. This does not replace the geometric generic fiber by any single closed fiber. The parameter bound concerns a system chosen generally over k, with Y then taken over its geometric generic point. Below we also give a version using uniformity of algebraic representatives over closed fibers.

### Comparison

Hanyong Wang, *The standard sign conjecture and Lefschetz inverses on the square*, 15 December 2026, DOI 10.5281/zenodo.25234082, proves the full-system equivalence with the even projector in rational Betti cohomology for very general complex hypersurfaces, and a further equivariant criterion. We use his two-point incidence idea. In the full system we single out **one degree** and give a different reconstruction using partial traces and a signed commutator, which also proves the even-projector test in arbitrary characteristic. For a system of dimension n the two-point incidence is not a projective bundle off the diagonal. It has a large extra stratum from identified pairs. The main new step is to control its possibly nonalgebraic ambient cohomology contributions and kill them on the needed primitive class. Compare also hexagon:2612.04457v2, Theorem 1 and Corollary 4, on the critical algebraic Lefschetz map of the square and generic section. Neither a hyperplane-section hypothesis on X nor numerical equals homological is used here.

## 1. A primitive test class

Use the convention in which a kernel on \(X^2\) acts by pulling back from the first factor and pushing forward to the second. Thus T acts on kernels by \(N(RL+LR)\). Let \(\Lambda\) be the weighted lowering operator on X. On \(L^j v\) with v primitive of degree k it gives \(j(n-k-j+1)L^{j-1}v\), zero at the bottom. Write
\[
 J|_{H^i}=(-1)^{\lfloor i/2\rfloor},\quad
 G|_{H^i}=n-i,\qquad x=[J\Lambda]\in H^{D-2}(A).
\]
Here brackets denote kernels by Künneth and duality. The relations \(JL=-LJ\), \(\Lambda L-L\Lambda=G\) give
\[
 Tx=N[JG],\qquad T^2 x=-2N^2[JL],\qquad T^3x=0.                       \tag{1}
\]
In particular C on X ensures that **Tx** is algebraic. Algebraicity of x under C implies B by composition with J and the usual \(\mathfrak{sl}_2\) formulas for complementary Lefschetz powers. Explicitly \(\Lambda^r L^r\) acts on degree \(n-r\) by finitely many positive integer eigenvalues in the string basis. The operator \(P(\Lambda^r L^r)\Lambda^r\) with \(P(a)=1/a\) at those eigenvalues, gives the inverse.

We will discard the strings from \(H^0,H^1\) on X. Their orthogonal projector and their weighted lowering are algebraic by the degree-zero and degree-one Lefschetz standard theorems. For clarity, for \(i=0,1\) take the inverse \(w_i\) of \(L^{n-i}\) between the endpoint groups, supported in that bidegree. This uses a point and the Picard variety theorem in degree one. Equivalently isolate the degree-one endpoints using the classical algebraic first and penultimate Picard projectors. Then
\[
 \sum_{j=0}^{n-i} L^j w_i L^{n-i-j}
\]
projects onto the indicated string space. It is self-transpose since the endpoint inverse is, and the summands kill other strings by primitivity. The analogous sum with factors \(j(n-i-j+1)\) and left exponent \(j-1\) for \(j\ge1\) gives the lowering there. Write Q for the complementary projector on X and \(P=Q\boxtimes Q\) on A. It commutes with T and kills \(H^0,H^1,H^2,H^3\) of A by Künneth. For the degree-sensitive form discard the strings beginning in all degrees through \(e=n-h+1\) instead. Here are details if the given inverse correspondences have unrelated components on other degrees. Start with the identity remainder. At step i its self-transpose projector R commuting with L has no cohomology below i or above \(2n-i\). Compress the inverse to \(L^{n-i}\) by R on both sides. The result can act only from the top remaining degree to the bottom since its degree shift is \(-2(n-i)\), and there it is the inverse on the remainder. Replace \(w_i\) in the displayed sum with this compression. The same argument extracts all strings starting in degree i and their lowering, and subtracting the projector gives the next remainder. Thus Q and the removed lowering are algebraic. Now P kills all degrees below \(2(e+1)\). Put \(x'=Px\). Under C it suffices to prove algebraicity of \(x'\), since the removed summands are algebraic.

## 2. Full system and recovery of all degrees

For either projector in Theorem 1 write \(\Pi\) for the chosen projector on Y. An algebraic realization on the geometric generic fiber spreads, with rational coefficients, to a relative cycle over an open of the parameter space. Indeed it is defined over a finite extension of the function field. Push down and divide by the degree before taking the closure. All conjugates give the same fiberwise degree projector, and inseparable multiplicities count in the degree by flat base change over a field.

On
\[
 I=\{(u,v,t)\in A^2\times |M|:u,v\in Y_t\}
\]
the off-diagonal part is a projective bundle over its image in \(A^2\), with relative hyperplane class from the parameter space. The diagonal incidence has codimension m on I. By the projective bundle formula and Chow localization, closure of the indicated cycle followed by restriction to the geometric generic fiber gives
\[
 \Pi=U b V+\lambda\,1_Y,                                               \tag{2}
\]
where b is induced by a rational codimension-m cycle on \(A^2\). In detail, lift the coefficients of powers of the relative hyperplane from the open of \(A^2\) to \(A^2\) and apply their operational classes to the incidence. Positive powers vanish on the generic fiber, and only the fundamental class of the diagonal incidence can remain on its complement. All ambient classes are defined over k.

Weak and hard Lefschetz give a nonzero variable subspace
\[
 E=\ker(V:H^m(Y)\to H^{m+2}(A))
\]
for N large. Indeed all nonmiddle Betti numbers stay bounded by weak Lefschetz and duality, and adjunction and the cohomological Euler characteristic give \(\chi(Y)=-N^D\int_A (L_1+L_2)^D+O(N^{D-1})\). The middle degree m is odd and both candidate projectors are zero there, hence \(\lambda=0\).

Multiplying (2) on the right by U shows that \(bT\) on \(H^i(A)\), \(i\le m\), is the projector prescribed by \(\Pi\) in that degree, since U is injective. In higher degrees \(T b T=V\Pi U\). For the one-projector test this is zero there, so \((bT)^2=0\) there and \((bT)^2=\pi_{D-2}(A)\) on the entire cohomology. For the even-projector test the same square is **not** generally zero on high even degrees. We give a separate argument for that test below.

**From \(\pi_{D-2}(A)\) to C on X.** For each even \(j=0,2,\ldots,D-2\), insert \(L^{j/2}\) on the second factor and contract against its normalized dual power. This realizes \(\pi_{D-2-j}(X)\) by a rational cycle. The top projector is known. For odd degrees contract the second tensor factor with an algebraic degree-preserving operator Z and take its categorical trace. This produces the algebraic correspondence
\[
 \Phi(Z)=\sum_{i+j=D-2}(-1)^j\operatorname{tr}(Z|_{H^j(X)})\,\pi_i(X).
\]
Here one composes on the second factor with Z, identifies its input and output by the diagonal, and pushes to the remaining factors. The sign is the usual supertrace from Künneth.

The odd projector O is already algebraic by subtracting all the even projectors from the identity. On odd degree i the eigenvalue of \(\Phi(O)\) is \(-b_{i+2}\), with \(b_j=\dim H^j(X)\) and out-of-range values zero, by duality. Nonzero odd cohomology occurs on one uninterrupted interval with step two by hard Lefschetz and duality. Thus on the odd part the zero eigenvalue isolates the highest nonzero odd degree. Its projector is obtained by rational interpolation, then transposition gives the lowest odd projector. If \(i\) is the current highest known odd degree, contraction with \(\pi_{D-i}\) gives a nonzero multiple of \(\pi_{i-2}\) whenever that next group is nonzero. Repeating gives all degree projectors. Empty odd cohomology is harmless. This proves C. Finally \(bTx=x\), so (1) proves B.

**Full even-projector test.** We spell out the coefficient-field version of Wang's rank argument here, since in the etale setting one must recover *rational* correspondences after linear algebra over \(\mathbf Q_\ell\). The algebraicity of the even projector on X follows by inserting \(1\) in the second factor of A, applying \(bT\) and restricting the second factor to a point. This works below degree D by injectivity of U, and the action on the top degree can be corrected by the usual point projectors (the scalar is rational by the degree formula). On each parity space F of X, \(T b T=T\) on \(F\otimes F\), with b compressed by its algebraic projector.

Let R and S be the algebras over \(\mathbf Q_\ell\) spanned by all rational correspondences in all degrees on F and \(F\otimes F\), compressed by the indicated projectors. These are finite-dimensional unital algebras on the indicated nonzero spaces. Write J temporarily for the radical of R. A faithful finite-dimensional matrix algebra in characteristic zero has radical equal to the trace radical: the radical is nilpotent, and conversely \({\rm tr}(za)=0\) for all a forces all powers of \(za\) to have trace zero, hence every \(za\) to be nilpotent. Now
\[
 J\otimes R+R\otimes J\subseteq {\rm rad}(S).
\]
Indeed partial trace of a correspondence on the square is again a correspondence after compression, with an overall sign to turn the categorical trace into ordinary trace on this fixed parity. Taking full traces gives the inclusion.

Let \(F_0\) be the associated graded for the J-adic filtration. The associated graded of \(F\otimes F\) for the radical filtration of S is isomorphic, as an \(R\otimes R\)-module, to \(F_0\otimes F_0\). Both factor through the semisimple algebra \((R/J)\otimes(R/J)\) by the inclusion, separability and characteristic zero. Both have the composition factors of the original tensor product, the latter by the product filtration. This proves the assertion by Jordan–Hölder. An inner inverse for T gives equality of its rank before and after the S-filtration, since \(Tb\) is idempotent with image the image of T and the same holds on the associated graded. Thus for \(l=L|_F\), \(l_0={\rm gr}(l)\) the ranks of \(l\otimes 1+1\otimes l\) and its counterpart for \(l_0\) agree.

For completeness, put \(c_k={\rm rk}(l^{k-1})-{\rm rk}(l^k)\), \(g_k={\rm rk}(l^k)-{\rm rk}(l_0^k)\ge0\), \(g_0=0\). The tensor-sum cokernel has dimension \(\sum_{k\ge1}c_k^2\), since two Jordan blocks of lengths a,b contribute \(\dim\mathbf Q_\ell[x,y]/(x^a,y^b,x+y)=\min(a,b)\). On the graded it has \(c_k\) replaced by \(c_k+g_k-g_{k-1}\). Subtracting gives
\[
 0=\sum_{k\ge1}(g_k-g_{k-1})^2+2\sum_{k\ge1}(c_k-c_{k+1})g_k.
\]
The \(c_k\) count blocks of length at least k, so all \(g_k=0\).

Now for \(z=l^r\) choose an inner inverse modulo J by semisimplicity, and lift it to w in R. The generalized 1-eigenspace of \(zw\) has dimension \({\rm rk}(l_0^r)={\rm rk}(z)\) by passage to the graded and lies in the image of z, hence equals it. Its projector is a polynomial in \(zw\) with zero constant coefficient (use the two coprime powers of t and \(t-1\)). Thus z has an inner inverse in R. Keeping only its component shifting degree by \(-2r\) preserves this identity. On degree \(n+r\) it gives the inverse of \(L^r\).

To return to rational cycles choose a rational combination w of the same finite list of homogeneous rational correspondences, compressed to the appropriate parity, for which \(wL^r\) is invertible on \(H^{n-r}\). This is possible by the nonvanishing just proved and density for polynomials over the infinite subfield \(\mathbf Q\). The characteristic polynomial of \(wL^r\) on the whole parity space is rational by Newton identities, since all traces are rational up to the fixed parity sign by the correspondence trace formula. Remove the power of t dividing this polynomial. A rational polynomial inverse to t modulo the remaining factor gives an inverse for \(wL^r\) on \(H^{n-r}\), and composing it with w gives the required rational inverse correspondence. This proves Theorem 1 in the reverse directions.

In both theorems the forward implication follows from the classical product and smooth hyperplane properties of B and \(B\Rightarrow C\) (Kleiman). Alternatively the lowering operator on A is the scaled tensor sum, and on Y the nonmiddle projectors are induced using weak Lefschetz, restriction, Gysin and algebraic splittings of T on the corresponding degrees. The middle projector is obtained by subtraction.

## 3. The identified-pair locus of a small system

For the remaining proof take \(2\le h\le n\), with \(h=n\) in the unqualified statement. Let the system be spanned by general sections \(s_0,\ldots,s_h\) of M. Its base Z is smooth of dimension \(D-h-1\), and it defines \(f:A\setminus Z\to\mathbf P^h\). We need the open set
\[
 R=\{(u,v)\in(A\setminus Z)^2:u\ne v,\ f(u)=f(v)\}.
\]
Take N large enough that the embedding by M separates all subschemes of length at most four, for instance by uniform Serre vanishing on the corresponding projective Hilbert schemes. The following assertion is only about **cohomology**, with no algebraicity conclusion for the extending class.

**Lemma.** For a general system, R is smooth of dimension \(2D-h\) if nonempty. Every codimension \(D-h\) algebraic cycle class on R is the restriction of a class in \(H^{2(D-h)}(A^2)\).

**Proof.** On the blowup \(B={\rm Bl}_\Delta(A^2)\) each ordered pair determines a length-two subscheme, using the indicated tangent direction on the exceptional divisor. This is the standard ordered length-two family: locally with differences \(v_i-u_i=t a_i,\ a_j=1\), its equations for a third point z are \(z_i-u_i=a_i(z_j-u_j)\) and \((z_j-u_j)(z_j-u_j-t)=0\) in smooth coordinates. Equivalently use the pullback of the universal length-two subscheme under the canonical map to the Hilbert scheme. The spans of the embedded length-two subschemes give a projective-line bundle W on B with proper map
\[
 g:W\longrightarrow \mathbf P(H^0(A,M)^\vee)=\mathbf P^b.
\]
W is smooth of dimension \(w=2D+1\). The map is finite over the complement of A in the target: a point off A lies on at most one such geometric length-two span, up to ordering, by separation of length four. Indeed two spans can intersect only in the span of the scheme-theoretic intersection, since the union of length at most four spans the expected space. This also excludes a third point of A on a secant. Properness and quasi-finiteness give finiteness there.

Let \(K\subset\mathbf P^b\) be the codimension \(h+1\) linear space cut out by the sections. On the open of ordered distinct pairs, omitting the two endpoints in the line fibers, \(g^{-1}(K)\) away from the base pairs is isomorphic to R. The point of the secant lying in K is unique for proportional nonzero evaluations. On this open the differential of g has full rank: the affine tangent spaces to the embedded cone at the two nonzero vectors span a space of dimension \(2D+2\). To ensure this last assertion choose N additionally so that simultaneous first jets at two distinct points are separated, by the same length bound with \(2(D+1)\) in place of four. Differentiating the linear combination with both coefficients nonzero now proves the rank assertion in all characteristics. Bertini on that open gives smoothness and the dimension claimed.

Here is the cohomology extension argument, allowing the compact section \(W_K=g^{-1}(K)\) to be singular. Apply the decomposition theorem to \(Rg_*\mathbf Q_\ell[w]\) on \(\mathbf P^b\). Off A this shifted complex is perverse since the map there is finite. Choose a decomposition and retain the unshifted perverse summands whose support is not contained in A, denoting their sum by \(\mathcal P\). All other summands vanish off A. The decomposition theorem and generic linear-section facts used here hold geometrically in arbitrary characteristic by the pure-complex formalism of Beilinson–Bernstein–Deligne, or by spreading to a finite field for a generic system. The required linear-section statement is the following: if \(\iota:K\hookrightarrow\mathbf P^b\) is general of codimension \(s=h+1\), then
\[
 \iota^!\mathcal P=\iota^*\mathcal P[-2s](-s),\qquad
 H^a(\mathbf P^b,\mathcal P)\longrightarrow H^a(K,\iota^*\mathcal P)
       \text{ is an isomorphism for } a<-s .
\]
Indeed a general hyperplane is normally nonsingular for constructible complexes (equivalently use generic base change in the universal hyperplane and purity there), and shifted restriction by \([-1]\) preserves perversity. For a single cut the cohomology assertion follows by the exact triangle and Artin vanishing with compact supports on the affine complement. Iterate over a general flag. These statements may be applied simultaneously to the finitely many summands.

Take the closure on \(W_K\) of any of the cycles in the lemma. It has dimension D. Its Borel–Moore class lies in degree \(2D\) homology. Using \(W\) smooth, proper base change for extraordinary restriction identifies this group, up to twists, with
\[
 H^{w-2D}(K,\iota^! Rg_*\mathbf Q_\ell[w]).
\]
The \(\mathcal P\)-component therefore lies in \(H^{1-2s}(K,\iota^*\mathcal P)\), and \(1-2s<-s\). It lifts from the ambient perverse summand. Including the latter into the full direct image yields a class on W of degree \(w+1-2s=2(D-h)\). On the smooth open R this class restricts to the desired cycle class. Indeed there all discarded terms vanish and the ordinary restriction is identified with refined pullback on Borel–Moore classes by the purity isomorphism for the transversal cut. This argument does not require a cycle class in ordinary cohomology on the singular compactification.

By the projective bundle formula on W and the blowup formula on B, the restricting class comes from \(A^2\) up to powers of the relative hyperplane. The blowup contributions vanish off the diagonal. On the indicated open, projection of the secant line vector onto its first endpoint line is everywhere nonzero, identifying the tautological line with the pullback of \(M^{-1}\) from the first factor. Thus the hyperplane powers also come from \(A^2\). This proves the lemma.

## 4. Contributions of the extra strata

We now take the incidence I over \(\mathbf P^h\). Its dimension over the independent-pair open is \(2D+h-2\). The rank-one pair strata are the diagonal away from Z, R, and pairs with exactly one point in Z. The rank-zero stratum lies over \(Z^2\). The same dimension counts as before, using the lemma, give no component of the full dimension on these strata. On the independent-pair open the projective bundle formula gives the term \(UbV\) with b a rational algebraic correspondence over k. The remaining cycle has dimension \(D+h-1\).

On R the incidence is a projective bundle of relative dimension \(h-1\). Only the part pulled back from a cycle of codimension \(D-h\) on R can survive restriction to Y, since positive powers from the parameter vanish. Discarding pairs involving Z and the diagonal for the moment, the contribution in \(Y^2\) is pushforward from
\[
 R_Y=\{(u,v)\in(Y\setminus Z)^2:u\ne v,\ f(u)=f(v)\in\mathbf P^{h-1}\}.
\]
Here \(\mathbf P^{h-1}\) is the generic parameter hyperplane in the target of f. This locus has the expected codimension \(h-1\) on the indicated open of \(Y^2\) by the dimension of the incidence over R and generic restriction, or is empty. Its class there is the pullback of the diagonal in \((\mathbf P^{h-1})^2\). These statements hold scheme-theoretically by the rank-one equations and the refined intersection formula for a regular embedding in the expected codimension. Restriction of the pulled-back class from R uses ordinary pullback on cohomology, since the incidence over R is a projective bundle and generic restriction is flat. More explicitly one caps the operational class from smooth R with the incidence and restricts to the generic fiber. Its cycle class is the cap product with the restricted ordinary class, also when the identified-pair fiber is singular. Thus the lemma and the projection formula give, on this open, the restriction of an ambient class
\[
 \left(\sum_{q=0}^{h-1}T_1^q T_2^{h-1-q}\right)\psi,
 \qquad \psi\in H^{2(D-h)}(A^2),                                      \tag{3}
\]
where \(T_i\) here are the two copies of T on \(A^2\). Notice that we **do not** assert that \(\psi\) is algebraic.

It follows by the cohomology sequence with supports that on all of \(Y^2\)
\[
 \Pi=U b V+\sum_{q=0}^{h-1} U T^{h-1-q}\Psi T^q V
             +\lambda\,1_Y+\mathcal E,                                 \tag{4}
\]
where \(\Psi\) is the operator with kernel \(\psi\), and \(\mathcal E\) is supported on \(Z\times Y\) or \(Y\times Z\), or a sum of such classes. Indeed first pass to \((Y\setminus Z)^2\). Its remaining diagonal has codimension m and is connected, so only a scalar multiple of its class can occur. Subtract that multiple of the full diagonal. The result after subtracting all the terms already displayed restricts to zero on \((Y\setminus Z)^2\). By Künneth over a field the kernel of restriction to this product is the sum of tensors with a factor in the kernel of \(H^*(Y)\to H^*(Y\setminus Z)\). By purity that kernel consists of Gysin images from Z. This proves the asserted decomposition even when the two supports intersect in small codimension. A contribution supported on \(Z\times Y\) acts through restriction to Z, and one supported on \(Y\times Z\) has output in the Gysin image from Z.

On the variable middle group E, restriction to Z is zero. In fact the Gysin from \(H^m(Z)\) to A is injective by weak Lefschetz in the dual degree, since \(m>\dim Z\), and the composite on E is \(T^h V=0\). All Gysin output from Z in this middle degree is ambient, since \(m-2h<\dim Z\) and lower classes on Z extend from A by weak Lefschetz. The ambient middle image of U meets E trivially by \(VU=T\) and hard Lefschetz. Since \(\Pi\) is zero on E, we again get \(\lambda=0\).

On \(Ux'\) in degree \(D-2\) the restriction to Z is also zero: \(D-2>\dim Z\) and the Gysin to A gives \(T^{h+1}x'=0\) by (1). Output through Z in that degree is of the form \(U T^h v\) with v in degree \(D-2-2h\) on A, by weak Lefschetz. Thus \(P T^h v=0\) since \(D-2-2h<2(e+1)\). In the case \(h=n\) this output is zero even before projection.

Both projectors considered fix \(Ux'\). By (4), \(VU=T\) and injectivity of U in degree \(D-2\), applying P after returning to A gives
\[
 x'=P b T x'+\sum_{q=0}^{h-1}P T^{h-1-q}\Psi T^{q+1}x'.
\]
Terms with \(q\ge2\) vanish by (1). For \(q=0,1\), move P past the left power of T. It then acts on degree \(D-2-2(h-1-q)=2n-2h+2q\le 2e\), which is killed by P. Consequently \(x'=P b T x'\). The right side is rational algebraic over k under C on X by Section 1, even though the intermediate calculation used arbitrary cohomology. This proves B under hypotheses 3 or 4 of Theorem 2.

Finally C on Y gives C on X. For the projection \(a:Y\to X\) to the first factor, \(a^*\) is split by a rational multiple of \(a_*\) after multiplication by the \((n-1)\)-st power of the second polarization. Indeed the projection formula gives the positive scalar \(N\int_X L^n\). Composing with the relevant degree projector on Y therefore gives the degree projector on X after base extension. Such an equality with a constant class descends to k by spreading the witnessing cycle and specializing at a k-point of a nonempty smooth open, by smooth proper base change on the constant product. This proves Theorem 2.

## An unconditional one-projector version after at most one curve blowup

The single-projector part of Theorem 2 does not need the extra condition C on X if \(b_1(X)>0\). In general one can remove that condition after at most one blowup of X along a smooth curve, leaving the dimension and number of parameters unchanged. This assertion concerns the one degree \(D-2\), not an automatic extraction of that one degree from the even projector alone.

To see this, first observe that for **any** smooth such hypersurface in \(X^2\), the single degree projector \(\Pi\) gives the algebraicity of
\[
 V\Pi U=T\pi_{D-2}(A).
\]
If the hypersurface is geometric generic, descend this equality of constant classes to k as in Section 4. Suppose that a rational algebraic degree-minus-two operator w on X acts only from \(H^{j+2}\) to \(H^j\), with \(c=\operatorname{tr}(wL|_{H^j})\ne0\). Take the partial trace on the second factor after composing there with w. The \(L_1\) term contributes zero by the degree shift, while the other term gives
\[
 N(-1)^j c\,\pi_{D-2-j}(X).
\]
The scalar c is rational by the correspondence trace formula. For even \(j=0,2,\ldots,D-2\), one can take w from the string generated by 1. If \(b_1>0\), the \(H^1\)-strings give such w for every odd \(j=1,3,\ldots,D-3\). Explicitly with \(i=0\) or 1, \(r=n-i\), \(j=i+2s,\ 0\le s<r\), take \(w=L^s w_i L^{r-s-1}\) with the endpoint inverse of Section 1. Its trace after L is \(b_i>0\). Transposition supplies the remaining top degrees. This proves C on X.

Suppose now \(b_1=0\). In dimensions two and three, the even projectors just recovered and transposition or subtraction already suffice. For \(n\ge4\), let \(X'={\rm Bl}_C X\) for a smooth connected curve C of positive genus, available by cutting with sufficiently high very ample divisors and adjunction. Take the small-system test on \(X'^2\). Denote the ample operator on \(X'\) here by L, and the exceptional contribution \(H^1(C)\to H^3(X')\) by u, given by pullback to the exceptional divisor and Gysin. Include the algebraic first projector of C in u. The transpose satisfies
\[
 {}^tu\,L^{n-3}u=-a^{n-3}\,1_{H^1(C)},
\]
with \(a>0\) the degree of L on an exceptional fiber line. Indeed the exceptional normal class is minus the hyperplane and the fiber is \(\mathbf P^{n-2}\), so fiber integration gives this scalar. Hence \(w_3=-a^{3-n}u\,{}^tu\) acts only from \(H^{2n-3}(X')\) to \(H^3(X')\). The same formula \(w=L^s w_3 L^{n-4-s}\), \(0\le s<n-3\), gives trace \(b_1(C)\) after L by cyclicity. This supplies \(j=3,5,\ldots,2n-5\). Transposition gives the remaining degree \(2n-3\), since the odd degree-one and penultimate groups are zero. We obtain C on \(X'\).

Finally \(B(X')\iff B(X)\). For clarity the blowup decomposition is algebraic in both directions and identifies the extra graded piece with \(H^*(C)\otimes H^*(\mathbf P^{n-3})\) shifted up by two. On the whole direct sum take the block operator given by the ample class on X and the usual tensor-sum raising on the extra piece, centered at n. It is algebraic and satisfies hard Lefschetz. Given either B, all degree projectors on the blowup are algebraic, using the decomposition in the forward direction. Changing between this block raising and any ample raising preserves algebraicity of the complementary inverses: on each degree normalize the new power by the known inverse of the old one and use Cayley–Hamilton, with rational characteristic polynomial from the degree projector and the correspondence trace formula. The extra piece already has B. Compressing the block inverse to X proves the converse. Thus for every X there is an explicit choice of X or one curve blowup of the same dimension for which B(X) is equivalent to algebraicity of just the single projector on the geometric generic section of a general n-dimensional system.

## 5. A closed-fiber formulation

Suppose X descends to a finite field and put \(k=\overline{\mathbf F}_p\). Fix one general n-dimensional system as in Theorem 2 defined over k. In its nonempty smooth locus the projector onto degree \(D-2\) is algebraic on each individual closed fiber by Katz–Messing. The additional requirement equivalent to B is the following uniformity property.

There is a **finite** list of Hilbert polynomials, relative to a fixed projective embedding of the family of squares, such that on a Zariski dense set of closed parameters the projector is a rational linear combination of the classes of m-dimensional subschemes with polynomials on this list. **No** bound on denominators or number of summands is needed.

Indeed an algebraic generic class spreads after finite extension, taking closures over an open and using generic flatness. Its degree-projector property holds throughout a possibly smaller open by lisse cohomology and compatibility of cycle classes. For the converse we work with all classes in each finite-type family at once. This avoids assuming that rational independence in an etale vector space is bounded by the dimension over the coefficient field.

Form the disjoint union of relative Hilbert schemes for the list. Stratify the smooth-parameter base into finitely many locally closed sets such that, after a finite surjective base change over each sufficiently small open, the geometric fibers of the parameter scheme are covered by a fixed finite number of families with geometrically connected fibers and sections. Only the open containing the generic point is needed. To see this directly, take the finitely many reduced irreducible components of the geometric generic fiber, descend them and a point of each to a common finite extension, and close them over the normalization in that extension. Shrink so that the closures have geometrically irreducible fibers, cover the whole underlying space and the points give sections. These are ordinary generic constructibility and properness statements, including inseparable extensions. The base may be taken smooth after shrinking since k is perfect.

In each connected Hilbert fiber the universal flat family gives one cohomology class, by algebraic equivalence of its cycles. Thus the finitely many sections supply **all** possibilities, up to rational linear combination. Their classes are sections of the appropriate lisse higher direct image on the smooth open of the new base, as is the degree projector by Künneth and duality. A rational combination giving equality at any one point of the dense set in this open therefore gives equality at the geometric generic point, proving the claimed equivalence. Merely having algebraic projectors on the closed fibers without any such uniformity is insufficient for this argument.

### Limits

The identified-pair calculation establishes a reduction, not algebraicity of the required projector on a geometric generic fiber. It leaves B open in general, and does not imply the Hodge standard sign or numerical equals homological.
