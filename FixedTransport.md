# Fixed-part transport and absolute Lefschetz inverses over a curve

*Proposed proofs. Arbitrary characteristic and rational algebraic correspondences.*

## Abstract

For a projective fibration over a curve we construct an algebraic approximation to a Lefschetz inverse with kernel exactly the dual of the primitive fixed part of a smooth fiber. In cohomological degree two there is no assumption on the fibers other than geometric generic smoothness and connectedness. In degree three we need the degree-two inverse on the geometric generic fiber. No assumptions on the singular fibers or lower inverses on the total space are needed in these degrees.

An absolute inverse exists precisely when a specified pairing tensor on two independently moving fibers is algebraic. There is also a criterion with one fixed fiber. In particular we obtain the inverse in degree two if the invariant second cohomology is spanned by divisors, and in degree three under a curve generation condition on the invariants and the indicated fiber hypothesis. For a threefold we isolate the possible radical of curve correspondences in the parabolic cohomology of the transcendental second cohomology of the fibers.

## 1. Statement

Let \(f:X^n\to B\) be a surjective morphism of smooth connected projective varieties over an algebraically closed field k of arbitrary characteristic. The base B is a curve. Assume the geometric generic fiber F is smooth and connected. Fix a very ample class L on X and write l for its restriction. Use geometric étale cohomology over \(\mathbf Q_\ell\) for an invertible prime, and omit twists unless needed for clarity. The property \(B_i(X,L)\) means that the inverse to the cup product
\[
                 L^{n-i}:H^i(X)\longrightarrow H^{2n-i}(X)
\]
is induced by a rational algebraic cycle of codimension i on \(X^2\). No action in other degrees is prescribed.

Choose a dense smooth open of the fibration \(j:U\hookrightarrow B\) and put
\[
 \mathcal R^a=R^a f_{U*}\mathbf Q_\ell,\qquad I_a=H^0(U,\mathcal R^a).
\]
We view these spaces inside the cohomology of any smooth geometric fiber by evaluation. They are canonically identified between different fibers. For \(2\le i<n\) write \(d=n-i\) and put
\[
       P=I_i\cap\ker(l^d:H^i(F)\to H^{2n-i}(F)),\qquad
       Q_P(x,y)=\int_F x\,l^{d-1}y .                                   \tag{1}
\]
This is the **primitive fixed part**. We have \(I_i=l I_{i-2}\oplus P\). Its form \(Q_P\) is nondegenerate. Indeed the primitive decomposition of the smooth fiber is monodromy invariant, and a monodromy invariant perfect pairing on a semisimple local system is perfect on its invariants. Use geometric semisimplicity from the decomposition theorem. The inverse tensor of (1) is understood as a map from the dual to P, with the usual graded Künneth convention. Any overall convention for the sign of the alternating identification gives the same test for algebraicity.

**Theorem 1.** Assume one of the following.

* \(i=2\).
* \(i=3\) and \(B_2(F,l)\) holds.
* \(2\le i<n\), all inverses \(B_j(F,l)\) with \(j<i\) hold, and there is no point-supported summand of \({}^pH^{-d}(Rf_*\mathbf Q_\ell[n])\). The last condition is automatic for a smooth fibration.

There is a rational symmetric algebraic correspondence
\[
                       b_0:H^{2n-i}(X)\longrightarrow H^i(X)
\]
with kernel precisely \(r^*P^\vee\) and image its annihilator. Here r is the surjection \(H^i(X)\to I_i\) by restriction, \(r^*\) denotes its linear dual under Poincaré duality, and \(P^\vee\subset I_i^\vee\) is taken to annihilate \(l I_{i-2}\). In particular the rank missed is exactly \(\dim P\).

The following are equivalent.

1. \(B_i(X,L)\) holds.
2. The inverse pairing tensor of (1) is algebraic on the product \(F_s\times F_t\) of the fibers over the geometric generic point of \(B\times B\), where the two parameters vary independently.
3. There is a rational algebraic codimension-i cycle on this product whose component in \(P_s\otimes P_t\) is nondegenerate. Project by Künneth degree and the orthogonal projections on the fixed primitive pieces. Contributions in all other components are allowed.
4. For one smooth fiber \(F_o\) over k, the inverse tensor from the fixed part of \(F_o\) to that of the geometric generic F is algebraic on \(F_o\times F\).

When these hold, the same inverse tensor is algebraic between any two smooth geometric fibers, after common base extension. The two-parameter and one-fixed-fiber statements concern an actual specified tensor, with **no** assumption of algebraicity of the full invariant projector of a fiber.

**Corollary 2.** In the situations \(i=2,3\), \(B_i(X,L)\) holds if the following generation condition is met on the geometric generic fiber:

* for \(i=2\), the invariant part \(I_2\) is contained in the span of divisor classes,
* for \(i=3\), the invariant part \(I_3\) is contained in the span of the images of \(H^1\) of curves by codimension-two correspondences.

For degree three the hypothesis \(B_2(F,l)\) of Theorem 1 remains in force. These conditions are only on the invariant parts. No assumption on the absence of variable transcendental cohomology in the indicated degree is necessary.

In Section 7 we prove a further result on all threefolds over curves, without a hypothesis on \(B_2\). It gives in particular homological vanishing of numerically zero mixed curve families whose images are supported over finitely many points of B.

## 2. The three filtration steps

We give some details including the point supports. Write
\[
   H=H^i(X),\quad H'=H^{2n-i}(X)=H^\vee,\qquad
   \Omega:H\to H',\quad x\mapsto L^d x .
\]
The perverse filtration has the form
\[
 \begin{array}{ll}
 0\subset V\subset M\subset H,& M=\ker r,\quad H/M=I_i,\\
 0\subset V'\subset M'\subset H',& V'=\operatorname{ann}(M),\quad
                                      M'=\operatorname{ann}(V).
 \end{array}                                                          \tag{2}
\]
Here \(V\) is the Gysin image from \(H^{i-2}\) of a smooth fiber. In particular \(V\) identifies with the dual of \(I_{2n-i}\), or using fiber duality and semisimplicity with \(I_{i-2}\) up to twist. The corresponding statement holds in degree \(2n-i\). The middle piece is
\[
     M/V = H^1(B,j_*\mathcal R^{i-1})\oplus D_-,
           \qquad M'/V'=H^1(B,j_*\mathcal R^{2n-i-1})\oplus D_+,         \tag{3}
\]
where \(D_\pm\) are the spaces of the point-supported summands in perverse degrees \(\pm d\). The signs indicate the two different degrees, with the two copies identified in the middle-degree variant \(d=0\).

To check (2)–(3), take \(K=Rf_*\mathbf Q_\ell[n]\). The full-support summands of \({}^p H^a K\) are \(j_{!*}\mathcal R^{n-1+a}[1]\), and the other summands are skyscraper sheaves at points. For the ordinary cohomological degree i, the three possible base degrees \(2,1,0\) correspond to perverse indices \(-d-1,-d,-d+1\), respectively. The outer two terms are the group of coinvariants in the lower fiber degree, with twist, and the group of invariants in the upper one. Restriction to a smooth fiber realizes the quotient to the latter, by the edge map and decomposition. Duality gives the Gysin statement and identifies the two flags as mutual annihilators. In the middle step the two distinct supports are mutually orthogonal for the duality between the graded pieces. These descriptions use no splitting on X by algebraic cycles.

The operator \(\Omega\) preserves the two flags and induces an isomorphism on the middle pieces, separately on the two summands in (3). This is relative hard Lefschetz. On V its image inside \(V'=I_i^\vee\) is precisely
\[
                      \Omega(V)=\operatorname{ann}_{I_i^\vee}(P).      \tag{4}
\]
Indeed for \(v\) obtained by Gysin from y the form on H evaluates as
\(\int_X v L^d x=\int_F y l^d r(x)\).
The kernel of \(l^d\) on \(I_i\) is P. Thus \(V\) is the radical of the form on M induced by \(\Omega\), by the middle isomorphism. In particular \(\Omega^{-1}\) gives a nondegenerate pairing on
\[
                             K_P=r^* P^\vee\subset V'.                  \tag{5}
\]
For the latter assertion, the radical of the inverse form on \(V'=\operatorname{ann}(M)\) is \(\Omega(V)\). Indeed an element \(\xi\in V'\) is orthogonal to \(V'\) just when \(\Omega^{-1}\xi\in M\), then in \(M\cap M^\perp=V\). Equations (4)–(5) give the direct complement. This argument works for alternating forms as well.

### 2.1. The supported image

Let \(B\setminus U\) contain the bad values and at least one additional smooth value. For its reduced inverse image take smooth projective alterations \(S_\nu\) of all irreducible components, writing \(k_\nu:S_\nu\to X\) for the resulting maps. Put
\[
   A=\bigoplus_\nu H^{i-2}(S_\nu),\qquad
            O=\sum_\nu (k_\nu)_*:A\longrightarrow H .
\]
Then
\[
                    \operatorname{im} O\subset M,\quad
     \operatorname{im} O\supset V,\quad
                    (\operatorname{im}O)/V=D_- .                        \tag{6}
\]
Indeed the image of cohomology supported on these fibers is the span of the indicated Gysin images. To recall the argument, use the dual restriction to the reduced inverse image and then to the union of its alterations. In degree t the kernel of the second restriction has weights at most \(t-1\) by proper cohomological descent: the positive simplicial degree a terms use degree \(t-a\) cohomology of proper schemes. It therefore meets the image of the pure cohomology from X trivially. Duality on X and its open complement gives the Gysin assertion. This weight argument over finite fields applies over arbitrary algebraically closed fields by spreading the diagram, with constructibility and base change on a common dense open for the ranks of the relevant maps. Alternatively this is the usual proof of the coniveau-one description by smooth sources.

Now take U affine, as above. In the restriction to the inverse image of U the middle full-support term injects by
\(H^1(B,j_*\mathcal R^{i-1})\hookrightarrow H^1(U,\mathcal R^{i-1})\),
the low-degree Leray edge sequence for j. The lower step V vanishes there and so do the point terms. This follows directly by restricting a decomposition of K and noting that U has cohomological dimension one. It proves (6), including the case of reducible fibers. Sections 2 and 2.1 also apply when \(i=n\), with \(\Omega=1\) for the middle statement and the same filtration formulas.

## 3. A relative inverse and the correction at points

Use the hypotheses of Theorem 1. There are symmetric algebraic correspondences \(g_j\) on F supported just from degree \(2(n-1)-j\) to degree j giving the inverses of \(l^{n-1-j}\), for \(j<i\). In degrees zero and one this uses only the classical degree and Picard constructions. In general, to see the purity of the operators, remove in order the strings already split in lower degrees. On the remaining piece the required shift has just the two extreme degrees as possible source and target. Compression by the remaining symmetric projector therefore gives the pure primitive inverse. For a primitive inverse u of length exponent a, \(\sum_{k=0}^a l^k u l^{a-k}\) is the algebraic projector onto the whole string. Its matrix units give all the intermediate inverse arrows as well. This proves the assertion by induction. Restore the known strings when forming the full degree inverse. Transposes agree on the indicated pairs by duality and one can symmetrize the cycles. The same construction gives an algebraic symmetric projector \(Q_F\) removing every string starting below i.

Consider the correspondence on F
\[
                      b_F=g_{i-1}+l g_{i-2}+g_{i-2}l .                  \tag{7}
\]
It has codimension \(i-1\) and shift \(-2d\). At the geometric generic point it can be descended to the function field by normalized trace. Indeed the cohomological operations specified above are canonical for l, hence their actions are invariant. Purely inseparable degrees are counted with multiplicity. Extend by closure to the relative square \(X\times_B X\), and symmetrize. As a cycle on \(X^2\) it has codimension i and gives a map \(b_{\rm rel}:H'\to H\).

We recall why this procedure controls the full-support terms even for singular fibers. Cycles on \(X\times_B X\) of dimension \(2n-i\) give morphisms \(K\to K[-2d](-d)\) by proper base change, adjunction and the Borel–Moore cycle class. More precisely the relevant Hom is \(\operatorname{Hom}(\mathbf Q_\ell,p_2^!\mathbf Q_{\ell,X}[-2d](-d))\) on the fiber product for the second projection \(p_2\). Smoothness of X identifies this with the indicated twisted Borel–Moore group. This construction gives the usual action on total cohomology. It preserves the filtration with the perverse shift shown, and on the full-support graded sheaves acts by middle extension of (7) on a possibly smaller smooth open. There are no maps between simple constituents with different strict supports.

Consequently \(b_{\rm rel}\) has the following maps on the flags.
* On \(V'=I_i^\vee\to V\), the map is surjective with kernel \(K_P\). Under fiber duality it is \(g_{i-2}l\) on \(H^{2n-i-2}(F)\), which inverts \(l^d\) on the image of \(H^{i-2}(F)\) and kills \(l^{d-1}P^i(F)\), where \(P^i(F)\) denotes the whole primitive part. Take coinvariants, canonically isomorphic to invariants by geometric semisimplicity.
* On \(H'/M'\to H/M\) the map is injective with image \(lI_{i-2}\), by transposition or the formula \(l g_{i-2}\).
* On the full-support part of (3) it is the inverse of the middle map of \(\Omega\). There is also some map \(D_+\to D_-\). We have not controlled it.

### 3.1. Repairing the middle point terms

If the point terms are absent put \(b_0=b_{\rm rel}\). Otherwise \(i=2\) or 3 by assumption. With O as in (6) take
\[
                  G={}^tO\,\Omega O:A\longrightarrow A^\vee .
\]
There is a rational algebraic inner inverse \(c:A^\vee\to A\), with
\(GcG=G\) in actual cohomology. Indeed these are maps on copies of degree zero or degree one and their Poincaré duals. Use degree projectors in the first case. In the second, identify the duals using the classical Picard inverse and use the isogeny category of abelian varieties. Morphisms of these algebraic first cohomology summands are induced by homomorphisms up to isogeny: the Picard and Albanese constructions give the two directions and Poincaré divisors realize the maps. Poincaré complete reducibility gives the inner inverse. Taking an average with its geometric transpose gives a symmetric c since G is symmetric for geometric transpose. All these operations can be supported on the indicated degrees.

Put \(b_{\rm pt}=O c\,{}^tO\). This is a rational correspondence of the required shift. It has image in M and kills \(V'\). On the graded middle, \(b_{\rm pt}\Omega\) is the identity on \(D_-\) and zero on the other summand. Indeed \(Od\) represents an arbitrary point component by (6), and
\[
                    G(cG-1)d=0 .
\]
Thus \(O(cG-1)d\) is orthogonal to \(\operatorname{im}O\) under \(\Omega\). As the form on the point term is nondegenerate, this difference is in V. The assertion on the full-support term follows by orthogonality. Adding a general rational multiple of \(b_{\rm pt}\) to \(b_{\rm rel}\) therefore gives a symmetric \(b_0\) with an isomorphism on the entire middle graded piece. In fact on the point block the determinant as a polynomial in the multiplier has nonsingular leading coefficient.

On the outer pieces the two maps have not changed. It follows by the flags that \(\ker b_0=K_P\): an element killed must first lie in \(M'\) by the top injection, then in \(V'\) by the middle isomorphism, where the kernel is known exactly. Transpose symmetry identifies the image with its annihilator. This proves the approximation assertion.

### 3.2. A rationality observation

For any degree-preserving rational correspondence on a smooth projective variety, its characteristic polynomial on each fixed cohomological degree has rational coefficients in the étale theory being used here. In characteristic zero one may use Betti comparison after descent to a finitely generated field. In positive characteristic spread the variety and cycle over a finite-type base over a finite field, shrinking for smooth properness and compatibility of the cycle. Each degree gives a map of lisse sheaves of constant characteristic polynomial. At a closed point the degree projectors are algebraic by the Frobenius polynomial construction and the disjoint weights. Thus all power traces in that degree are rational by the correspondence trace formula, giving the claim. This observation does not assert that numerical equivalence of a cycle is preserved at arbitrary closed points.

## 4. Detecting the remaining block

For a codimension-i correspondence b on \(X^2\), the tensor on \(I_i\otimes I_i\) given by restricting to two fibers and taking degree \((i,i)\) is the tensor of its map \(H'\to H\) after applying r in both slots. It is the same tensor for all pairs of smooth fibers using the canonical identifications. Indeed both factors come by restriction from X. The projection onto \(P\otimes P\) is nondegenerate exactly when
\[
              K_P\ \xrightarrow{\ b\ }\ H
                          \longrightarrow H/\operatorname{ann}(K_P)   \tag{8}
\]
is an isomorphism. The duality here is between \(H'\) and H. In particular for an actual inverse to \(\Omega\), (5) proves nondegeneracy.

Suppose a cycle in item 3 of Theorem 1 is given geometrically. Normalize its trace to \(k(B\times B)\). Its projected tensor is unchanged, since the two P spaces are fixed and the projections onto them are monodromy equivariant. Close the cycle in \(X^2\). Its codimension remains i because the parameters are independent. This gives b with (8). If the block has size zero take b zero.

Consider \(b_0+t b\). Write the source as a complement followed by \(K_P\) and the target as \(\operatorname{ann}(K_P)\) followed by a complement. The coefficient of \(t^{\dim K_P}\) in the determinant is the product of the nonsingular first block of \(b_0\) and the determinant of (8). Therefore some rational t yields an isomorphism. The endomorphism \((b_0+t b)\Omega\) on H has rational characteristic polynomial by Section 3.2. Its polynomial inverse followed by \(b_0+t b\) induces the inverse to \(\Omega\). This proves \(3\Rightarrow1\).

Conversely suppose item 1 holds. Use its inverse b. Multiply the restricted cycle on both factors by the projectors \(Q_F\) from Section 3. These projectors exist on every smooth fiber: the given generic lower inverses specialize there by taking the closure over a finite cover of the base and the usual specialization of cycles in a smooth proper family. One may also use the invariant normalized trace and specialize along the original smooth curve. Their cohomological actions are specified by the polarization, hence unchanged by this procedure. After base change the same assertion holds for all smooth geometric fibers.

On a class of codimension i the two projectors leave only degree \((i,i)\), primitive on both sides. Indeed smaller degrees have been removed, and the total degree is \(2i\). The original degree-\((i,i)\) restrictions already have both slots in the fixed parts. Thus the resulting algebraic tensor \(b_{st}\) is supported precisely in \(P_s\otimes P_t\) and nondegenerate there. This reasoning does **not** require an algebraic projector onto degree i on F when \(i<n-1\).

To correct it to the canonical tensor, use \(b_{tt}\) on the target fiber and compose with \(l^{d-1}\) in the source of this operator. The resulting endomorphism of \(H^i(F_t)\) is invertible on P and zero on its orthogonal complement. It has rational characteristic polynomial. Invert it on P by a rational polynomial, taken zero on the complementary zero block. Compose this correction on the target with \(b_{st}\). In the canonical identifications the same restricted matrix b was used for both, so the result is the inverse tensor of (1). This proves items 2 and 4 and the assertion for all pairs.

Item 2 implies 3 directly. Finally in item 4 use two copies of the stated algebraic tensor with independent generic target parameters. Contract their fixed-fiber slots by cup product against \(l_o^{d-1}\) on that fiber. This is an algebraic operation and yields the required inverse tensor up to the harmless transpose sign. Thus \(4\Rightarrow2\), finishing Theorem 1.

## 5. Generating the fixed part

We prove Corollary 2. In degree two the fixed divisor span on F comes by restriction of divisors on X. Indeed take the finite monodromy orbit of each geometric generic class, using a field of definition of the divisor, average its translates and take the closure of the trace on X. Averaging is onto the invariant span. Project to the primitive summand by removing the polarization. Choose a rational basis in this span over the cohomology coefficient field, using the nondegenerate intersection matrix. Exterior products and the inverse Gram matrix give the tensor of Theorem 1.

In degree three we give the details of a related lifting argument. We need finitely many correspondences from **constant** smooth projective curves to X whose restrictions cover \(I_3\) in cohomology. Start with a finite sum of the given curve generators on the geometric generic fiber covering \(I_3\), including all their conjugates. Over a finite extension of \(k(B)\) spread each source curve and the relative cycle on an open in the normalization of B. One obtains smooth projective curve families there. Compactify them over B and resolve the resulting surfaces, keeping the smooth families over a smaller open. Write T for such a smooth projective surface. The relative codimension-two cycle over the cover maps by pushforward and closure to an absolute codimension-three cycle on \(T\times X\) supported over B. It sends \(H^1(T)\) to \(H^3(X)\).

Here is why their restrictions contain the required invariant space. Over the smooth open the direct images of the curve local systems under the finite covers are semisimple and the maps from them to \(\mathcal R^3\) are the sums of the conjugate maps with inseparable multiplicity. One can check this after separating the generically étale and universally homeomorphic parts of the covers. Pullback is an isomorphism in the latter case with pushforward its inverse times the degree. Semisimplicity follows also from the decomposition theorem on the compactified surfaces. The combined image contains the constants \(I_3\), so invariants of the source surject onto these constants. Those invariants are restrictions of \(H^1(T)\) by the invariant cycle theorem for the compactifications, as in Section 2. The asserted compatibility with the absolute maps follows by restriction of the relative correspondences, or by the outer edge of the same perverse filtration. Finally \(H^1(T)\) is obtained by algebraic correspondences from a smooth projective curve by the classical Picard construction. This proves the required generation on X.

Let Z denote the combined family from the disjoint union C of these constant curves, and \(Z_s\) the induced map \(H^1(C)\to P_s\) on a fiber after projecting to the primitive degree by the available lower projectors. On the source use the degree-one projector of each curve. All these maps are identical under the fixed-part identifications and surjective. The alternating form
\[
                         G={}^t Z_s\, l_s^{d-1} Z_s
\]
on \(H^1(C)\) has kernel precisely \(\ker Z_s\), since (1) is nondegenerate on P. Choose a rational algebraic inner inverse c for G in degree one as in Section 3.1, using one fixed smooth fiber to make the choice. Then \(Z_t c\,{}^t Z_s\) is the inverse tensor on the indicated subspaces. Indeed \(G c G=G\) and surjectivity give the inverse identities by testing against the generating vectors. This proves the corollary, without any positivity conjecture for the threefold or the total space.

## 6. What the transport test requires

Theorem 1 separates the middle contribution of a relative inverse from the independent-parameter correspondence needed for an absolute inverse. For example in degree two on a threefold over a curve, the relative operator uses only degree and the Picard inverse of a surface. If the only fixed line is the polarization there is no remaining test. In general \(H^2(F)\) may have a fixed transcendental summand. The theorem then needs a pairing tensor on **different** fibers. A relative diagonal has the wrong codimension on \(X^2\) for that purpose.

In higher degree the point-term hypothesis can also be replaced by the existence of the actual algebraic inner inverse to \(G={}^tO\Omega O\) in Section 3.1. No requirement beyond (7) is then imposed on the variable full-support part. In particular numerical semisimplicity on the higher-degree auxiliary groups alone would not justify that replacement. The proof in low degree is unconditional at this step.

## 7. The residual space for curve correspondences on a threefold

Now let \(n=3\) and use \(H=H^3(X)\) with its ordinary alternating pairing, regardless of the algebraicity of \(\pi_3(X)\). Define
\[
 N=\sum_{\Gamma,C}\operatorname{im}
             (\Gamma_*:H^1(C)\longrightarrow H^3(X)),\qquad
 R=N\cap N^\perp ,
\]
where C ranges over smooth projective curves and \(\Gamma\in\mathrm{CH}^2(C\times X)_{\mathbf Q}\). Write \(\mathcal A\subset\mathcal R^2\) for the geometric generic divisor span and \(\mathcal T=\mathcal A^\perp\) for the orthogonal complement under the surface cup product. The span \(\mathcal A\) is stable under monodromy, has finite monodromy and is nondegenerate by the divisor theorem on surfaces. We suppress twists as before.

**Theorem 3.** There is a canonical injection
\[
                            R\lhook\joinrel\longrightarrow
                              H^1(B,j_*\mathcal T).                     \tag{9}
\]
More precisely there is a nondegenerate subspace \(N_0\subset N\) with an algebraic orthogonal projector on \(H^3(X)\) through curves, such that \(N_0^\perp\) maps isomorphically to the right side of (9) by the middle filtration quotient followed by projection. The projector can be supported in degree three. No algebraic projector on the whole third cohomology is required.

Consequently a numerically zero rational codimension-two correspondence on \(C\times X\), projected to degree one on C, has zero cohomology class if its mixed image on X is supported on finitely many fibers. More generally such a class vanishes if its projected image on the right side of (9) is zero. If that group is zero, the comparison holds for the mixed block of **every** curve. To include the remaining two Künneth blocks in \(D^2(C\times X)\) one needs just the one-cycle comparison on X, since divisors already satisfy numerical versus homological comparison.

**Proof.** Use (2)–(3) in degree three with \(d=0\). In this case
\[
     V=M^\perp,\qquad H/M=I_3=lI_1,\qquad
     M/V = D_0\oplus H^1(B,j_*\mathcal A)\oplus H^1(B,j_*\mathcal T).
                                                                         \tag{10}
\]
The three summands are pairwise orthogonal and nondegenerate, by duality for strict supports and duality of the two middle extensions with their separate coefficient pairings. The last two summands use the ordinary decomposition on the generic surface. All of \(\operatorname{im}O\) is in N by (6) and the Picard construction on the smooth surface alterations. It contains V and covers \(D_0\).

The summand \(H^1(B,j_*\mathcal A)\) is covered modulo V by classes in N inside M. Indeed spread a finite set of divisors on a finite cover of the generic fiber, meaning divisors on F defined over a finite extension of the parameter field. Their closures over the normalizations \(B'\) give correspondences from smooth projective curves \(B'\) to X supported over B. The maps from the finite direct images of the constant sheaves on the covers onto \(\mathcal A\) split geometrically by semisimplicity. Taking middle extensions and hypercohomology gives the claimed surjection from the sum of \(H^1(B')\). Their images in (10) are in the indicated full-support block. Indeed the correspondence preserves base degree and there is no map from a full-support simple constituent to a skyscraper sheaf. The descent multiplicity in the inseparable case is handled as in Section 5.

Together these images and \(\operatorname{im} O\) form precisely the preimage in M of the first two summands of (10). Its radical is V. Choose an algebraic complement in \(H^1(X)\) to the pullback of \(H^1(B)\), by the Picard variety and complete reducibility. Denote it by A. Restriction identifies A with \(I_1\) by invariant cycles and the low-degree filtration, or the degree-one Leray edge sequence. To see the kernel assertion, the kernel on the smooth open is pulled back from the open base. Its contribution to the cohomology of the compact X is the intermediate extension of the degree-zero local system, and the restriction to that open is injective on \(H^1(X)\) by purity. Thus no point term occurs in this degree. Equivalently the Albanese of X modulo the subvariety generated by the smooth fibers is the Albanese of B, by the connected-fiber factorization.

Adjoin \(L A\) to the preimage just described in M. These new classes map isomorphically to \(I_3\) and pair perfectly with V by the restriction–Gysin formula. Hence their sum \(N_0\) with that preimage is nondegenerate: a radical vector first pairs against V, forcing its \(L A\) component to vanish, then against the two nondegenerate summands modulo V, and finally against \(L A\). All the spaces used are generated by correspondences from curves. In particular for a surjection \(u:\bigoplus H^1(C_i)\to N_0\) given by these correspondences the map \(u c\,{}^tu\) is an orthogonal projector, with c an algebraic inner inverse of \({}^tu\,u\) on the curves. It is the identity on \(N_0\) and zero on its orthogonal complement. Use degree-one projectors on the curves to make it zero outside degree three on X.

Now \(N_0^\perp\subset M\) has zero projection to the first two summands of (10). Its intersection with V is zero by the perfect pairing with \(L A\). Dimensions or the same perfect pairing give the asserted isomorphism with the third summand. Since \(N_0\subset N\), (9) follows. The injection on R uses only the filtration map and the canonical decomposition in (10), so it is independent of the choices of lifts.

If \(\Gamma\) is numerically zero, every composite \({}^t\Gamma'\Gamma\) with another curve family is a numerically zero divisor on a product of curves, and hence zero in cohomology. Therefore \(\Gamma_*H^1(C)\subset R\). A class supported over finitely many fibers maps to zero on the right of (9), by (6) after removing those values. The mixed Künneth class is determined by its action on \(H^1(C)\). This proves the consequences. The pure endpoint components come from \(H^4(X)\) and \(H^2(X)\), respectively, and the claim about their comparison follows by the algebraic curve projectors.

### 7.1. Equivalence and a finite-field test

Conversely comparison on the mixed block for all curves implies \(R=0\). Choose a finite sum of curve families giving \(u:\bigoplus H^1(C_i)\twoheadrightarrow N\). The kernel of \({}^tu u\) is cut out by an algebraic projector e on the curves, using an inner inverse as above. Then \(u e\) has image exactly R. With the degree-one projectors inserted it is numerically zero, because testing against a codimension-two cycle is testing the pairing with another mixed family and all such images are in N. Thus the stated comparison forces \(u e=0\) in cohomology.

Here is one sufficient condition on the residual group that does not require it to vanish. Suppose k is the algebraic closure of a finite field and take a finite field of definition for f and L. Equip \(W=H^1(B,j_*\mathcal T)\) with its alternating pairing of weight three, and use geometric Frobenius for a field of size q. If the characteristic polynomial on W is square-free over \(\mathbf Q_\ell\) and each irreducible factor has its roots stable under \(\lambda\mapsto q^3/\lambda\), then the mixed comparison holds for all curves. Indeed the entire radical R is stable under that Frobenius, because the defining span uses all geometric curve families. Its image in W is totally isotropic by (10), with the residual pairing induced by the original cup product. But each irreducible block of W is nondegenerate, since it is orthogonal to the other blocks and W is nondegenerate. Square-freeness makes every invariant subspace a sum of such blocks. Hence the image is zero. This test is for the specified coefficient prime. It does not infer independence of ranks of arbitrary correspondences across primes.

## 8. Scope and references

The construction gives an equivalence, and cases of actual Lefschetz inverses under fixed-part generation. It does not produce the transport tensor on arbitrary fibrations, nor exclude a nonzero radical inside the last summand of (10). In particular the last summand can carry nontrivial curve cohomology.

For the classical Lefschetz inverses and their relation to Künneth projectors see S. Kleiman, *The standard conjectures* (1994). The fibration context includes S. G. Tankeev, *On the standard conjecture of Lefschetz type for complex projective threefolds* and its sequel. For relative Lefschetz correspondences and the issue of strict supports see G. Ancona, M. Cavicchi, R. Laterveer and G. Saccà, *Relative and absolute Lefschetz standard conjectures for some Lagrangian fibrations*, arXiv:2304.00978, in particular Section 4. Compare also M. de Cataldo and L. Migliorini, *The projectors of the decomposition theorem are motivic* (2015). Here the central lifting uses one filtered map over a curve and a correction on point supports, and the absolute test is on the product of two independently moving fibers.

We use the decomposition theorem, geometric semisimplicity, relative hard Lefschetz and duality from Beilinson, Bernstein and Deligne, *Faisceaux pervers* (1982), with the usual spreading to arbitrary algebraically closed fields, Deligne, *La conjecture de Weil II* (1980), proper cohomological descent, de Jong's theorem on smooth alterations, and the classical Picard, Albanese and isogeny theories of smooth projective varieties and abelian varieties. The surface compactifications in Section 5 can use resolution of singularities of surfaces. No divisorial Tate theorem or conjectural Hodge standard positivity is used.
