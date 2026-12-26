# Albanese restriction for a divisor and the exceptional fibration in normal numerical dimension one

Argument using the unconditional nonnegative homological inequality of general-numerical-sign-w-4c91.md, Theorem A, only in codimension two. No Tate input. Work over an algebraically closed field in arbitrary characteristic. Write \(P_T=\operatorname{Pic}^0(T)_{\rm red}\), use rational geometric etale cohomology at an invertible prime, and suppress Tate twists.

Let \(i:S\hookrightarrow Y\) be a smooth connected divisor on a smooth connected projective n-fold, \(n\ge3\). Fix integral ample h on Y, write h also for its restriction, and put \(N=c_1(\mathcal O_S(S))\).

**Theorem.**

1. Let \(f:S\to C\) be a surjection onto a smooth positive-genus curve. Write F for the full fiber divisor. If \(N F h^{n-3}>0\), the Jacobian of C is an isogeny factor of \(P_Y\). In particular \(b_1(Y)\ge 2g(C)\). No positivity of N on other curves and no separability are needed.
2. If N is big on S, or if it is nef with \(N^2h^{n-3}>0\), the natural restriction \(H^1(Y)\to H^1(S)\) is an isomorphism.
3. Suppose N is nef and numerically nonzero. Restriction is injective. If it is not an isomorphism, there is a morphism \(q:S\to C_0\) to a smooth projective curve of positive genus with \(q_*\mathcal O_S=\mathcal O_{C_0}\) such that
\[
 N\equiv c\,q^*[\text{point}],\quad c>0,\qquad
 H^1(S)=i^*H^1(Y)+q^*H^1(C_0).
\]
The sum need not be direct. In this case N is numerically semiample, and over the algebraic closure of a finite field the normal bundle is semiample. If \(b_1(Y)=0\), every map from S to an abelian variety factors through this curve up to translation.

## A normal intersection inequality

Use the rational homomorphism of abelian varieties
\[
 T:P_S\longrightarrow P_Y,\qquad
 T=(h^{n-1})^{-1} h^{n-2} i_*
\]
in cohomological notation. Equivalently this is the adjoint of \(i^*\) for the polarizations on the Picard varieties coming from \(h^{n-2}\) on S and \(h^{n-1}\) on Y. Indeed the polarization on each Picard variety is obtained, up to a positive factor, by restriction to a smooth complete-intersection curve and its canonical polarization. Restriction has finite kernel by weak Lefschetz. The formula follows from the cup pairing on this curve, the projection formula and hard Lefschetz on \(H^1\). One may take equal high multiples of h and remove the known factors in the isogeny category.

Let \(K\subset P_S\) be any positive-dimensional abelian subvariety killed by T. Let \(g:S\to K^\vee\) be the Albanese map followed by the dual quotient, with a base point chosen. Its image generates \(K^\vee\). There is an ample class \(\theta\) on \(K^\vee\) such that
\[
                         N g^*\theta\,h^{n-3}\le0.                       \tag{1}
\]
To see this, take a pointed smooth complete-intersection curve \(B\subset K\) generating K up to translation, taking B equal to K in dimension one. One can translate it to contain zero. Pull the normalized Poincare bundle on \(K\times K^\vee\) back to \(B\times S\) using B and g. Its first Chern class d is mixed, with S component in the Tate module of K inside \(H^1(S)\), under the usual identification up to a twist. This follows also by viewing the family as the inclusion \(B\to K\to P_S\). On \(B\times Y\) set \(z=(1\times i)_*d\). It is cohomologically primitive for the sum polarization \(a+h\), with a ample on B: multiplying by \((a+h)^{n-2}\) gives zero since \(H^3(B)=0\) and \(h^{n-2}i_*\) kills the indicated subspace. Thus
\[
          0\le \int_{B\times Y} z^2(a+h)^{n-3}
             = \int_{B\times S}d^2 N h^{n-3}.
\]
Here self-intersection supplies N and d squared already saturates the curve degree.

The pushforward of \(d^2\) to S is \(-2g^*\theta\) numerically. Indeed \(K^\vee\to P_B\) has finite kernel because B generates K, and \(\theta\) is the pullback of the canonical theta class. For the sign and factor, on \(B\times P_B\) twist the universal line bundle by a fixed line bundle of degree \(g(B)-1\) on B. The inverse determinant of cohomology is the theta line bundle: compute the complex after adding a high effective divisor on B as a two-term evaluation between equal-rank bundles, whose determinant defines the theta divisor. Riemann–Roch for the projection gives first Chern class of the determinant of cohomology equal to half the pushforward of the square of the normalized mixed class. Products of that class with any degree-two class on B vanish. Pullback gives the formula, proving (1).

The very same argument works with any homomorphism \(K\to P_S\) killed by T, using its dual map \(\operatorname{Alb}(S)\to K^\vee\). It is not necessary that K be the whole kernel.

## Proof of the theorem

For (1) of the theorem, if \(T f^*:P_C\to P_Y\) has positive-dimensional kernel, take a positive-dimensional abelian subvariety K therein. In the last form of (1) the resulting g factors as f followed by a nonconstant map \(C\to K^\vee\), since the Abel image generates the Jacobian and its dual quotient onto \(K^\vee\) is surjective. Thus \(g^*\theta\) is a strictly positive multiple of F numerically. This contradicts (1). The finite-kernel conclusion gives the claimed isogeny factor by complete reducibility.

In both of the remaining parts \(S^2 h^{n-2}=N h^{n-2}>0\). Restriction on \(H^1\) is injective. Otherwise there would be a nonzero abelian quotient of \(\operatorname{Alb}(Y)\) on which S is constant. Pull back an ample divisor from that quotient to get a nonzero nef class D on Y with \(D S h^{n-2}=0\), contrary to the divisor index theorem for the weight \(h^{n-2}\), since \(D^2 h^{n-2}\ge0\). Consequently \(T i^*\) is an isogeny in rational notation: the restriction of the chosen polarization to the image of \(P_Y\) is a polarization. In the isogeny category
\[
                        P_S=i^*P_Y\oplus K,\qquad K=(\ker T)^0_{\rm red},
\]
clearing a denominator in T. Assume that \(K\ne0\), and apply (1) to K. Write \(D=g^*\theta\) on S. This is nef and nonzero since g is nonconstant.

If N is big, write a multiple as an ample plus an effective divisor. Intersection with \(D h^{n-3}\) is strictly positive, contradicting (1). If N is nef with \(N^2h^{n-3}>0\), the same strict inequality follows by the divisor index theorem on S. This proves part 2. In the remaining nef case (1) gives zero. Two nonzero orthogonal nef classes for the Lorentzian divisor pairing must be proportional and isotropic. In particular \(D^2 h^{n-3}=0\). The dimension of \(g(S)\) is then one, since two general very ample sections from a higher-dimensional image would give a nonzero effective codimension-two intersection. The Stein factorization gives q as asserted. The normal projective curve in it is smooth and has positive genus by its nonconstant map to \(K^\vee\). The finite part of the factorization makes D a positive multiple of the fiber class. The pullback of \(H^1(K^\vee)\) by g is precisely the subspace corresponding to K and is contained in \(q^*H^1(C_0)\), proving the sum assertion.

Over a finite-field closure, after clearing denominators the difference of the normal bundle and the corresponding pullback is numerically trivial, hence torsion by the finiteness of the torsion subgroup of the Neron–Severi group and the torsion of the points of \(P_S\). When \(b_1(Y)=0\), K is all of \(P_S\) and g is the Albanese morphism, which gives the final factorization.

## Necessity of the distinctions

The conclusion in part 1 concerns the Jacobian. The map f itself need not extend. In \(\mathbf P^2\times E\) for a smooth plane cubic E, take \(S=E\times E\) and f the addition map. Its normal class is pulled back from a positive-degree divisor on the first factor and has positive intersection with a fiber of f. Every map of the ambient variety to E is constant on each projective plane. This also realizes the obstruction in part 3. For a nondirect sum, take a smooth high-degree curve in an abelian surface times a fixed smooth connected curve, inside the product of the abelian surface with that same fixed curve. The new normal class is pulled back from the high-degree curve, whose first cohomology also contains the restriction from the surface.
