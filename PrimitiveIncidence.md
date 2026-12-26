# Grothendieck's signed incidence problem and the unrestricted curve-fibration sign

Paper proof from Theorem A of general-numerical-sign-w-4c91.md (the unconditional semidefinite version). The arguments here require no divisorial Tate theorem. Compare the formulations and current special cases in hexagon:2612.02919v1, Section 1 and Proposition 4.1, and hexagon:2612.02991v1, Proposition 2.1, Lemmas 2.2–2.3, and Section 7. No integral or principal-polarization assertion is made.

## 1. Every primitive mixed family

Let V be smooth projective of odd dimension \(2m-1\), h a rational ample class, and T an abelian variety over an algebraically closed field. For a rational family \(z\in {\rm CH}^m(T\times V)_{\mathbf Q}\) assume its component in \(H^1(T)\otimes H^{2m-1}(V)\) lands in \(H^1(T)\otimes\ker h\). The other components are unrestricted. Remove the two axes from the incidence divisor
\[
                  (p_{12})_*(p_{13}^*z\,p_{23}^*z)
\]
on \(T^2\), calling the remaining mixed class d. Then
\[
                        A_z=(-1)^m\Delta_T^*d/2
\]
is nef. It is ample if and only if the homomorphism of d is a rational isogeny.

Indeed pull back by any morphism \(g:C\to T\) from a smooth projective connected curve. Projecting the family to the degree-one part of C gives a rational algebraic class \(\xi\) since the projector of C is the diagonal minus the two point-axis classes. It is primitive for a sum polarization on \(C\times V\), using \(H^3(C)=0\) and the assumption on the mixed part. Directly
\[
                \deg g^* A_z=\tfrac12(-1)^m\int_{C\times V}\xi^2\ge0.
\]
To see the exact sign, write the mixed component as \(\sum_i e_i\otimes v_i\). Only pairs of parameter degrees adding to two survive integration along V. The terms involving degree zero are precisely the axes. For the remaining terms \(v_i\) crosses \(e_j\) with a minus sign, both in the mixed divisor and in the square on the curve product. Thus there is no extra sign between those integrals. Apply the unconditional homological inequality. This proves nefness by normalizing integral curves. For a symmetric mixed divisor the homomorphism of its diagonal pullback is twice that of d, so the isogeny condition is equivalent to nonzero top self-intersection of \(A_z\) by the degree theorem on abelian varieties. A nef class of nonzero top self-intersection on an abelian variety is ample. For example, a big class becomes ample by writing a multiple as ample plus effective, since every effective divisor on an abelian variety is nef by translation. The converse is the usual polarization criterion. Everything is rational, including in characteristic two.

## 2. Primitive incidence factors

In particular this proves the signed polarization assertion in the formulation of hexagon:2612.02991v1 for **every** subspace \(W\subset\ker(h:H^{2m-1}(V)\to H^{2m+1}(V))\) cut out by an algebraic correspondence acting on middle cohomology as its orthogonal projector. No hypothesis on other degrees of the correspondence is needed. Here is the reduction using the classical incidence quotient. Let \(P=P^m(V)\) be Saito's quotient by cycles invisible to all divisor-valued correspondences. Use Saito's normalized universal family U with induced rational map \(1_P\), and normalized symmetric rational incidence isogeny \(\rho:P\to P^\vee\) (Saito, Section 4, in particular Proposition 4.4, as in the cited Proposition 2.1). Composition with transposed families computes the mixed divisor map. Thus two families inducing \(a,b\) give \(b^\vee\rho a\) by first comparing each with U. A correspondence with zero middle cohomological action acts as zero on P: compose with U and its transpose, use that the resulting divisor homomorphism has zero map on Tate modules, then invert \(\rho\).

The projector induces an idempotent e on P in the isogeny category and \(e^\vee\rho=\rho e\). Write \(e=i r,\ ri=1_B\). The restriction \(i^\vee\rho i\) is a rational isogeny, inverse \(r\rho^{-1}r^\vee\). Applying the given correspondence to the restriction of U to B gives a family with the required primitive mixed component and this incidence homomorphism. Section 1 proves ampleness. This also proves the assertion on the entire primitive factor whenever its orthogonal projector is algebraic. That projector exists if the inverse to \(h^2:H^{2m-3}\to H^{2m+1}\) is algebraic, by subtracting \(h(h^2)^{-1}h\) from the identity in middle degree. In dimension three the needed inverse is classical. If \(H^{2m-3}=0\) one simply takes the identity. For a smooth hyperplane section of an even-dimensional variety with algebraic middle-odd Lefschetz inverse on the ambient variety, its variable factor has such a projector on **every** smooth member by restriction, the ambient inverse, and Gysin. This includes factors newly appearing on a special member, without extending a family from the generic fiber.

## 3. All curve fibrations of the indicated kind

Let Y be any smooth projective threefold with \(b_1(Y)=0\). Let \(i:S\hookrightarrow Y\) be a smooth connected divisor admitting a surjective morphism \(f:S\to C\) to a smooth projective connected curve of genus \(g>0\). Let F be a fiber class, with scheme multiplicities. Then
\[
                               [S]\cdot F\le0.
\]
Project the graph in \(C\times Y\) to its component \(\xi\in H^1(C)\otimes H^3(Y)\) by the curve projector. This algebraic class is primitive for a sum polarization, since \(H^5(Y)=0\). Its map \(u=i_*f^*\) from \(H^1(C)\) satisfies \({}^t u\,u=([S]\cdot F) I\) by self-intersection on S and the projection formula. The odd trace sign gives \(\int \xi^2=-2g([S]\cdot F)\). Theorem A gives the result directly. This includes all separability types, singular fibers, nonabelian Galois closures, and arbitrary normal bundles. It does not imply that f extends to Y.
