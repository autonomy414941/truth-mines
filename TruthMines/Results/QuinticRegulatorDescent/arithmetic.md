# Arithmetic input and two interpolating bases

Throughout, \(G=G_{\mathbf Q}\), \(\chi\) is the 3-adic cyclotomic character, \(F\) the splitting field of \(f=X^5-X-1\), \(L=\mathbf Q(\theta)\) for a root, \(T=\mathbf Z_3^5_{\sum=0}\). Use the place convention \(r_2=\) number of pairs of complex embeddings. Fix a compatible system of roots of unity for scalar coordinates on Tate twists.

## Field and representation

The discriminant is \(2869=19\cdot151\) (both prime), by taking the norm of \(5\theta^4-1\). Modulo 3, \(\gcd(f,X^9-X)=1\) excludes factors of degrees 1 and 2, proving irreducibility. Modulo 2 the factorization is \((X^2+X+1)(X^3+X^2+1)\). Thus the group is transitive on five letters and contains a transposition, by cubing a Frobenius of cycle type \((2,3)\). The conjugate-edge graph of this transposition has components of equal size, so is connected. Its edges generate \(S_5\). The only possible nontrivial abelian subextension is \(\mathbf Q(\sqrt{2869})\). The unique quadratic subextension of the 3-power cyclotomic extension is \(\mathbf Q(\sqrt{-3})\). Hence
\[
  G\twoheadrightarrow H=S_5\times\mathbf Z_3^\times,\quad
  g\mapsto(\sigma(g),\chi(g)),\qquad N=\ker(G\to H).
\]

In characteristic zero and characteristic three the augmentation representation is absolutely simple. Any nonzero vector in a submodule has two different coordinates since \(5\) is invertible, and subtracting a transposition gives a multiple of a coordinate difference. Permuting generates all differences. The four-dimensional representation is nonmonomial. An inducing linear character would require an index-four subgroup, whereas a transitive action on four letters would give a homomorphism \(S_5\to S_4\) with transitive image, impossible by simplicity of \(A_5\) and the orders. The same argument works for induction through a larger finite quotient since the kernel acts trivially on the cosets. Even projectively, the action on \(T/3\) is faithful. A scalar must preserve the support of each coordinate difference, forcing the permutation to fix every two-element subset.

For any finite 3-primary \(\mathbf Z_3^\times\)-module \(B\) with trivial \(S_5\)-action,
\[
 (T\otimes B)^H=0,\qquad H^1(H,T\otimes B)=0.                        \tag{5}
\]
Indeed \(B^5\) splits as constants and the augmentation by division by five. Its \(S_5\)-cohomology in degree one is \(\operatorname{Hom}(S_4,B)=0\) by Shapiro and abelianization. The augmentation has no \(S_5\)-invariants. Inflation-restriction gives (5). All tensor products with \(T\) are over \(\mathbf Z_3\).

## Integral regulator and its rank

For \(n\ge2\), the odd-prime Quillen–Lichtenbaum theorem identifies
\[
 \mathbf Z_3\otimes_{\mathbf Z} K_{2n-1}(\mathcal O_K[1/3])
 \simeq H^1_{\mathrm{et}}(\mathcal O_K[1/3],\mathbf Z_3(n))
 \simeq H^1(G_K,\mathbf Z_3(n))
\]
for each number field \(K\). Use the integral comparison normalization, e.g. [Johnston–Nickel, (1.2)](https://arxiv.org/abs/2010.03186) with \(r=1-n\), \(i=1\) and the identity extension. In the second isomorphism every class is unramified off three. At a finite place of norm \(q\) prime to three, inertia acts trivially, and the possible restriction belongs to the invariants of \(\mathbf Z_3(n-1)\) under Frobenius. They vanish because \(q^{n-1}-1\ne0\). This follows by taking the pro-3 part of tame inertia. A representative zero on these inertias is zero on the closed normal subgroup they generate. Degree-one étale cohomology with these coefficients agrees with the unramified-outside-three version, by the fundamental group and passage to the limit on finite coefficients.

Apply this comparison to the factors of \(L\otimes E\). Shapiro identifies their direct sum in degree one with cohomology of the permutation lattice twisted by \(n\). Project by \(1-\frac15\mathrm{diag}\circ\sum\) on that lattice, so the sum is the total cohomological trace. This defines precisely the integral trace-zero part used here. The permutation set is the set of five embeddings into \(\overline{\mathbf Q}\) restricted to \(G_E\), with its orbits indexing the factors. Under a further base change the Shapiro maps give the restrictions to the refined orbits, by the double coset formula. The comparison is functorial for pullback. Thus the image after removing torsion is exactly \(R_n(E)\) with its stated restriction maps. No rescaling by a factorial or by a period is made.

The two real critical points of \(f\) have negative function values, giving signature \((1,2)\). Borel's ranks for \(K_{2n-1}\) are \(r_1+r_2\) for odd \(n\), \(r_2\) for even \(n\) (localization at three does not change them). Subtracting the rank for \(\mathbf Q\) from that for \(L\) gives two in both cases. The groups \(H_n(E)\) are finitely generated over \(\mathbf Z_3\) by finite generation of these \(K\)-groups. The \(S_5\)-invariant calculation and surjectivity onto \(H\) give \((T/3(n))^G=0\), hence \(H_n(\mathbf Q)\) has no torsion by the multiplication-by-three sequence.

For any finite Galois \(D/\mathbf Q\) with group \(J\), \(T(n)^{G_D}=0\) since the cyclotomic image of \(G_{DF}\) is open. Inflation-restriction gives \(H_n(\mathbf Q)\simeq H_n(D)^J\). Rationalizing gives \(R_n(\mathbf Q)\otimes\mathbf Q_3\simeq (R_n(D)\otimes\mathbf Q_3)^J\). Consequently the saturation of restriction in \(R_n(D)\) is \(R_n(D)^J\). Restriction is injective on the free quotient for any finite \(E\), by corestriction or passage to the normal closure.

## A small local computation gives unobstructed lifting

Put \(G_{K,3}=\operatorname{Gal}(K_{\{3,\infty\}}/K)\) for the maximal extension unramified outside 3 and infinity. For \(\epsilon=0,1\) and \(U_\epsilon=\mathbf F_3(\epsilon)\) we have
\[
\begin{array}{c|cc}
 K & h^1(G_{K,3},U_\epsilon)& h^2(G_{K,3},U_\epsilon)\\ \hline
 L & 3 &0\\
 \mathbf Q&1&0
\end{array}                                                        \tag{6}
\]
where dimensions are over \(\mathbf F_3\).

The squarefree discriminant gives the integral power basis. Minkowski's ideal bound is \((4/\pi)^2(120/5^5)\sqrt{2869}<4\), and the two factorizations exclude ideals of norms two and three. Thus \(L\) has class number one, and three is inert. For odd parity Kummer theory for 3-units gives (6) in degree one, since the unit ranks after inversion are 3 and 1, both 3-class groups vanish, and neither field contains \(\mu_3\) in full.

For even parity use the ray class exact sequence as the modulus runs through powers of 3. Since the class numbers are one, the abelian pro-3 quotient is the product of local principal units modulo the closure of global units projected there. Infinite sign conditions have order prime to three. There is just one prime over three in each field, unramified of degree \(5\) or \(1\). The local logarithm identifies the principal units with \(3\mathcal O_{K,3}\). In \(L\) the global units \(\theta,\theta-1\) both have norm one, and their images measured by
\[
                 u\longmapsto (u^{242}-1)/3 \pmod3
\]
in the power basis are respectively
\[
                (1,2,1,1,1),\qquad (2,0,1,2,2).
\]
For example raise the two polynomials \(X,X-1\) to 242 modulo \((9,f)\) and subtract one. The map is the logarithm modulo the next layer, scaled by the 3-adic unit 242. Independence and the global unit rank two give quotient dimension \(5-2=3\) modulo three. Over \(\mathbf Q\) the unit rank is zero, giving one. These calculations also show that \(\theta,\theta-1,3\) give a basis of the 3-units modulo cubes, using the valuation at three for the last element.

Finally the global Euler–Poincaré characteristic for a finite 3-primary module unramified outside the chosen places gives \(h^0-h^1+h^2=-r_2-\epsilon r_1\) here. The real-place term uses the minus dimension and the 3-primary cohomological dimension is at most two. This proves (6). Equivalently (6) can be read from the usual number-field formulas for the two parity components. Only the elementary local logarithm check is particular to the quintic.

## Interpolation over the cyclotomic variable

Set \(\Lambda=\mathbf Z_3[[X]]\), \(\mathfrak m=(3,X)\). Write any \(u\in\mathbf Z_3^\times\) uniquely as \(\omega(u)4^{\ell(u)}\) with \(\omega(u)=\pm1\), \(\ell(u)\in\mathbf Z_3\). Here 4 topologically generates \(1+3\mathbf Z_3\) by the logarithm. Give \(\Lambda_\epsilon\), a copy of \(\Lambda\), the action
\[
     g\cdot v=\chi(g)^\epsilon(1+X)^{\ell(\chi(g))}v .
\]
Specialization at \(x_n=4^{n-\epsilon}-1\) for \(n\equiv\epsilon\bmod 2\) gives the \(n\)-th Tate twist. This includes \(x_1=0\).

For each parity choose two cocycles of \(G_{L,3}\) complementary in cohomology to the scalar pullback from \(G_{\mathbf Q,3}\) in degree one with \(U_\epsilon\) coefficients. Restriction is injective by the degree five. For odd parity take the Kummer classes of \(\theta,\theta-1\). Each lifts to a continuous \(\Lambda_\epsilon\)-valued cocycle, by successive lifting modulo \(\mathfrak m^j\). The kernels of the successive reductions are sums of copies of \(U_\epsilon\), so degree two vanishes by (6). Compatible representatives exist since a degree-zero cochain lifting a coboundary adjustment can be lifted at each step. The inverse limit is continuous in the \(\mathfrak m\)-adic topology.

Inflate to \(G_L\), apply Shapiro to the permutation module over \(G\), and project to the augmentation. This gives continuous cocycles
\[
        c_{\epsilon,i}:G\longrightarrow T\otimes\Lambda_\epsilon
        \qquad (i=1,2).
\]
Shapiro here uses a finite coset set and commutes with coefficient reduction. The resulting classes stay independent modulo \(\mathfrak m\) in \(H^1(G,T/3\otimes U_\epsilon)\). Indeed a relation would express the original combination over \(G_L\) as pullback of a class over \(G\). Such a class is unramified outside three. For each rational prime \(q\ne3\), at least one place above it has ramification index prime to three since the local degrees sum to five. The coefficient is unramified there, so a homomorphism on inertia zero on this subgroup of index prime to three must be zero. This proves the assertion by the chosen complementary classes.

At every \(n\ge2\) of the appropriate parity the two specializations give a \(\mathbf Z_3\)-basis of \(H_n(\mathbf Q)\). Indeed their reductions remain independent, \(H_n(\mathbf Q)/3\) injects into mod-three cohomology, and the free rank is two. At \(x_1=0\) in odd parity the two specialized classes likewise form a basis of the trace-zero part of the 3-unit completion of \(L\). For this assertion stay over \(G_{L,3}\) before projection. By Kummer theory the integral cohomology there is the 3-unit completion, and trace to \(\mathbf Q\) is the norm. The projection subtracts one fifth of the restriction of that trace, still a 3-unit class. This trace-zero module is freely generated by the classes of \(\theta,\theta-1\) by the unit and valuation checks. We may therefore make a constant change of basis over \(\mathbf Z_3\) and subtract coboundaries to arrange that \(c_{1,1}(0),c_{1,2}(0)\) are **exactly** the Kummer cocycles of their ordered conjugate units with product-one choices of roots as in [the explicit construction](radicals.md). A cochain to be subtracted at zero can be lifted to constant coefficients before evaluation.

## Full joint image

Let
\[
 U=\bigoplus_{\epsilon=0,1}(T\otimes\Lambda_\epsilon)^2,\qquad
 \Phi=(c_{\epsilon,i})_{\epsilon,i}:G\longrightarrow U.
\]
Then
\[
                 \Phi(N)=U,\qquad (\Phi,\sigma,\chi):G
                         \twoheadrightarrow U\rtimes H.              \tag{7}
\]
On \(N\) the action is trivial. Its image is a compact additive subgroup, hence a closed \(\mathbf Z_3\)-submodule, and is \(H\)-stable by the cocycle law. Apply the two sign projectors for \((1,-1)\) to split the parities. On each summand \((1,4)\) acts by \(4^\epsilon(1+X)\), so the corresponding image is stable under \(X\), and under \(\Lambda\) by closure.

Modulo \(\mathfrak m\) its image in each pair is the entire pair. Otherwise this submodule of two copies of an absolutely simple \(S_5\)-module is killed by a nonzero scalar row. Indeed a direct sum of simples is semisimple even when the entire group algebra is not, and the endomorphism field here is \(\mathbf F_3\). The resulting combination restricts to zero on \(N\), contradicting independence and inflation-restriction with (5). Nakayama on each quotient now gives the equality. Surjectivity of the semidirect product map follows from surjectivity on translations and on \(H\).

These arguments use standard Shapiro, class field theory, global Euler characteristic, Kummer and Borel results. The integral comparison is the sole passage from the étale statement to higher algebraic \(K\)-theory.
