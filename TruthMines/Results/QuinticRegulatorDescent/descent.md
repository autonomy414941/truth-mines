# Simultaneous divisibility, sharp indices and the minimal tower

Use [the arithmetic input](arithmetic.md), especially its cocycles and (5), (7). At \(n\ge2\) write \(z_{n,i}=c_{\epsilon(n),i}(x_n)\) for the two basis classes. We use the same notation for their cocycle representatives.

## A general degree formula with specified directions

Prescribe any collection \(\mathcal C\) of triples \((n,\lambda,s)\) with \(n\ge2\), \(\lambda=(\lambda_1,\lambda_2)\in\mathbf Z_3^2\), \(0\le s\le A\) for a common finite \(A\). Require
\[
     \operatorname{res}_{E/\mathbf Q}\Big(\sum_i\lambda_i z_{n,i}\Big)
                    \in 3^s R_n(E)                                   \tag{8}
\]
for each triple. For each \(\epsilon\) let \(J_\epsilon\le\Lambda^2\) be the common kernel of the maps
\[
   (f_1,f_2)\longmapsto \sum_i \lambda_i f_i(x_n)\bmod 3^s
\]
for triples of that parity. These are submodules over \(\Lambda\), containing \((3^A,X^A)\Lambda^2\) when \(A>0\). The quotients \(Q_\epsilon=\Lambda^2/J_\epsilon\) are finite, even for infinitely many prescriptions. Their underlying modules carry the indicated \(\Lambda_\epsilon\) action of \(\mathbf Z_3^\times\) on both coordinates.

**Degree formula.** The least degree is
\[
                         h=\prod_\epsilon |Q_\epsilon|^4.              \tag{9}
\]
It divides every admissible degree. All fields of degree \(h\) satisfying the requirements are conjugate and linearly disjoint from \(F(\mu_{3^\infty})\). At any of these minimal fields a further triple, of any finite exponent, holds if and only if its evaluation kills \(J_{\epsilon(n)}\) modulo that exponent. The same criterion holds in the normal closure. In particular this describes the full lattice of divisibility relations at a minimum field.

**Proof.** Form the finite \(H\)-module \(W=\bigoplus_\epsilon T\otimes Q_\epsilon\) and let \(\Psi:G\to W\) be the quotient of \(\Phi\). Then \(|W|=h\), and \(G\) maps onto \(W\rtimes H\) by (7). Let \(N_E=N\cap G_E\). Each triple holding in the free quotient implies
\[
          \sum_i \lambda_i z_{n,i}|_{N_E}\in
                          3^s\operatorname{Hom}_{\rm cont}(N_E,T(n)).
\]
Indeed \(N_E\) acts trivially, so coboundaries restrict to zero and classes of finite order map to zero in a torsion-free module. Thus \(N_E\) lies in \(\ker(\Psi|_N)\). Now
\[
  [E:\mathbf Q]=[H:\operatorname{im}(G_E\to H)]\,[N:N_E],
\]
and the second factor is divisible by \(h\).

Take the field \(B\) fixed by the inverse image of \(\{0\}\rtimes H\), i.e. the zero set of \(\Psi\). This open subgroup projects onto \(H\), hence \(B\) has the asserted disjointness and degree. Each prescribed combination on \(G_B\) has **values** divisible by \(3^s\). Dividing pointwise gives a continuous integral cocycle, proving (8). This works also for every further triple whose map kills \(J_\epsilon\). Conversely
\[
              \Phi(N_B)=\bigoplus_\epsilon T\otimes J_\epsilon
\]
by (7), so restricting to \(N_B\) excludes every other triple.

At equality the image of \(G_E\) in \(W\rtimes H\) projects onto \(H\) with trivial intersection with \(W\), and \(G_E\) contains \(\ker(\Psi|_N)\). Thus it is the full preimage of the graph of a continuous one-cocycle on \(H\) (compactness gives continuity). By (5) the graph is conjugate to the zero graph by a translation. This proves uniqueness. Conjugating the field preserves the divisibility of restricted classes, since inner conjugation on the original cohomology acts trivially. The core of the zero graph in \(W\rtimes H\) is \(\{0\}\rtimes\ker(H\to\operatorname{Aut}W)\). Its intersection with \(W\) is still zero. Hence the normal closure has the same intersection with \(N\) as \(B\), and the additional-triple test is unchanged. This proves the formula.

For comparison, with a single twist and any two prescribed elementary divisors \(3^{e_1},3^{e_2}\), the least possible degree, even if the basis is unspecified, is \(3^{4(e_1+e_2)}\). For the lower bound use a Smith basis for restriction at the field in question. Its two rows form an invertible matrix, so the quotient in (9) has order \(3^{e_1+e_2}\). Conversely use the two standard rows and (9). The additional-triple test shows the resulting divided generators are simultaneously primitive in the saturation. More explicitly a row \(\lambda\) works at exponent \(s\) exactly when \(3^s\mid 3^{e_i}\lambda_i\) for each \(i\), which characterizes that lattice.

## Scalar requirements, all higher twists and the normal field

Requiring the entire basis at \(n\) to be divisible by \(3^{a_n}\) gives \(J_\epsilon=I_\epsilon\oplus I_\epsilon\), since evaluation at \(x_n\) has kernel \((X-x_n)\). Formula (9) becomes (3) in [the theorem statements](README.md). The further-triple test gives precisely \(3^{b_n},3^{b_n}\) since \(\operatorname{ev}_{x_n}J_\epsilon=(3^{b_n}\mathbf Z_3)^2\). A single requirement at \(n\) has quotient \(\Lambda/I_{\epsilon(n)}=\mathbf Z/3^a\). At \(s\) of the same parity use
\[
       v_3(x_s-x_n)=1+v_3(s-n)
\]
by the 3-adic logarithm, with infinite valuation for zero. This proves Theorem 2.

For the uniform requirement \(a_n=a\) on every \(n\ge2\), the points \(x_n\) of each parity are dense in \(3\mathbf Z_3\). Indeed the positive even exponents are dense in \(\mathbf Z_3\), and \(t\mapsto4^t\) parametrizes \(1+3\mathbf Z_3\). Both ideals are therefore the same ideal \(I(a)\) of functions zero modulo \(3^a\) on \(3\mathbf Z_3\). The evaluated ideal at any such point is exactly \(3^a\mathbf Z_3\), using the constant \(3^a\).

The additive evaluation image is
\[
   \Lambda/I(a)\simeq
       \bigoplus_{j:\,d_j<a}\mathbf Z/3^{a-d_j},\qquad d_j=j+v_3(j!).    \tag{10}
\]
Terms from \(X^a\) onward vanish, and the monic polynomials
\(P_j(X)=\prod_{i=0}^{j-1}(X-3i)\), \(0\le j<a\), give a triangular change of basis from monomials. At \(3y\),
\[
                            P_j(3y)=3^j j!\binom yj .
\]
The binomial functions are integral by density and continuous evaluation. Evaluating at \(y=0,1,\ldots,a-1\) gives a triangular matrix with unit diagonal for these normalized functions. Thus a linear combination vanishes modulo \(3^a\) exactly when each scaled coefficient vanishes. This proves (10), hence \(m_a=3^{16C(a)}\). Legendre's formula \(d_j=(3j-s_3(j))/2\) with \(s_3\) the base-three digit sum gives \(C(a)=a^2/3+O(a\log(a+1))\) by summing up to \(j<a\).

Use the same cocycles for each \(a\). The zero sets nest since \(I(a+1)\subseteq I(a)\), giving \(B_a\subseteq B_{a+1}\). Write \(W_a\) for \(W\) here. The kernel of \(H\) on \(W_a\) is
\[
                           K_a=\{1\}\times(1+3^a\mathbf Z_3).
\]
The even module at \(X=0\bmod3\) detects the permutation action faithfully, and the odd one at \(X=0\bmod3^a\) then detects the unit modulo \(3^a\). Conversely \(u\equiv1\bmod3^a\) acts trivially by evaluation at all twists. The core calculation gives the normal closure \(D_a=B_aF(\mu_{3^a})\) with degree \(m_a|H/K_a|=240\cdot3^{a-1}m_a\).

For any Galois field satisfying the uniform requirement, let \(V\) be the image of its absolute group in \(W_a\rtimes H\). This is a normal subgroup meeting \(W_a\) trivially. Commutators with translations force its projection to \(H\) to lie in \(K_a\), which is central in \(H\). Conjugating \((w,k)\in V\) by \((0,u)\) gives \((uw,k)\) for \(u\in H\). Trivial intersection then forces \(w\in W_a^H=0\). Hence \(V\subseteq\{0\}\rtimes K_a\), proving that the field contains \(D_a\). Applying the saturation calculation for Galois fields in [the arithmetic input](arithmetic.md) proves (2) and Theorem 1.

## Norms on the rationally descended part

Fix \(n\). For any finite \(E\) set
\[
 S_n(E)=R_n(E)\cap \operatorname{res}\big(R_n(\mathbf Q)\otimes\mathbf Q_3\big)
                       \quad\text{inside }R_n(E)\otimes\mathbf Q_3 .
\]
At \(B_a\) and \(D_a\), a basis is given by \(3^{-a}\operatorname{res}(z_{n,i})\) for \(i=1,2\). Put \(\delta_a=C(a+1)-C(a)\). Between consecutive \(B\)'s, corestriction in these bases is the scalar
\[
                             3^{16\delta_a-1}.
\]
Between consecutive \(D\)'s it is \(3^{16\delta_a}\). Indeed corestriction of a rationally restricted class multiplies by the relative degree, and the new basis divides by one further three. As \(\delta_a\ge1\), a norm-compatible system in these sublattices has every fixed component divisible by arbitrarily large powers of three, hence is zero. This excludes norm-compatible primitive lifts confined to the rationally descended span. Classes with new rational components or modified norm relations are outside this assertion.
