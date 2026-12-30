# From the minors to higher even K-groups

Use [Theorem 1 and the notation (1)–(2)](README.md). We first give the fractional ideal with its exact denominator. We then specialize to the **unmodified** higher even \(K\)-group. All Fitting ideals without an index mean the initial Fitting ideal.

## The shifted ideal

Let \(G=\prod_{i=1}^r G_i\) be an abelian \(p\)-group with \(r\ge1\) and cyclic factors. Write \(R=\mathbf Z_p[G]\), \(\mathcal R=R[[T]]\), and take
\[
 Z^0=\ker\left(\bigoplus_{i=1}^r \mathbf Z_p[G/G_i]
                      \xrightarrow{\sum\mathrm{aug}}\mathbf Z_p\right),
               \qquad T Z^0=0 .
\]
For \(\sigma_i\) generating \(G_i\), take \(\tau_i=\sigma_i-1,\ \nu_i=\sum_{g\in G_i}g\).
Put \(t=\binom r2,\ q=t-r+1\). In \(\mathcal R[1/T]\) we have
\[
 \boxed{\displaystyle
 \operatorname{Fitt}^{[1]}_{\mathcal R}(Z^0)
 =\mathcal I(T):=
 \sum_{e=0}^t\ \sum_{(a,b)\ {\rm in}\ (2)}
          \mathcal R\, T^{q-e}\nu^a\tau^b .}                        \tag{3}
\]
This proves [GKK, Conjecture 4.13](https://arxiv.org/abs/2006.05667). In its setting take \(T=\gamma_K-1\). The disjointness and inertness assumptions identify the local summands with the indicated permutation modules on which \(\gamma_K\) acts trivially.

Here is a derivation to check the exponent, using the resolution in GKK §4.4. For each cyclic factor take the free periodic resolution with odd differential \(\tau_i\) and even differential \(\nu_i\), beginning in degree zero. Tensor all resolutions over \(\mathbf Z_p\) to obtain \(C\). Tensor instead with just the \(i\)-th resolution and the other group rings concentrated in degree zero to obtain \(C_i\). These resolve the trivial module and \(R/(\tau_i)\), respectively. The sum map \(\bigoplus C_i\to C\) is inclusion on the pure powers in positive degrees and addition in degree zero.

For clarity, add to the target the contractible complex \(R^r\to R^r\) in degrees one and zero. Map the source to this summand by identity in degree zero and by its differential in degree one. The resulting chain map is split injective in each degree. Its cokernel has homology only in degree one, there equal to \(Z^0\), by the homology sequence. Cokernel ranks in degrees zero, one, two are \(1,r,t\). Its last map onto \(R\) is split surjective, with kernel free of rank \(r-1\) since \(R\) is local. The degree-three differential is exactly (1) in the quotient bases. Consequently there is a short exact sequence
\[
                0\longrightarrow \operatorname{coker}_R(A)
                   \longrightarrow R^{r-1}\longrightarrow Z^0\longrightarrow0
\]
using row vectors. As \(\mathcal R\)-modules the middle term has projective dimension at most one and Fitting ideal \((T^{r-1})\). Thus by the definition of the first shift, multiply \(\operatorname{Fitt}_{\mathcal R}(\operatorname{coker}_R A)\) by \(T^{1-r}\). Stacking \(T I_t\) below \(A\) presents this cokernel over \(\mathcal R\). Expansion along identity rows gives the ideal \(\sum_{e=0}^t T^{t-e}\operatorname{Min}_e(A)\). Every minor occurs by taking the complementary identity rows. This proves (3) by Theorem 1, also when \(r=1\).

## An arithmetic specialization

Let \(p\) be odd. Let \(K/k\) be a finite abelian \(p\)-extension of totally real number fields and \(k_\infty/k\) the cyclotomic \(\mathbf Z_p\)-extension. Assume \(K\cap k_\infty=k\). Write \(K_\infty=K k_\infty,\ \Gamma=\operatorname{Gal}(K_\infty/K)\), and use \(G=\operatorname{Gal}(K/k)\) acting trivially on \(k_\infty\). Suppose a nonempty set \(S'=\{v_1,\ldots,v_r\}\) away from \(p\) contains all ramification away from \(p\), the decomposition groups in \(K/k\) are cyclic and form a direct product \(G=\prod G_i\), and the primes above each \(v_i\) stay inert in \(K_\infty/K\). These are the independent cyclic hypotheses in GKK. Let \(S=S_p\cup S'\), with \(S_p\) the \(p\)-adic places.

Let \(X\) be the Galois group of the maximal abelian pro-\(p\) extension of \(K_\infty\) unramified outside \(p\). Assume \(\mu(X)=0\) for the application of GKK Theorem 0.1. This is unconditional for \(K/\mathbf Q\) abelian by Ferrero–Washington and the usual Kummer duality (compare GKK Remark 5.3). The formulas for the auxiliary ideal itself need no \(\mu\)-hypothesis.

For every \(n\ge2\) divisible by \(p-1\), take \(x=\chi_{\rm cyc}^n(\gamma_K)-1\), using a topological generator \(\gamma_K\) of \(\Gamma\). The power of the character factors through \(\Gamma\). Write \(D_n=\mathbf Q_p/\mathbf Z_p(n)\) with the Tate twist applied to the quotient. For a finite \(G\)-module the superscript \(\vee\) denotes Pontryagin dual with contragredient action.

**Theorem 2.** In \(R\) we have
\[
 \operatorname{Fitt}_{R}
    \left((K_{2n-2}(\mathcal O_K)\otimes\mathbf Z_p)^\vee\right)
                  =\Theta_n\,\mathcal I(x),                         \tag{4}
\]
where \(\mathcal I(x)\) is generated over \(R\) by the specialization of (3), and for a character \(\psi\) of \(G\)
\[
 \psi(\Theta_n)= L_S(1-n,\psi)
   \prod_{\substack{v\in S'\\\psi\ \mathrm{unramified\ at}\ v}}
      \frac{1-\psi(\sigma_v)N(v)^n}{1-\psi(\sigma_v)N(v)^{n-1}} .
\]
Here \(\sigma_v\) is arithmetic Frobenius modulo inertia. We use fixed embeddings of algebraic numbers as in GKK. All components of \(\Theta_n\) are nonzero by the parity and functional equation, and \(x\ne0\). The fractional ideal on the right becomes integral after multiplication by \(\Theta_n\).

Indeed the odd-prime Quillen–Lichtenbaum theorem identifies the \(K\)-group with \(H^2(\mathcal O_K[1/p],\mathbf Z_p(n))\). Inverting \(p\) does not change the \(p\)-part by localization and the orders of the finite-field groups. The rational degree-one and degree-two groups vanish by the same comparison, Borel's rank theorem and finiteness in positive even degrees. The coefficient connecting map identifies the desired group with \(H^1(G_{K,S_p},D_n)\), with archimedean places understood throughout. Inflation-restriction identifies this with
\[
                       \operatorname{Hom}_{\rm cts}(X,D_n)^\Gamma .
\]
In fact the kernel acts trivially on \(D_n\), degree two of \(\Gamma\) vanishes and \(H^1(\Gamma,D_n)=D_n/xD_n=0\). Invariance means \(f(\gamma_K u)=(1+x) f(u)\) with the conjugation action on \(X\). Since the \(G\)-factor acts trivially on the twist, dualizing gives \(X/(T-x)X\) as an \(R\)-module. The initial Fitting ideal commutes with this base change. Now apply GKK Theorem 0.1, their Definition 1.4 and (3), clearing \(T^{r-1}\) before specialization and cancelling \(x^{r-1}\) afterwards. This proves (4).

Equation (4) is a comparison with an explicit integral module in higher twists. The factor \(\Theta_n\) uses the cited main theorem. The new generator calculation is on the other factor. Equality of Fitting ideals alone would be insufficient to deduce equality of arbitrary determinant classes.
