# Flat-connection support of the SU(2) Seifert residue expansion

For a closed oriented Seifert three-manifold over the sphere, every phase occurring in the all-orders SU(2) Witten–Reshetikhin–Turaev expansion is the Chern–Simons phase of a flat SU(2) connection. This holds for both signs of the Euler number and for Euler number zero, with arbitrary fiber multiplicities. We prove the vanishing required in Hansen's Conjecture 4.9 in the non-normalized Seifert presentation. This gives the missing phase-support inclusion in Hansen's formulation of the asymptotic expansion conjecture for every sphere base. We also prove its converse away from the signed integer walls and compute the leading coefficient of each surviving residue in terms of an SU(2) convolution density. [Hansen, §§4.1–4.2](https://arxiv.org/pdf/math/0510549)

## Reusable core & next barrier

The endpoint-weighted exponential sum in Hansen's residue splits into a periodic kernel and a product correction. On an empty chamber all signed arguments of the periodic kernel lift at the same odd cube vertex. Both terms then vanish to order at least one *after division by the pole*. On a nonempty regular chamber the top coefficient is a strictly positive orbital density times explicit nonzero factors. These statements apply to individual Seifert labels. Several labels can share a Chern–Simons value, and their complex amplitudes must be added to determine the growth at that phase.

## Statement and conventions

Write the Seifert invariants in non-normalized form with pairs \((\alpha_i,\beta_i)\), \(1\le i\le n\), where \(\alpha_i>0\), \(\gcd(\alpha_i,\beta_i)=1\), and \(E=-\sum_i\beta_i/\alpha_i\). Choose integers \(\alpha_i\sigma_i-\beta_i\rho_i=1\). This presentation is available for every table of normalized invariants by absorbing its integer \(b\) into a pair via \(\beta_1\mapsto\beta_1+b\alpha_1\), inserting an ordinary fiber if needed. The central fiber generator has image \((-I)^l\) in a polar label. The label consists of \(l\in\{0,1\}\) and \(n_i'\in\mathbb Z+l\beta_i/2\), with \(x_i=n_i'/\alpha_i\in[0,1/2]\). Put \(C_i=\{g\in SU(2):\operatorname{tr} g=2\cos(2\pi x_i)\}\). Its realization condition is \(I\in C_1\cdots C_n\), by the Seifert group relations \(q_i^{\alpha_i}h^{\beta_i}=1\), \(\prod q_i=1\), \(h\) central. Indeed each chosen class satisfies the power relation. In normalized coordinates the product target is \((-I)^{bl}\), so the choice of presentation must precede the computation of the labels.

There is a missing translation in the normalized branch of Hansen's Theorem 4.1. In §5, insert equation (79) into the definitions of \(V_l\) and \(T_l\). The substitution gives
\[
 V_l(T_l^{-1}(x,y))
 =\sum_j\frac{y_j-l\beta_j/2}{\alpha_j}
   +\frac l2\left(\beta_0+\sum_j\frac{\beta_j}{\alpha_j}\right)
 =\sum_j\frac{y_j}{\alpha_j}+\frac{l\beta_0}{2}.
\]
The corresponding display on p. 57 drops the last term. When \(l\beta_0\) is odd this changes the argument of the kernel by a half-integer. In the non-normalized branch \(\beta_0=0\), so the displayed reduction is exact. All applications of Hansen's expansion here use that branch. [Hansen, §5](https://arxiv.org/pdf/math/0510549#page=57)

For example, take normalized invariants \(b=-1\), \((3,1),(3,1),(5,1)\), with \(l=1\) and \(n_i'=1/2\). The angles \((1/6,1/6,1/10)\) can give product \(I\) by the triangle inequalities. They cannot give the required \(-I\), since their sum is \(13/30<1/2\). Absorbing \(b\) into the last pair gives \((5,-4)\) and replaces its class by its translate by \(-I\), with angle \(2/5\). Now the target is \(I\) and the label is empty since \(2/5>1/6+1/6\). Indeed (3) below gives \(D=-2\) on the unshifted angles and \(D=0\) after absorption. This refutes the literal normalized reading of Conjecture 4.9. In both tables the phase \(1/30\) has exactly this one polar label, as direct enumeration of Hansen's phase formula verifies. Even wall membership must be tested after this change: for normalized pairs \((5,1),(5,1),(5,2)\) with \(b=-1,l=1\), the angles \((1/10,1/10,2/10)\) have a zero signed sum but cannot reach \(-I\), since their sum is less than \(1/2\). After absorption the angles are \((1/10,1/10,3/10)\), off-wall with empty product at the identity.

A label is *off-wall* if \(a_\epsilon=\sum_i\epsilon_i x_i\notin\mathbb Z\) for every \(\epsilon\in\{-1,1\}^n\). These are Hansen's \(\mathcal I_2^b\). Let \(m\) count indices with \(0<x_i<1/2\).

**Residue theorem.** For an off-wall label the genus-zero polar polynomial \(Z_1^{(l,\mathbf n')}(r)\) vanishes identically if \(I\notin C_1\cdots C_n\). If \(I\in C_1\cdots C_n\), then \(m\ge3\) and its degree is exactly \(m-3\). Here \(r=k+2\) is the shifted level. The proof below gives its leading coefficient including central factors.

**Phase theorem.** Hansen's all-orders expansion for any closed oriented Seifert three-manifold with underlying base \(S^2\) has the form
\[
 \tau_r(X)\sim\sum_{q\in-\mathrm{CS}(\mathcal M_{\rm flat}(X,SU(2)))}
           e^{2\pi i r q}\sum_{j\ge j_0}c_{q,j}\,r^{-j/2}.
\]
The common lower bound \(j_0\) is an integer. The sign is Hansen's orientation convention. The remainders are those of his analytic expansion. This includes sphere-base rational homology spheres with shared fiber factors and arbitrarily many exceptional fibers. Together with Hansen's positive-genus theorem it gives this phase statement for every orientable base. Individual coefficients can vanish.

## The polar kernel

For \(n\le2\) the polar part is zero. For \(n\ge3\), put \(A_i=2\pi\rho_i x_i\), \(B_i=\pi/\alpha_i\), \(u=2\pi i r z\), and \(w_i(\epsilon,z)=\epsilon\sin(A_i-\epsilon B_i z)\). On an off-wall label Hansen's \(Z_1\) is \(-\pi i/(-2)^n\) times the residue at \(z=0\) of
\[
 \frac{\exp(i\pi r E z^2/2)}{\sin^{n-2}(\pi z)}
 \sum_\epsilon\left(\prod_iw_i(\epsilon_i,z)\right) K(a_\epsilon,u),\qquad
 K(a,u)=\operatorname{sgn}(a)e^{-ua}
       \left(\tfrac12+\sum_{h=1}^{\lfloor|a|\rfloor}e^{\operatorname{sgn}(a)hu}\right).
 \tag{1}
\]
The summand at \(h=0\) has weight \(1/2\). The other endpoint is never an integer here. This is the polar expression of Theorem 4.1, also used at \(E=0\) in the eventual-level identity of Theorem 4.4. [Hansen](https://arxiv.org/pdf/math/0510549)

Write \(\{a\}=a-\lfloor a\rfloor\). For either sign of a noninteger \(a\), summing the finite geometric series gives
\[
 K(a,u)=\frac{e^{(1-\{a\})u}}{e^u-1}
              -\left(\frac1{e^u-1}+\tfrac12\right)e^{-au}.
 \tag{2}
\]
The signed sum multiplying the last scalar in (2) is
\(\prod_i\sum_{\epsilon=\pm1}w_i(\epsilon,z)e^{-u\epsilon x_i}\).
Each factor is \(O(z)\) because \(w_i(+,0)+w_i(-,0)=0\). At fixed \(r>0\), even after division by \(e^u-1\) and by \(\sin^{n-2}(\pi z)\), this term is \(O(z)\).

## Empty class products

The SU(2) product criterion of Jeffrey and Mare says that \(I\in C_1\cdots C_n\) precisely when
\(\sum_{i\in F}2x_i-\sum_{i\notin F}2x_i\le |F|-1\) for every odd-cardinality subset \(F\). Writing \(v_i=1/2\) on \(F\) and \(0\) elsewhere makes the corresponding inequality \(\|x-v\|_1\ge1/2\). [Jeffrey–Mare, Theorem 2.2](https://arxiv.org/pdf/math/0211424)

By the sufficient direction of this criterion, if the product misses \(I\) there is a violated vertex \(v\). For every sign vector, \(\epsilon\cdot v\in\mathbb Z+1/2\) and \(|\epsilon\cdot(x-v)|<1/2\). Consequently
\(\{a_\epsilon\}=1/2+\epsilon\cdot(x-v)\) *simultaneously for all signs*. The numerator of the first term of (2), summed with its weights, is exactly
\[
 e^{u/2}\prod_i\sum_{\epsilon=\pm1} w_i(\epsilon,z)e^{-u\epsilon(x_i-v_i)}.
\]
This again is \(O(z^n)\). Thus the entire meromorphic expression (1) extends across the origin with value zero. This proves the conjectured all-orders cancellation at each empty label.

## Degree on the realizable chambers

Let \(s=n-m\) and let \(b_-\) count central entries with \(x_i=1/2\). At a central entry \(w_i=-\cos(A_i)\sin(B_i z)\) independently of its sign. At every noncentral entry \(\sin A_i\ne0\), since \(\gcd(\rho_i,\alpha_i)=1\) and \(2n_i'\in\mathbb Z\). The residue in (1) uses numerator terms through degree \(n-3\) after multiplying by the analytic factor \((z/\sin\pi z)^{n-2}\). The central factors already consume \(s\) degrees. Each power of \(r\) in \(K\) costs one degree of \(z\), while each power in the Gaussian costs two. This gives a polynomial of degree at most \(m-3\), identically zero for \(m<3\). A feasible off-wall product needs at least three noncentral factors, since at most two noncentral factors with central product necessarily commute and give an integer signed sum.

For \(m\ge3\), restrict sign vectors \(\eta\) below to the noncentral indices and put \(p=m-2\), \(y_\eta=b_-/2+\sum\eta_i x_i\). Define
\[
 D=\frac{1}{p!}\sum_\eta\Bigl(\prod\eta_i\Bigr)B_p(1-\{y_\eta\}),\qquad
 \frac{u e^{vu}}{e^u-1}=\sum_{j\ge0}B_j(v)u^j/j!.
 \tag{3}
\]
At the top degree the central factors contribute their linear terms and all other sine and Gaussian factors contribute their lowest terms. The fractional parts in (2) are independent of the central signs. In its last term the signed sum of the exponentials over the noncentral indices is \(O(u^m)\), so its coefficient of \(u^{m-3}\) vanishes even after the simple pole. Taking this coefficient in the first term of (2) gives \(2^s D\). In full,
\[
 [r^{m-3}] Z_1=\frac{-\pi i}{(-2)^n}
 \frac{(2\pi i)^{m-3}2^s}{\pi^{n-2}}\,
 \prod_{i\ {\rm central}}(-B_i\cos A_i)
 \prod_{i\ {\rm noncentral}}\sin A_i\ D. \tag{4}
\]

To evaluate the sign and support of \(D\), put \(\theta_i=2\pi x_i\) on the \(m\) noncentral entries. Multiply \(m\) independent elements distributed according to the invariant probability measures of their conjugacy classes. Let \(\mu\) be the product law and \(\kappa=(-I)^{b_-}\). The full label is realizable exactly when \(\kappa\) is in the image of this product map. We claim
\[
 D=(-1)^{m+b_-}\frac{8}{\pi^{m-2}}\left(\prod_i\sin\theta_i\right) f(\kappa),
 \tag{5}
\]
where \(f\) is the smooth density of \(\mu\) near \(\kappa\) with respect to Haar probability.

To justify smoothness, use an invariant inner product on \(\mathfrak{su}(2)\) and right-translate the differential of the product. At \((g_i)\) its image is the sum of \(\mathrm{Ad}(g_1\cdots g_{i-1})\operatorname{im}(1-\mathrm{Ad}(g_i))\). A vector orthogonal to this sum is fixed by \(g_1\), then \(g_2\), and successively by every \(g_i\), under the adjoint action. A nonzero common fixed vector puts all factors in its circle centralizer. A commuting preimage of \(\kappa\) would give some \(y_\eta\in\mathbb Z\). Thus \(\kappa\) is a regular value, including the case of empty preimage. By compactness the critical values are closed. On a neighborhood of \(\kappa\), integration along the fibers in submersion charts with a partition of unity gives a smooth density, strictly positive at any value with a preimage because the original class measures have strictly positive smooth densities. Outside the image the local density is zero.

For \(0<t<1\) the normalized SU(2) Poisson kernel at the identity is
\[
 P_t(\phi)=\sum_{h\ge1} h t^{h-1}\chi_h(\phi)
 =\frac{1-t^2}{(1-2t\cos\phi+t^2)^2},\qquad
 \chi_h(\phi)=\frac{\sin(h\phi)}{\sin\phi}.
\]
The series follows by differentiating the geometric generating function for the SU(2) characters of dimensions \(h\). Its Haar integral is 1 by character orthogonality, it is positive, and it tends uniformly to zero off any neighborhood of the identity. Hence \(\int P_t(\kappa^{-1}g)\,d\mu(g)\to f(\kappa)\). By Schur's lemma, orbital averaging of each irreducible representation gives the scalar \(\chi_h(\theta_i)/h\). Multiplying these scalars and accounting for \(\kappa\), the integral is
\[
 \frac{1}{\prod_i\sin\theta_i}
 \sum_{h\ge1}\frac{t^{h-1}(-1)^{(h-1)b_-}}{h^p}\prod_i\sin(h\theta_i).
\]
Finally the periodic Bernoulli polynomial has nonzero Fourier coefficients \(-p!/(2\pi i h)^p\), by integration by parts from \(B_1(v)=v-1/2\), and has mean zero. Its Abel series converges to its value at every argument of (3) since they lie off integers. Substitution into (3) supplies the factor \((-2i)^m(-1)^{hb_-}\prod_i\sin(h\theta_i)\), and positive and negative modes contribute equally since \(p=m-2\). Comparison with the preceding integral gives (5), including \(m=3\). Equations (4) and (5) prove exact degree whenever the product is feasible. The dimension of its regular quotient by simultaneous conjugacy is \(2m-3-3=2(m-3)\), since every stabilizer is the center.

The sine series is the classical spherical-polygon volume series. Formula (4) identifies its precise multiplier in each off-wall Seifert residue, including central holonomies. [Vu The Khoi, §2](https://arxiv.org/pdf/math/0507281)

**Example with repeated fiber orders.** Take five pairs \((16,1)\) and \(l=0\). The relation matrix for the abelianized Seifert presentation has absolute determinant \(16^5(5/16)=327680\), so this is a rational homology sphere. At \(\mathbf n'=(4,4,4,4,4)\) every signed sum is an odd multiple of \(1/4\). The product contains \(I\), and (3) gives \(D=-1/4\), so \(Z_1\) has exact degree two in \(r\). With \(\rho_i=-1\), formula (4) gives \([r^2]Z_1=-i/32\). On the same manifold \(\mathbf n'=(7,1,1,1,1)\) lies at distance \(5/16\) from the odd vertex \((1/2,0,0,0,0)\) in the \(x\) coordinates. Its whole polar polynomial vanishes.

For a zero Euler number example, take three pairs \((16,1)\) and three \((16,-1)\). The abelianized relations over \(\mathbb Q\) give \(q_i=-\beta_i h/16\); their sum imposes no further relation, so \(b_1=1\). For \(l=0\) and \(\mathbf n'=(4,4,4,4,4,2)\), the signed numerators are congruent to \(2\bmod 4\). Equation (3) gives \(D=11/192\), so the polar polynomial has degree three. The label \((7,1,1,1,1,1)\) on the same manifold has empty product since \(7>1+1+1+1+1\).

## Passage to the WRT expansion

In genus zero \(Z_0=0\). Hansen's saddle labels \(\mathcal I_1\) have abelian representations, and signed integer wall labels \(\mathcal I_2^a\) have diagonal representations obtained by choosing the wall signs. Section 4.1 identifies their phases and those of all realizable polar labels with minus the Chern–Simons values modulo one. For \(E\ne0\), Theorem 4.1 puts all terms outside the polar sum on \(\mathcal I_1\cup\mathcal I_2^a\). For \(E=0\), use the eventual-level identity in Theorem 4.4, whose additional \(Z_{\rm spec}\) uses only \(\mathcal I_2^a\). For \(n\le2\) the result already follows from Hansen's Theorem 4.10. In all other cases (1) eliminates every remaining unsupported label. The prefactor for the normalized RT invariant in Hansen's convention is a nonzero constant times \(r^{-1}\exp(i a/r)\) for a real \(a\). Multiplication preserves the phases and the expansion to all orders. This proves the phase theorem. [Hansen, §§3–4](https://arxiv.org/pdf/math/0510549)

## Verification and scope

The exact finite checks, independent review and source comparison are documented in [audit.md](audit.md) and [sources.md](sources.md). The general result concerns the SU(2) phase support. Resurgent summability, the identification of all amplitudes with torsion, and growth after coincident phases have been combined are separate questions.
