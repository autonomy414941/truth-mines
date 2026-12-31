# Character tests versus all proper quotient orders

We compute two losses for the [specialized shifted ideal](arithmetic.md). In particular there is a range in which even testing the **integral** ideal on every proper quotient of the group misses classes. The [arithmetic application](quotients.md) gives integral counterexamples to this test for higher even \(K\)-groups.

Let \(p\) be odd, \(G=C_p^r,\ r\ge3,\ R=\mathbf Z_p[G]\). Let \(x\in p\mathbf Z_p\setminus\{0\}\), \(d=v_p(x)\), and abbreviate
\[
         t=\binom r2,\quad q=t-r+1,\quad c=p-2,\quad L=(r-1)c .
\]
Use the fractional \(R\)-ideal \(I=\mathcal I(x)\) of (3). Write \(I_{\rm char}\) for the ideal after extension to the maximal order in \(\mathbf Q_p[G]\). Define
\[
 I_{\rm quot}=\{z\in\mathbf Q_p[G]:\rho_H(z)\in\rho_H(I)
                          \text{ for every }1\ne H\le G\}
\]
with \(\rho_H\) the map to \(\mathbf Q_p[G/H]\). Here the image of the **lattice** is taken in the smaller group algebra. We have \(I\subset I_{\rm quot}\subset I_{\rm char}\) since each character factors through a proper quotient. These constructions commute with multiplication by any unit of the rational algebra. The ambient domain here is rational. Intersecting a normalized test with \(R\) is treated separately in the arithmetic application.

## The result

For \(m\ge1\) put \(B_m=\{0,\ldots,c\}^{m-1}\), and let \(\mathcal O=\mathbf Z_p[\zeta_p]\), \(\pi=\zeta_p-1\). There is an additive isomorphism
\[
 I_{\rm char}/I \ \simeq\
 \bigoplus_{m=1}^r\ \bigoplus_{|W|=m}\ \bigoplus_{b\in B_m}
                    \mathcal O/(\pi^{(|b|-q)_+}) .               \tag{5}
\]
For the second test put
\[
 \mathcal D=\left\{b\in\mathbf N^r:
     |b|\le\min(c,L-q-1),\quad |b|=c\Longrightarrow
                     |\{i:b_i>0\}|\ge3\right\}.
\]
Then
\[
 \boxed{\displaystyle
   I_{\rm quot}/I \simeq\bigoplus_{b\in\mathcal D}\mathbf F_p,\qquad
   z_b=\frac1p\prod_{i=1}^r\tau_i^{c-b_i}\quad (b\in\mathcal D)
 }                                                               \tag{6}
\]
where the representatives are taken **on the full support component only**, zero elsewhere. In particular \(z_0\) is literally the indicated product. For \(r\ge3\) both tests are exact precisely when \(r\ge2p-2\). In the remaining range \(3\le r\le 2p-3\) the second defect is nonzero and killed by \(p\), independently of \(d\). At \(p=3,r=3\) both defects have order three. The threshold follows from \(L>q\) exactly when \(r<2p-2\).

## Decomposition before normalizing

For \(W\subset V=\{1,\dots,r\}\) the component of support \(W\) uses nontrivial characters in precisely the positions in \(W\). The corresponding idempotent is
\[
                   \prod_{i\notin W} E_i\prod_{i\in W}(1-E_i),
                        \qquad E_i=\nu_i/p .
\]
The image of the order in that component is \(A_W=\bigotimes_{i\in W}\mathcal O\) over \(\mathbf Z_p\), with \(\tau_i\) mapping to \(\pi_i\) in the indicated factor and to zero outside \(W\). Let \(\mathfrak n_W=(\pi_i:i\in W)\) for nonempty \(W\). Each \(\pi_i^{p-1}\) generates the same ideal as \(p\). We claim that \(I\) itself is a product in these rational coordinates, with factors
\[
              I_\varnothing=p^{\,t-(r-1)d}\mathbf Z_p,\qquad
              I_W=p^{(1-d)(r-|W|)}\mathfrak n_W^q \quad(W\ne\varnothing).
                                                                    \tag{7}
\]
Indeed at the trivial character only norms survive. The minimum cost is \(dq+(1-d)t\). It is realized on the trivial component alone by orienting the complete graph with every vertex of positive outdegree (start with a directed cycle). Use the outdegrees as norm exponents. Admissibility follows by counting edges, and every nontrivial character is killed.

On \(W\ne\varnothing\) a surviving monomial has norm support \(P\subseteq W^c\) and differences supported on \(W\). With \(j=|P|\) and \(l=|a|-j\), its value up to a unit is
\[
            p^{(1-d)j}p^l x^{q-l-|b|}\pi^b .
\]
The exponent \(q-l-|b|\) is nonnegative by (2). This proves containment in the predicted component. For surjectivity take \(P=W^c\), use each of its norms once and take any \(q\) differences on \(W\). Condition (2) holds since each active vertex can take one distinct edge to a fixed vertex of \(W\). This gives all the generators in (7), supported on subsets of \(W\). Having already isolated the empty component, subtract smaller components in order of increasing cardinality. Multiplication by \(R\) fills the component ideals. This proves (7) without assuming a product decomposition of \(R\).

## The character quotient

For \(m=|W|>0\) number the factors from one to \(m\). Use the first copy of \(\mathcal O\) as scalars. The normalization of \(A=A_W\) is \(B=\prod_{\alpha\in(\mathbf F_p^\times)^{m-1}}\mathcal O\), where \(\pi_j\mapsto\zeta_p^{\alpha_j}-1\) for \(j>1\). In \(B\) let \(u_j=\pi_j/\pi_1\). The products \(u^b=\prod_{j>1}u_j^{b_j}\) with \(b\in B_m\) give an \(\mathcal O\)-basis of \(B\). This follows by reducing modulo \(\pi\) and evaluating monomials on the product grid, a tensor of invertible Vandermonde matrices.

For any \(j\ge0\),
\[
 \mathfrak n^j=A\cap \pi^j B
       =\bigoplus_{b\in B_m}\pi^{\max(j,|b|)}\mathcal O u^b .      \tag{8}
\]
The equality at \(j=0\) follows from the tensor power basis. The containment in the intersection follows from valuations. Each basis generator of the intersection is a monomial of degree at least \(j\) in the \(\pi_i\), giving the reverse inclusion. The normalization of the ideal is \(\pi^j B\). This proves (5).

## The proper quotient calculation

All components except the full one are already detected integrally by killing a missing cyclic factor. By (7) we may subtract them. On the full component write \(A=A_V,\ \mathfrak n=\mathfrak n_V\), and identify \(\tau_i\) with \(\pi_i\). For each nonzero \(g=(g_i)\in\mathbf F_p^r\), the projection to the quotient by its span retains just the factors on which \(\prod (1+\pi_i)^{g_i}=1\). Write \(A_g\) for the image of \(A\) there. Only these cyclic kernels need be tested. The product decomposition (7) shows the condition there is membership in the image of \(\mathfrak n^q\). Use
\[
   N_g=1+g+\cdots+g^{p-1}
\]
in multiplicative group-ring notation. On rational factors it is \(p\) times the projector onto the retained factors.

### Necessity

Take a passing full component \(z\). For every \(g\ne0\),
\(N_g z\in N_g\mathfrak n^q\). Summing the norms of the lines in the coordinate plane on the first two axes gives \(p+N_{\rm plane}\), acting by \(p\) on full support. Hence \(u=pz\in\mathfrak n^q\). By (8) and the character test we even have \(u\in\mathfrak n^{q+p-1}\). In particular its reduction lies in degrees at least \(q+p-1\) of
\[
               \bar A=\mathbf F_p[X_1,\ldots,X_r]/(X_i^{p-1}),
                         \qquad \pi_i\mapsto X_i .
\]
The map from passing classes \(z\bmod\mathfrak n^q\) to \(\bar u\) is injective. If \(z\in A\) then (8) and the character test give \(z\in\mathfrak n^q\).

We have \(N_g u=0\) modulo \(pA\) for every \(g\). In \(\bar A\) the first possible homogeneous part of that norm in degree \(p-1\) is \((\sum g_i X_i)^{p-1}\). These forms span the degree-\((p-1)\) part. Indeed the multinomial coefficients are units and the coefficient functions of \(g\) are independent by polynomial interpolation with individual degrees less than \(p\). The lowest nonzero homogeneous part of \(\bar u\) must therefore be killed by every monomial of degree \(p-1\). In a truncated polynomial algebra of top degree \(rc\) this forces degree at least \(rc-(p-2)=L\). Otherwise choose a degree-\((p-1)\) submonomial of the complement of a term in the top monomial. Multiplication cannot cancel that surviving term.

Consider now degree \(L\). On the quotient given by \(\sigma_i=\sigma_j^\lambda\), \(1\le\lambda<p\), the image order is the tensor on the other \(r-1\) positions, since nontriviality at \(j\) implies it at \(i\). The image of \(u\) must vanish modulo \(p\). A degree-\(L\) term can survive only if all exponents outside \(i,j\) equal \(c\), with the two remaining exponents summing to \(c\). Substitution \(X_i=(1+X_j)^\lambda-1\) gives the top term with coefficient \(\lambda^{a_i}\) for exponent \(a_i\). Vanishing for all \(\lambda\) forces all these coefficients separately to vanish by Vandermonde. Thus the allowed degree-\(L\) terms are exactly subject to the additional support restriction in (6). Taking deficits from \((c,\ldots,c)\) gives the upper bound there.

### Sufficiency

Let \(u=\prod\pi_i^{c-b_i}\) for \(b\in\mathcal D\). Its degree \(s\) is at least both \(L\) and \(q+p-1\). To project \(u/p\), a one-coordinate kernel leaves no full-support factor. For every other kernel eliminate one variable \(\pi_j\) with \(g_j\ne0\) by
\[
                  \pi_j=\prod_{i\ne j}(1+\pi_i)^{a_i}-1=:F,
       \qquad a_i\equiv -g_i/g_j\bmod p,\quad 0\le a_i<p .
\]
All surviving variables belong to the image of \(\mathfrak n\). Each term now has degree at least \(s\) in \(r-1\) variables. If its degree is larger than \(L\), some exponent is at least \(p-1\). Divide by \(p\) there using that \(\pi_i^{p-1}/p\) is a unit in its own cyclotomic factor. The result has degree at least \(s-(p-1)\ge q\) in the ideal filtration.

It remains to handle the top monomial of degree \(s=L\) in those \(r-1\) variables. With just two coordinates in the kernel generator it cannot occur by the support condition. With at least three coordinates, \(F\) has at least two linear coefficients which are units. Pick a mixed degree-\((p-1)\) term of its linear part raised to \(p-1\), with exponents \(p-2,1\). Its coefficient is a unit. Multiply \(F^{p-1}\) by the complementary monomial to the top monomial on the \(r-1\) variables. The result divided by \(p\) belongs to the image of \(\mathfrak n^{L-(p-1)}\), since \(F=\pi_j\) in the image order. Every other term after division already belongs to that same ideal by the excess exponent argument. Subtraction and division by the unit coefficient give the required top monomial divided by \(p\). This proves sufficiency. The reductions of the stated \(u\)'s are linearly independent, proving (6).
