# What proper sections and cyclotomic specializations miss

## Result and conventions

Let $p$ be odd, $r\ge 1$, and $E$ the extraspecial group of exponent $p$ and order $p^{1+2r}$. It is the central product of $r$ Heisenberg groups. Use generators $x_i,y_i,z$ of order $p$, with $[x_i,y_i]=z$ and all other basic commutators trivial. Here $[a,b]=aba^{-1}b^{-1}$. Write $Z=\langle z\rangle$. Set

$$
G=E\times C_M,\qquad M=p^N,\quad N\ge1,\quad m=M/p,\quad C_M=\langle t\rangle.
$$

Use $O=\mathbb Z_p[\zeta]$ for a primitive $p$th root of unity $\zeta$, $\pi=\zeta-1$, $B=O[C_M]$, $T=t-1$. Let $D(G)$ be the quotient of the units of the maximal **central** order in $\mathbb Q_p[G]$ by reduced norms of $\mathbb Z_p[G]^\times$. We view a unit as a Galois-equivariant family of determinants indexed by absolutely irreducible representations. Thus $D(G)=K_0(\mathbb Z_p[G],\mathbb Q_p)_{\mathrm{tors}}$ by the standard local description in [Johnston–Nickel, §3](https://arxiv.org/abs/1210.8298). The argument below can also be read entirely in terms of determinants.

A restriction to $J$ evaluates the tuple at representations induced from $J$, extending tuples multiplicatively over direct sums. Passage to a quotient evaluates on inflated representations. A proper section means $J/L$ with $L\triangleleft J\le G$ and $|J/L|<|G|$. A cyclotomic test at $\xi^M=1$ applies $t\mapsto\xi$ and asks for a **single** unit in $\mathbb Z_p[\xi][E]$ giving the resulting tuple on all irreducibles of $E$. It keeps the integral group ring of $E$ intact.

**Theorem 1.** Normalize a class killed by $G/Z$ to have every linear coordinate $1$. Record the remaining coordinates as one element $s\in\mathbb Q_p(\zeta)[C_M]^\times$ as described below.

1. The class is zero exactly when $s\in 1+p^r\pi B$. It vanishes on all abelian subgroups exactly when $s\in 1+\pi B$. It vanishes on all proper subgroups exactly when $s\in 1+p^{r-1}\pi B$.
2. Put $A=B/pB=\mathbb F_p[\pi,T]/(\pi^{p-1},T^M)$. In the last subgroup write $s=1+p^{r-1}\pi b$. The class determines $\bar b\in A$ and conversely. Write $Y=t^m-1=T^m$ in $A$ and
   $$
   \bar b=\sum_{l=0}^{p-1}b_l(T)Y^l,\qquad
   b_l\in (\mathbb F_p[\pi]/\pi^{p-1})[T],\quad \deg_T b_l<m.
   $$
   The kernel of all proper sections is given by $b_l\equiv0\bmod\pi^{p-1-l}$ for every $l$. It is elementary abelian of rank $mp(p-1)/2$.
3. Adding **all** cyclotomic tests leaves precisely the additive ideal
   $$
   T^{(p-1)m}A,\qquad \dim_{\mathbb F_p}=(p-1)m.
   $$


The joint kernel therefore survives both the proper sections and the separate noncommutative integral tests at every root, even at the full conductor. For $N=0$, i.e. $G=E$ alone, the proper-section kernel is $(1+p^{r-1}\pi O)/(1+p^r\pi O)$ of rank $p-1$. Testing at $t=1$ then trivially kills the whole kernel. The case $r=1,p=3,N=0$ of the proper-section result was already computed in [Wu–Peng, §8](https://zenodo.org/records/25698968). See [Johnston–Nickel, §7.3](https://arxiv.org/abs/1703.06803) for earlier noninjectivity.

## 1. Normalization and the determinant ideal

For a nontrivial central character $z\mapsto\zeta^j$ there is one irreducible $\rho_j$ of degree $p^r$. It is the tensor product of $r$ copies of the shift and diagonal model on vectors $e_u$, $u\in\mathbb F_p$, with $x e_u=e_{u+1}$ and $y e_u=\zeta^{-ju}e_u$. The commuting diagonal matrices separate the basis vectors, and translations act transitively. The trace is $p^r\zeta^{ja}$ at $z^a$ and zero off $Z$. The degrees of these and the $p^{2r}$ linear characters have squares summing to $|E|$. In particular the nonlinear part of $\mathbb Q_p[E]$ is $M_{p^r}(\mathbb Q_p(\zeta))$. One can check surjectivity after scalar extension using the matrix units from the diagonal projections and shifts. For $G$ we tensor with $\mathbb Q_p[C_M]$. The coordinate at $\rho_j\otimes(t\mapsto\xi)$ is $\sigma_j(s)(\xi)$, where $\sigma_j$ acts on **coefficients only** by $\zeta\mapsto\zeta^j$.

The integral group rings of the finite $p$-groups here are local. Modulo the coefficient maximal ideal the augmentation ideal is nilpotent, and a lift of a unit is a unit by completeness. Thus a unit from the abelian quotient lifts, giving the normalization. Stable invertible matrices add no determinants because elimination over a local ring reduces them to diagonal units and elementary matrices.

Here is a version of the computation also covering the central quotients. Suppose $R$ is the ring of integers of a finite extension of $\mathbb Q_p$, or such a ring with a finite abelian $p$-group adjoined. Use central coefficient ring

$$
B'=R\otimes_{\mathbb Z_p} O
\quad\text{or}\quad
B'=(R\otimes_{\mathbb Z_p}O)[u]/(u^e-\zeta^j)
$$

in the nonlinear block, where $e$ is a $p$-power. The second case comes from adjoining a central element $u$ with $u^e=z^j$. The underlying group contains $E$ since it is a central product with a cyclic group (or a direct product if $j=0$). All the coefficient rings are finite free over $\mathbb Z_p$, complete, and $p$ and $\pi$ are non-zero-divisors. The same calculation works coefficientwise over $\mathbb Z_p[[T]]$.

A unit with all linear determinants $1$ maps to the identity after killing $z$, since all characters of the resulting abelian group separate its group algebra in characteristic zero. Hence it equals $1+(z-1)a$. Write $A_0=\rho_1(a)$ in the shift model, with the new central variables acting formally. Every $\operatorname{tr}(A_0^i)$ is in $p^rB'$ by the trace formula. For $1\le i\le p^r$ the Newton identities for the elementary coefficients $e_i$ give $i e_i\in p^rB'$. Thus

$$
\pi^i e_i\in p^r\pi B',\qquad i-1\ge (p-1)v_p(i).
$$

This proves necessity for $\det(1+\pi A_0)$. For sufficiency put

$$
f(V)=\frac{(1+V)^p-V^p-1}{p}\ \in\ V+V^2\mathbb Z_p[V].
$$

For $V\in\pi B'$ take a central lift $\widetilde V$ in the ideal $(z-1)$ by lifting $V/\pi$ and multiplying by $z-1$. Then $1+\widetilde V(1-x_1)$ has linear coordinates $1$ and nonlinear determinant

$$
\big((1+V)^p-V^p\big)^{p^{r-1}}=(1+p f(V))^{p^{r-1}}.
$$

The power series inverse of $f$ exists over $\mathbb Z_p$ and converges on $\pi B'$. The logarithm and exponential identify $1+p\pi B'$ with $p\pi B'$ because $p$ is odd. Taking the $p^{r-1}$th power consequently gives all of $1+p^r\pi B'$. This proves the lifting criterion, including its claimed base changes.

## 2. Restrictions

An abelian subgroup of $E$ projects to a totally isotropic subspace of $E/Z$ for the symplectic commutator pairing. A maximal abelian subgroup $L$ contains $Z$ and corresponds to a Lagrangian. Every character of $L$ nontrivial on $Z$ induces the single $\rho_j$ with that central character, by Frobenius reciprocity and the trace formula. Characters trivial there induce sums of linears. Restriction to $L\times C_M$ thus gives $1$ on the trivial central branch and $s$ on the other, independent of the extension of the central character. In the abelian group ring this is a unit exactly for $s\in1+\pi B$. Indeed the kernel of augmentation on the $Z$ factor is $(z-1)$ and its image at $\zeta$ is $\pi B$. Conversely lifting in this factor gives the unit. Every abelian subgroup is contained in one of these products.

A maximal subgroup of $G$ has index $p$ and contains $Z$. If its projection to $E$ is proper it has the form $E_0\times C_M$ for the inverse image $E_0$ of a hyperplane. For $r=1$ this was just treated. For $r>1$ a symplectic basis exhibits $E_0$ as $E_{r-1}\times C_p$, with $E_{r-1}$ extraspecial of rank parameter $r-1$ and $C_p$ the extra radical line. Each nonlinear character with specified central and radical character induces $\rho_j$ by degree and central character, and linear characters induce sums of linears since they kill $Z$. Section 1, or passage to the quotient killing the radical line followed by the same lift, gives exactly $s\in1+p^{r-1}\pi B$.

The other maximal subgroups $J$ project onto $E$. They are kernels of $\lambda\eta$, with $\lambda$ linear on $E$ and $\eta$ of order $p$ on $C_M$. There need be no direct-product splitting. The central kernel of the projection is $\langle t^p\rangle$, and $[J,J]=Z$. Every character of $J$ with nontrivial central character on $Z$ occurs as the restriction of some $\rho_j\otimes\psi$. Each such restriction is irreducible since its matrices are the full $E$ action up to scalars. Inducing back gives the $p$ twists by $(\lambda\eta)^i$. Twisting $\rho_j$ by a linear character of $E$ leaves its isomorphism class unchanged. The restricted nonlinear coordinate is therefore

$$
\operatorname{Norm}_{B/O[\langle t^p\rangle]}(s),
$$

and the linear values are $1$. Write $s=1+p^{r-1}\pi b$. Multiplication by any element of $B$ in the basis $1,t,\ldots,t^{p-1}$ has trace divisible by $p$. Newton's identities give a factor $p$ in each elementary coefficient of degree $1,\ldots,p-1$, and $(p^{r-1}\pi)^p$ belongs to $p^r\pi O$. The norm is in $1+p^r\pi O[\langle t^p\rangle]$. To lift it, choose a noncentral $x\in E$ killed by $\lambda$, so $(x,1)\in J$. In each $\rho_j$ it has every $p$th root as eigenvalue with multiplicity $p^{r-1}$ by the trace formula. The explicit unit of §1 uses only $x,z,t^p$ and realizes precisely this norm. This proves the proper-subgroup test without assuming a splitting.

## 3. Quotients and roots of unity

For a nontrivial normal subgroup $U$, any noncentral element of $U$ has commutators generating $Z$, so either $Z\subset U$ or $U$ is central. In the latter case $U$ contains an order-$p$ line, necessarily of the form $t^m=z^j$ if $Z$ is absent. The tests for these $p$ central quotients are sufficient, by transitivity of the quotient maps. Section 1 applies with $e=m$. The condition on $\bar b$ is vanishing in

$$
(\mathbb F_p[\pi]/\pi^{p-1})[T]/(T^m-((1+\pi)^j-1)),\qquad j=0,\ldots,p-1.
$$

Write $c_j=((1+\pi)^j-1)/\pi$, using the polynomial quotient before reduction. Each displayed ring is free on $1,\ldots,T^{m-1}$, and the evaluations are $\sum_l \pi^l b_l c_j^l$. The Vandermonde matrix $(c_j^l)$ is invertible as $c_j\bmod\pi=j$. Hence precisely $\pi^l b_l=0$ is required. The number of free $\mathbb F_p$ coefficients is $m\sum_{l=0}^{p-1} l$. Multiplication acts on $\bar b$ by $b\oplus b'=b+b'+p^{r-1}\pi bb'$ modulo $p$. Even for $r=1$ the quotient has exponent $p$ by the binomial theorem and $\pi^p O=p\pi O$. This proves the rank assertion and accounts for all proper sections.

For a primitive root of order $p^k$ put $O_k=\mathbb Z_p[\xi]$ and $d_k=\varphi(p^k)$, including $O_0=\mathbb Z_p$, $d_0=1$. By §1 the test is

$$
 b(\xi)=0\quad\text{in}\quad (O\otimes_{\mathbb Z_p}O_k)/p.
$$

It is essential to keep the tensor product. Multiplying the two cyclotomic coefficient rings inside a fixed algebraic closure would lose conditions. The cyclotomic polynomial at $1+T$ reduces to $T^{d_k}$, so all tests together require exactly $\bar b\in T^{d_N} A$. This implies all quotient conditions above and the ideal has square zero, giving the additive law. When $G=E$ alone, every nontrivial normal subgroup contains $Z$. The same hyperplane and normalized determinant arguments give the asserted rank $p-1$.

## 4. The compatible limit

Keep $E$ fixed. For normalized data $s=1+p^{r-1}\pi b$ with $b\in O[[T]]$, a simultaneous determinant over $\mathbb Z_p[[T]][E]$ exists precisely when $b\in pO[[T]]$. Necessity and sufficiency follow from §1. Testing all $p$-power roots of **unbounded** order suffices because $\bigcap_N T^{d_N}(O/p)[[T]]=0$. For any fixed $N$ it misses exactly the indicated part of the reduction at layer $N$. In particular the finite-layer obstruction is consistent with descent using the entire tower. The [arithmetic examples](arithmetic.md) show why a fixed truncation cannot replace that infinite family uniformly.
