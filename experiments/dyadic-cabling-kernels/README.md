# The successive kernels of even cabling in algebraic knot concordance

Let $\mathcal G$ be Levine's integral algebraic concordance group of classical knots in $S^3$. Let $C_w$ denote the endomorphism induced by taking the $(w,1)$-cable, for $w\ge1$. For **each** $N=2^s$, $s\ge1$, the quotient

$$
                 \ker C_N / \ker C_{N/2}
$$

contains a direct summand isomorphic to $\bigoplus_{j\ge1}\mathbb Z/2$. Its generators can be represented by hyperbolic arborescent knots of unknotting number one. For each generator the winding numbers at which the cable is algebraically slice are precisely the multiples of $N$. At every other winding a Fox–Milnor factorization already fails. Thus a single change of crossing in the companion can remove an obstruction persisting through arbitrarily many doublings of the winding.

## Reusable core & next barrier

Construct a primitive element $\alpha=\gamma^N$ for a number field containing the $N$-th roots of unity. The unique embedding taking $\alpha$ to its inverse sends $\gamma$ to $-\gamma^{-1}$. Inversion therefore preserves every rational orbit of $m$-th roots for $m\mid N/2$, and exchanges the orbits in pairs for $m=N$. Normalization at 1 makes the orbit polynomial realizable by knots. An odd-degree field norm transports the parity obstruction to all positive windings. The same $\gamma$ gives a metabolizer for twice any realizing algebraic concordance class.

The next geometric question is whether a realizing knot admits a rational slice disk of complexity *equal* to $N$. We prove that every such disk must have complexity divisible by $N$. At the first algebraically admissible winding the proof leaves geometric sliceness and ribbonness undecided.

## Exact statement

Write $\Lambda=\mathbb Q[t,t^{-1}]$, with $t^*=t^{-1}$. The Fox–Milnor condition on a knot polynomial means equality to $f(t)f(t^{-1})$ up to a unit $\pm t^e$, with $f\in\mathbb Z[t,t^{-1}]$. The order of the rational Alexander module is read up to a unit in $\Lambda$. A prime is reciprocal if its image under $*$ is an associate.

**Theorem.** For each $N=2^s\ge2$ put $M=\max(4,N)$ and $D=2N\varphi(M)$. There are infinitely many distinct primitive, reciprocal, irreducible $\Delta_j\in\mathbb Z[t]$ of degree $D$ with $\Delta_j(1)=1$. Choose any $K_j$ realizing each polynomial. Then

1. $[K_j]$ has order two in $\mathcal G$. For every $w\ge1$, the following are equivalent: $N\mid w$, the $(w,1)$-cable of $K_j$ is algebraically slice, and $\Delta_j(t^w)$ passes Fox–Milnor.
2. The classes $[K_j]$ split off the indicated countable direct sum in $\ker C_N/\ker C_{N/2}$.
3. If the $(w,1)$-cable bounds a locally flat disk in a rational homology four-ball, the meridional complexity $c$ of that disk satisfies $N/\gcd(N,w)\mid c$. In particular $N\nmid w$ excludes topological sliceness in $B^4$, smooth sliceness and ribbonness.
4. At every $j$ one may choose $K_j$ hyperbolic and arborescent with genus $D/2$ and unknotting number one.

In particular, for *all* positive $a,b$,

$$
         \ker C_a\subseteq\ker C_b
         \quad\Longleftrightarrow\quad v_2(a)\le v_2(b).
$$


## Construction of the field and polynomial

Fix a primitive $M$-th root of unity $\zeta$. In $F=\mathbb Q(\zeta)$ write a bar for complex conjugation. Choose any prime $p$ dividing $2^{M/2}+1$. The order of 2 modulo $p$ is $M$, since $M$ is a power of two and $2^{M/2}\equiv-1\bmod p$. Thus $p$ is odd and splits completely in $F$. The Galois group acts freely and transitively on the primes over $p$. Choose one such prime $P$, so $P\ne\bar P$. Choose $A\in\mathbb Z[\zeta]$ congruent to 1 at $P$, of valuation one at $\bar P$, and a unit at every remaining prime over $p$. For instance, the Chinese remainder theorem gives a solution equal to $p\bmod\bar P^2$ and to 1 modulo every other prime over $p$.

For $j=1,2,\ldots$, set $b=pj$ and

$$
 h_j(T)=T^N+(T^N-1)\{A T^N-\bar A+b(T^{N-1}+T)\}.
$$

The leading and constant coefficients are $A,\bar A$. Modulo $P$ the polynomial is $T^{2N}$, and $v_P(\bar A)=1$. Eisenstein over the local discrete valuation ring proves irreducibility in $F[T]$. Two further identities are

$$
 h_j(\xi)=1\quad(\xi^N=1),\qquad
 T^{2N}h_j(-1/T)=\overline{h_j}(T).
$$

If $\gamma$ is a root, the second identity gives an automorphism $\tau$ of $E=F(\gamma)$ acting by the bar on $F$ and taking $\gamma$ to $-1/\gamma$. Indeed this gives an embedding by irreducibility, its image generates $E$, and its square fixes both generators.

**Separation.** Suppose $h_k(T)$ and $\rho(h_j)(\eta T)$ are proportional for $\rho\in\operatorname{Gal}(F/\mathbb Q)$ and $\eta^N=1$. Since $\eta^{2N}=1$, the constant-to-leading ratio $\bar A/A$ is fixed by $\rho$. Its valuations above $p$ are $+1$ at $P$, $-1$ at $\bar P$, and zero at the others. Hence $\rho(P)=P$ and $\rho=1$. The leading coefficients force proportionality constant one. The coefficient at $T^{2N-1}$ is $pj$, doubled when $N=2$; comparing it gives $k=j\eta^{-1}$, hence $k=j$ and $\eta=1$.

The embeddings of $E$ are described by a choice of $\rho$ on $F$ and a root of $\rho(h_j)$. If two images of $\gamma$ have the same $N$-th power, they differ by some $\eta\in\mu_N\subset F$. The corresponding rotated irreducibles have a common root, hence are proportional. Applying the inverse coefficient automorphism reduces to the separation argument. Thus all $D=[E:\mathbb Q]$ images of $\gamma^N$ are distinct, and $E=\mathbb Q(\alpha)$ for $\alpha=\gamma^N$. The same argument separates images from different $j$. In particular $\tau$ is the unique embedding taking $\alpha$ to $\alpha^{-1}$.

Set

$$
 \Delta_j(S)=\operatorname{Norm}_{F/\mathbb Q}
                 \big(\operatorname{Res}_T(T^N-S,h_j(T))\big),
$$

where the outer norm multiplies the coefficient-conjugate polynomials. Its coefficients are rational algebraic integers. Its degree is $D$ and its roots are the distinct conjugates of $\alpha$: the inner resultant is $A^N\prod_{h_j(x)=0}(S-x^N)$, since $2N$ is even. At $S=1$ the other product formula for the resultant gives $\prod_{\xi^N=1}h_j(\xi)=1$. Thus $\Delta_j$ is primitive and irreducible. Inversion preserves its roots by $\tau$; evaluating at 1 fixes the scalar in the reciprocal identity. These polynomials are pairwise distinct by separation.

## Reciprocal factors at every winding

For $m\mid N$, the $m$ roots over $\alpha$ are $\beta_\xi=\xi\gamma^{N/m}$, $\xi\in\mu_m$. Each lies in $E$ and generates it since $\beta_\xi^m=\alpha$. No two have the same rational orbit: an embedding taking one to another would fix $\alpha$. They therefore give all $m$ irreducible factors of $\Delta_j(t^m)$, each of degree $D$ and multiplicity one.

An embedding carrying $\beta_\xi$ to $\beta_\eta^{-1}$ must carry $\alpha$ to its inverse, so it must be $\tau$. Directly,

$$
                  \tau(\beta_\xi)=(-1)^{N/m}\beta_\xi^{-1}.
$$

Consequently all $m$ primes are reciprocal when $m<N$. At $m=N$ the reciprocal partner has index $-\xi$, and the two factors are distinct. No factor becomes reciprocal in any further substitution at this level: a root conjugate to its inverse would have a power at level $N$ conjugate to its inverse.

For $N\nmid w$, write $w=mu$ with $m=2^{v_2(w)}<N$ and $u$ odd. Take the field norm from $\mathbb Q(t)$ to $\mathbb Q(z)$ where $z=t^u$. Inversion on the larger field restricts to inversion on the smaller field, so it commutes with this norm (for instance by the determinant definition). Were $\Delta_j(t^{mu})$ a reciprocal norm up to a Laurent unit, then $\Delta_j(z^m)^u$ would be one as well. The norm of a Laurent unit is a Laurent unit. At any reciprocal irreducible of $\Delta_j(z^m)$ the valuation on the left is $u$, while every $g g^*$ in the rational function field has even valuation there. This proves Fox–Milnor failure for every such $w$.

## Algebraic concordance and disks

Use the faithful description of the integral algebraic concordance group of knots by rational Blanchfield Witt classes. A nonsingular linking form pairs the primary summand of a prime only with the primary summand of its reciprocal: coprime annihilators on the two sides force the pairing to vanish by Bézout. When there are no reciprocal primes, the sum of one primary summand from each dual pair is its own annihilator. It follows that $C_w[K_j]=0$ for every multiple of $N$. Algebraic sliceness implies the integral Fox–Milnor factorization, by the block determinant of a metabolic Seifert matrix. Together with the odd-degree norm argument this proves the winding equivalences.

At $w=1$ the rational Alexander module has order the irreducible $\Delta_j$, hence is one dimensional over $E=\Lambda/(\Delta_j)$, identifying $t$ with $\alpha$. In the Blanchfield form $B$ the adjoint scalar of multiplication by $x\in E$ is $\tau(x)$: take a Laurent representative in $t$ and use sesquilinearity. Since $\gamma\tau(\gamma)=-1$, $B(\gamma v,\gamma w)=-B(v,w)$. In $B\oplus B$ the graph of multiplication by $\gamma$ is isotropic and equals its own annihilator: orthogonality of $(u,v)$ to every $(x,\gamma x)$ is equivalent to $u+\tau(\gamma)v=0$, or $v=\gamma u$. Thus $2[K_j]=0$, and the failed Fox–Milnor test gives exact order two.

For each $j$ select a reciprocal prime $Q_j$ of $\Delta_j(t^{N/2})$. The choices for different $j$ are coprime because their parent polynomials are coprime and Bézout identities survive substitution. The parity of the multiplicity of any reciprocal prime in the Alexander polynomial defines a character of $\mathcal G$: direct sum multiplies orders and a metabolic class has even valuation. Apply all the $Q_j$-characters after $C_{N/2}$. This gives a map from $\ker C_N/\ker C_{N/2}$ to $\bigoplus_j\mathbb Z/2$, since every polynomial has finite support. It takes $[K_j]$ to the $j$-th basis vector. The order-two classes therefore define a section. Finally $C_u C_v=C_{uv}$ by substitution on Blanchfield forms. Odd cabling is injective by Cha–Livingston–Ruberman, Theorem 6, so $\ker C_a=\ker C_{2^{v_2(a)}}$. The strict inclusions just proved give the claimed criterion for inclusion.

A rational slice disk has complexity $c$ if a meridian represents $c$ times a generator, up to sign, in the free quotient of the first integral homology of its exterior. Puncturing it gives a rational concordance to the unknot of the same complexity. Cochran–Franklin–Hedden–Horn's twisted Fox–Milnor formula at that complexity forces $\Delta_j(t^{wc})$ to be a reciprocal norm over $\mathbb Q$ up to a Laurent unit. The odd-degree argument above detects failure already over $\mathbb Q$, so $N\mid wc$. In $B^4$ a slice disk has $c=1$. Finally $t^{-D/2}\Delta_j(t)$ meets Stoimenow's realization hypotheses. Theorem 3.1 gives genus $D/2$, arborescency, and unknotting number at most one. Degree $D\ge8$ excludes the unknot and trefoil polynomials, giving hyperbolicity and unknotting number exactly one.

[Primary sources, comparison and verification](audit.md) · [Opening literature search](opening-prior-work.md) · [Construction-specific literature search](prior-work.md) · [Exact polynomial verifier](verify_cabling_orbits.py)
