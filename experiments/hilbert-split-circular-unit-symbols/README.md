# Higher circular-unit residue symbols at principal auxiliary primes

For an odd prime $p$, write $K=\mathbf Q(\zeta_p)$ and $k=K^+$. The classical circular-unit test for Vandiver uses auxiliary prime ideals to detect global $p$th powers. Searching for an auxiliary ideal via an element of prime norm forces that ideal to be principal. What information survives if the auxiliary ideals must be principal in $K$? We determine the joint distribution at **every** power of $p$. On each character line, once the unrestricted test gives a nontrivial symbol, principality removes exactly one base-$p$ digit if a primitive global unit on the line is locally a $p$th power, and otherwise preserves the whole distribution. We identify where each unramified character first appears and characterize the circular-unit index in terms of these fields and local powers. At $p=37$ we give two explicit integral circular units with the same local depth. One is a global $37$th power and the other is globally primitive at $37$. Their joint higher symbols at principal primes are independent and identically distributed at every level.

## Reusable core & next barrier

Over the field of $p^m$th roots of unity, the Galois group of the division field is an abelian group of translations. Over $K$ the cyclotomic scalar $1+p$ acts on these translations. Inertia at $p$ projects onto that scalar group. Killing inertia therefore kills all translations divisible by $p$. Complex conjugation separates the surviving translations from the totally ramified cyclotomic factor. This identifies the maximal unramified subfield using only first radicals of real units. For circular units those radicals can first appear **above level one**, at a height determined by global divisibility.

The identity for the character indices also applies to any positive index at a hypothetical counterexample. Using it requires determining the unramified subfield at the relevant division level. Proving that all those indices vanish for every $p$ still requires global information. The results give no new range of verified primes. See the [primary-source comparisons and independent reviews](audit.md).

## Lattices, symbols and the distribution

Let $E=\mathcal O_k^\times/\{\pm1\}$ and let $C\subset E$ be the real circular units modulo sign. Roots of signs cause no ambiguity at odd powers. Write $\Delta=\operatorname{Gal}(K/\mathbf Q)$ and $\omega$ for the Teichmüller character. Throughout, $\chi$ ranges over the nontrivial even characters of $\Delta$ with values in $\mathbf Z_p^\times$. Write $E_\chi=e_\chi(E\otimes\mathbf Z_p)$ and similarly for $C$. Each $E_\chi$ is a free line over $\mathbf Z_p$. Indeed $C$ has finite index in $E$ and is the augmentation representation of $\operatorname{Gal}(k/\mathbf Q)$ as a lattice. The character projectors are integral at $p$. Put $C_\chi=p^{s_\chi}E_\chi$. The circular-unit index formula gives $v_p(h_k)=\sum_\chi s_\chi$. We use character indices of the **unit quotient** throughout. [Schoof, §2](https://reneschoof.github.io/realcyc.pdf)

Let $\lambda$ be the unique prime above $p$, using the same letter for its contraction. Map units to the pro-$p$ completion of $\mathcal O_{k_\lambda}^\times$. Define $b_\chi$ as the greatest $b$ for which the image of a generator of $C_\chi$ is divisible by $p^b$, allowing $\infty$. The local real unit module is torsion-free after pro-$p$ completion, since $k_\lambda=\mathbf Q_p(\zeta_p)^+$ has no $p$-power roots of unity. Thus $b_\chi\ge s_\chi$, and $b_\chi>s_\chi$ exactly when the image of a generator of $E_\chi$ is divisible by $p$. Passage to $K_\lambda$ gives the same power test on real units by the norm and the fact that $2$ is invertible. Set

$$
d_\chi=s_\chi+\mathbf1_{\{b_\chi>s_\chi\}}=\min(s_\chi+1,b_\chi).
\tag{1}
$$

In classical terms, if $W_\chi$ is the corresponding line of principal local units, then $b_\chi=v_p[W_\chi:\overline{C_\chi}]=v_p(L_p(1,\chi))<\infty$. The difference $b_\chi-s_\chi$ is $v_p[W_\chi:\overline{E_\chi}]$. Interpolation modulo $p$ gives $L_p(1,\omega^i)\equiv-B_i/i\bmod p$ for $i=2,4,\ldots,p-3$. In particular, when Vandiver holds at $p$, the lines losing a digit are precisely its irregular indices. We use the local-power definition of $b_\chi$ so the distribution has a proof independent of the analytic formula. [Marshall, p. 12](https://www.impan.pl/shop/en/publication/transaction/download/product/83108#page=12), [Washington, Theorem 1 and proof](https://doi.org/10.1215/ijm/1256047937)

Fix $m\ge1$, put $F_m=\mathbf Q(\mu_{p^m})$, and count degree-one prime ideals $P$ of $F_m$ by norm, omitting the prime above $p$. For $q=NP$ the symbol of a unit $u$ is the unique root of unity in $\mu_{p^m}$ reducing to $u^{(q-1)/p^m}\bmod P$. Choose a primitive $p^m$th root of unity to identify this group additively with $R_m=\mathbf Z/p^m$. The symbol extends linearly to the $p$-adic unit lattice modulo $p^m$. Choose a generator of each $C_\chi$ and let $x_\chi(P)\in R_m$ be its symbol. Different generators multiply coordinates by units.

**Principal-prime distribution.** Condition on $P\cap K$ being principal. Then $x(P)$ is uniform on the product

$$
\prod_\chi p^{d_\chi}R_m .
\tag{2}
$$

Here a subgroup with exponent at least $m$ is zero. Uniformity means equal conditional natural density for each vector, including independence between characters. Without the principality condition the product has exponents $s_\chi$. Requiring complete splitting in any fixed finite everywhere-unramified Galois extension of $K$ that contains its Hilbert class field gives exactly (2) again. The same conclusion holds if that extension contains just the maximal unramified elementary abelian $p$-extension. Prime ideals of $F_m$ specify the embedding of the roots of unity in each residue field.

For example, when $b_\chi=1$, the two index values $s_\chi=0,1$ give the very same marginal distribution at principal primes for every $m$. When $b_\chi\ge2$, a principal prime with a nontrivial $p^2$-symbol on $C_\chi$ exists exactly when $s_\chi=0$. More generally, when $b_\chi\ge j+1$, existence of a nontrivial $p^{j+1}$-symbol at a principal prime is equivalent to $s_\chi<j$, for $j\ge1$. These are statements about the indicated symbol distribution. Other information, including the ideal class of an unrestricted auxiliary prime, can distinguish cases with equal distributions.

## Which radicals survive unramified splitting?

For $B=E$ or $C$ put $T_m(B)=F_m(B^{1/p^m})$ and let $U_m(B)$ be its maximal everywhere-unramified subextension over $K$. In $E/pE$ define

$$
V=\ker(E/pE\longrightarrow K_\lambda^\times/K_\lambda^{\times p}),\qquad
D_m(B)=\{\bar u:p^{m-1}u\in B+p^mE\}.
$$

The last expression uses additive lattice notation. Then

$$
U_m(B)=K\big((D_m(B)\cap V)^{1/p}\big).
\tag{3}
$$

At level one this is the classical primary-unit criterion. At every higher level we still have $U_m(E)=K(V^{1/p})$. The Galois group in (3) is elementary abelian, with complex conjugation acting by inversion. For $B=C$, its $\omega\chi^{-1}$-component first becomes nonzero at level

$$
\tau_\chi=
\begin{cases}
s_\chi+1,& b_\chi>s_\chi,\\
\infty,& b_\chi=s_\chi .
\end{cases}
\qquad
s_\chi=\min(b_\chi,\tau_\chi-1).
\tag{4}
$$

Use $\infty-1=\infty$. For each $j\ge1$, $s_\chi\ge j$ if and only if $b_\chi\ge j$ and the $\omega\chi^{-1}$-component of $\operatorname{Gal}(U_j(C)/K)$ vanishes. This characterizes the index at a specified level. Computing the vanishing component is a global field problem. A finite list of trivial residue symbols does not establish its vanishing.

**Proof of (3).** Write $T=T_m(B)$, $A=\operatorname{Gal}(T/F_m)$ and $\Gamma=\operatorname{Gal}(F_m/K)$. A real unit that is a $p^m$th power in $F_m$ has its unique real $p^m$th root in $F_m^+$. All conjugates of that root over $k$ are real and have the same $p^m$th power, hence coincide. The root lies in $k$ and is a unit. Thus Kummer duality identifies $A$ with the dual in $\mu_{p^m}$ of $(B+p^mE)/p^mE$. This injectivity and the resulting unrestricted Frobenius pairing also occur in [Schoof, Lemma 2.1 and Theorem 2.2](https://reneschoof.github.io/realcyc.pdf).

Conjugation by a lift of $\gamma\in\Gamma$ acts on $A$ by the cyclotomic scalar $\gamma$ because $\gamma$ fixes $B$. Fix an embedding of the division field in $\mathbf C$ and restrict ordinary complex conjugation to it. This involution $j$ acts on $A$ by inversion and trivially on $\Gamma$. In every coset above $\gamma$ there is a unique $j$-fixed lift. Indeed, if $jgj^{-1}=ag$ with $a\in A$, the lift $a^{1/2}g$ is fixed by $j$, with $a^{1/2}$ unique in $A$. The fixed lifts form a complement. For $m\ge2$, $1+p$ generates $\Gamma$.

At the unique prime of $K$ over $p$, inertia in $T/K$ maps onto $\Gamma$ since $F_m/K$ is totally ramified. Every unramified Galois quotient kills the normal closure of inertia. For an inertia element $g$ lifting $1+p$ and any $a\in A$, this normal closure contains $[g,a]=pa$ in additive notation. Every unramified Galois quotient kills $pA$ (also true at $m=1$). In the Kummer pairing, the annihilator of $pA$ is the $p$-torsion of the image of $B$ in $E/p^mE$. Writing these elements as $p^{m-1}u$ gives precisely $D_m(B)$. The fixed field of $pA$ is therefore $F_mK(D_m(B)^{1/p})$. Over $K$ it is abelian. Its two factors are linearly disjoint, as $j$ acts trivially on the Galois group of the first and by inversion on that of the second.

The maximal unramified subfield is $j$-stable. The two eigenspaces split since $p$ is odd, and the fixed cyclotomic factor has no nontrivial unramified subfield. A first radical of real units is unramified away from $p$ by the unit derivative criterion for $X^p-u$ there. If such a cyclic radical field is unramified at $\lambda$, then $\lambda$ actually splits there. Indeed the decomposition groups over the different primes above $\lambda$ coincide in the abelian extension over $K$. Complex conjugation preserves the unique base prime and carries its unramified Frobenius to the same Frobenius. Its action on the radical group inverts that element. The Frobenius therefore has order dividing both $2$ and $p$. Thus unramifiedness is equivalent to the local $p$th-power condition. The Kummer correspondence, applied to all radical lines of the elementary abelian extension, proves (3).

On the $\chi$-line, $D_m(C)$ is zero for $m\le s_\chi$ and is all of $E_\chi/pE_\chi$ thereafter. The latter line is in $V$ exactly for $b_\chi>s_\chi$. Its Kummer-dual character is $\omega\chi^{-1}$. This proves (4).

**Proof of (2).** For a finite everywhere-unramified Galois extension $N/K$, $F_m\cap N=K$ by total ramification. Galois correspondence in the direct product gives

$$
T_m(E)\cap F_mN=F_m\big(T_m(E)\cap N\big).
$$

Indeed every intermediate field of $F_mN/F_m$ has the form $F_mN'$ for a subfield $N'$ of $N$, recovered by intersection with $N$. When $N$ contains $U_m(E)$, the intersection on the right is exactly $U_m(E)$. In the abelian extension $T_m(E)/F_m$, the uniformly allowed Frobenius elements therefore pair trivially with $V$ at level one, and this is their only restriction. More explicitly, Chebotarev in $T_m(E)N/F_m$ conditioned on the identity in $\operatorname{Gal}(F_mN/F_m)$ gives a uniform distribution on the kernel. Its elements are central, since their components in the two factors are in the abelian group $\operatorname{Gal}(T_m(E)/F_m)$ and the identity, respectively. Restriction identifies that kernel with $\operatorname{Gal}(T_m(E)/F_mU_m(E))$. Degree-one primes of $F_m$ have density one. For the Hilbert class field the splitting condition on these primes is precisely principality of $P\cap K$.

A symbol on a generator of $E_\chi$ thus ranges over $pR_m$ if the line modulo $p$ belongs to $V$, and over $R_m$ otherwise. Distinct lines are independent by the direct-product Kummer pairing. Evaluating instead on the generator of $C_\chi$ multiplies that coordinate by $p^{s_\chi}$ times a unit. This proves (2), and the unrestricted law follows by taking $N=K$.

**The kernel for ordinary units.** Write $E_{\rm loc}=\{u\in E:u\in K_\lambda^{\times p}\}$ in multiplicative terms, so $E_{\rm loc}/pE=V$ in lattice notation. The units testing as $p^m$th powers at every degree-one auxiliary prime as in (2) whose contraction to $K$ is principal are precisely

$$
p^{m-1}E_{\rm loc}\ \subset E .
\tag{5}
$$

Indeed in a basis of $E\otimes\mathbf Z_p$ lifting a basis adapted to $V$, the permitted functionals take arbitrary values divisible by $p$ on the first block, and arbitrary values on the complement. The annihilator modulo $p^m$ is $p^{m-1}V$, where $V$ is embedded by lifting its vectors and multiplying by $p^{m-1}$. Taking the inverse image in $E$ gives (5), since $pE\subset E_{\rm loc}$. This describes the kernel for all real units simultaneously.

## A bound for other splitting restrictions

Suppose now that auxiliary ideals must split in a finite Galois extension $N/K$ with nilpotent Galois group of class at most $a\ge1$. The extension may ramify. For $B=C$ or $E$ all symbols in $p^a A$ remain attainable. This subgroup is optimal over such choices of $N$. Indeed $F_mN/K$ still has class at most $a$ by its embedding into the product of the two Galois groups. The lower central series of $\operatorname{Gal}(T_m(B)/K)=A\rtimes\Gamma$ has $\gamma_2=pA$ and $\gamma_{j+1}=p^jA$ for $j\ge1$, by commutation with $1+p$. At $m=1$ both sides vanish from $\gamma_2$ on. Thus $T_m(B)\cap F_mN$ is fixed by $p^a A$. Chebotarev gives every element fixing that intersection, and $N=T_m(B)^{p^a A}$ attains equality.

The base field matters here. If the prescribed finite extension is Galois and nilpotent over $k$ itself, all elements of $A$ remain attainable after requiring splitting there and in $F_m$. Over $k$, $[j,A]=A$ since squaring is bijective on $A$. Every nilpotent quotient kills $A$, and the intersection with the compositum of the prescribed extension and $F_m$ is contained in $F_m$.

## A principal prime for the first irregular pair

Gras identified the first radical of the irregular circular generator in the reflected part of the Hilbert class field at 37. This accounts for the trivial first symbol at principal primes. We calculate a principal prime realizing the next symbol and compare all the higher distributions of two ordinary units. [Gras, Remark 4.11](https://arxiv.org/pdf/1808.03443)

For $p=37$, let $\eta=\zeta^{18}+\zeta^{19}$, the real circular generator associated to the primitive root $2$. Evaluate $e_{\omega^{32}}\eta$ modulo $37^m$ using the character projector modulo $37^m$. In multiplicative notation with $\sigma_a(\zeta)=\zeta^a$, its exponents on $\sigma_a\eta$ are $36^{-1}\omega(a)^{-32}\bmod 37^m$. The argument of §2 of Schoof gives a generator on every nontrivial character line. At $q=149$ with $\zeta\mapsto16$, the level-one symbol is $67\ne1$, proving $s_{\omega^{32}}=0$ directly.

The index-zero conclusion at 37 was already known. Locally let $\pi=\zeta-1$ and let $u$ be the integral lift of this projected unit formed with least nonnegative exponents at level two. Exact cyclotomic arithmetic gives $v_\pi(u^{36}-1)=68$. The same calculation in character $\omega^2$ gives $2$. The logarithm and exponential identify principal real local units with the maximal ideal of the real completion, since their $\pi$-valuation is at least $2>v_\pi(37)/(37-1)$. Taking $37^j$th powers adds $36j$ to the valuation on the additive side. Raising to $36$ removes prime-to-$37$ torsion and preserves the pro-$37$ depth. Consequently the two local depths are exactly $1,0$. The exact character projections differ from these level-two lifts by local $37^2$th powers, so their depths agree with the computed values. In particular $d_{\omega^{32}}=1$, and (2) gives a zero first symbol at **every** principal auxiliary prime. At height two each element of $\mu_{37}\subset\mu_{37^2}$ occurs with conditional density $1/37$.

One such prime is generated by $\zeta^3-\zeta^2-1$. Its norm is the rational prime $q=1\,385\,429\equiv1\bmod37^2$, and $\zeta$ reduces to $955\,212$. For $u$ the first symbol is $1$ and the second is $1\,175\,369$, of order $37$. Thus a principal prime realizes the first nonzero digit permitted by the theorem. The [exact verification record](audit.md) gives the computations and negative controls.

**Two integral circular units with indistinguishable marginal laws.** Keep the same ordinary unit $u$ (the finite product with the level-two weights), and set $v=\eta^{37}$. The symbol at $149$ proves that $u$ is globally primitive at $37$. The local computation on character $\omega^2$ shows $\eta$ is locally primitive, so $v$ has global and local depth one. Both $u$ and $v$ therefore have local depth one, while their global depths differ.

For every $m$, conditioned on principality in $K$, the joint symbols of $(u,v)$ are uniform on $(37R_m)^2$. In fact $\bar u$ is a nonzero vector in $V$ and $\bar\eta$ lies outside $V$. These two vectors can be included in a basis of $E/37E$ adapted to $V$ and lifted to a $\mathbf Z_{37}$-basis using $u$ and $\eta$ themselves. The proof of (2) then gives independent uniform symbols on $37R_m$ for $u$ and on $R_m$ for $\eta$. Taking the $37$th power of $\eta$ proves the assertion. At unrestricted primes the corresponding pair is uniform on $R_m\times37R_m$. Thus even with the local depths supplied, the principal-prime distributions at every height are unchanged on interchanging these two units of different global divisibility. The statement concerns the distribution, and does not identify the values point by point.
