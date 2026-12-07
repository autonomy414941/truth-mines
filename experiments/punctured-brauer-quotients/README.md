# What nontrivial Brauer quotients remember about a block twist

For a twisted semidirect product with abelian defect group, we determine exactly which changes of cocycle preserve a marked Brauer quotient together with its normalizer action. For abelian complement, one suitably chosen nontrivial subgroup detects the entire twist. In every fixed characteristic we construct a family in which **all** nontrivial Brauer quotients, including their iterated Brauer maps, agree, and count the distinct Morita classes among the blocks with one simple module. For defect group $(C_2)^{10}$ the construction gives three such Morita classes.

## Reusable core & next barrier

To test a twist at $Q$, put $H=C_E(Q)$ and $N=N_E(Q)$. Augmenting the copy of $kP$ in the Brauer quotient exposes a line of intertwiners for each $h\in H$. Their multiplication and the conjugation maps from $N$ recover the twist on $N$ modulo inflation from $N/H$. A cyclic $N/H$ makes that inflation zero. For the two-coordinate torus below, the ordinary local multiplications see none of the twist, and transport at one coordinate sees all of it.

The next issue for Puig's finiteness conjecture is to control what replaces these lines and their specified transport in a general source algebra, where an endopermutation factor or noninertial structure can intervene. The construction here works over an algebraically closed field in a finite family for each fixed defect group. Its size grows as the defect rank increases.

## Detection at a subgroup

Let $k$ be algebraically closed of characteristic $p$, $P\ne1$ a finite abelian $p$-group, and $E\leq\operatorname{Aut}(P)$ a $p'$-group. Take a normalized 2-cocycle $\alpha:E^2\to k^\times$ with trivial coefficient action. Set $R=kP$, $I=\ker(R\to k)$, and

$$
 A_\alpha=\bigoplus_{h\in E}R u_h,\qquad
 u_h r=h(r)u_h,\qquad u_hu_t=\alpha(h,t)u_{ht}.
$$

The marking specifies every element of $P$. Transport by $g\in E$ is conjugation by $u_g$, independent of scalar choices of the lifts. This specifies actual algebra maps, including their action on homogeneous elements.

**Theorem (local detection).** For $1\ne Q\leq P$, put $H=C_E(Q)$, $N=N_E(Q)$, and $B_\alpha=A_\alpha(Q)$. The following are equivalent for two twists $\alpha,\beta$.

1. $B_\alpha$ and $B_\beta$ are isomorphic as $P$-interior $k$-algebras by an $N$-equivariant map for the transport above.
2. Their quotients by $I B$ are isomorphic as $N$-algebras by a map preserving the individual intertwiner lines indexed by $H$, as defined below.
3. In $H^2(N,k^\times)$,
   $$
   \operatorname{res}^E_N[\alpha/\beta]\in
   \operatorname{im}\big(\operatorname{inf}_{N/H}^{N}:H^2(N/H,k^\times)\longrightarrow H^2(N,k^\times)\big).
   $$

Without the equivariance requirement in (1), the exact condition is $\operatorname{res}^E_H[\alpha/\beta]=0$. The algebras $A_\alpha$ themselves are source algebras of blocks of finite groups. Two are isomorphic respecting the given $P$-marking exactly when $[\alpha]=[\beta]$.

**The Brauer quotient and the lines.** By definition the Brauer quotient is the $Q$-fixed algebra modulo the sum of relative traces from proper subgroups of $Q$. On the basis $x u_h$, $x\in P$, conjugation by $q$ multiplies the first coordinate by $q h(q)^{-1}$. Non-singleton orbit sums are relative traces. Traces from proper subgroups have zero coefficient on every fixed basis element in characteristic $p$. The fixed basis elements span a subalgebra, giving

$$
 B_\alpha=\bigoplus_{h\in H}R u_h,\qquad B_\alpha/I B_\alpha=k_{\alpha|H}H .
$$

Here $I B_\alpha$ is a nilpotent two-sided ideal, defined by the marking. Transport by $N$ preserves it and permutes the homogeneous lines by conjugation on $H$.

For $h\in H$, take in $B_\alpha$ all $v$ satisfying $vx=h(x)v$ for every $x\in P$. The image of this space modulo $I B_\alpha$ is exactly $k\bar u_h$. Indeed, in $v=\sum_t a_tu_t$ the equation gives $a_t(t(x)-h(x))=0$. For $t\ne h$, faithfulness supplies an $x$ with nonzero difference, so $a_t$ is a nonunit in the local ring $R$, hence lies in $I$. Conversely $u_h$ is an intertwiner. Every marked isomorphism therefore gives the line-preserving map in (2).

**Recovering the central extension.** In the line quotient, the nonzero elements of the labelled lines form the central extension of $H$ by $k^\times$ defined by $\alpha|_H$. Their multiplication and $N$-transport are the restriction of the extension of $N$ and its canonical conjugation action. A line-preserving algebra isomorphism is precisely an isomorphism of these restricted extensions fixing scalars and labels. Conversely such a group isomorphism extends linearly since it commutes with scalar multiplication.

For clarity form the difference extension $D$ by taking pairs of lifts over the same element of $N$ in the $\alpha$- and $\beta$-extensions and quotienting by diagonal scalars. An isomorphism of the restrictions gives a section over $H$, by pairing each lift with its image. The section is multiplicative. Equivariance means its image $S$ is normal in $D$: conjugation above $n$ must take the unique selected lift above $h$ to the selected lift above $nhn^{-1}$. Conversely a normal splitting yields the equivariant isomorphism by this pairing. Then $D/S$ is a central extension of $N/H$ and $D$ is its pullback, via $d\mapsto(\bar d,dS)$, with $\bar d$ the image in $N$. Conversely any pullback has the normal section $h\mapsto(h,1)$. This proves (2) equivalent to (3).

Given the equivariant line map $\bar u_h\mapsto c_h\bar u'_h$, send $r u_h\mapsto r c_h u'_h$. The scalar multiplication equations on lines and the common action on $R$ prove multiplicativity. Conjugation acts on the $u_h$ by exactly the same scalars and permutations before and after augmentation, giving equivariance. This proves (1). Omitting transport leaves precisely isomorphism of extensions over $H$, equivalently equality of restricted classes. The same intertwiner argument on the full algebra, with all $h\in E$, proves the assertion on marked global isomorphism.

**Block realization.** Put $n=|E|$. The $n$-th power of the cocycle is a coboundary, as one sees by multiplying the cocycle identity for $g,h,t$ over all $t\in E$. Taking $n$-th roots of the resulting 1-cochain in $k$ gives a cohomologous $\mu_n$-valued cocycle. Write $K=\mu_n$. The corresponding finite central extension $\widehat E$ acts on $P$ through $E$. In $k[P\rtimes\widehat E]$ the summand for the inclusion character $\mu_n\to k^\times$ has algebra $A_\alpha$ by multiplication of lifts. The $P$-fixed algebra maps to $k\cdot1$ modulo $I A_\alpha$ by the intertwiner computation for $h=1$. Its kernel is nilpotent, so the fixed algebra is local. The unit of this summand is therefore both centrally primitive and primitive in the $P$-fixed algebra. In the group algebra its unit is $e_\chi=|K|^{-1}\sum_{z\in K}\chi(z)^{-1}z$ for the chosen character. Its support lies in the central kernel $K$, so $\operatorname{Br}_P(e_\chi)=e_\chi\ne0$, and $P$ is Sylow. The summand is a block with defect $P$ and its unit is a source idempotent.

**Single-subgroup corollary.** Suppose $Q$ is $E$-stable and $H^2(E/C_E(Q),k^\times)=0$. Its equivariant marked Brauer quotient determines the global marked algebra. In particular, when $E$ is abelian, take any irreducible $\mathbb F_p E$-submodule $Q$ of $\Omega_1(P)=\{x\in P:x^p=1\}$. The image of the commutative algebra $\mathbb F_p E$ on this simple module is a finite field, so $E/C_E(Q)$ is cyclic. A lift of a cyclic generator in a central extension by $k^\times$ can be rescaled to have the required order, proving the vanishing. In the nontrivial twist case this $Q$ is proper: an irreducible faithful action of an abelian $E$ would itself force $E$ cyclic.

## An exact Morita count with identical punctured Brauer data

Fix **any prime** $p$ and $d\ge1$ with $m=p^d-1>1$. Take $P=(\mathbb F_{p^d}^{+})^2$ and $E=(\mathbb F_{p^d}^{\times})^2$ acting by coordinate scaling. Embed the field in $k$, choose its multiplicative generator $\zeta$, and use exponents modulo $m$ for $E$. For $a\in\mathbb Z/m$ define

$$
 \alpha_a((i,j),(r,s))=\zeta^{a j r},\qquad A_a=A_{\alpha_a}.
$$

**Theorem (punctured data and Morita classes).** These $m$ pairwise distinct marked source algebras can be realized as blocks of a single finite group. For all $Q\ne1$, their $P$-interior Brauer quotients have simultaneous identifications compatible with further Brauer quotients along inclusions. Their $P\times P$-permutation bases and block fusion systems also agree. The $E$-transport at the single subgroup $\mathbb F_{p^d}^{+}\times0$ distinguishes all $m$ markings.

Exactly the parameters $a$ prime to $m$ have one simple module. Among these, $A_a$ and $A_b$ are $k$-linearly Morita equivalent if and only if

$$
 b\equiv \pm p^t a\pmod m\quad\text{for some integer }t .
$$

Thus the one-simple part of this family with the same punctured data has exactly

$$
 \frac{\varphi(p^d-1)}{|\langle p,-1\rangle\ \text{in }(\mathbb Z/(p^d-1))^\times|}
$$

Morita classes. All have Cartan matrix $(p^{2d})$. At fixed $p$ the count grows at least as $\sqrt{(p^d-1)/2}/(2d)$.

**Local identifications.** Use the same finite extension of $E$ by $C_m$ given by the addition law with central term $jr$, and its $m$ central characters $z\mapsto\zeta^{az}$. The block-realization argument applies to each character, including the nonfaithful ones. The commutator of the second and first standard lifts is $\zeta^a$, which distinguishes the classes. For $Q\ne1$, every coordinate on which $Q$ has nonzero projection forces the corresponding coordinate of $C_E(Q)$ to be 1 in the multiplicative group. Thus $C_E(Q)$ lies on one axis or is trivial. Each displayed cocycle is identically 1 on that subgroup squared. Identify the surviving basis $x u_h$ verbatim across the family. For $Q\le T\le P$, the conjugation action of $T$ on $A_a(Q)$ factors through $T/Q$. Applying the Brauer map for $T/Q$ on its fixed algebra retains exactly the basis components with $h\in C_E(T)$. This proves compatibility along chains, with transport omitted. Left and right multiplication by $P$ on the original basis also use no cocycle.

In the finite-group realization the same central-character idempotent is a block in each centralizer $C_G(Q)=P\rtimes\widehat{C_E(Q)}$, where the hat denotes inverse image. Indeed the same fixed-algebra proof applies. Write $e_\chi$ for that idempotent. Since $Q\trianglelefteq P$, the algebra $k C_G(Q)$ carries the conjugation action of $P$. Its $P$-stable block $e_\chi$ satisfies $\operatorname{Br}^{k C_G(Q)}_P(e_\chi)e_\chi=e_\chi\ne0$ in $k C_G(P)$, by the central support formula above. This is the normal inclusion criterion for Brauer pairs, giving $(Q,e_\chi)\le(P,e_\chi)$. Conjugation by every group element preserves $e_\chi$. A map between subgroups of $P$ comes from conjugation respecting these pairs precisely when it is a restriction of an element of $E$, giving the common fusion. At the first coordinate subgroup, conjugation by the first standard lift on the line of the second reads $\zeta^{-a}$.

**The basic algebra.** The ideal $I A_a$ is nilpotent, and its quotient $S=k_{\alpha_a}E$ is semisimple by averaging (equivalently it is a summand of the group algebra of a $p'$-group). Its center has basis the $u_h$ with $a h=0$ in both coordinates, by conjugating by the two standard lifts. This gives $\gcd(a,m)^2$ simples. For a unit parameter $a$, $S=M_m(k)$. We identify $S$ with the span of the chosen lifts in $A_a$.

Write $s_i=p^i\bmod m$ for $0\le i<d$. Choose commuting generators $x_i,y_i$ of $R$ of weights $(s_i,0),(0,s_i)$. Indeed $I/I^2=k\otimes_{\mathbb F_p}P$ via $z\mapsto z-1$, as is seen on an elementary abelian basis. Its weights come from the $d$ embeddings of the finite field into $k$. Averaging splits $I\to I/I^2$ as an $E$-module. Any lifts from such a splitting generate $R$ by its nilpotent filtration and have $p$-th power zero by commutativity and the exponent of $P$. Dimension $p^{2d}$ now gives the truncated polynomial basis.

Put $c=a^{-1}\bmod m$ and in $A_a$ take

$$
 X_i=x_i u_{(0,c s_i)},\qquad Y_j=y_j u_{(-c s_j,0)}.
$$

They centralize $S$ since conjugation on a lift $u_{(r,s)}$ by $u_{(i,j)}$ has scalar $\zeta^{a(jr-is)}$. Within each set the generators commute. All $p$-th powers vanish, and

$$
 X_iY_j=\zeta^{c s_i s_j}Y_j X_i.
$$

Indeed the two shifts act on the opposite variables with exponents $c s_i s_j$ and $-c s_i s_j$, and commuting the two lifts contributes $-c s_i s_j$. Ordered truncated monomials in the $X_i,Y_j$ give the corresponding distinct $R$-monomials times units of $S$. Multiplication therefore identifies $A_a=S\otimes_k D_c$, where $D_c$ has just the displayed truncations and commutations as defining relations. Its positive-degree ideal is nilpotent with quotient $k$. Thus $D_c$ is basic local of dimension $p^{2d}$, proving the Cartan claim. Morita equivalence over $k$ is equivalent to isomorphism of these basic algebras.

**Distinguishing the parameters.** For a basic local algebra $D$ use its intrinsic radical grading $G=\operatorname{gr}_{J} D$. Record those $\lambda\in k^\times\setminus\{1\}$ for which $v,w\in G_1$ satisfy $v^p=w^p=0$ and $0\ne vw=\lambda wv$. For $D_c$, its displayed grading is the radical grading because it is generated in degree one. We claim the recorded set is exactly

$$
 \big\{\zeta^{\pm c p^t}:0\le t<d\big\}.
$$

Pairs of opposite coordinate generators realize every listed value. If $p$ is odd, comparison of square-monomial coefficients in $vw=\lambda wv$ makes the supports of $v,w$ disjoint, since each generator square survives. For any two indices from the respective supports, the ordered monomial of the pair receives a single term in each product. It follows that $\lambda$ is their commutation parameter. A nontrivial such parameter must come from opposite coordinates.

If $p=2$, writing $v=\sum_i b_i X_i+\sum_j e_j Y_j$, its square has coefficients $b_i e_j(1+\zeta^{-c s_i s_j})$ on $X_iY_j$ and vanishes on all other monomials. All factors in parentheses are nonzero since $m>1$ and $c s_i s_j$ is a unit. Hence a square-zero linear form is supported on a single coordinate set. Two such forms in the same set commute. Forms realizing $\lambda\ne1$ with nonzero product must therefore have opposite supports, giving the same coefficient comparison. This proves the claim in every characteristic.

Equality of the recorded sets forces the inverses of two parameters to differ by multiplication by an element of $\langle p,-1\rangle$. Conversely, cyclically shifting the indices in one coordinate set multiplies the commutation exponents by $p$; interchanging the two sets negates them. These generator permutations realize the required basic-algebra isomorphisms. The action of this unit subgroup on unit parameters is free, and its order is at most $2d$. Finally, $\varphi(m)^2/m=\prod_{\ell^e\parallel m}\ell^{e-2}(\ell-1)^2\ge1/2$, since only the factor for $\ell=2,e=1$ can be below one. This gives the lower bound.

## Primary sources and verification

Dekimpe–Hartl–Wauters, Lemma 5.8, gives the partial-splitting criterion for inflation. With central coefficients this is precisely the normal-section argument above. The local detection theorem identifies its input with lines intrinsically recognized from the $P$-marking and the specified transport on a Brauer quotient, and shows the resulting line maps lift to full marked algebra isomorphisms. [Primary text](https://arxiv.org/pdf/1103.4052)

Holloway–Kessar, Theorem 4.2, and Benson–Kessar–Linckelmann, Theorems 1.2 and 4.14, supply the quantum basic-algebra presentations. Benson–Kessar, Proposition 2.4 and Theorem 4.2, classify the truncated algebras by simultaneous permutations of their commutation matrices. Their criterion already implies the numerical Morita count for our matrix. The set of nonidentity entries must be preserved, and coordinate shifts and interchange realize all allowed changes. The radical calculation supplies a direct proof for this matrix in every characteristic. The contribution here is the size of the fiber of the *punctured Brauer data*, together with the recovery criterion when normalizer transport is retained. [Holloway–Kessar, author manuscript](https://homepages.abdn.ac.uk/d.j.benson/pages/papers/h/holloway-kessar/BG.dvi) · [Benson–Kessar, author manuscript](https://homepages.abdn.ac.uk/d.j.benson/pages/papers/b/benson-kessar/twist.dvi) · [Benson–Kessar–Linckelmann](https://arxiv.org/pdf/1808.07317)

Further [source comparisons and audit results](audit.md) accompany the [opening search](opening-prior-work.md) and [targeted search](prior-work.md). Run the finite checks from this directory with `python3 -E -B -O verify_brauer_twists.py`. The proofs above cover arbitrary parameters and defect ranks.
