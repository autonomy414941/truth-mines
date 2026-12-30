# Abelian-section detection in three finite groups

Use $D_p(G)=K_0(\mathbb Z_p[G],\mathbb Q_p)_{\rm tors}$ in the determinant description of [Theorem 1](determinants.md). The object computed here is
$$
 \mathcal A_p(G)=\bigcap_{J\le G}
 \ker\big(D_p(G)\xrightarrow{\mathrm{res}}D_p(J)
                 \xrightarrow{\mathrm{quot}} D_p(J^{\rm ab})\big).
$$
These are all abelian **sections**, including abelian quotients of nonabelian subgroups. This kernel measures the residual integral ambiguity of a tuple once all these comparisons have passed. Determining the entire relative group, its valuation coordinates or a global Whitehead order is a different question.

**Theorem 3.** For $G=M_{12}$ or $\mathrm{PSU}_3(\mathbb F_3)$ and $M=3^N$, $N\ge0$, one has
$$
 \mathcal A_3(G\times C_M)\simeq(\mathbb F_3[C_M],+).
$$
For $N\ge1$, imposing all cyclotomic tests with the **full group $G$** over the respective rings of integers leaves a subspace of dimension $M/3$. At $N=0$ the abelian-section kernel is cyclic of order 3. For the double cover of $A_7$ one has
$$
 \mathcal A_2(2\cdot A_7)\simeq C_2^2.
$$
Both coordinates in the last calculation are needed. Restricting only to a Sylow subgroup misses one of them. [Theorem 4](realization.md) realizes the surviving defects by Euler data of pure motives.

## 1. Detection and induction

View tuples on the ordinary representation ring multiplicatively. As in Theorem 1, restriction of tuples means precomposition with induction of representations. Induction of tuples means precomposition with restriction of representations. On integral determinants these are restriction of scalars in a coset basis and the inclusion of group rings respectively. They preserve integrality, with stable matrices allowed. The Mackey double coset formula follows from that for ordinary representations. Induction preserves $\mathcal A_p$. In fact in each Mackey term, the restriction of a linear character of $J$ to an intersection $S$ is linear, so the unit in $\mathbb Z_p[S^{\rm ab}]$ maps to a unit in $\mathbb Z_p[J^{\rm ab}]$ with exactly those values.

We use the classical detection principle of [Gruenberg–Ritter–Weiss, Prop. 9](https://doi.org/10.1112/S0024611599011922), as explained in [Johnston–Nickel, §7.3](https://arxiv.org/abs/1703.06803). For the subgroup $\mathcal A_p$ it suffices to restrict to the nonabelian groups $C\times P$ with $C$ cyclic of order prime to $p$ and $P$ a $p$-group. Here is a justification of the version used, to specify precisely the descent of coefficients.

Take the unramified extension $F_0/\mathbb Q_p$ obtained by adjoining all roots of unity of order the prime-to-$p$ part of $|G|$, and $F=F_0(\mu_p)$. Suppose the tuple is trivial on the indicated subgroups and passes the abelian-section tests. Over $O_F$ it is then integral on every ordinary elementary subgroup. For a group elementary at $\ell\ne p$, write it $B\times A$ with $B$ nilpotent of order prime to $p$ and $A$ a cyclic $p$-group. Each irreducible of $B$ is induced from a linear character of a subgroup $S$. Evaluate the abelian-section unit of $S\times A$ there, obtaining an $O_F[A]$ unit in that block by induction in stages. The split matrix decomposition of $O_F[B]$ holds integrally since $|B|$ is invertible. Indeed in stable lattice bases the inverse matrix Fourier transform has denominator $|B|$ and integral matrix entries. Diagonal lifts in each block finish this step.

By Witt–Berman induction (Curtis–Reiner I, Theorem 21.6, compare [Johnston–Nickel, proof of Prop. 11.11 and Cor. 11.12](https://arxiv.org/abs/2010.03186)), the trivial $F$-character is a sum of inductions of virtual $F$-representations from $F$-elementary groups. These groups are ordinary elementary. In an $F$-$\ell$-elementary group the $\ell$-group acts on a cyclic $\ell'$-group through a Galois group of roots of unity over $F$. This Galois group is a $p$-group, trivial if $\ell=p$. Tensor the induction identity with an arbitrary character and use the projection formula. Stable lattices in the inducing representations allow twisting the subgroup units integrally, by sending $g$ to its representation matrix times $g$. This gives the original tuple over $O_F$.

Restriction of scalars to $O_{F_0}$ gives the $[F:F_0]$th power since the tuple is equivariant over $\mathbb Q_p$. It descends to $\mathbb Z_p$ by [Chinburg–Pappas–Taylor, Theorems 1.2 and 1.5](https://arxiv.org/abs/0904.2563) for the unramified extension. The standing hypotheses hold for these complete unramified integer rings with Frobenius and surjective integral trace. There is no residual prime-to-$p$ obstruction. Indeed lift the reduction of an $O_F[G]$ matrix realizing the tuple to an invertible matrix over $O_{F_0}[G]$ using the common residue field. Its character determinants have the same residues, by computing in stable lattices over splitting integers. Taking successive powers of the size of a common finite residue field gives the Teichmüller parts in the limit. The determinant image is compact, and these parts are equivariant, hence descend by the same fixed point theorem. The remaining principal units have $p$-primary image in the finite quotient $D_p(G)$. Its exponent on our class divides $[F:F_0]$, prime to $p$, proving the assertion.

## 2. A Sylow subgroup of order 27

More generally suppose $P\in\mathrm{Syl}_3(G)$ is the exponent-three group of order 27, $C_G(P)=Z(P)$, and some normalizer element inverts the center. Write $H=P\times C_M$. Any nonabelian 3-subgroup of $G\times C_M$ projects, up to conjugation, onto $P$, because every proper subgroup of $P$ is abelian. Its centralizer admits no nonidentity element of order prime to 3. Thus §1 gives an injection by restriction to $H$. Its image is fixed by $N_G(P)$.

On $H$, vanishing on the abelianization permits normalization by Theorem 1. The normalized condition for all abelian sections is precisely
$$
 s\in(1+\pi B)/(1+3\pi B),\qquad B=\mathbb Z_3[\zeta_3][C_M].
$$
Necessity follows from the abelian subgroups. Sufficiency follows from the proper-subgroup calculation there for $r=1$ and the abelianization. The normalizer acts on this group through its action on the center since the nonlinear irreducible is determined by its central character. Invariants are exactly $1+3u$ with $u\in\mathbb Z_3[C_M]$ taken modulo 3. To see this, inversion changes the sign of the first $\pi$ coefficient modulo $\pi^2$, so that coefficient must vanish. Then $\pi^2 O=3O$ and $3O/3\pi O$ is generated by 3 with trivial action. Conversely all these representatives are invariant.

Induce such a class to $G\times C_M$ and restrict back. Non-normalizer intersections lie in a proper subgroup of $P$ times $C_M$, so their terms vanish. Normalizer terms multiply the class in additive notation by $[N_G(P):P]$, a unit mod 3. This proves surjectivity onto the fixed group. The same argument works on the kernel of the root tests because both maps commute with evaluation on the independent cyclic factor (the coset representatives can be taken in $G$). By Theorem 1 a representative $1+3u$ passes the root tests precisely when $\bar u\in T^{2M/3}\mathbb F_3[T]/T^M$. This proves the dimension assertion.

Here are the group checks.

* For $M_{12}$, in its degree-12 permutation realization one may take
  $$
  \begin{aligned}
   x&=(1\,12\,2)(3\,7\,11)(4\,9\,6)(5\,10\,8),\\
   y&=(1\,12\,2)(3\,11\,8)(4\,6\,7)(5\,9\,10).
  \end{aligned}
  $$
  The [finite verification](checks/transfer.py) enumerates the generated Mathieu group, checks the sharply 5-transitive action, the relations, the centralizer order 3 and normalizer order 108, with 54 elements inverting $[x,y]$. The generating permutations and every test are in the script. Compare the [GAP character table data](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbltoc/data/M12.html).
* For $\mathrm{PSU}_3(3)=\mathrm{SU}_3(3)$ use the antidiagonal Hermitian form over $\mathbb F_9$. The upper unipotents have entries $a,b,-a^3$ in positions $12,13,23$ with $b+b^3=-a^4$. There are 27, of exponent three, with nontrivial commutator pairing and center the line $a=0$. They form a Sylow subgroup by the order $6048$. Their common fixed line and its orthogonal plane force their normalizer to be upper triangular. Its determinant-one diagonal is $(\lambda,\lambda^2,\lambda^{-3})$ with $\lambda\in\mathbb F_9^\times$. It acts by $\lambda^{-1}$ on $a$ and $\lambda^4$ on the center. This gives both required properties.

## 3. The quaternion computations

Write $P=Q_{16}=\langle a,b\mid a^8=1,\ b^2=a^4,\ bab^{-1}=a^{-1}\rangle$. Let $w=\zeta_8$ and $d=w+w^{-1}=\sqrt2$. The two-dimensional representations have $a$-eigenvalues $\lambda,\lambda^{-1}$ at $\lambda=i,w,w^3$ with $i=w^2$, and $b$ exchanges the two lines with square $\lambda^4$. After normalizing the four linear characters to 1 by lifting from the abelianization, let $t\in\mathbb Z_2^\times$ denote the $i$ determinant and $s=s_0+s_1d\in\mathbb Z_2[d]^\times$ the $w$ determinant. The $w^3$ coordinate is its conjugate.

Restriction to $\langle a\rangle$ forces
$$
 t\in1+4\mathbb Z_2,\qquad s\in1+2\mathbb Z_2[d].
$$
Indeed the realizing cyclic unit must be symmetric under $a\mapsto a^{-1}$ by its character values. Writing it $f_0+f_4a^4+\sum_{j=1}^3 f_j(a^j+a^{-j})$, the values at $\pm1$ give $f_1+f_3=0$ and $f_0+f_4+2f_2=1$. Its other values are $t=1-4f_2$ and $s=f_0-f_4+2f_1d$.

Under these conditions the **exact** remaining unit test is
$$
 \frac{s_0-1}{2}\equiv\frac{t-1}{4}\pmod 2. \tag{1}
$$
For necessity a normalized unit has the form $1+(a^2-1)(A(a)+b B(a))$ with $A,B\in\mathbb Z_2[X]$. Its determinant at $\lambda$ is
$$
 1+\operatorname{Tr}((\lambda^2-1)A(\lambda))
  +\operatorname{Nm}(\lambda^2-1)
     \big(\operatorname{Nm} A(\lambda)-\lambda^4\operatorname{Nm} B(\lambda)\big)
$$
for trace and norm under inversion. Write $A(i)=u+vi$, $B(i)=j+ki$. Then $(t-1)/4=-u+u^2+v^2-j^2-k^2\equiv v+j+k\bmod2$. At $w$, the constant coefficient of $\operatorname{Tr}((i-1)A(w))$ modulo 4 is $-2$ times the sum of the even-indexed coefficients of $A$ modulo 2. This follows by checking $1,w,w^2,w^3$ and using $w^4=-1$. Also $\operatorname{Nm}(i-1)=2$ and the constant coefficient of each norm modulo 2 is the sum of the coefficients modulo 2, by reducing at $w=1$. This gives the same parity $v+j+k$.

For sufficiency the unit $1+(a^2-1)b$ gives $t=-3$ and its powers are dense in $1+4\mathbb Z_2$ by the 2-adic logarithm. Compactness of the unit group lets us divide out any prescribed $t$ satisfying the cyclic test. The congruence is multiplicative in the coordinates, so the residual $s$ belongs to $1+2d\mathbb Z_2[d]$. The units $1+(a^4-1)b$ and $1+(a^4-1)a$ keep $t=1$ and give $5$ and $5-2d$. The logarithms generate $2d\mathbb Z_2[d]$ over $\mathbb Z_2$. Indeed $\log 5$ generates $4\mathbb Z_2$ and the $d$ coefficient of $\log(1-2d/5)$ is $2$ times a unit, as all odd powers of degree at least 3 contribute a multiple of 4 there. The logarithm is an isomorphism on $1+2d\mathbb Z_2[d]$. This proves (1).

The class with $t=1,s=-1$ violates (1), is killed by all proper quotients since nontrivial normal subgroups contain $a^4$, and restricts trivially to all proper subgroups. On $C_8$ use $a^4$. On either maximal $Q_8$ the nonlinear value is the product of the two conjugates of $-1$, and all linear values are 1. Thus $\mathcal A_2(P)=C_2$, generated by this class, denoted $v$.

We also need $Q=Q_8$ over an unramified integer ring $R$ above 2 with residue field $k$. Normalize the four linear coordinates to 1 and write $q$ for the remaining determinant. Restriction to $C_4$ requires $q\in1+2R$ by the cyclic values $1,q,1,q$ in order of the four characters. This condition suffices on all abelian sections by the same cyclic computation and the normalized abelianization. A full lift requires $q\in1+4R$ since a normalized unit has the form $1+(z-1)A$ for the central involution $z$, and the quaternion trace of $A$ is even. Conversely for $1+4c$ choose $B\in R$ with $B^2\equiv c\bmod 2$ and solve $A^2-A=c-B^2$ by Hensel's lemma. The element $1+(z-1)(A+B a_0)$ with $a_0$ of order four gives the desired determinant. The residual class is therefore $(q-1)/2\bmod 2\in k$.

## 4. The double cover of $A_7$

Take $G=2\cdot A_7$ in the spin double cover. Its Sylow 2-group is $P=Q_{16}$. Indeed the involutions of $A_7$ are double transpositions and lift to order four, by multiplying orthogonal unit vectors for the two transpositions in the Clifford algebra. Hence a Sylow group above $D_8$ has a unique involution and is generalized quaternion. Its proper nonabelian subgroups are $Q_8$.

In $A_7$ the Klein groups are of two types. A transitive orbit of size four gives the regular Klein group there with three fixed letters by parity. Otherwise there are three pairs and one fixed letter, since the action must be faithful and even. In the second case the three point stabilizers of the pairs are distinct, so the centralizer is a 2-group. The first type admits a commuting $C_3$ on the remaining letters. Its lift centralizes the quaternion preimage, since any commutators of the lift with that preimage are central of order dividing two and the lift has order three. No odd-order nonidentity element centralizes $P$, since the centralizer of a permutation of type $(4)(2)(1)$ has order eight in $S_7$. Thus §1 requires just $P$ and $E=Q\times C_3$ up to containment and conjugacy, with $Q$ the quaternion preimage of the first type. All groups of this last type are conjugate under $G$.

The decomposition $\mathbb Z_2[C_3]=\mathbb Z_2\times\mathbb Z_2[\omega]$, $\omega^2+\omega+1=0$, gives
$$
 \mathcal A_2(E)=\mathbb F_2\oplus\mathbb F_4,\qquad (\alpha,\beta).
$$
Indeed all subgroups of $E$ split into their Sylow factors, and §3 applies on both blocks. Restriction to $Q$ is $\alpha+\operatorname{Tr}_{\mathbb F_4/\mathbb F_2}\beta$, by multiplying the three character coordinates. The normalizer is the preimage of $(S_4\times S_3)\cap A_7$ of order 72 downstairs, since it preserves the set of three fixed letters and the Klein group is normal in $S_4$. Hence $[N_G(E):E]=6$. Half the cosets invert $C_3$ and half fix it. They act trivially on the quaternion determinant itself.

A class from $G$ has $\beta\in\mathbb F_2$ by this action. Its restriction to $Q$ vanishes since both classes on $P$ vanish there. Thus $\alpha=0$, giving an upper bound of two binary coordinates in total. To prove attainment:

* Induce $v$ from $P$. Mackey restriction to $P$ gives $[N_G(P):P]v=v$, since the index is odd and proper-intersection terms vanish. Restriction to $E$ is zero since its Sylow 2-group is smaller.
* Induce a class $(\alpha,\beta)$ from $E$ with $\operatorname{Tr}\beta=1$. On restricting back to $E$, apply $(a,b)\mapsto b-a$ with $\mathbb F_2\subset\mathbb F_4$. Proper intersections either are abelian or equal $Q$, whose induction to $E$ is diagonal. These terms disappear. Normalizer terms give $3(\beta+\beta^2)-6\alpha=1$. The second coordinate is therefore nonzero.

The restrictions inject into an elementary abelian group, proving the claimed isomorphism. These arguments only require the small permutation and quaternion calculations recorded in [the verification script](checks/transfer.py) and standard induction and determinant facts. Compare the [table for the double cover](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/ctbltoc/data/2.A7.html).
