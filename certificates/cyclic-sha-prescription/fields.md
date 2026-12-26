# Choosing the ramified primes

Use the notation in [the theorem](README.md) and the facts in [base.md](base.md). Put $V=E[p]$. For a tame prime $q\equiv1\bmod p^h$, $q\nmid pN$, we can use the degree-$p^h$ quotient of $(\mathbf Z/q)^\times$, totally ramified at $q$ and unramified at all other finite primes. We write the characters additively with values in $\mathbf Z/p^a$, scaling the degree-$p^h$ map by $p^{a-h}$. Impose splitting of the primes dividing $pN$ by requiring each of $p,N$ to be a $p^a$th power modulo $q$. We will always have $q\equiv1\bmod p^a$.

## 1. The first $d$ primes

For rank two use one prime with identity Frobenius on $E[p^a]$. For rank three use in addition a second prime with Frobenius conjugate on $E[p^a]$ to
$\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$.
Use degree $p^a$ at each of these primes. Choose them so that localization is an isomorphism
$$
      S\ \xrightarrow{\sim}\ \bigoplus_{q\ \mathrm{first}} H^1_{\rm ur}(\mathbf Q_q,V).
                                                        \tag{5}
$$
Indeed the summands are $V/(\mathrm{Fr}_q-1)V$, of dimensions two and (when used) one. At a good prime away from $p$ this unramified condition is the usual Kummer condition.

Here is the Chebotarev argument including the splitting requirements. Put
$$
   D=\mathbf Q(\mu_{p^a},p^{1/p^a},N^{1/p^a}),\qquad M=D(E[p^a]).
$$
Since $D/\mathbf Q$ is solvable and $\mathrm{SL}_2(\mathbf Z/p^a)$ is perfect for $p\ge5$, the image over $D$ is the full special linear group. In particular $-I$ over $D$ is central in $\mathrm{Gal}(M/\mathbf Q)$, by the embedding into the product of the two Galois groups. The restriction of $H^1(\mathbf Q,V)$ to $G_M$ is injective by inflation-restriction and the central $-I$ lemma. For a basis of $S$, simultaneous evaluation on $G_M$ surjects onto $V^r$. Its image is a submodule and a proper submodule would be killed by a nonzero scalar row, by simplicity and scalar endomorphisms of $V$. That contradicts injectivity. Thus for a lift of either desired matrix fixing $D$, multiplication by elements of $G_M$ prescribes the evaluations modulo $\mathrm{Fr}_q-1$ arbitrarily. Chebotarev in the finite quotient cut out by this data gives (5), choosing a prime upstairs, with freedom to exclude any finite list.

Take any unit coefficient at each of these first primes, normalizing the first to 1. Their sum is a surjective character. Its degree-$p$ subfield is ramified at each first prime.

## 2. One more prime for each factor

Write $D_1,\ldots,D_d$ for the individual prime-conductor fields just chosen. Inductively adjoin a new field of prime conductor $q_i$ and degree $p^{b_i}$ for each summand of $B$, with the $b_i=a$ cases first. Require the following.

* Frobenius at $q_i$ is the identity on $E[p^a]$ and generates $\mathrm{Gal}(D_1/\mathbf Q)$. It is trivial in every other earlier individual prime-conductor field.
* The new field splits $p,N$ and every earlier ramified prime.

For existence, let $R$ be $\mathbf Q(E[p^a])$ with $p^a$th roots of $p,N$ and all the earlier primes adjoined. Its maximal abelian subextension is $\mathbf Q(\mu_{p^a})$. Indeed the kernel over the division field embeds into a product of groups of $p^a$th roots of unity. Conjugation by a lift of a matrix of determinant 2 acts on that kernel as squaring, putting the entire kernel in the commutator. On the matrix quotient the abelianization is the determinant. The earlier individual fields are linearly disjoint by their distinct total ramification, and their product is unramified at $p$. Hence the product is disjoint from $R$. Apply Chebotarev with identity on $R$ and the prescribed Frobenius on the product. Splitting in $R$ gives precisely the required power residues for the second condition.

Each individual coefficient is a unit modulo its indicated order. Let $\chi$ be the sum including the first primes. Its field $L$ has degree $p^a$. All first primes have full inertia. At $q_i$ the inertia order is $p^{b_i}$ and the decomposition group is full. In fact if $b_i<a$, the unramified part from the earlier fields has primitive value, and later terms do not change it. Thus there is only one place above every ramified prime. For $0<j\le a$ the degree-$p^j$ character is the reduction modulo $p^j$, and at $q_i$ the log inertia order is
$$
                      b_{ij}=\max(0,b_i+j-a).
$$

## 3. Selmer conditions in the layers

We use [Mazur–Rubin, *Diophantine stability*, Propositions 6.3, 7.8 and Lemmas 7.3, 8.4](https://arxiv.org/abs/1503.04642v3). The faithful twist $A_j$ uses the lattice $\ker(\mathbf Z[C_{p^j}]\to\mathbf Z[C_{p^{j-1}}])$, generated as an ideal by $\gamma^{p^{j-1}}-1$ for a generator $\gamma$. This is a free line over $\mathbf Z[\zeta_{p^j}]$ by the cyclotomic polynomial relation. Thus $A_j[\lambda]$ is identified with $V$ for $\lambda=\zeta_{p^j}-1$. Its Selmer group is computed on $V$ by changing the local Kummer conditions. The group of points of $A_j$ killed by $p$ over $\mathbf Q$ vanishes by the filtration with quotients $V$. The same holds for the dual.

At the split primes $p,N$ and infinity there is no change. At good unramified primes away from $p$ the condition is unramified. At a fully ramified prime the condition is independent of $j$ and is
$$
      \ker\big(H^1(\mathbf Q_q,V)\longrightarrow H^1((L_1)_q,V)\big).
$$
It is complementary to the unramified condition by Mazur–Rubin (7.9)–(7.11). It consists of the multiples of the degree-$p$ character by vectors in $V^{\mathrm{Fr}_q}$, by inflation-restriction. Both conditions are isotropic for the symmetric local Tate form induced by the Weil pairing. For the ramified one this follows also from the cup square of a scalar character being zero in odd characteristic.

At $q_i$ with $0<b_{ij}<j$ the condition is **unramified**. To check this directly put $\mathcal O=\mathbf Z_p[\zeta_{p^j}]$. The Tate module of $A_j$ is $T_pE$ tensored with the character lattice over $\mathcal O$, up to inversion of the character. A Frobenius lift acts on the latter by a primitive $p^j$th root because decomposition is full and inertia proper. On $T_pE$ it is identity modulo $p^a$. Thus Frobenius minus 1 on the twisted lattice is $\lambda$ times an invertible matrix. Inertia acts trivially modulo $\lambda^2$ since it has order $p^{b_{ij}}$ on the character. It follows that the local rational $p$-primary torsion is exactly $A_j[\lambda]$. Local points have a pro-$q_i$ open subgroup, so their quotient by $\lambda$ is represented by that torsion. The Kummer images are unramified since division of these representatives uses only $A_j[\lambda^2]$. Their dimension two is the dimension of the unramified space. This proves equality.

Consequently it suffices to kill the degree-$p$ modified Selmer group. Subsequent layers have exactly the same conditions, including at the partially ramified primes.

## 4. Varying one coefficient

Initially use just the first $d$ primes. In the global group relaxed at these primes, localization is orthogonal to the full sum of the unramified spaces by (5), global reciprocity and self-orthogonality of the other Kummer conditions. Thus it is in the unramified spaces, so the relaxed group was $S$. Changing to complementary conditions at all the first primes kills it by (5).

Insert the $q_i$ with $b_i=a$ in order. Suppose the current modified Selmer group is zero. Relax at the next $q_i$ and retain all earlier conditions. Since $V$ is trivial locally, identify
$$
     H^1(\mathbf Q_{q_i},V)=V\oplus V,\quad c\mapsto
           (x,y)=(c(\mathrm{Frob}),c(\mathrm{tame\ generator})).
$$
This uses the maximal elementary abelian $p$-quotient and any fixed Frobenius lift. The Tate form is proportional to
$e(x,y')-e(y,x')$, where $e$ is the alternating form on $V$. The relaxed global image is isotropic by reciprocity. Projection onto $y$ is injective on the relaxed group since its kernel is the old zero group. For any nonzero image vector isotropy gives $e(x,y)=0$, hence $x=t y$. Moreover the same $t$ works on the whole image, by linearity if the projection has dimension two.

The new condition is the graph $x=t' y$ where $t'$ is the ratio of the degree-$p$ character on the Frobenius lift to its value on the tame generator. Writing $u$ for the new coefficient modulo $p$, this ratio is
$$
                   t'=\frac{c+u f}{u h}.
$$
Here $c\ne0$ by the splitting and generator choices in §2, $h\ne0$ by total ramification of the individual field, and $f$ is its unscaled Frobenius value. The old local conditions do not change since the new field splits at the earlier primes. The ratio is injective in $u\in\mathbf F_p^\times$. At most one residue is excluded by the relaxed image. For any other choice the modified Selmer group remains zero. At the $q_i$ with $b_i<a$ take arbitrary unit coefficients, since these do not affect the degree-$p$ character.

This proves $\mathrm{Sel}_{\lambda}(A_j/\mathbf Q)=0$ for every layer. It implies vanishing of the entire $p^\infty$-Selmer group. Indeed Kummer gives rank zero and $\mathrm{Sha}(A_j/\mathbf Q)[\lambda]=0$, and any nonzero primary torsion module over the cyclotomic order would have nonzero $\lambda$-torsion. The product of $E$ and the $A_i$, $1\le i\le j$, is isogenous to the Weil restriction from $L_j$ (see [groups.md](groups.md)). Thus the Selmer corank over $L_j$ is $r$ by isogeny invariance and Shapiro. By [the base criterion](base.md) this proves point equality, order of vanishing and primary finiteness.

The free coefficients at the other $d-1$ first primes, at least $p-2$ residues with $p^{a-1}$ lifts at each further full prime, and all choices at the partial primes give (3). Character kernels are distinct since the fields of individual prime conductor are independent and the coefficient of the first is normalized. The tame discriminant is fixed by the inertia orders, with exponent $p^a-p^{a-h}$ at a prime of inertia order $p^h$. Repeating with disjoint support gives linearly disjoint families across the sets, since there are no nontrivial extensions of $\mathbf Q$ unramified at all finite primes.
