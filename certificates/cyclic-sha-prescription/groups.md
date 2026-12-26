# Descent to the whole group and optimality

We first compute the orders and then exhibit all classes by restriction. Use the notation of [the theorem](README.md) and [the construction](fields.md).

## 1. Order comparison

The following calculation works for any competitor in the minimality assertion. For an abelian variety $A$ over $\mathbf Q$ write $h(A)$ for the base-$p$ log order of its primary Sha, and $h_j$ for the analogous number of $E$ over $L_j$. The groups used here are finite by the base case, twist vanishing and isogeny. Write $c_q(A)$ for the Tamagawa number. We claim
$$
          h_j-h_{j-1}+r=\sum_{q\ \mathrm{ramified\ in}\ L}v_p(c_q(A_j)).
                                                        \tag{6}
$$

Here are details, including the regulator contribution. Put
$$
 Y_j=\mathrm{Res}_{L_j/\mathbf Q} E,\qquad
 X_j=E\times\prod_{i=1}^j A_i.
$$
Map $\phi:X_j\to Y_j$ by the diagonal and the inclusions of the norm kernels followed by the diagonal pullbacks from $L_i$. Over a splitting field this uses the inclusion of integral lattices given by constants and the successive kernels of summation along cosets in the regular permutation module. It is an isogeny of $p$-power degree since the orthogonal projections onto the successive constant-on-cosets spaces are averages with $p$-power denominators. Let $D$ be the absolute determinant of this integral inclusion.

Apply [Dokchitser–Dokchitser, *On the Birch–Swinnerton-Dyer quotients modulo squares*, Definition 4.1 and Theorem 4.3](https://arxiv.org/abs/math/0610290) to $\phi$. There is no $p$-torsion on rational points of either side or the duals. Indeed over the $p$-extensions this follows from $E(\mathbf Q)[p]=0$ by the invariants of a $p$-group, and for the twists and their duals one can use the filtration modulo $p$ with quotients $E[p]$. On free rational points $\phi$ has index one by point equality. The dual composed with $\phi$ on the constant factor is $[p^j]$, with all other factors rank zero. Thus $v_p(Q(\phi^t)/Q(\phi))=jr$ in that theorem. There is no divisible primary Sha contribution. Shapiro identifies the Sha of $Y_j$ with the one over $L_j$.

Use a top form on $Y_j$ and its pullback on $X_j$. In split coordinates at infinity the period ratio is $D$, and at $p$ the ratio of the differential factors has absolute value $|D|_p$ because $p$ splits and all split products have product minimal differentials. These cancel at $p$. At other places the differential factors are $p$-units. The component ratios at split places cancel, and at unramified good places all factors have good reduction. At a ramified good prime the $p$-part of the component group of $Y_j$ is trivial. Over the maximal unramified local extension its $p$-primary torsion is a product of divisible groups, by the permutation action of inertia and good reduction of $E$. It surjects on the geometric $p$-primary component group since the identity component on these local points is $p$-divisible, by smooth reduction and divisibility over the algebraically closed residue field. A finite quotient of a divisible group is zero.

Theorem 4.3 therefore gives
$$
   \sum_{q\ \mathrm{ramified\ in}\ L}\sum_{i=1}^j v_p(c_q(A_i))-h_j=jr,
$$
using zero primary Sha of $E$ and the twists. Differencing proves (6).

## 2. Local terms

At a ramified good $q\ne p$, let the inertia order in $L_j$ be $p^k$. For $k=0$ there is no contribution. Otherwise use $\mathcal O=\mathbf Z_p[\zeta_{p^j}]$ and $\lambda=\zeta_{p^j}-1$. Inertia acts on the twisted lattice by a scalar of order $p^k$. Thus its invariants on the divisible torsion are
$$
             (\mathcal O/(\lambda^{p^{j-k}}))^2
$$
with Frobenius acting by the matrix for $E$ times the character scalar, up to inversion on the twisting character. This follows by identifying the kernel on divisible points with the cokernel on the lattice via multiplication by $\zeta_{p^k}-1$. These finite invariants give the entire geometric primary component group. Indeed the identity component over the maximal unramified extension is $p$-divisible as above, so its finite $p$-primary torsion is zero. Taking Frobenius invariants gives the rational primary component group.

If $k=j$, the exponent of $p$ in $c_q(A_j)$ is consequently $\dim E(\mathbf F_q)[p]\le2$. For $0<k<j$ and a **single place** over $q$, a Frobenius lift has primitive scalar $z$ on the twisting lattice. This follows because it generates the nontrivial quotient by inertia in the full cyclic group. Thus the length of the invariant subgroup above is at most the $\lambda$-valuation of
$$
                       1-a_q z+qz^2,
$$
by Smith form over $\mathcal O$. This valuation is zero if $p\nmid\#E(\mathbf F_q)$, and otherwise is two. Indeed $q\equiv1\bmod p$ by tame abelian ramification, so in the latter case one has $(1-z)^2$ modulo $p$, and $v_\lambda(p)=\varphi(p^j)>2$. In that case the length is exactly two since $p^{j-k}\ge p$.

For the chosen primes the first $d$ contribute $r$ in aggregate at each step by (5). Each further $q_i$ contributes two if $b_{ij}>0$ and zero otherwise. Summation of (6) gives
$$
                    h_j=2\sum_i b_{ij}. \tag{7}
$$
The base criterion (4) gives (2) of the theorem. Conversely, for a competitor the two target orders imply $h_a-h_{a-1}=2m$. As each prime contributes at most two to (6), the number of ramified primes is at least $\lceil(2m+r)/2\rceil=m+d$. This argument uses one place per ramified prime. No lower bound in an unrestricted class is asserted.

## 3. Descent and transition maps

Let $W_j$ be the group of $p$-primary Weil–Châtelet classes over $\mathbf Q$ that become locally trivial over $L_j$. Restriction is injective by inflation-restriction. In fact $E(L_j)=E(\mathbf Q)$ has trivial Galois action and no $p$-torsion. Write $R_{q,j}$ for the kernel of restriction on local primary Weil–Châtelet groups. It is killed by $p^j$. It vanishes outside the ramified primes. Indeed the troublesome places $p,N$ split, and elsewhere local duality identifies the kernel with the dual of the norm quotient, given at good $q\ne p$ by
$$
                        E(\mathbf F_q)/e E(\mathbf F_q)
$$
for inertia order $e$. To see this, the formal group is uniquely $p$-divisible, inertia contributes the multiplier $e$ and the finite-field trace on points is onto. For the last claim, given a rational point $P$ of the reduction, solve $(F^f-1)U=P$ over the algebraic closure with $F$ Frobenius and $f$ the residue degree, using Lang's theorem. Then $(F-1)U$ is defined over the degree-$f$ extension with trace $P$.

Since the base primary Sha vanishes, $W_j$ is killed by $p^j$ by localization. Finite Poitou–Tate duality gives
$$
     W_j\simeq\ker\left(\bigoplus_q R_{q,j}
         \longrightarrow (E(\mathbf Q)/p^j)^\vee\right). \tag{8}
$$
In detail, in the $p^j$-Selmer group enlarge the usual local conditions to the preimages of $R_{q,j}$ under Kummer. The quotient of the enlarged group by the original one is $W_j$, by Kummer and base vanishing. Its image in the sum of the local quotients is the annihilator of the dual original Selmer group, by the self-dual Kummer conditions. That group is $E(\mathbf Q)/p^j$, and the pairing is local Tate evaluation against points modulo norms. This proves (8).

The first $d$ local norm quotients together are $(\mathbf Z/p^j)^r$ by the specified matrices on $E[p^a]$. Indeed one can compute their types on $E[p^j]$ by taking Frobenius invariants, since a finite abelian group modulo $p^j$ has the type of its $p^j$-torsion. The map from $E(\mathbf Q)/p^j$ to them is an isomorphism, by reduction modulo $p$ using (5) and equal orders. Thus projection of the kernel in (8) onto the remaining local kernels is an isomorphism. Each of these kernels is $(\mathbf Z/p^{b_{ij}})^2$ by identity Frobenius modulo $p^a$. They already account for the full order in (7). This proves surjectivity onto primary Sha over $L_j$, with every class descending as stated.

Finally the groups $W_j$ are nested in the same global group. The projections just used commute with their inclusions. At $q_i$ the nested local kernels are precisely $p^{a-j}$ times the top kernel, by the norm quotients (or their orders and exponents inside $(\mathbf Z/p^{b_i})^2$). This gives simultaneous identifications in (1). Corestriction on descended classes multiplies by the relative degree by the restriction-corestriction identity.
