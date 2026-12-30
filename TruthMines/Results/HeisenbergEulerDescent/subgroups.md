# Prime-order Sylow subgroups do not suffice for detection on abelian subgroups

## Two different restriction problems

Let $D_p(G)=K_0(\mathbb Z_p[G],\mathbb Q_p)_{\rm tors}$. In this note the kernel
$$
 \mathcal B_p(G)=\bigcap_{A\le G,\ A\ {\rm abelian}}\ker(D_p(G)\longrightarrow D_p(A))
$$
uses only **subgroups**. The [abelian-section kernel](transfer.md) $\mathcal A_p(G)$ also tests every abelian quotient of every subgroup. The classical reduction in [Johnston–Nickel, §7.3](https://arxiv.org/abs/1703.06803) concerns abelian subextensions, which can be sections. It does not justify the universal assertion $\mathcal B_p(G)=0$ for prime-order Sylow $p$-subgroups.

**Theorem 5.** Let $p$ be odd, let $\ell$ be prime with $\ell\mid p-1$, and let $B$ be the Heisenberg group of exponent $\ell$ and order $\ell^3$ for $\ell$ odd. For $\ell=2$ take either $Q_8$ or $D_8$. Then for $G=C_p\times B$,
$$
 \mathcal A_p(G)=0,\qquad \mathcal B_p(G)\simeq C_\ell^{\,\ell(\ell-1)/2}.
$$
Every element of the latter kernel occurs as the class of an Euler omission for a pure motive of weight 11 ($\ell$ odd) or 22 ($\ell=2$), with one motive and one extension per group, by varying the omitted set. These are actual imprimitive value ratios in the absolute convergence region.

## 1. A counterexample with 24 elements

For $C_3\times Q_8$ assign to $\chi\otimes\rho$ the value $(-1)^{\dim\rho}$ if $\chi=1$ on $C_3$, and 1 otherwise. This equivariant tuple of units defines a class. Each abelian subgroup is $A_3\times A_2$ with $[Q_8:A_2]$ even. The $C_3$-trivial part of a character induced from it either vanishes or has dimension $[Q_8:A_2]$. Every restricted tuple is therefore identically 1. The quotient by $Q_8$ sees $(-1,1)$ in $\mathbb Z_3^\times\times\mathbb Z_3[\zeta_3]^\times$. The two entries disagree in the common residue field. This class has order two.

There is a small arithmetic source. At 7 take the weight-22 motive $\operatorname{Sym}^2 M_\Delta\otimes\chi_{-4}$. The residual eigenvalues of $\Delta$ at 3 for Frobenius at 7 are $1,1$ by $\tau(7)=-16744$, whereas $\chi_{-4}(7)=-1$. Hence the inverse Euler polynomial at $7^{-n}$ is a unit congruent to $2^3=-1\bmod 3$ for every integer $n$. Prescribe decomposition and inertia both $C_3$ in the direct product, possible since $7\equiv1\bmod3$. Use the [regular permutation construction](realization.md) over $\mathbb Q$ at this place. The local inverse Euler tuple has just the stated residue discrepancy, as made precise below. For $n\ge13$ it is a ratio of nonzero $L$-values, one omitting that place.

## 2. Exact kernel

Set $O=\mathbb Z_p[\zeta_p]$. For any unramified extension ring $R$ of $\mathbb Z_p$ the map from $R[C_p]$ to $R\times(R\otimes O)$ is the pullback matching residues in the residue field of $R$. This follows by evaluating at 1 and $\zeta_p$ and using the ideal $(g-1)$ in the first kernel. The same matching condition applies to units. In particular $D_p(C_p)=\mathbb F_p^\times$.

The character blocks of $B$ split integrally over $\mathbb Z_p$. For odd $\ell$ use the shift model with $\mu_\ell\subset\mathbb Z_p$. For $D_8$ the usual integral two-dimensional representation works. For $Q_8$ the quaternion algebra splits at every odd $p$. Concretely take the two anticommuting matrices
$$
 \begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
 \begin{pmatrix}u&v\\v&-u\end{pmatrix},\qquad u^2+v^2=-1.
$$
There is a solution modulo $p$ by intersecting the two sets of $(p+1)/2$ possible values of $u^2$ and $-1-v^2$, and Hensel lifting gives an integral solution. In every case matrix Fourier inversion is integral since $p\nmid|B|$. Thus
$$
 D_p(C_p\times B)=\prod_{\rho\in{\rm Irr}(B)}\mathbb F_p^\times.
$$
A coordinate is the residue of the $C_p$-trivial determinant divided by that at a nontrivial $C_p$ character. This also proves the assertion about the class of the omission at 7.

It is enough to restrict to $C_p\times L$ for maximal abelian $L\le B$. In case $\ell=2$ one may compute over unramified splitting integers for the cyclic subgroup of order four, since the residue matching conditions descend. A character of $L$ nontrivial on $Z(B)$ induces a nonlinear irreducible of $B$, so all nonlinear coordinates must be 1. A character trivial on the center induces the sum of its $\ell$ linear extensions to $B$. In the two-dimensional dual space $V$ of $B^{\rm ab}$ these extensions are precisely one affine line. All affine lines arise. The remaining condition is that the product of the coordinates on each line be 1. The abelianization of $G$ sees all these coordinates individually, proving $\mathcal A_p(G)=0$.

The product on the whole plane is 1 by partition into parallel lines. Multiplying all lines through a point then shows that its coordinate has $\ell$th power 1. Choose a generator of $\mu_\ell(\mathbb F_p)$ and write the coordinates as exponents $f:V\to\mathbb F_\ell$. The exact condition is zero sum on every affine line. These are precisely polynomial functions of total degree at most $\ell-2$:

* Such polynomials sum to zero on any affine line, by summing univariate powers of degree at most $\ell-2$ over $\mathbb F_\ell$.
* The span of line indicators is the space of polynomials of total degree at most $\ell-1$. One direction follows from the indicators $1-(L-c)^{\ell-1}$. Conversely functions of a nonzero linear form $L$ are linear combinations of its level indicators. The powers $(X+aY)^j$ for $a\in\mathbb F_\ell$ span each homogeneous degree $j\le\ell-1$ by Vandermonde and the nonvanishing binomial coefficients.
* Evaluation is injective for degrees in each variable below $\ell$ by univariate root counting twice. Orthogonal complementation now gives dimension $\ell^2-\ell(\ell+1)/2=\ell(\ell-1)/2$.

This proves the exact kernel. The elementary finite-plane rank calculation serves here to identify the group-ring obstruction.

## 3. Realizing every class by a single motive for each group

For $\ell=2$ the kernel has order two. For general odd $p$ the same construction as at 7 works with a character chosen so the local scalar has nonsquare residue. More precisely take a faithful character $\chi$ of a cyclic extension of degree $p-1$ inside a prime-conductor cyclotomic field of conductor different from $p$. Use the coefficient field $\mathbb Q(\mu_{p-1})$, which splits at $p$. At a rational prime $q\equiv1\bmod p$ prescribe unipotent residual $\Delta$ and a character value reducing to $\lambda\in\mathbb F_p^\times$ with $1-\lambda$ a nonsquare. This is possible by Chebotarev, since the character field extension cut out by $\chi$ is totally ramified at its conductor while the residual and $p$th cyclotomic fields are unramified there. One may take the identity in the latter compositum. Choose the inverse character value instead if needed by the Frobenius convention. At a place with decomposition and inertia $C_p$ the motive $\operatorname{Sym}^2 M_\Delta\otimes\chi$ gives scalar $(1-\lambda)^3$ modulo $p$. Taking $(p-1)/2$ distinct copies of this prescription gives the constant $-1$ on linears and 1 on the degree-two block. Use the simultaneous construction in [Theorem 4, §5](realization.md), over $\mathbb Q$.

For odd $\ell$ use $M_\Delta\otimes\chi$ with the same degree-$(p-1)$ character. Fix $\omega\in\mathbb F_p^\times$ of order $\ell$. Choose $\lambda$ with $1-\lambda^\ell$ a nonzero non-$\ell$th power. To justify this choice, let $U$ be the subgroup of $\ell$th powers. It has size $>1$ since $\ell$ is odd. If $1-U\subset U\cup\{0\}$ then all differences of elements of $U$ lie in $U\cup\{0\}$. Interchanging two distinct elements gives $-1\in U$, so $U\cup\{0\}$ is an additive subgroup of $\mathbb F_p$, impossible for this size.

Take $g\in B$ noncentral, and use local inertia $C_p$ with Frobenius lift $g$ in $B$, by adjoining the unramified degree-$\ell$ extension to the totally ramified degree-$p$ one. Prescribe the character value at this prime to reduce to $\lambda\omega^j$ for any chosen $j$. On a linear character of $B$ with value $\omega^i$ at $g$, the residue discrepancy is $(1-\lambda\omega^{i+j})^2$. On each nonlinear block it is the product over $i$ since $g$ has regular spectrum there. Taking $(p-1)/\ell$ copies converts the linear residues to an $\ell$th-root-valued function. Its exponent vector $u$ has nonzero sum, because the product is $(1-\lambda^\ell)^{2(p-1)/\ell}\ne1$. Therefore the translates of $u$ span all functions on $\mathbb F_\ell$ by the local ring $\mathbb F_\ell[C_\ell]$, where a nonzero augmentation makes an element a unit.

We may now prescribe any zero-sum function of the linear form $i$ on $V$. The nonlinear coordinate is automatically trivial since it is the product of that function's root-of-unity values. Varying $g$ gives all nonzero linear forms. Powers through degree $\ell-2$ span the kernel by §2. Prescribing a finite stock of disjoint places for the indicated translates and their multiplicities realizes all classes on one extension with the same motive. All twists give the same residues since $q\equiv1\bmod p$. Absolute convergence holds for $n\ge7$ in weight 11 and $n\ge13$ in weight 22.

## 4. The residue condition at a faithful cyclic complement

For $G=C_p\rtimes C_e$ with faithful action, $1<e\mid p-1$, put $E=\mathbb Q_p(\zeta_p)^{C_e}$. The central unit coordinates are the $e$ linear values $a_\psi\in\mathbb Z_p^\times$ for the complement and the nonlinear determinant $d\in O_E^\times$. Indeed the nonlinear representation is obtained by induction from a nontrivial $C_p$ character, with its conjugates. It is realized on $\mathbb Q_p(\zeta_p)$ as an $E$-vector space by multiplication and the Galois action. The exact condition is
$$
 d\equiv\prod_\psi a_\psi\pmod{\mathfrak p_E}.
$$
In the induced coset basis over $\mathbb Z_p[\zeta_p]$, reduction makes the $C_p$ action trivial and leaves the regular representation of $C_e$, proving necessity. Conversely first lift the linear values in $\mathbb Z_p[C_e]$. Its nonlinear determinant is their product. Take the unique $e$th root $v\equiv1\bmod\mathfrak p_E$ of the remaining ratio. By the pullback in §2, $(1,v)$ is a unit of $\mathbb Z_p[C_p]$. Its nonlinear determinant is $v^e$ as $v$ is fixed by the complement. This proves sufficiency.

Consequently restriction to $C_p$ is an isomorphism onto $\mathbb F_p^\times$, up to the convention of inverting the discrepancy. In particular at $S_3$ and 3 the defect is $C_2$ with test $a_{\bf 1}a_{\rm sgn}\equiv d\bmod3$. The integral crossed product of a ramified extension by its Galois group cannot be treated as a maximal matrix order in this argument. This is consistent with [Johnston–Nickel, Prop. 3.4 and Cor. 3.5](https://arxiv.org/abs/1210.8298).

## 5. A sufficient replacement for the subgroup claim

Suppose a Sylow $p$-subgroup $P$ has order $p$ and $C_G(P)$ is abelian. Then $\mathcal B_p(G)=0$. Indeed every ordinary elementary subgroup of order divisible by $p$ is abelian. At the prime $p$ it is a product of a cyclic $p'$-group with $P$ up to conjugacy. At a different prime the $p$-part belongs to the central cyclic factor, so the whole subgroup lies in a conjugate of $C_G(P)$. Subgroups of order prime to $p$ have trivial defect. The ordinary elementary-subgroup detection argument in [Theorem 3, §1](transfer.md) from Witt–Berman induction onwards now applies directly using only subgroup tests. The case $p\nmid|G|$ is immediate.

In particular the subgroup conclusion at odd primes holds for the following seven groups.

| Group | Centralizer check at the odd divisors of the order |
|---|---|
| $A_5$, $S_5$ | The possible cycles have length three or five. The centralizers in $S_5$ are $C_3\times C_2$ and $C_5$. |
| $\mathrm{SL}_2(3)$, $\mathrm{GL}_2(3)$ | The centralizer of an order-three Jordan block in the full matrix algebra consists of polynomials in that block. |
| $2S_4^-$ | The centralizer maps into $C_3$ downstairs with central kernel of order two. |
| $\mathrm{SL}_2(5)$ | The order-three and order-five elements are nonscalar in dimension two. Their matrix centralizers are commutative. |
| $\mathrm{PSL}_2(7)$ | A centralizing projective element lifts to one commuting with the odd-order lift of the chosen element, since the other sign has even order. The nonscalar matrix argument applies. |

The orders show that all the odd Sylow subgroups in this table have prime order when nontrivial. This checks the subgroup implication alone. Arithmetic hypotheses in any application still require their own verification.
