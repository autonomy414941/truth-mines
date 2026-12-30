# A ramified Euler quotient that passes every proper section and every character test

## The obstruction

Fix an odd prime $p$, $r\ge1$, $h\ge2$, and put $K=\mathbb Q(\mu_p)$. Let $E$ have order $p^{1+2r}$ as in [Theorem 1](determinants.md). The cyclotomic $\mathbb Z_p$-extension of $K$ has layers $K_N$ of degree $p^N$.

**Theorem 2.** There exists one pure motive $V$ over $K$ of weight 11 and rank $2p^h$ with the following property. For every $a\ge0$ there are infinitely many rational primes $q$, two places $v,w$ of $K$ above $q$, and an $E$-extension $L/K$ disjoint from $K_\infty$ such that the following holds. Put $G_N=\operatorname{Gal}(LK_N/K)$. For each $n\ge7$ form the tuple

$$
\mathcal R_N(\tau,n)=\frac{L^{(v)}(V\otimes\tau,n)}{L^{(w)}(V\otimes\tau,n)},
\qquad \tau\in\operatorname{Irr}(G_N).
$$

Here $(v)$ omits the local factor at $v$, and likewise for $w$. We use the Artin twist convention specified in §1. The tuple is a unit in the maximal central order at $p$, and the following conclusions hold simultaneously for all these $n$.

* It is an integral group-ring determinant for $N<a+h$.
* At $N=a+h$ it has **exact order $p$** modulo integral determinants. Yet on every proper section it is an integral determinant. For each character of $\operatorname{Gal}(K_N/K)$ all the remaining $E$ coordinates jointly come from a unit over that character's ring of integers.
* It still fails to lift at every $N>a+h$. Every abelian-subgroup test still passes.

The same assertions hold for the local Euler quotients at every integer twist. The motive and base stay fixed as $a$ varies. The place and the auxiliary ramified extension may vary. One may also take a rank $p^h$ Artin motive in place of $V$. The weight-11 construction uses the level-one modular form $\Delta$.

Thus a procedure discarding such a pair of ramified Euler corrections once the proper-section and single-character comparisons have passed can change the integral answer for actual higher-twist values. In particular even agreement at all smaller levels and all these twists is insufficient. This does **not** contradict ETNC. Its cohomological element must be changed along with the Euler data, and common formulations require ramified places in the omitted set throughout. Nor does this address unramified Euler moves where an invertible group-ring element supplies the correction at once.

## 1. Local calculation and a sharp degree threshold

Suppose $q\equiv1\bmod p$, $v_p(q-1)=a+1$, and $v,w$ have norm $q$. In the $E$-extension let the inertia groups be $\langle x_1\rangle$ and arithmetic Frobenius modulo inertia be $z,z^{-1}$ respectively. Choose a generator $t$ of the cyclotomic direction so that Frobenius at both places is $t^{p^a}$. This is possible because the cyclotomic image is $1+p\mathbb Z_p$ and $\log q$ has valuation $a+1$. Let the motive be unramified there with the same inverse Euler polynomial $P(X)\in\mathbb Z[X]$ and $P(1)\in\mathbb Z_p^\times$. The variable $X$ in the inverse local factor specializes to $q^{-n}$.

Use geometric Frobenius for cohomology and take the dual of the arithmetic Artin representation in the twist. On tame inertia invariants this pairs the eigenvalues of the motive with those of $\tau$ on arithmetic Frobenius (transpose does not change them). Using the opposite Artin indexing just applies the contragredient involution to the tuple. A linear character has the same factor at both places, even when its inertia invariants vanish. On $\rho_j$, the $x_1$-fixed space has dimension $p^{r-1}$. In the notation of Theorem 1 the nonlinear coordinate is

$$
s_r=s_1^{p^{r-1}},\qquad
s_1=\frac{P(\zeta U)}{P(\zeta^{-1} U)},\qquad U=q^{-n}t^{p^a}.
$$

The group ring $B=O[C_{p^N}]$ is local, with residue $\zeta=t=1\bmod(\pi,T)$. Both factors are units and $s_1\in1+\pi B$. Hence $s_r\in1+p^{r-1}\pi B$ by binomial expansion. All proper-subgroup tests pass.

For $r=1$ there is an exact test on the polynomial. Decompose its reduction
$$
\overline P(X)=\sum_{i=0}^{p-1} X^i P_i(X^p),\qquad
d=\min_{1\le i<p}\operatorname{ord}_{Y=1} P_i(Y)
$$
with $\operatorname{ord}0=+\infty$. Assume $N=a+h$ with $h\ge 1$. Then
$$
\begin{aligned}
s_1\text{ lifts }&\iff d\ge p^{h-1},\\
s_1\text{ passes all root tests }&\iff d\ge(p-1)p^{h-2}\quad(h\ge2).
\end{aligned}
$$
For $h=1$, passing all root tests forces a lift. At $N\le a$ the lift criterion is the same as at $t=1$.

Indeed, in computing $(s_1-1)/\pi$ modulo $p$, divide the polynomial difference **before** reduction. The denominator is a unit. The numerator becomes
$$
\sum_{i=1}^{p-1}\epsilon_i\,X^i P_i(X^p),\qquad
\epsilon_i=(\zeta^i-\zeta^{-i})/\pi,\qquad X=1+T^{p^a}.
$$
The $\epsilon_i$ are units since $\epsilon_i\equiv 2i\bmod \pi$. Substitution embeds $(O/p)[X]/(X-1)^{p^h}$ into $B/pB$. Divisibility by $(X-1)^{pk}$ is equivalent to divisibility of every $P_i(Y)$ by $(Y-1)^k$, using the basis $1,X,\ldots,X^{p-1}$ over the ring in $Y=X^p$. Apply Theorem 1 with thresholds $T^{p^N}$ and $T^{(p-1)p^{N-1}}$. For $h=1$, a multiple of $(X-1)^{p-1}$ modulo $X^p-1$ has all coefficients equal in the power basis, whereas the displayed numerator has constant coefficient zero there. This proves the test.

In particular a failure hidden from all roots requires degree at least $(p-1)p^{h-1}+1$ for $h\ge2$. This lower bound for polynomials is attained by $1+X(X^p-1)^{(p-1)p^{h-2}}$. If the reduction is reciprocal up to a nonzero scalar with degree preserved, its degree must be a multiple of $p$. Indeed mod $X^p-1$ it is a nonzero constant by the root criterion. Reversal multiplies this constant by $X^{\deg P}$. For $h=2$ the reciprocal lower bound is therefore $p^2$, attained by the Artin example below.

For $r>1$ the following implication suffices. If $s_1$ lifts for rank parameter $1$, then $s_r$ lifts for $r$. If $\bar b=(s_1-1)/\pi\bmod p$ is nonzero in the joint kernel $T^{(p-1)m}A$, then
$$
(s_r-1)/(p^{r-1}\pi)\equiv b\bmod p.
$$
Indeed $\bar b^2=0$. In the first $p$th power the terms of degrees $2,\dots,p$ after division by $p\pi$ have integral coefficients times $b^j$, including $\pi^{p-1}b^p/p$. They vanish modulo $p$. Induct in the same way for subsequent powers.

## 2. The motive and the primes

Set $D=p^h+1$. Choose a monic integral polynomial of degree $D$ with separable reductions at three distinct primes away from $p$, of factor degrees $(D)$, $(1,D-1)$ and $(2,1,\ldots,1)$. Take the first prime $1\bmod p$ and the last larger than $D$. Finite-field irreducibles, Dirichlet's theorem and the Chinese remainder theorem give such polynomials. The splitting field $F$ has group $S_D$. In fact the first pattern gives transitivity, the second gives a transitive point stabilizer and the third gives a transposition. The sign field is ramified away from $p$ at some finite prime. Otherwise it would be the unique quadratic subfield of $\mathbb Q(\mu_p)$ by the quadratic discriminant formula, but the first prime splits there and its $D$-cycle is odd. Since $D\ge10$ and $A_D$ is simple, every nontrivial Galois subfield of $F$ contains the sign field. Thus $F$ is disjoint from every finite Galois extension of $\mathbb Q$ unramified away from $p$ at finite primes.

Let $W$ be the deleted permutation representation of $S_D$, of dimension $p^h$, and take
$$
V=(M_\Delta\otimes W)|_K.
$$
Here $M_\Delta$ is the standard rank-two weight-11 modular motive attached to the normalized weight-12 discriminant cusp form. We use the classical theorems of [Scholl](https://doi.org/10.1007/BF01231194) on modular motives and [Deligne](https://www.numdam.org/item/SB_1968-1969__11__139_0/) on their Galois representations. In particular at $q\ne p$ the inverse polynomial for $\Delta$ is $1-\tau(q)X+q^{11}X^2$, and its integral residual representation at $p$ is unramified outside $p$.

In the compositum of the residual field and $\mathbb Q(\mu_{p^{a+2}})$ take an element of $p$-power order lifting $1+p^{a+1}$. Such a lift exists by taking the $p$-part of any lift in the cyclic group it generates. Its residual eigenvalues are both $1$. Impose also a $D$-cycle in $F$ using disjointness. By Chebotarev there are infinitely many such primes $q$. They have $v_p(q-1)=a+1$ and split completely in $K$. The same residual eigenvalues occur with either Frobenius convention. The inverse Euler polynomial at each prime above $q$ satisfies
$$
\overline P(X)=D_h(X)^2,\qquad
D_h(X)=\sum_{i=0}^{p^h}X^i=1+X(X-1)^{p^h-1}\ \text{in }\mathbb F_p[X].
$$
The single factor $D_h$ is the inverse polynomial for $W$ at a full cycle. In particular $P(1)\equiv1$.

Put $k=p^{h-1}-1$. For $P=D_h$ or $D_h^2$ modulo $p$, the minimum $d$ of §1 is $k$. To see this, write
$$
D_h=1+X(X-1)^{p-1}(X^p-1)^k.
$$
The coefficient at $X^1$ of $X(X-1)^{p-1}$ is $1$. Modulo $(X^p-1)^{k+1}$ the term persists, multiplied by $2$ in the square since $k\ge1$. Thus $d=k$, between $(p-1)p^{h-2}$ and $p^{h-1}-1$. This gives the nonzero joint kernel element at $N=a+h$, and the same argument for the smaller thresholds gives lifts at all smaller levels, including $t=1$. A lift at any larger level would project to the failed one. The exponents $n$ dropped out when reducing modulo $p$. Finally $n\ge7$ lies in the absolute convergence region by weight 11 and the [Weil bound](https://doi.org/10.1007/BF02785225). The Artin factors have finite image and the finitely many ramified local denominators are nonzero there. Consequently the displayed ratios really are ratios of nonzero imprimitive values, with no analytic continuation or leading-term conjecture needed.

## 3. Constructing the ramification

Here are explicit Kummer equations, in the spirit of the classical Heisenberg covering (compare [Hirano–Morishita, §2](https://arxiv.org/abs/1906.00627)). Choose integers $A,c_0$ with $v_q(A)=1$, $q\nmid c_0$ and $B_0=1+c_0^p A$ of valuation one at another prime away from $pq$. One can take $c_0=1$ and prescribe $A$ modulo the squares of the two primes. Choose an integer $c$ that is a non-$p$th power unit mod $q$. Set
$$
 \alpha^p=A,\quad \beta^p=B_0,\quad H=1+c_0\alpha,\quad
 C=\prod_{i=0}^{p-1}(1+c_0\zeta^i\alpha)^i,\quad \gamma^p=c C.
$$
The classes of $A,B_0$ in $K^\times/K^{\times p}$ are independent by their valuations. Write $x$ for the automorphism multiplying $\alpha$ by $\zeta$ and fixing $\beta$, and $y$ for the one multiplying $\beta$ by $\zeta$ and fixing $\alpha$. The norm of $H$ is $B_0$ and $xC/C=H^p/B_0$. If $\gamma$ lay in $K(\alpha,\beta)$ then $x\gamma/\gamma$ would be a constant $p$th root of unity times $H/\beta$ and $y\gamma/\gamma$ a constant $p$th root. These formulas contradict commutation of $x$ and $y$. Thus the degree is $p^3$, and we can take
$$
 x\gamma=(H/\beta)\gamma,\qquad y\gamma=\gamma,\qquad z\gamma=\zeta\gamma
$$
with $z$ fixing $\alpha,\beta$. They have order $p$ by the norm identity, and $xy=zyx$. This is the required Heisenberg group.

Choose $v,w$ where the respective residues of $\zeta$ are $c^{(q-1)/p}$ and its inverse. They are distinct since $p$ is odd. Choose primes above them with $\beta\equiv1$. Locally $\beta$ belongs to the ground field by Hensel's lemma, $\alpha$ is totally ramified of degree $p$, and $C\equiv1$ at $\alpha=0$. The last radical gives an unramified extension of degree $p$ over the $\alpha$-field since the residue of $c$ is a non-$p$th power. The decomposition group is $\langle x,z\rangle$ as it fixes $\beta$ and has order $p^2$. The element $x$ fixes the residue of $\gamma$, and $q$th powering on that residue multiplies it by $c^{(q-1)/p}$. Thus inertia and Frobenius are exactly as required.

For $r>1$ take $r-1$ further triples with $A_i\equiv1$, $c_{0,i}\equiv0$ modulo $q$ and $c_i=1$. They split at $q$ by Hensel's lemma at each step. Ensure independence of all $2r$ Kummer classes as follows. At each step pick two fresh primes away from $pq$ and all earlier $A_i B_{0,i}$. Take $c_{0,i}=q$, and prescribe $A_i$ to have valuation one at the first prime and $1+c_{0,i}^p A_i$ to have valuation one at the second. The other entry is a unit there in each case. This works by the Chinese remainder theorem. The resulting valuation matrix is triangular with invertible diagonal blocks, also after base change to $K$, since the primes are unramified in $K$.

The compositum has the full direct product as group. It surjects onto the abelianization by Kummer independence, and every maximal subgroup of a finite $p$-group contains the commutator subgroup. Quotient by the kernel of multiplication on the $r$ centers to get $L$ with group $E$. The first factor embeds and retains precisely the local behavior at $v,w$. No degree-$p$ subextension of $L/K$ can be unramified outside $p$, since every nonzero Kummer combination has valuation nonzero modulo $p$ at one of the chosen primes. This gives disjointness from $K_\infty$ and completes Theorem 2.

## 4. Small data and an independent phase example

Take $p=3,r=1,h=2,a=0,q=7$. One may use
$$
 \alpha^3=7,\qquad \beta^3=57,\qquad
 \gamma^3=3(1+2\zeta\alpha)(1+2\zeta^2\alpha)^2.
$$
Use the valuations at 7 and 19, and $3^2=2\bmod7$. For $W$ take the polynomial $X^{10}-2X-4$. The factor degrees at $7,5,13$ are $(10),(1,9),(1,2,7)$ respectively. The seventh power of the last permutation is a transposition. From the product for $\Delta$, $\tau(7)=-16744$. If $\lambda_1,\lambda_2$ are the roots of $Y^2+16744Y+7^{11}$, the exact polynomial is
$$
 P(X)=\prod_{j=1}^2\sum_{i=0}^9 (\lambda_jX)^i.
$$
The first failing group has order $243$. The proper-section kernel has rank 9 and the joint kernel rank 6. For this $P$, $(s_1-1)/\pi$ reduced further modulo $\pi$ has $T$-order 7. Indeed it is $2X\overline P'(X)/\overline P(X)$ with $X=1+T$, and $D_2'(X)=-(X-1)^7$ in characteristic 3.

The same field at layer zero gives a different conclusion with the weight-11 modular motive $M_\Delta\otimes\chi_{-4}$, where the quadratic factor has value $-1$ at 7. Its polynomial is $Q(X)=1-16744X+7^{11}X^2$. Put $u=7^{-n}$ and $e_x=(1+x+x^2)/3$. Each of the two individual inverse Euler tuples can be normalized by the group-ring unit $1+(Q(u)-1)e_x$. Indeed $Q(u)\equiv1\bmod 3$ and the inverse uses $Q(u)^{-1}$ in place of $Q(u)$. On the nonlinear block the normalized values are
$$
s_\pm=Q(\zeta^{\pm1}u)/Q(u)\equiv-2\zeta^{\pm1}\pmod{3\pi}.
$$
For the congruence subtract $Q(u)$ before using $u\equiv1$ and $Q(X)\equiv1-X+X^2\bmod 3$. The product gives $4$ and the ratio gives $\zeta^2$. The latter has nonzero linear term in $\pi$, the former first differs from 1 at order two in $\pi$. They generate the full $C_3^2$ of Theorem 1 at $N=0$. Thus two **actual** Euler omissions generate the entire proper-section kernel. The ratio has complex absolute value one on every character since the numerator and denominator are conjugates. Its nontrivial relative class is the class of a root of unity, even though the ratio itself need not be a root of unity. At $n\ge7$ the common primitive value cancels as above.
