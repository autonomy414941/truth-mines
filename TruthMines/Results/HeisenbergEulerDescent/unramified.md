# Unramified Euler corrections with an arbitrarily late first failure

## Theorem 6

Fix $p=11$, $K=\mathbb Q(\mu_{11})$, and the cyclotomic layers $K_N/K$ of degree $11^N$. There exist a **fixed** Heisenberg extension $L/K$ of degree $11^3$ disjoint from $K_\infty$ and a **fixed** rank-two weight-11 motive $V$ such that the following holds. Write $G_N=\operatorname{Gal}(LK_N/K)$. Use a chosen coefficient prime with completion $\mathbb Q_{11}$.

For every $N\ge2$ there are disjoint sets $S_+,S_-$ of two finite places each, all away from 11 and **unramified in the tower and for the motive**. For every $n\ge7$ with $n\not\equiv1\bmod11$, form
$$
 R_j(\tau)=\frac{L^{(S_+)}(V\otimes\tau,n)}{L^{(S_-)}(V\otimes\tau,n)},
 \qquad \tau\in{\rm Irr}(G_j).
$$
One may use the same additional finite omitted set on both sides, in particular one containing all ramified places. The following statements hold simultaneously for those $n$.

1. For every $j<N$, $R_j$ is the determinant of an integral group-ring unit.
2. At $j=N$ it is a maximal central unit of **exact order 11 modulo integral determinants**. Nevertheless it lifts integrally on every proper section. For each $11^N$th root $\xi$, the specialization in the cyclotomic variable lifts to a **single** unit over $\mathbb Z_{11}[\xi]$ of the Heisenberg group ring.
3. For the **same four places** the tests at all finite-order characters of the whole cyclotomic direction pass, retaining the full Heisenberg group over each coefficient ring. Nevertheless at every $j\ge N$ the class has exact order $11^{j-N+1}$. For $j>N$ it is already detected on a maximal abelian subgroup. At $N=2$ one can take the places above the explicit rational primes $30097$ and $38083$ given in §4. A second choice of sets at each $N$ covers the excluded residue class, with $V,L,K$ unchanged.

The example uses two **nonunit** unramified Euler corrections on each side, whose valuations cancel. It rules out discarding their quotient on the basis of characterwise valuations, integral proper-section comparisons and all the individual cyclotomic tests together. It is compatible with the usual change-of-set formula for ETNC. The associated local perfect complexes have a nonzero relative difference, calculated in §5. In particular this is a counterexample to a descent implication, not to ETNC.

## 1. An integral calculation at any odd prime

Let $P=\langle x,y,z\rangle$ be the Heisenberg group of order $p^3$ and exponent $p$ with $xy=zyx$. Put $G=P\times C_M$, $M=p^N$, $N\ge2$, $C_M=\langle t\rangle$. Use $B=\mathbb Z_p[\zeta_p][C_M]$ and $\pi=\zeta_p-1$ as in [Theorem 1](determinants.md). Suppose
$$
 \alpha,\beta\in1+p\mathbb Z_p,\qquad
 v_p(1-\alpha)=v_p(1-\beta)=1,\qquad v_p(\beta-\alpha)=N .
$$
Consider the rational unit
$$
 U(t)=\frac{1-\alpha t}{1-\beta t}.
$$
The normalized tuple with all linear coordinates 1 and nonlinear coordinate
$$
 s=\left(\frac{U(\zeta_p t)}{U(t)}\right)^p \tag{1}
$$
is a nonzero member of the joint kernel of Theorem 1.

To see this put $W=\sum_{i=0}^{M-1}t^i$, $W_\zeta=\sum_{i=0}^{M-1}\zeta_p^it^i$ and
$$
 \lambda=\frac{p(\beta-\alpha)}{1-\beta^M}\in\mathbb Z_p^\times,\qquad
 u=1+\frac{\lambda}{p}W.
$$
The valuation of $1-\beta^M$ is $N+1$ by successive binomial expansions. Expanding the cyclic geometric sum gives
$$
 U=1+\frac{\lambda}{p}\,t\sum_{i=0}^{M-1}\beta^i t^i.
$$
Thus $U-u$ is integral and has augmentation divisible by $p$, since both augmentations belong to $1+p^{N-1}\mathbb Z_p$. As $W^2=MW$ and multiplication by $W$ uses only the augmentation,
$$
 u^{-1}=1-\frac{\lambda W}{p(1+\lambda M/p)}
$$
makes $(U-u)u^{-1}$ integral. The augmentation proves $U/u\in\mathbb Z_p[C_M]^\times$. For any such unit $A$ the full-group unit $A(zt)/A(t)$ gives the tuple in (1) with $A$ in place of $U$. It therefore suffices to use $u$.

Now
$$
 u^p=1+cW,\qquad
 c=\frac{(1+\lambda M/p)^p-1}{M}\equiv\lambda\bmod p.
$$
Here $N\ge2$ and $p$ odd ensure every higher term after division by $M$ vanishes mod $p$. The reduced coordinate is
$$
 s_0=\frac{1+cW_\zeta}{1+cW},\qquad
 \frac{s_0-1}{\pi}=\frac{c}{1+cW}\sum_{i=0}^{M-1}
                 \frac{\zeta_p^i-1}{\pi}\,t^i. \tag{2}
$$
The denominator is a unit by augmentation. The coefficient at $t^1$ of the sum is 1, so $s_0\in1+\pi B$ and $s_0\notin1+p\pi B$. At any $M$th root $\xi$ the sum factors as
$$
 \left(\sum_{a=0}^{p-1}\frac{\zeta_p^a-1}{\pi}\otimes\xi^a\right)
 \left(\sum_{b=0}^{M/p-1} 1\otimes\xi^{pb}\right).
$$
The last factor is either zero or $M/p$, divisible by $p$. This computation holds in the **tensor product** of coefficient rings, without identifying the two roots. Theorem 1 gives all proper-section and root tests, nonvanishing and exact order $p$. Projection to any smaller layer is a proper quotient. Equivalently (2) reduces modulo $\pi$ to $-\bar c\,t(t-1)^{M-2}$, since $W=(t-1)^{M-1}$ in characteristic $p$ and $W$ annihilates this derivative.

## 2. A modular motive and primes with a prescribed difference

Take $p=11$ from now on. The [exact checks](checks/unramified.py) use
$$
 q_0=30097,\qquad \tau(q_0)\equiv722\bmod1331,\qquad
 \tau(2)=-24.
$$
Let $g$ denote a Frobenius matrix at $q_0$ in the integral 11-adic representation of $\Delta$ with trace $\tau(q_0)$ and determinant $q_0^{11}$. We use the representation convention where arithmetic Frobenius has this polynomial, or the dual of the cohomological realization. The two eigenvalues have distinct residues and are $25,92\bmod121$ in that order. Diagonalize over $\mathbb Z_{11}$ by the integral eigenspace projectors. Then
$$
 g^{10}\equiv I+11\operatorname{diag}(3,8)\pmod{121}.
$$
A Frobenius $h$ at 2 has nonsplit residual polynomial, since the discriminant is $7\bmod11$. Both off-diagonal entries of $h$ in this basis are nonzero modulo 11. For
$$
 \kappa=h g^{10} h^{-1}g^{-10}=I+11D
$$
the coefficient $D_{11}$ is a unit. Indeed modulo 11 it equals $h_{12}h_{21}(3-8)/\det(h)$. We use actual Frobenius lifts in the absolute Galois group when forming the commutator, so its cyclotomic character is 1. For $N\ge2$,
$$
 \kappa^{11^{N-1}}\equiv I+11^N D\bmod 11^{N+1}.
$$
Consequently the first eigenvalues of $g$ and $\kappa^{11^{N-1}}g$ differ by valuation exactly $N$. In the diagonal basis the product of the off-diagonal perturbations is zero modulo $11^{N+1}$ and the two diagonal entries stay distinct modulo 11. This argument avoids any large-image assumption.

Let $\chi$ be the order-five character modulo 191 chosen to have Euler eigenvalue $\lambda_0$ at $q_0$, the Teichmüller lift of 4 at our chosen place of $\mathbb Q(\mu_5)$. Indeed $q_0^{38}=49\bmod191$ has order five. Set $V=(M_\Delta\otimes\chi)|_K$. The coefficient field splits at 11 and $\lambda_0\equiv1170\bmod1331$. Use the Artin convention of [Theorem 2](arithmetic.md).

Choose two rational primes $q_1,q_2$ with Frobenius images in the representation modulo $11^{N+1}$ prescribed by $g,\kappa^{11^{N-1}}g$ respectively, cyclotomic images both $q_0\bmod11^{N+1}$ and character values both $\lambda_0$. In the compositum without $L$ these prescriptions are compatible by construction using lifts of $g$ and the commutator. Section 3 shows they can be combined with the required local data in $L$. Since $v_{11}(q_0-1)=1$, $q_0$ defines a generator $t$ of the cyclotomic direction.

Let $\alpha,\beta$ be the first eigenvalues at $q_1,q_2$ multiplied by $\lambda_0q_i^{-n}$ respectively. Then $v_{11}(\beta-\alpha)=N$ and they are 1 modulo 11. The congruence $\lambda_0\cdot25\equiv q_0^n\bmod121$ holds precisely at $n\equiv1\bmod11$. Outside that class the hypotheses on $\alpha,\beta$ in §1 hold. The second eigenvalues after scaling are different from 1 modulo 11, so the ratio of their linear factors is an integral **unit** in $\mathbb Z_{11}[C_M]$. It can be removed as in §1.

For the excluded class replace $g$ throughout the two prescriptions by $\kappa g$ while keeping the same commutator $\kappa$. The first eigenvalue changes nontrivially modulo $121$, so this time its scaled difference from 1 has valuation one for $n\equiv1$. The new eigenbasis can be chosen congruent to the old one modulo 11. Thus $D_{11}$ remains a unit and the difference at precision $N$ is unchanged in valuation.

## 3. One fixed field for all layers

Write $Q_1=30097$, $Q_2=38083$, $C_0=Q_1Q_2\cdot127601\cdot1163119$, $A=1+33 C_0$ and $B_0=1+C_0^{11}A$. Then $v_2(A)=v_3(B_0)=1$, $B_0$ is odd, and $A,B_0$ are units at 23. Write $\zeta=\zeta_{11}$. Choose $c\in\mathbb Z[\zeta]$ by these fixed Chinese remainder conditions at split rational primes.

* At $Q_i$ take primitive generators $g_1=10,g_2=3$ of the residue multiplicative groups. Put $r_i=g_i^{(Q_i-1)/11}$. Impose $c\equiv g_i$ at $\zeta\mapsto r_i$, and $c\equiv1$ at all the other primes over $Q_i$.
* Use the identical rule at $127601$ and $1163119$ with primitive generators 6 and 3 respectively. These additional conditions give the same fixed tower in [Theorem 7](symmetric-powers.md).
* At 23 take the prime $\zeta\mapsto2$. Require $c\equiv23$ modulo its square and $c\equiv1$ modulo the other primes over 23.

The script constructs one such $c$ by polynomial interpolation. Form the [Heisenberg radicals of Theorem 2](arithmetic.md) using
$$
 \alpha_0^{11}=A,\qquad \beta_0^{11}=B_0,\qquad
 C=\prod_{j=0}^{10}(1+C_0\zeta^j\alpha_0)^j,\qquad
 \gamma^{11}=cC.
$$
The proof there permits $c\in K^\times$. It gives $L=K(\alpha_0,\beta_0,\gamma)$ and a generator $z$ of its center multiplying $\gamma$ by $\zeta$.

Here is the independence needed to prescribe Frobenius in the tower. Write $E_0=K(\alpha_0,\beta_0)$. Its degree over $K$ is $11^2$ by the valuations above 2 and 3. It is Galois over $\mathbb Q$. For $i\in(\mathbb Z/11)^\times$ let $\sigma_i$ fix the two radicals and send $\zeta$ to $\zeta^i$ (the monomial basis gives the extension). The conjugates $\sigma_i(c C)$ have independent classes modulo eleventh powers in $E_0^\times$. Indeed $E_0$ is unramified at 23 since both radicands are units there, and all the factors of $C$ are units there since their product without exponents is $B_0$. Each conjugate therefore has valuation one above a distinct prime of $K$ over 23 and zero above the others. Adjoining all their eleventh roots gives the compositum $L^*$ of the conjugates of $L$ over $\mathbb Q$. In particular $L^*/E_0$ has group $C_{11}^{10}$, and at 23 the inertia groups generate these ten factors separately (one ramified radical and the other radicals unramified at each such place).

Every subextension of $L^*/K$ unramified above 23 lies in $E_0$ when it is Galois over $K$. No nontrivial subextension of $E_0/K$ is unramified at both 2 and 3. Hence $L^*$ is disjoint over $K$ from every finite Galois extension of $K$ unramified away from 11 and 191. This applies both to the fields used in §2 and to all cyclotomic layers. When taking the field of the representations in §2 include the indicated cyclotomic field, hence also $K$.

By independence choose an element of $\operatorname{Gal}(L^*/E_0)$ acting by $z$ on $L$ and trivially on the nine other radicals. Combine it with either prescription in §2, whose restriction to $K$ is trivial. By Chebotarev choose infinitely many rational primes and a prime upstairs giving the specified element, not just its conjugacy class. The prime $v$ of $K$ below has norm $q$ and Frobenius $z$ on $L$. Conjugate the chosen prime by an element inducing $\sigma_{-1}$ on $K$. The new prime $w$ of $K$ is distinct and has Frobenius 1 on $L$. This follows from triviality on the conjugate field. The two primes have the same motive polynomial by base change and the same cyclotomic projection. All chosen primes avoid ramification. Take one pair $v_i,w_i$ for each $q_i$ and set
$$
 S_+=\{v_1,w_2\},\qquad S_-=\{w_1,v_2\}.
$$

## 4. Explicit level two

The prescribed radicals split as required **at all four primes dividing $C_0$**. At every place over any of them, the first two radicals split by Hensel lifting and $C\equiv1$ since $C_0\equiv0$. The last radical is unramified. For $Q_i$ its arithmetic Frobenius is $z$ at $\zeta\mapsto r_i$ and trivial at $\zeta\mapsto r_i^{-1}$. Use these two places for $v_i,w_i$. The motive is unramified there too. At these rational primes the data modulo $11^3$ are

| $Q$ | $Q\bmod1331$ | $\tau(Q)\bmod1331$ | roots of $Y^2-\tau(Q)Y+Q^{11}$ | $Q^{38}\bmod191$ | $r_i$ |
|---|---|---|---|---|---|
| 30097 | 815 | 722 | $872,1181$ | 49 | 25480 |
| 38083 | 815 | 1206 | $751,455$ | 49 | 35830 |

The exact coefficients are $\tau(30097)=3695903401368542740970546$ and $\tau(38083)=7438826921539965668118332$. The first roots reduce to $25\bmod121$ and their difference is $121\bmod1331$. At $n=7$ their scaled residues are $562,78\bmod1331$ respectively. The other roots reduce to $92\bmod121$. This gives §1 at level two directly, independently of the existence argument for varying $N$. The [script](checks/unramified.py) computes the coefficients by the Jacobi triple product identity
$$
 \Delta(q)=q\left(\sum_{i\ge0}(-1)^i(2i+1)q^{i(i+1)/2}\right)^8.
$$
It uses exact integer multiplication with disjoint coefficient slots and checks (2) in the finite cyclic group ring.

## 5. The analytic and cohomological meaning

Let $F_i$ be integral motive Frobenius matrices scaled by $q_i^{-n}$ at the chosen prime of the coefficient field, with the eigenvalues of §2. At layer $N$ put $P_i(X)=\det(1-X F_i)$. At the two places over $q_i$ the group elements are $zt$ and $t$. On linear characters the corresponding factors cancel. On the nonlinear block $z$ acts by $\zeta_p$ and the representation has dimension $p$, so the basic coordinate is
$$
 \left(\frac{P_1(\zeta_p t)P_2(t)}
              {P_1(t)P_2(\zeta_p t)}\right)^p.
$$
The second eigenvalue factors give a group-ring unit as in §2. The remaining coordinate is exactly (1). The same formula with the other embeddings of $\zeta_p$ gives all conjugates. This proves the asserted failure and the tests. At any higher layer, projecting a lift to layer $N$ would contradict (2). All ratios are defined by absolute convergence at $n\ge7$ since the motive has weight 11.

There is an equivalent local module statement. Put $\Lambda=\mathbb Z_{11}[G_N]$. At a chosen place $v$ over $q_i$ with arithmetic Frobenius $g_v$, form the two-term complex of free right $\Lambda$-modules with differential given by left multiplication
$$
 \Lambda^2\xrightarrow{1-g_v F_i}\Lambda^2 .
$$
This is the unramified local Frobenius complex in the indicated determinant convention. Equivalently it computes the finite-field term by the procyclic Frobenius resolution, taking the motive action with geometric Frobenius and the dual Artin convention. Its differential becomes invertible over $\mathbb Q_{11}$ by the complex absolute values, so it is injective and its cokernel $C_v$ is finite with projective dimension at most one. None of the four maps is an integral isomorphism since the augmentation determinant is divisible by 11. In the convention assigning the relative triple $[\Lambda^2,1-g_v F_i,\Lambda^2]$ to the cokernel, the difference
$$
 [C_{v_1}]+[C_{w_2}]-[C_{w_1}]-[C_{v_2}]
$$
has order 11. Indeed the determinant on each representation is the local inverse Euler factor, giving exactly the preceding tuple. Its image on every proper section and in every cyclotomic specialization is zero. Using the opposite boundary convention negates the class without changing any of these statements. Thus the discrepancy is present in actual local perfect complexes as well as in the associated ratios of values. The usual ETNC change of omitted set retains this relative class on both sides.

## 6. All torsion characters and the higher-layer order

Keep the **same primes and twist**. We prove the stronger claim in part 3. The argument also explains why the compatible-limit observation of [Theorem 1, §4](determinants.md) requires integrality of the coefficient series.

The actual cyclotomic exponents $e_i=\log(q_i)/\log(q_0)$ lie in $1+p^N\mathbb Z_p$. On a larger layer the two powers of $t$ can differ. Nevertheless $zt^{e_i}=(zt)^{e_i}$. For the near-1 eigenvalues in §1 replace $\alpha,\beta$ by
$$
 A_1=\alpha^{1/e_1},\qquad B_1=\beta^{1/e_2}
$$
using continuous powers in $1+p\mathbb Z_p$. This changes each by a multiple of $p^{N+1}$, retaining all the valuations in §1. In $\mathbb Z_p[[t-1]]$ the factor $1-\alpha t^{e_1}$ differs from $1-A_1t$ by the unit
$$
 \sum_{i\ge1}\binom{e_1}{i}(A_1t-1)^{i-1}
$$
whose reduction at the maximal ideal is 1. The same holds for $\beta$, and the other two eigenvalue factors are units. These series evaluate at $t$ and $zt$ in the integral group rings at every layer because the elements minus 1 are topologically nilpotent there. They give honest unit corrections as in §1. Thus we may use (1) with $U(X)=(1-A_1X)/(1-B_1X)$ at **every** layer.

For a root $\xi$ of order $p^h$ with $h>N$ use the full ring $O\otimes O_h$ of Theorem 1. There is an identity
$$
 \frac{U(\zeta_p\xi)}{U(\xi)}-1
 =\pi\,\frac{(B_1-A_1)\xi}{(1-B_1\zeta_p\xi)(1-A_1\xi)}.
$$
The fraction on the right is integral in this tensor product. Multiply the first denominator factor by the geometric sum of length $p$ to get $1-B_1^p\xi^p$ in $O_h$. The two resulting denominator valuations there sum to $(p+1)/\varphi(p^h)<N$. The numerator has the required factor of valuation $N$. The $p$th power is therefore in $1+p\pi(O\otimes O_h)$, giving the root test. The smaller orders were covered at layer $N$. In particular all coordinates are maximal-order units at all levels.

To compute the order take $m=p^j$, $j\ge N$, and $a\ge0$. Put
$$
 f(X)=(B_1-A_1)X/(1-B_1X),\qquad U=1+f.
$$
At every $p$-power root $\xi$ one has $v_p f(\xi)\ge N-1$ (also at 1). In every split coordinate, the $p^a$th power of (1) is therefore
$$
 1+p^{a+1}\big(f(\zeta_p\xi)-f(\xi)\big)+
         \text{an error of valuation at least }N+a+1.
$$
Indeed after dividing out $1+f(\xi)$ the linear term incurs error of valuation at least $a+1+2(N-1)$. The higher binomial terms have valuation at least $a+1-v_p(k)+k(N-1)$ for $k\ge2$, which suffices since $p$ is odd. Inverse Fourier transformation divides by $p^j$, so every coefficient error has valuation at least $N+a+1-j$.

For $1\le i\le m$ the coefficient of $t^i$ (with $t^m=1$) in the linear term is exactly
$$
 \frac{p^{a+1}(B_1-A_1)}{1-B_1^m}B_1^{i-1}(\zeta_p^i-1).
$$
It vanishes for $p\mid i$. Otherwise it has valuation $N+a-j+1/(p-1)$, strictly below the error bound. It follows that the minimum coefficient valuation after subtracting 1 is exactly $N+a-j+1/(p-1)$. By Theorem 1 a lift requires and suffices that this be at least $1+1/(p-1)$. Since the power with $a=j-N+1$ lifts, the class has order precisely $p^{j-N+1}$. At $a=0$ and $j>N$ the minimum valuation is negative, so even the maximal abelian restriction condition fails.

The root tests here apply to the ratio of nonunits. A priori it is a fraction over the cyclotomic algebra, with an actual pole in the displayed expression for $U$. The integral-coefficient hypothesis in the positive limit test cannot be dropped. Individual torsion specializations, even at unbounded conductors, give no uniform bound on the order of the error under these weaker hypotheses.
