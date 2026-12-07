# Frobenius denominators of cubic fusion rings

For a based fusion ring $R$, the Frobenius divisibility question asks whether $\operatorname{FPdim}(R)/\operatorname{FPdim}(b)$ is an algebraic integer for every basis element $b$. We compute the **least positive integer clearing each quotient** in every rank-three based ring whose rational algebra is a cubic field. The answers depend on just two fusion coefficients. Requiring the quotients to come from virtual objects gives different denominators. Their discrepancy is unbounded even when every Frobenius quotient is integral.

Combining the calculation with the formal-codegree $d$-number test gives a rigidity theorem. Among these cubic rings with squarefree $k\ell$, exactly one, up to based isomorphism, passes both tests. Without the squarefree assumption we classify the rings passing the $d$-number test and admitting both virtual-object quotients. These are results about abstract fusion rules. The only surviving ring is already known to be categorifiable. Kaplansky divisibility for general spherical fusion categories remains open.

## Reusable core & next barrier

The trace dual identifies the Euler element $\Delta=\sum_b bb^*$ with a generator of the different of the based order. At primes where a simple class $x$ generates the order, its characteristic polynomial gives an exact Frobenius denominator at each character with $\chi(x)\ne0$. At other primes the exponent of the local additive quotient bounds the error. In rank six every odd denominator occurs with integral derivative prediction, and the bound is attained. In the cubic field case, $[\!R:\mathbb Z[x]\!]=k$ and $|\mathrm{Norm}(x)|=\ell$ are coprime, so there is no error at any denominator prime. In higher rank an index prime can also divide the norm. A sharper comparison there, or a categorical restriction on the resulting local valuations, would extend the criterion. Even in rank three the simultaneous arithmetic tests with repeated prime factors in $k\ell$ leave an open classification here.

## A local derivative test in arbitrary rank

Let $R$ be a commutative fusion ring with distinguished basis $B$, involution $*$, unit $1$ and unit-coefficient functional $\tau$. Write $A=\mathbb Q\otimes R$. This is a product of number fields. For a character $\chi:A\to\overline{\mathbb Q}$ and an algebraic number $z$, let $e_p(z)$ be the least $e\ge0$ such that $p^e z$ is integral at every place over $p$. The character used in Frobenius divisibility is $\chi=\operatorname{FPdim}$, for which $\chi(\Delta)=\operatorname{FPdim}(R)$.

**Theorem 1.** Suppose $x\in B$ generates $A$ as a rational algebra. Let $f(T)=\sum_{i=0}^r a_iT^i$ be its monic characteristic polynomial, $t=v_p(\exp(R/\mathbb Z[x]))$, and $\alpha=\chi(x)\ne0$. Then
$$
 e_p(f'(\alpha)/\alpha)\ \le\ e_p(\chi(\Delta)/\alpha)\
 \le\ e_p(f'(\alpha)/\alpha)+t.
$$
Here the exponent of the trivial additive quotient is one, and $t\le v_p([R:\mathbb Z[x]])$. If $a_1=0$, the derivative exponent is zero. Otherwise, writing $g(T)=\sum_{j=0}^s c_jT^j$ for the monic minimal polynomial of $\alpha$, it is the least $e\ge0$ satisfying
$$
 v_p(c_j)+j(e+v_p(a_1))\ \ge\ v_p(c_0)\qquad(1\le j\le s),
$$
with $v_p(0)=+\infty$. In particular this is an exact coefficient test for the Frobenius exponent at every prime of index valuation zero.

*Proof.* For $z\in A$, the diagonal coefficient of multiplication by $z$ at $b$ is $\tau(zbb^*)$. Thus $\mathrm{Tr}(z)=\tau(\Delta z)$. Since $\tau(bc^*)=\delta_{bc}$, the trace dual $R^\#=\{w:\mathrm{Tr}(wR)\subset\mathbb Z\}$ equals $\Delta^{-1}R$. Nondegeneracy of the trace pairing implies that $\Delta$ is invertible in $A$.

For $S=\mathbb Z[x]$, the trace dual is $S^\#=f'(x)^{-1}S$. Indeed $f$ has distinct roots since $x$ generates the étale algebra. Interpolation gives $\mathrm{Tr}(h(x)/f'(x))=[T^{r-1}]h(T)$ for $\deg h<r$. The pairing taking the top coefficient after multiplication modulo $f$ has ones on its antidiagonal and zeros on the side where the degrees sum to less than $r-1$. Its determinant is a unit.

Localize at $p$. From $p^tR_p\subset S_p\subset R_p$ and trace duality one gets $R_p^\#\subset S_p^\#$ and $p^tS_p^\#\subset R_p^\#$. Hence $f'(x)/\Delta\in S_p$ and $p^t\Delta/f'(x)\in R_p$. Applying $\chi$ proves both inequalities. At $t=0$ the ratio is a local unit. Finally $f'(\alpha)/\alpha-a_1/\alpha$ is integral. For $a_1\ne0$, the monic polynomial of $p^e a_1/\alpha$ is $Z^s g(p^e a_1/Z)/c_0$ because this element generates $\mathbb Q(\alpha)$. Its coefficients give exactly the stated inequalities. $\square$

## Exact denominators in the cubic case

Use Ostrik's presentation $K(k,\ell,m,n)$ on the self-dual basis $1,x,y$:
$$
 x^2=1+mx+ky,\quad xy=kx+\ell y,\quad y^2=1+\ell x+ny,
 \qquad k^2+\ell^2=1+\ell m+kn .
$$
The parameters are nonnegative integers. We take $k,\ell>0$ and $A=K$ a field. These parameters cover the cubic field case of Ostrik’s Proposition 3.1. The other based-ring presentation is the group ring of $C_3$, whose rational algebra splits. If $k=0$, the span of $1,x$ is a two-dimensional unital subalgebra. If $\ell=0$, use $1,y$. Neither can occur inside a cubic field by the tower law. A common prime divisor of $k,\ell$ would divide 1 by the displayed relation. The FP character embeds $K$, so algebraic integrality can be tested in its ring of integers $\mathcal O_K$. Put $\Delta=1+x^2+y^2$. For $z=x,y$ and $L=R,\mathcal O_K$ denote by $q_L(z)$ the least positive integer $q$ with $q\Delta/z\in L$.

**Theorem 2.** The four least denominators are
$$
\begin{array}{c|cc}
 & z=x & z=y\\ \hline
q_{\mathcal O_K}(z) & \ell/\gcd(\ell,(k^2+1)^2) & k/\gcd(k,(\ell^2+1)^2)\\
q_R(z) & \ell/\gcd(\ell,k^2+1) & k/\gcd(k,\ell^2+1).
\end{array}
$$
In either row the simultaneous denominator is the product of its entries.

*Proof.* The determinant of the change from $1,x,y$ to $1,x,x^2$ is $k$. Multiplication by $x$ has characteristic polynomial
$$
 f(T)=T^3-(m+\ell)T^2+(m\ell-k^2-1)T+\ell .
$$
Hence $\ell/x\in R$ and only primes dividing $\ell$ can occur in either denominator. At each such prime $p$, the index $k$ is a unit. By Theorem 1 the local integrality of $q\Delta/x$ is equivalent to that of $qh/x$ with $h=k^2+1$, since $f'(x)/x+h/x\in R$. The three non-leading coefficients of the monic polynomial of $qh/x$ are
$$
 qh(m\ell-h)/\ell,\qquad -(m+\ell)q^2h^2/\ell,\qquad q^3h^3/\ell .
$$
The first is integral at $p$ precisely when $v_p(qh^2)\ge v_p(\ell)$, which suffices for the other two. This proves the first entry.

For the based order, $R/xR$ has cardinality $\ell$ by the determinant. In this quotient $\ell y=0$ and $ky=-1$. As $\gcd(k,\ell)=1$ this gives $y=-k^{-1}$ in the cyclic ring $\mathbb Z/\ell$ (and the zero ring for $\ell=1$). Indeed $\ell$ kills the additive quotient by its cardinality, and $1$ generates it by the relation for $y$. The residue $\Delta=1+y^2$ generates the same additive cyclic subgroup as $k^2+1$, giving the second row. Interchanging $x,y$ interchanges $(k,\ell,m,n)$ with $(\ell,k,n,m)$. The two denominators in each row divide the coprime integers $\ell,k$. $\square$

**Concrete separation of tests.** Ostrik's §5.3 table (arXiv:1309.4822v1, p. 20) prints 18 additional tuples. Seventeen satisfy the fusion relations as printed. The tuple $(34487,23653,50489,16090)$ has associativity residual $k^2+\ell^2-1-\ell m-kn=-294570$. Holding $(k,m,n)$ fixed gives two possible values of $\ell$, namely $23563$ and $26926$. Only $23563$ passes the cyclotomic and $d$-number tests in that table. The corresponding discriminants of the based order are $501650642529$ (square) and $129263813028677628$ (nonsquare). We use $23563$ as an arithmetic reconstruction.

Both nontrivial Frobenius quotients fail integrality in each of the 17 valid printed examples and the reconstructed example. The simultaneous denominator is $k\ell$ in all except $(43037,25271,74851,13924)$, where it is $43037\cdot683$, with $25271=37\cdot683$. For $(29,13,62,7)$ it is $377$.

## Rigidity with the formal-codegree test

An algebraic integer is a $d$-number if its principal ideal in the ring of all algebraic integers is Galois invariant. In the cubic field case the three character values of $\Delta$ are the formal codegrees. They are distinct conjugates, since $\Delta=3+(m+\ell)x+(k+n)y$ lies outside $\mathbb Q$ and $[K:\mathbb Q]=3$. It suffices to test one. All formal codegrees of a categorified based ring are $d$-numbers by Ostrik's theorem.

**Theorem 3.** Up to interchanging $x$ and $y$, the only cubic field ring in this presentation with $\Delta$ a $d$-number and $\Delta/x,\Delta/y\in R$ is $K(1,1,1,0)$. If $k\ell$ is squarefree, the same classification holds with $\mathcal O_K$ in place of $R$.

*Proof.* Theorem 2 gives $\ell\mid k^2+1$ and $k\mid\ell^2+1$ in the based order. Equivalently, $T=(k^2+\ell^2+1)/(k\ell)$ is an integer. Assume $k\ge\ell$. When $\ell\ge2$, we have $k>\ell$, and replacing $k$ by $k'=(\ell^2+1)/k=T\ell-k$ gives $0<k'<\ell$. The move preserves $T$ and is an involution. Descent ends at $\ell=1$, $k\mid2$, so $T=3$. Reversing shows that the unordered pairs are consecutive entries in $1,1,2,5,13,34,\ldots$, with recurrence $u_{j+1}=3u_j-u_{j-1}$. Indeed at a strictly unequal pair just one move increases the larger entry, after reordering. For $k\ge5$, $5/2\le k/\ell<8/3$, since $r\mapsto3-1/r$ preserves this interval starting at $5/2$.

We need one local consequence of the $d$-number test. At $p\mid\ell$, the assumed divisibility gives $p\mid k^2+1$. Thus $f\bmod p=T^2(T-m)$. If $p\nmid m$, two roots reduce to zero and the remaining root to the simple root $m$ in a splitting field at a fixed place over $p$. The derivative has positive valuation at the former and zero at the latter. At this prime $\Delta/f'(x)$ is a unit in the based order by Theorem 1, so the valuations of the conjugates of $\Delta$ differ. A $d$-number has unit ratios between any two conjugates, a contradiction. Consequently $\operatorname{rad}(\ell)\mid m$, and symmetrically $\operatorname{rad}(k)\mid n$, where $\operatorname{rad}$ denotes the product of distinct prime factors.

Since $k^2+\ell^2+1=3k\ell$, the associativity relation gives all integral solutions in the form
$$
 m=2\ell+jk,\qquad n=2k-(3+j)\ell.
$$
Indeed $2\ell^2+2k^2-3k\ell=k^2+\ell^2-1$ and $k,\ell$ are coprime. For $k\ge5$ nonnegativity of $m,n$ gives $j=0,1,2$. The radical conditions become $\operatorname{rad}(\ell)\mid j$ and $\operatorname{rad}(k)\mid3+j$. At $j=0$ this would force $3\mid k$, impossible since $\ell^2+1$ is never divisible by 3. At $j=1$ it forces $\ell=1$. At $j=2$ the smaller entry is a power of 2. The recurrence modulo 4 repeats $1,1,2$, so an even entry has valuation one. This leaves $(k,\ell,m,n)=(5,2,14,0)$.

For completeness the remaining short computations use $b=\mathrm{Tr}_K(\Delta)$ and $c=\mathrm{N}_K(\Delta)$. If $\Delta$ is a $d$-number then $c\mid b^3$: in a normal closure $b/\Delta$ is integral and $\Delta^3/c$ is a unit, so $b^3/c$ is a rational algebraic integer. The traces and norms, obtained from $I+M_x^2+M_y^2$ in the displayed basis, are
$$
\begin{array}{cc|rr}
(k,\ell)&(m,n)& b&c\\ \hline
(5,2)&(14,0)&290&1300\\
(2,1)&(0,2)&26&148\\
(2,1)&(2,1)&27&108\\
(2,1)&(4,0)&38&148\\
(1,1)&(1,0)&14&49 .
\end{array}
$$
The middle three rows exhaust $\ell m+kn=4$. A reducible rational algebra, if encountered in this check, is already outside the hypothesis. The first four fail $c\mid b^3$. For $K(1,1,1,0)$ the characteristic polynomial of $x$ is irreducible modulo 2, the order quotients are integral by Theorem 2, and the characteristic polynomial of $\Delta$ is $Z^3-14Z^2+49Z-49$. The polynomial $Z^3-(14/\sqrt[3]{49})Z^2+\sqrt[3]{49}\,Z-1$ of $\Delta/\sqrt[3]{49}$ has algebraic-integer coefficients ($49\mid14^3$) and unit constant term. This exhibits $\Delta$ as a unit times $\sqrt[3]{49}$ and proves the $d$-number assertion. The case $(m,n)=(0,1)$ is its basis swap. For squarefree $k\ell$ the two rows of Theorem 2 agree termwise, which proves the last claim. $\square$

## No bounded virtual-object certificate

**Theorem 4.** There are infinitely many pairwise nonisomorphic cubic field based fusion rings with $\Delta/x,\Delta/y\in\mathcal O_K$ and with $q_R(y)$ tending to infinity. In particular, no fixed integer multiplier converts all integral Frobenius ratios in this class into virtual-object quotients.

*Proof.* Start with $v_0=v_1=1$ and set $v_{i+1}v_{i-1}=v_i^4+1$. This is a rank-two cluster exchange recurrence. For integrality one only needs the invariant for adjacent entries $a,b$: $a\mid b^4+1$ and $b\mid a^4+1$. They are coprime; setting $c=(b^4+1)/a$ gives $ac\equiv1\bmod b$, hence $b\mid c^4+1$. The sequence increases strictly from $v_1$ onward and $v_{i+1}>v_i^3$ for $i\ge2$. Its parities repeat odd, odd, even. After an odd pair the next entry is even with 2-adic valuation one; after odd, even the next entry is odd; after even, odd division cancels exactly one factor of two.

Use all adjacent odd pairs $v_i,v_{i+1}$ with $i\ge3$, and set $\ell=v_i^2$, $k=v_{i+1}^2$. To realize the parameters, put $s=k^2+\ell^2-1$, choose $0\le m<k$ congruent to $s\ell^{-1}\bmod k$, and put $n=(s-\ell m)/k$. This is a nonnegative integer since $k>\ell$. The cubic of $x$ modulo 2 is $T^3+(m+1)T^2+mT+1$, which has no root in $\mathbb F_2$. Thus the rational algebra is a cubic field. Distinct increasing unordered pairs give nonisomorphic based rings, whose only possible basis permutation interchanges $x,y$.

The two adjacent divisibilities squared give $\ell\mid(k^2+1)^2$ and $k\mid(\ell^2+1)^2$. Theorem 2 gives both Frobenius quotients in $\mathcal O_K$. Since $\ell^2+1=v_{i+1}v_{i-1}$, the order denominator is
$$
 q_R(y)=\frac{v_{i+1}}{\gcd(v_{i+1},v_{i-1})}
 \ \ge\ \frac{v_{i+1}}{v_{i-1}}\ \longrightarrow\ \infty .
$$
This is a barrier for arguments constructing quotients in the based order of abstract fusion rings. The construction imposes no categorical realization. $\square$

## Sharpness of the local index bound in rank six

**Theorem 5.** For each positive odd integer $L$ there is a commutative based ring $H$ of rank six with a rationally generating simple class $w$ such that $f_w'(\operatorname{FPdim}(w))/\operatorname{FPdim}(w)$ is integral and the least Frobenius denominator of $w$ is exactly $L$. At every prime dividing $L$ equality holds in the upper bound of Theorem 1 with the exponent of the local additive quotient.

*Proof.* Take $R=K(1,L,0,L^2)$. Its basis element $x$ generates $R$ over $\mathbb Z$ and has polynomial $f(T)=T^3-LT^2-2T+L$. This is irreducible modulo 2. Form $H=R[C_2]$ with its product fusion basis, write $g$ for the element of order two and set $w=xg$. Over $\mathbb Q$ evaluation at $g=\pm1$ sends $w$ to $(x,-x)$. The monic irreducible polynomials $f(T)$ and $h(T)=-f(-T)$ are distinct, so $f_w=fh$ has degree six and $w$ generates the rational algebra. The FP character sends $g$ to 1. Identifying the cubic field with its FP embedding, one has $\Delta_H=2\Delta_R$ inside $H$ and the Frobenius quotient at $w$ is $2\Delta_R/x$. Its denominator is $L$ by Theorem 2 and oddness of $L$.

The identity $f(-x)=2L(1-x^2)$ gives $h(x)/x=-2(L/x)(1-x^2)\in R$, so $f_w'(x)/x=f'(x)h(x)/x$ is integral. In fact $1-x^2$ is a unit of $R$ since its norm is $-f(1)f(-1)=1$. For an odd prime $p\mid L$, evaluation at $g=\pm1$ identifies $H_p$ with $R_p\times R_p$. Under the two presentations by $T\mapsto x,-x$, the cokernel of the additive map $\mathbb Z_{(p)}[T]\to R_p\times R_p$ is $\mathbb Z_{(p)}[T]/(f,h)$ by the difference of residues. This is the elementary exact sequence for two ideals. The last quotient equals $R_p/h(x)R_p=R_p/LR_p$. Thus $v_p(\exp(H/\mathbb Z[w]))=v_p(L)$ and the upper bound is attained. $\square$


Exact checks, the source comparison and the independent review record are in [the audit](audit.md).
