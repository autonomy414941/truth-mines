# Unconditional scalar reduction for a quartic orbit at every length

## Theorem B

Take $f=4$ in [the affine orbit problem](higher-degree.md). For **every prime**, every full orbit, every $\lambda\ge1$, every admissible choice of the linear coordinates and every matrix size $m\ge1$,
$$
 \boxed{\mathcal J_m=\mathcal J_1\bmod(p^8,T^\lambda).}
$$
The same conclusion in degree three fails at some primes and lengths by the [cubic theorem](README.md). In degree four no condition on irreducible constant translates is needed.

By (1) of [Theorem A](higher-degree.md), it is enough to prove a more general assertion about matrices over $S=W(\mathbb F_{p^4})[[T]]$. Write $R=\mathbb Z_p[[T]]$, let $\sigma$ be either generator of the Galois group, and let $N,\operatorname{Tr}$ be the norm and trace. Write $e_i$ for the elementary symmetric functions of the four conjugates. Suppose the two by two minors of a square matrix $W$ are in $(p^4,T^\lambda)$. Then
$$
 Q=\operatorname{tr}(W\sigma W\sigma^2 W\sigma^3 W)
$$
is the norm of an element of $S$ modulo $(p^4,T^\lambda)$. In particular this holds for the matrices of cofactors that occur in the affine problem.

We use the bar for reduction modulo $p$, and order for the $T$-adic order of a residue series, with order $+\infty$ at zero. A unit of $R$ is a norm of a unit by surjectivity of the residue norm and trace, followed by successive lifting. Thus multiplying a target by a unit of $R$ preserves the question. Our basic expansion, modulo $p^4$, is
$$
 N(T^d+pB)=T^{4d}+pT^{3d}\operatorname{Tr} B+
               p^2T^{2d}e_2(B)+p^3T^d e_3(B). \tag{1}
$$

## 1. Finite-field facts

Put $k=\mathbb F_{p^4}$, $k_0=\mathbb F_p$. We will use three facts.

1. There is $y\in k$ of degree four with $\operatorname{Tr}y=e_2(y)=0$ and $e_3(y)\ne0$. The map $(\operatorname{Tr},e_2)$ has surjective differential there.
2. Every pair of values in $k_0^2$ is realized by $(v e_2(x),v e_3(x))$ for $x\in k,\ v\in k_0^\times$, at a point where this map has surjective differential.
3. If $p\ge5$, there is $x$ of degree four such that $2e_i(x)=e_i(1)$ for $i=1,2,3$.

To prove the first fact for odd $p$, on the trace-zero three-space $e_2(x)=-\operatorname{Tr}(x^2)/2$ is nondegenerate. Its projective conic has $p+1$ points. Indeed a nondegenerate ternary form over a finite field of odd order is isotropic by intersecting two translated sets of squares of size $(p+1)/2$ after diagonalization. Parametrizing by lines through a point gives the count. No nonzero point belongs to the quadratic subfield, since a trace-zero element of that subfield has $e_2(x)=-2x^2$. If in addition $e_3(x)=0$, the characteristic polynomial is $X^4+c$. Frobenius permutes the roots by a four-cycle. A multiplier $p\equiv-1\bmod4$ on their exponents cannot do so. For $p\equiv1\bmod4$ we must have $x^p/x$ equal to one of two primitive fourth roots. Each choice gives at most one projective point. Thus some point has $e_3(x)\ne0$. At $p=2$ use a root of $X^4+X+1$, irreducible by testing linear and irreducible quadratic factors. The differentials of the four $e_i$ at a degree-four element are independent by the Vandermonde argument of Theorem A.

For the second fact, the pair $(0,0)$ comes from $1/y$ by reversing the polynomial of $y$. The pair with first entry zero and second nonzero comes from $y$, with $v$ adjusted. For a nonzero first entry and second zero take a nonzero trace-zero element of the quadratic subfield at odd $p$, and a primitive cube root in $\mathbb F_4$ at 2. Then $e_2\ne0$, $e_3=0$, and the differential
$$
 h\longmapsto\operatorname{Tr}((x^2-e_1(x)x+e_2(x))h)
$$
of $e_3$ is nonzero. Varying $v$ supplies the other coordinate. Finally, if both entries are nonzero it suffices to find one such point, then scale $x$ and $v$ separately. The two exponents 2 and 3 differ by 1, giving both the desired values and an invertible differential in the two scaling variables. Take $x=1$ for $p\ge5$. At 3 take $1+i$ with $i^2=-1$ in the quadratic subfield, giving $e_2=e_3=2$. At 2 take a root of $X^4+X^3+X^2+X+1$, of degree four since 2 has order four modulo 5.

For the third fact choose a nonsquare $z\in\mathbb F_{p^2}$ of trace $-3/2$ to $k_0$. To see existence, write $z=c+u t$ with $c=-3/4$, $u^2$ a nonsquare in $k_0$ and $t\in k_0$. Its norm $c^2-u^2t^2$ is never zero and takes nonsquare values. Indeed the sum of its quadratic characters has absolute value 1 by counting solutions of $v^2=t^2-a$ for $a\ne0$ via $(t-v)(t+v)=a$. An element of $\mathbb F_{p^2}$ is a square exactly when its norm is. Now $y_0^2=z$ gives a degree-four element with $e_1=e_3=0$ and $e_2=3/2$. The element $x=y_0+1/2$ has the required coordinates.

We use all these surjective differentials also for series over the residue fields. Starting at the specified constant term, solve the same linear system for each successive coefficient. The analogous assertion for the three $e_i$ over $S$ at a regular residue point uses lifting modulo powers of $(p,T)$, as in Theorem A.

## 2. A short range relative to the order

If $Q\in(p,T^d)^4$ in the truncated ring and $3d\ge\lambda$, then $Q$ is a norm. Indeed write
$$
 Q=p^2T^{2d}A+p^3T^d C
$$
there. Use fact 2 to match the reductions of $A,C$ by $v e_2(B),v e_3(B)$ as series. Lift through one more digit for $e_2$ by the same differential, or lift both coordinates fully. Formula (1) multiplied by $v$ gives the result.

## 3. Absorbing a last-digit discrepancy

Suppose $3d<\lambda$, put $j_0=\lambda-3d$, and suppose
$$
 Q\equiv N(T^d+pB)+p^3T^{2d+j}G\pmod{(p^4,T^\lambda)},\qquad
 j\ge\min(t,\lceil d/2\rceil,j_0), \tag{2}
$$
where $G\in R$ and $t=\operatorname{ord}(\bar B-\sigma\bar B)$. We prove that $Q$ is a norm. For $d=0$ the result follows from the unit assertion.

**If $t\le j$**, change $B$ to $B+pC$ with $\operatorname{Tr} C=0$. The change in (1) is $-p^3 T^{2d}\operatorname{Tr}(BC)$ modulo $p^4$. Modulo $p$ the image of this last trace on trace-zero $C$ is exactly the ideal $(T^t)$ by the perfect trace pairing. Indeed precisely the scalar coefficients annihilate the trace-zero space. Exact trace-zero lifts exist by surjectivity of the trace.

**If $t>j\ge\lceil d/2\rceil$**, write $B=b+T^jY+pC$, with $b\in R$ and $\bar Y(0)=0$. By fact 1 replace $Y$ by $Y'$ with $\bar Y'(0)$ nonscalar, keeping its trace exactly and $e_2$ modulo $p$ as series. This changes $e_2(B)$ by a multiple of $pT^j$. To see this, expand after the scalar shift by $b$. The change of the quadratic part in $T^jY$ is divisible by $pT^{2j}$, and the cross term with $pC$ is divisible by $pT^j$. The change in $e_3(B)$ modulo $p$ is divisible by $T^{3j}$, since the trace and second elementary function agree. Thus the norm changes by an element of $p^3T^{2d+j}R$ modulo $p^4$ since $2j\ge d$. The preceding case now applies with $t=j$.

**Remaining range.** We may take $j=j_0<t$ and $2j<d$. Indeed any larger exponent can be absorbed into $G$. Here $\lambda=3d+j<4d$. Through degree $j$ all coefficients of $\bar B$ are scalar. At $p=2$ the elementary functions $e_1,e_2,e_3$ of a scalar all vanish modulo 2. At odd $p$ suppose first that $\operatorname{ord}\bar B\ge j$. In these two cases $e_1(\bar B)$ is divisible by $T^j$ and $e_2(\bar B),e_3(\bar B)$ by $T^{j+1}$. Hence (1) and (2) put $Q$ in $(p,T^{d'})^4$ with $d'=d+\lceil j/3\rceil$. Here $2\lceil j/3\rceil\le j+1$, and the terms arising at the next digit from $e_1$ or $e_2$ have the required orders as well. Section 2 applies.

It remains to treat odd $p$ with $B=T^v b+pC$, $0\le v<j$, $\bar b(0)$ a nonzero scalar. If $p\ge5$ choose $b'$ with
$$
 2e_i(b')=e_i(b)\quad(i=1,2,3)
$$
by fact 3, scaling the starting point by $\bar b(0)$ and lifting. Then $2N(T^d+pT^v b')$ and $N(T^d+pT^v b)$ agree modulo $(p^4,T^\lambda)$. Include $pC'$ in the new $B'$ with $2\operatorname{Tr} C'=\operatorname{Tr} C$. The remaining discrepancy is divisible by $p^3T^{2d+v}$, since the cross terms with $C,C'$ have this bound. The first case applies after dividing the target by 2, now with $t=v$.

Finally take $p=3$. Here $e_2(\bar b(0))=0$ and $e_3(\bar b(0))\ne0$. We may correct any coefficient at $p^3T^{2d+i}$ successively for $j\le i<\lambda-2d$. Multiply the norm by the unit
$$
 V=1+cT^{d+i-3v},\qquad c\in\mathbb Z_3 ,
$$
where the exponent is positive since $2v<d$ and $i>v$. At the same step replace $C$ by $C+C'$ with
$$
 \operatorname{Tr} C'=-V^{-1}(V-1)
             \big(T^{2v-d}e_2(b)+\operatorname{Tr} C\big).
$$
The right side is integral, divisible by $T^{i-v}$, and modulo 3 by $T^{i-v+1}$ since $e_2(\bar b(0))=0$ and $d>2v$. Choose $C'$ with these bounds using a constant of trace 1. The change in the first digit vanishes modulo $T^\lambda$ by $4d+i-2v\ge\lambda$. The entire change in the second digit cancels by the prescribed trace. In digit three the cross term of $T^v b$ with $C'$ begins at least at $2d+i+1$, as does the change from multiplying the previous cross term by $V$. The change from $e_3$ has coefficient $c\,e_3(\bar b(0))$ at $2d+i$ and is zero below it. This allows the successive corrections. Previously introduced unit factors have constant 1 and so preserve these statements about the first changed coefficient. This proves (2) in all cases.

## 4. Reduction using a pivot

Let $a$ be the least order of any entry of $\bar W$. If $3a\ge\lambda$ then §2 applies with $d=\lceil\lambda/3\rceil$. Otherwise use the pivot $A=T^a+p h$ and column $U$, row $V$ as in Theorem A. The estimates in (2) there only use the pivot, so here
$$
 Q\equiv N(V\sigma U/(\sigma A))
  \pmod{(p^4,T^\lambda,p^3T^{\lambda-a})}. \tag{3}
$$
Either denominator has the same norm. If $a=0$ the contraction is integral, so we are done.

Write $U=A u+p s,\ V=A v+p r$ with $u_i=v_j=1$ for pivot position $(i,j)$, $s_i=r_j=0$. Put $w=v\sigma u$. If $3(a+\operatorname{ord}\bar w)\ge\lambda$, including $\bar w=0$, use §2 with $d=\lceil\lambda/3\rceil$. Indeed the contraction has order at least $d$ modulo $p$ and lower exponent bounds $(1-j')a\ge (1-j')d$ for digits $j'\ge1$. Its norm has the bounds of $(p,T^d)^4$ as in Theorem A. The error in (3) respects them.

We may therefore put
$$
 l=\operatorname{ord}\bar w,\qquad d=a+l,\qquad
 3d<\lambda,\qquad \delta=\lambda-3a>3l,\qquad j_0=\delta-3l.
$$
We can choose $w=T^l C$ with $C$ a unit. When $l>0$ some coordinate of $u$ outside position $j$ is a unit, since otherwise $w$ would be a unit. Change the corresponding component of $v$ by a multiple of $p$, adjusting $r$ to keep $V$ fixed. This permits the required lift of $w$.

Let $c,b$ be the least orders of entries of $\bar r,\bar s$ respectively, each capped at $a$. Assume $c\le b$. Otherwise transpose $W$ and replace $\sigma$ by $\sigma^{-1}$. This leaves $Q$ unchanged by transposition and cyclic permutation of a trace, and replaces $w$ by $\sigma^{-1}w$. Define
$$
 R_1=r\sigma u/C,\qquad S_1=v\sigma s/C,\qquad P=r\sigma s/C .
$$
After dividing the target by $N(C)$ the contraction in (3) is
$$
 Z=T^l A+p R_1+p(A/\sigma A)S_1+p^2 P/(\sigma A)
  =T^d+pB+p^2 D/(\sigma A),
$$
$$
 B=T^l h+R_1+S_1,\qquad D=(h-\sigma h)S_1+P. \tag{4}
$$
Its norm is needed with error $p^3 T^{\lambda-a}$, which is allowed by (2) of §3 since $\lambda-a=2d+j_0+l$.

The minor relation, reduced modulo $A$, gives the key extra condition
$$
 s_\alpha r_\beta\in(A,p^2,pT^\delta h^3)S
 \quad\text{for every }\alpha,\beta . \tag{5}
$$
Indeed $A W_{\alpha\beta}-U_\alpha V_\beta$ is a minor up to sign or zero. Use $T^\lambda=(-p h)^3 T^\delta$ in the quotient by $A$, then divide by $p^2$. This division is valid since $p$ is a non-zero-divisor modulo $A$, as is seen by first reducing modulo $p$ where $\bar A=T^a$. In particular $c+b\ge a$. Write $x=\operatorname{ord}\bar h$.

## 5. When $x+b\ge a$

Here $\bar D$ is divisible by $T^a$. Choose $D_0$ with this quotient as reduction and write
$$
 D=(\sigma A) D_0+pE.
$$
The estimate needed is
$$
 l+\operatorname{ord}\bar E\ge
             \min(t,\lceil d/2\rceil,j_0),\qquad t=\operatorname{ord}(\bar B-\sigma\bar B).
 \tag{6}
$$
Indeed $Z$ then has the integral part $T^d+pB+p^2D_0$ and the remaining term $p^3 E/(\sigma A)$. In its norm the latter gives at worst $p^3 T^{3d-a+\operatorname{ord}\bar E}$, with $3d-a=2d+l$. The error in (3) was already allowed. Section 3 finishes the proof in this case.

Here are details of (6). Put $y=\operatorname{ord}(\bar h-\sigma\bar h)$. From $B$ in (4) we have
$$
 y\ge x,\qquad l+y\ge\min(t,c). \tag{7}
$$
The expression for $D$ is a sum of multiples of $\sigma s_\alpha$ by coefficients from $(h-\sigma h)v$ and $r$, divided by $C$. It suffices to estimate the error after division by $\sigma A$ on these products individually. Multiplication by an integral factor preserves a lower bound for the error, by multiplying the chosen quotient lift by the same factor. Changing a quotient lift changes $\bar E$ by a multiple of $T^a$, harmless since $l+a=d$.

Suppose $c<a$. Choose an entry $r_\beta=T^c R+pR'$ with $R$ a unit. For each $s_\alpha=T^b S_0+p S'$ use (5). Comparing the constant and first digits gives
$$
 \bar S'-T^{b-a}\bar h\,\bar S_0
 \ \in\ T^M k[[T]],\qquad
 M=\min\big(b-c,\max(0,\delta+3x-c)\big).
 \tag{8}
$$
Indeed the quotient by $A$ in the constant digit is $T^{c+b-a}\bar R\bar S_0$. Subtract the product of $A$ and the lift $T^{c+b-a}R S_0$, divide by $p$ and reduce. This yields
$$
 T^c\bar R\,\bar S'+T^b\bar R'\bar S_0-
   T^{c+b-a}\bar h\,\bar R\bar S_0\in (T^a,T^{\delta+3x}).
$$
Dividing by $T^c\bar R$ proves (8), since $b\le a$ and the left expression in (8) is integral. Infinite orders use the zero-series convention.

For a factor $L$ from $h-\sigma h$ or an entry of $r$, let $z=y$ or $z=c$ respectively. Write $L=L_0+pL_1$ with $L_0$ divisible by $T^z$ (zero is allowed). We have $z+b\ge a$. Use $L_0 T^{b-a}\sigma S_0$ as lift of the quotient of $L\sigma s_\alpha$ by $\sigma A$. The first error after division by $p$ reduces to
$$
 T^b\bar L_1\sigma\bar S_0+
    \bar L_0\,\sigma\big(\bar S'-T^{b-a}\bar h\,\bar S_0\big).
$$
Its order is at least $\min(b,z+M)$. When $c=a$ also $b=a$ and the same estimate holds with $M=0$ directly, without (8).

For $z=c$ we have $c+M\ge\min(b,\delta)$ in the case $c<a$, and $b+l\ge\lceil d/2\rceil$ since $2b\ge a$. For $z=y$ the term $l+y+b-c$ is at least $\min(t,\lceil d/2\rceil)$. In fact if $t\le c$ use (7). Otherwise it is at least $b$ by (7), and at least $l+a-c$ since $y+b\ge a$. The larger of $b,l+a-c$ is at least $\lceil d/2\rceil$ since $b\ge c$. Finally
$$
 l+y+\max(0,\delta+3x-c)\ge\min(t,\delta)
$$
by (7). The same estimates with $c=b=a$ cover $M=0$. These inequalities imply (6).

## 6. When $x+b<a$

In this case (5) implies
$$
 c+b\ge a+\delta+2x,\qquad c>\delta+3x. \tag{9}
$$
Indeed choose entries of orders $c,b$, both strictly below $a$. In the digit comparison preceding (8), the third term has order $c+b-a+x<c$, strictly below both other terms and below $a$. Hence this order is at least $\delta+3x$. This gives the first inequality and then the second by $b<a-x$. In particular $\lambda<4a$.

Use now the integral comparison series
$$
 Z_0=T^l A+pR_1+p\sigma^{-1}S_1 .
$$
We claim
$$
 N(Z)\equiv N(Z_0)\pmod{(p^4,T^\lambda,p^3T^{2d+\delta})}. \tag{10}
$$
The error is again allowed by §3. In the expansion of the norm in (4), the terms using only the base $T^l A$ and $pR_1$ are already identical. The terms using only the base and $p(A/\sigma A)S_1$ agree in total because
$$
 N(T^l A+p(A/\sigma A)S_1)=N(T^l A+p\sigma^{-1}S_1).
$$
The common base term is counted only once.

Every other term uses both kinds of perturbation or a factor $p^2P/(\sigma A)$. We check its support to justify (10). In the following table the entries are lower bounds for exponents, and the orders of $p$ have been **included** in the column positions. A dash means a zero digit.

| Factor | digit 0 | digit 1 | digit 2 | digit 3 |
|---|---:|---:|---:|---:|
| $T^l A$ | $d$ | $l+x$ | $l$ | $l$ |
| $pR_1$ | – | $c$ | $0$ | $0$ |
| $p(A/\sigma A) S_1$ | – | $b$ | $\min(0,b+x-a)$ | unused |
| $p^2P/(\sigma A)$ | – | – | $c+b-a$ | $\min(c-a,c+b+x-2a)$ |

The bounds follow by expanding the single denominator. For instance the first two digits of $P$ start at $c+b,c$ since $c\le b$. The table also bounds the corresponding factors for $Z_0$. At digit 2 the mixed terms start at $2d+c+b$ or $3d-a+c+b$, both at least $\lambda$ by (9). At digit 3, raising one of the two perturbation digits or replacing a base factor by its first digit gives bounds at least
$$
 2d+\min(c,c+b+x-a)\ge 2d+\delta .
$$
For terms with the last row of the table, the corresponding lower bound is $2d+l+\min(c,c+b+x-a)$. Taking an additional perturbation gives at least $d+c+b+c$ for three single perturbations and at least $2d+c+b-a+c$ for the last row with a single perturbation. Both are at least $2d+\delta$ by (9) and $c>\delta>3l$. Carries from digit 2 start at degree at least $\lambda$. This proves (10).

Combining (3), (10) and (2) proves the norm assertion in the final case. The affine reduction in Theorem A now proves Theorem B.

## 7. Direct checks

The [arithmetic checks](checks/quartic.py) take the unramified ring in the power basis of a root of $X^4+X+b$, verify irreducibility by finite-field powers, and lift Frobenius. At $p=2,3,5,7,11,13$ they construct a scalar preimage in two different cases of the proof.

* For lengths 25 and 29 the nonzero discrepancy from $T^{4d}$ begins at $p^3 T^{16}$ and $p^3 T^{19}$ respectively. The calculation introduces a nonscalar isotropic coefficient as in §3 and adjusts along an exact trace-zero direction.
* For length 20 use $a=6$, $c=b=4$, $h=1$ in the notation of §6. Here (5) uses the $T^\lambda$ term in the minor bound. At 3 the calculation carries out the successive unit and trace adjustments in the last paragraph of §3. The other primes use the short range or the regular point construction.

For each of these 18 examples it verifies the scalar norm including the unit factor. Independently it lifts the four orbit blocks through precision $p^8$ and computes the eight by eight determinant and the scalar four by four determinant by the permutation formula. The diagonal blocks have the same prescribed linear determinants. The complementary blocks are identity blocks. The [closed quartic and all-degree statements](Statement.lean) use the original affine coefficients and all matrix sizes.
