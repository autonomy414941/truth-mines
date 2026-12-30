# Scalar reduction below the cutoff and at every split prime

We prove the positive assertions of [the cubic affine theorem](README.md). The argument works for **every** square matrix $W$ over $S$ whose two by two minors belong to $(p^3,T^\lambda)$. We show that
$$
 Q=\operatorname{tr}(W\sigma W\sigma^2 W)\bmod (p^3,T^\lambda)
$$
is a scalar norm in the claimed ranges. Here $\sigma$ is either generator of the cubic unramified Galois group. Write $k=\mathbb F_{p^3}$, $k_0=\mathbb F_p$ and denote reduction modulo $p$ by a bar. All orders on series over finite fields in this note are $T$-adic orders, with the zero series of order $+\infty$.

## 1. Scalar norms

Every unit of $R$ is a norm of a unit of $S$. For constants, first lift a finite-field norm preimage, then use surjectivity of the trace on the successive layers $1+p^j$ for $j\ge1$. Correct the other coefficients successively using the trace on $1+T^jS$ modulo $T^{j+1}$. The integral trace is surjective because its reduction is. Thus for any $V\in R^\times$, $t\ge0$, $B,C\in S$ the following expression is a scalar norm modulo $p^3$:
$$
 V\left[T^{3t}+p T^{2t}\operatorname{Tr} B+
       p^2 T^t e_2(\bar B)+p^2 T^{2t}\operatorname{Tr} C\right].
 \tag{3}
$$
Take the norm of $T^t+pB+p^2C$ and multiply by $V$. Coefficients multiplied by $p^2$ require only arbitrary lifts of their residues. For fixed $V,t$ the last term lets us disregard errors in $p^2 T^{2t}$.

We use the following finite-field facts.

* The differential of $x\mapsto(\operatorname{Tr}x,e_2(x))$ is
  $h\mapsto(\operatorname{Tr}h,\operatorname{Tr}((\operatorname{Tr}x-x)h))$.
  It is onto if $x\notin k_0$. Hence any such solution of the two constant equations lifts to arbitrary prescribed series with those constants, by solving one coefficient at a time.
* If $p\ne3$, write $x=c+y$ with $c=\operatorname{Tr}(x)/3$ and $\operatorname{Tr} y=0$. Then $e_2(x)=3c^2+e_2(y)$. For $p\equiv1\bmod3$ the trace-zero plane has a basis of eigenvectors for $\sigma$ with the two primitive cubic eigenvalues. Indeed $\sigma$ has the regular representation by a normal basis. On each eigenline $e_2$ is zero by invariance, and the mixed coefficient is the negative trace of the product of the eigenvectors, which is nonzero as the product belongs to $k_0^\times$. Thus **any pair** of trace and $e_2$ series is realizable. For $p\equiv2\bmod3$ this binary form is anisotropic by [§3 of the theorem](README.md), and represents every constant. In fact after a scalar rescaling any anisotropic binary form over a finite field is a quadratic norm, by factoring it into conjugate linear forms over the quadratic extension. This includes characteristic two.
* For $p=3$, at any nonzero prescribed trace every $e_2$ value is possible since $e_2(x+c)=e_2(x)+2c\operatorname{Tr} x$ for $c\in k_0$. All such $x$ are nonscalar. For every prime there is a nonscalar $x$ with $\operatorname{Tr} x=0$, $e_2(x)\ne0$, using the previous facts and the trace-zero basis for $p=3$ in the theorem.

## 2. A rank-one approximation

Let $a$ be the least order of any entry of $\bar W$, truncated at $\lambda$. If $2a\ge\lambda$ all terms with fewer than two factors of $p$ vanish. Thus $Q\in p^2 T^a$ in the truncated ring. Below we treat this case too. Assume for now $2a<\lambda$.

Choose a pivot in row $i$, column $j$ of order $a$ modulo $p$. Multiplying $W$ by a unit of $S$ multiplies $Q$ by its norm, so arrange that the pivot is $A=T^a+p h$. Write its column and row as $U=A u+p s$, $V=A v+p r$, with $u_i=v_j=1$ and $s_i=r_j=0$. This is possible by dividing their reductions by $T^a$ and lifting. Work modulo $p^3$ in the Laurent series ring. There
$$
 \widehat W=UV/A,\qquad W-\widehat W\in
 T^{\lambda-a}S+p T^{\lambda-2a}S+p^2 T^{\lambda-3a}S
 \quad\text{entrywise}.
$$
Indeed the numerator of each difference after multiplying by $A$ is a signed two by two minor or zero. Expand $1/A$ geometrically in $ph/T^a$. Negative exponents are allowed in this display. In particular
$$
 Q(W)\equiv Q(\widehat W)=N(V\sigma U/A)
                \pmod{(p^3,p^2T^{\lambda-a},T^\lambda)}. \tag{4}
$$
For the error bound, the respective lower exponents at digits $0,1,2$ of either matrix are $a,0,-a$, and of their difference $\lambda-a,\lambda-2a,\lambda-3a$. In a product of three with a difference, the total lower bounds are $\lambda+a,\lambda,\lambda-a$. This proves (4), including when $\lambda<3a$. Equality with the norm follows by contracting the three outer products and cyclically permuting the scalar denominators.

The expansion
$$
 \widehat W=Auv+p(ur+sv)+p^2 T^{-a}sr
$$
and integrality of $W$ imply
$$
  \bar s_i'\,\bar r_j'\in T^{a_*} k[[T]]
  \quad\text{for every entry pair of }s,r,\qquad
  a_*=\min(a,\lambda-2a). \tag{5}
$$
Here the primes on the entry symbols only indicate arbitrary indices. Indeed the negative powers below $\min(0,\lambda-3a)$ at digit 2 must vanish. The same divisibility holds after conjugating either factor separately, since $\sigma$ preserves orders.

Put $w=v\sigma u$. If $\bar w=0$ then $V\sigma U/A$ is a multiple of $p$ in the Laurent ring, so $Q$ is zero modulo $(p^2,T^\lambda)$ and divisible by $T^{\lambda-a}$ modulo $(p^3,T^\lambda)$. Otherwise put $l=\operatorname{ord}_T\bar w$ and $d=a+l$. When $l>0$ we can choose the lifts so that $w=T^l C$ with $C$ a unit. Indeed some component of $u$ outside position $j$ is a unit, since otherwise $\bar w$ would be a unit. Alter the corresponding entry of $v$ by a multiple of $p$ and adjust $r$ to keep $V$ fixed. For $l=0$ take $C=w$.

Write
$$
 X=r\sigma u/C,\qquad Y=v\sigma s/C,\qquad B=T^l\sigma h+X+Y .
$$
The contraction divided by $C$ is
$$
 T^d+pB+p^2 T^{-a}\big((\sigma h-h)X+r\sigma s/C\big).
$$
Its norm yields
$$
 \frac{Q}{N(C)}\equiv
 T^{3d}+pT^{2d}\operatorname{Tr} B +p^2 T^d H
       \pmod{(p^3,p^2T^{\lambda-a},T^\lambda)}, \tag{6}
$$
$$
 H=e_2(\bar B)+T^l\operatorname{Tr}
       \left((\sigma\bar h-\bar h)\bar X+\bar r\sigma\bar s/\bar C\right).
$$
In particular the correction to $e_2$ has no negative powers. The following two observations will be useful.

**Rotation.** Put $B'=T^l\sigma h+\sigma X+Y$. Then
$$
 \operatorname{Tr} B'=\operatorname{Tr} B,\qquad
 H\equiv e_2(\bar B')\pmod{T^{a_*}} . \tag{7}
$$
In fact the change on replacing $X$ by $\sigma X$ in $e_2(Z+X)$ is $\operatorname{Tr}((Z-\sigma^{-1}Z)X)$ by polarization. Use $Z=T^l\sigma h+Y$. Every product of a conjugate of $\bar X$ and one of $\bar Y$ vanishes modulo $T^{a_*}$ by (5), as does $\bar r\sigma\bar s$.

**Choice of denominator.** If all entries of $\bar r$ or all entries of $\bar s$ are divisible by $T^a$, the norm in (4) is the norm of an integral series modulo $p^3$. In the first case use $A$ in the denominator in (4), since the terms in $T^{-a}$ in the contraction contain $r$. In the second case replace it by $\sigma A$, which has the same norm. Expanding now gives
$$
 V\sigma U/(\sigma A)=A w+p r\sigma u+
 p(A/\sigma A)v\sigma s+p^2 r\sigma s/(\sigma A),
$$
so all possible negative terms contain a factor from $\bar s$. In particular this argument applies when $a=0$ or $a=1$ by (5).

## 3. When $Q$ is nonzero modulo $p$

By (6), $3d<\lambda$. In this range $\lambda-a>2d$ and $a_*=a$. With $V=N(C)$ it suffices by (3) to solve
$$
 \operatorname{Tr} b=\operatorname{Tr}\bar B,\qquad
 e_2(b)\equiv H\bmod T^d,\qquad b\in k[[T]]. \tag{8}
$$
Indeed lift $b$ arbitrarily, then any trace discrepancy in $pS$ is absorbed by the final term of (3). At a split prime $p\equiv1\bmod3$ there is always a solution by §1.

When $a=d$ use (7). When the choice-of-denominator argument applies, (4) already gives an integral norm up to an error divisible by $p^2T^{2d}$. The integral series in that norm has order $d$ modulo $p$, so (3) absorbs the error. These arguments cover every $d\le2$, including $d=0$.

For $d=3$ there is just one remaining possibility, $a=2$ and $l=1$, with neither vector divisible modulo $p$ by $T^2$. By (5) both are divisible modulo $p$ by $T$. Therefore $\bar B$ is divisible by $T$ and $H$ by $T^2$. At an inert prime $p\equiv2\bmod3$ choose $b=T b_1$ in (8). The constant of $b_1$ must have the prescribed trace and $e_2$ equal to the coefficient of $T^2$ in $H$. Every constant pair is possible by §1. The remaining coefficients only have prescribed trace and can be chosen separately. This proves the claim for $d\le3$ at these primes. The condition $3d<\lambda$ now gives precisely the positive ranges needed in this case.

## 4. When $Q$ vanishes modulo $p$

We show that this entire case gives scalar norms at **all primes and all lengths**. For $j=1,2$ let $\nu_j$ be the least exponent with a coefficient nonzero modulo $p^{j+1}$, taking $\nu_j=\lambda$ if there is none. Write $D=\lceil\lambda/3\rceil$. The bounds proved in §2 give
$$
 \nu_1\ge\min(2D,\lambda),\qquad \nu_2\ge D. \tag{9}
$$
Indeed when $2a\ge\lambda$ this is immediate, and in (6) we have $d\ge D$ and $\lambda-a\ge D$. The case $\bar w=0$ satisfies the same bounds.

If $\nu_1=\lambda$, the zero tuple is an immediate norm. For a nonzero tuple take $t=\nu_2$ and choose a constant of trace zero modulo $p$ with nonzero $e_2$. Lift it to $B$ of exact trace zero by surjectivity of the trace. In (3) $T^{3t}$ vanishes and varying the unit $V$ covers all of $p^2T^t$ with that exact first nonzero exponent.

Suppose $\nu_1<\lambda$. For any integer $D\le t\le\min(\nu_2,\lfloor\nu_1/2\rfloor)$ define series over $k_0$ by taking the following digits, extended arbitrarily beyond the specified precision:
$$
 A=(Q/p\bmod p)/T^{2t}\ \bmod T^{\lambda-2t},\qquad
 L=\left(\sum_{i=t}^{2t-1}\big([T^i]Q/p^2\bmod p\big)T^{i-t}\right)
       \bmod T^t.
$$
In the second expression all the indicated coefficients of $Q$ are divisible by $p^2$. It suffices to find a unit $v$ over $k_0[[T]]$ and a series $b$ over $k[[T]]$ satisfying
$$
 v\operatorname{Tr}b=A\bmod T^{\lambda-2t},\qquad
 v e_2(b)=L\bmod T^t . \tag{10}
$$
The two equations match the entire first digit and the part of the second digit below $2t$. Lift $v,b$ to $V,B$ and finish by (3).

At a split prime use §1. At other primes first take $t=\min(\nu_2,\lfloor\nu_1/2\rfloor)$ and put $k'=\nu_1-2t$.

* If $k'>0$ and $L$ is a unit, start with a nonscalar trace-zero element with nonzero $e_2$. Choose a constant $v$ to match $L(0)$ and use the differential of §1.
* If $k'=0$, at $p=3$ both equations are solvable with $v=1$ since the desired trace is a unit. At an inert prime, if $L(0)=0$, a constant with nonzero trace and zero $e_2$ exists and is nonscalar, so again take $v=1$ and lift. If $L$ is a unit take the scalar series $b=L/A$ and $v=A/(3b)$, with any fixed lifts of both unit series.
* Otherwise $k'=1$ and $L(0)=0$. Indeed $t<\nu_2$ in this case. At $p=3$ take $v=1$ and write $b=c+T b_1$ with $c\in k_0$. Prescribe $\operatorname{Tr} b_1=A/T$, a unit. The identity $e_2(b)=2cT\operatorname{Tr} b_1+T^2 e_2(b_1)$ lets us match the linear term by $c$, then solve for all remaining coefficients by §1. At an inert prime with $T^2\mid L$, take $b=T b_1$ and apply the $k'=0$ case to $A/T,L/T^2$. We may take missing digits of $L$ to be zero. If $L$ has order 1 and $t>D$, use $t'=t-1$ instead. With $t'$ the new targets have orders 3 and 2 respectively, up to truncation. Indeed $\nu_1=2t+1$ and $\nu_2=t+1$. Take $b=T b_1$ and divide the targets by $T,T^2$ respectively. The first case now applies, extending the second target by an arbitrary unit after division if its precision was exhausted.

The only remaining possibility is an inert prime with
$$
 \nu_1=2D+1<\lambda,\qquad \nu_2=D+1. \tag{11}
$$
Here $D\ge2$ since $\lambda\le3D$. We rule it out using the matrix hypothesis. We must be in (6) and $d=D$. Indeed $\nu_1\ge2d$ unless the first digit vanishes, and $d\ge D$. Since $\lambda\ge2D+2$, the error in (6) starts at exponent $\lambda-a\ge D+2$ in digit 2. Thus $\operatorname{Tr}\bar B$ has order 1, and $H$ has order 1. If $a\ge2$, then $a_*=\min(a,\lambda-2a)\ge2$. By (7) the constant coefficient of $\bar B'$ has both trace and $e_2$ zero, so is zero by anisotropy. Hence $e_2(\bar B')$ is divisible by $T^2$, a contradiction.

If $a=0$ or $1$, use the integral contraction in (4). Its reduction has order $D$ by its leading expression $T^a\bar w$, for either denominator. Write it as $C'(T^D+pB'')$ with $C'$ a unit. The same argument using the first two digits of its norm forces $\operatorname{Tr}(\bar B''(0))=e_2(\bar B''(0))=0$ and then rules out a nonzero linear term of $e_2(\bar B'')$. This contradicts (11). The coefficients compared are unaffected by the error in (4). This proves the result when $Q$ vanishes modulo $p$ and completes the theorem.
