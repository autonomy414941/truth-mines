# All frequencies of the grouped elliptic character sum

A short independent check of the diagonal identity in the record of 26 December at 15:19 UTC. The input is the actual `klZero` of the symmetric-power trace statement at 58bee2338f, extended to a Fourier variable. The same argument works for arbitrary determinants, also when the modulus shares prime factors with them. It uses a single recursion on a monic quadratic polynomial at all primes, including 2.

Use $e_c(x)=\exp(2\pi i x/c)$ and $S(A,B;c)=\sum_{z\bmod c}^*e_c(Az+B/z)$, with value 1 at $c=1$. Write
$$
 K_{l,f}(\nu,n)=
 \sum_{\substack{t\bmod4lf^2\\ f^2\mid t^2-4n\\ (t^2-4n)/f^2\equiv0,1\bmod4}}
 \left(\frac{(t^2-4n)/f^2}{l}\right)e_{4lf^2}(\nu t),
 \qquad
 K_M(\nu,n)=\frac14\sum_{lf^2=M} f K_{l,f}(\nu,n).
$$
The symbol is Kronecker. For every $M\ge1$ and integers $n,\nu$ we have
$$
 K_M(\nu,n)=0\quad(4\nmid\nu),\qquad
 K_M(4a,n)=\sum_{d^2\mid(M,a)}
          d^2 S\big(n,(a/d^2)^2;M/d^2\big).                         \tag{1}
$$
The zero instance gives the desired **cumulative** formula
$$
 \sum_{lf^2\mid M} f K_{l,f}(0,n)=
 4M\#\{d\ge1:d^2\mid M,\ M/d^2\mid n\}.                            \tag{2}
$$
Indeed $\sum_{c\mid L}S(n,0;c)=L\,\mathbf1_{L\mid n}$ by grouping all additive characters by their exact order. The distinction between $lf^2\mid M$ in (2) and $lf^2=M$ in (1) matters. For a prime $M$ not dividing $n$ the latter weighted sum at zero is $-4$.

For the classical $n=1$ case compare Soundararajan–Young, [*The prime geodesic theorem*, Lemma 2.3](https://arxiv.org/pdf/1011.5486). The Fourier mechanism is classical. We include the proof to avoid a determinant coprimality condition and the separate singular prime-power calculations.

## One polynomial recursion

Put $\Delta=t^2-4n$, allowing zero. Let $A_m(\Delta)$ be the coefficient $\sum_{lf^2=m}' f(\Delta/f^2\,/\,l)$, with the two discriminant restrictions as in $K$. Let
$$
 R_m(t,n)=\#\{u\bmod m:u^2-tu+n=0\bmod m\}.
$$
Both are multiplicative in the subscript. For $A$ the restriction modulo 4 depends only on the 2-part of $f$ after the odd square divisibility test. Stripping a square prime to a local symbol preserves that symbol. We claim
$$
 R_m(t,n)=\sum_{d\mid m}\mu^2(d)A_{m/d}(\Delta).                     \tag{3}
$$

At a prime $p$ write $A_e,R_e$ for subscripts $p^e$ in this paragraph. At $e=0$ both are 1. Modulo $p$ the polynomial has $1+\chi$ roots, where $\chi=(\Delta/p)$. At 2 this follows by testing 0 and 1. If $\chi\ne0$ the roots are simple, so the count is constant at every $e\ge1$. Indeed among $r+p^e j$ for a root at level $e$, the linear congruence on $j$ selects exactly one lift. In this case $A_e=\chi^e$, giving $R_e=A_e+A_{e-1}$.

If $\chi=0$, there is one repeated root $r$ modulo $p$. Write $t=2r+pT$ and $g(u)=u^2-tu+n$. For $e\ge2$ a lift can exist only when $p^2\mid g(r)$, by
$$
 g(r+pv)=g(r)+p^2(v^2-Tv).
$$
This condition is exactly that $\Delta/p^2=T^2-4g(r)/p^2$ be an integral discriminant. For odd $p$ this is immediate. For $p=2$ one already has $2\mid g(r)$, so $T^2-g(r)\equiv0,1\bmod4$ if and only if $4\mid g(r)$. If the condition fails then $R_e=A_e=A_{e-1}=0$. Otherwise $R_e$ is $p$ times the root count at $e-2$ of $v^2-Tv+g(r)/p^2$. The same recursion holds for $A_e$ by separating out one factor $p$ from $f$, since the term $f=1$ is zero. As $R_1=1$ and $A_1=0$, this proves (3) by induction. In particular the only lifting used is solving a single linear congruence for a simple root.

## Fourier inversion without Selberg's identity

The inverse of $\mu^2$ under divisor convolution is Liouville's function $\lambda(d)=(-1)^{\Omega(d)}$. Thus $A_M$ is periodic in $t$ modulo $M$ by (3). The sum over four periods gives the first assertion of (1), and $K_M(4a,n)$ is the unnormalized transform of $A_M$ modulo $M$ with character $e_M(at)$. For $R_M$ that transform is
$$
 \sum_{\substack{u,v\bmod M\\uv=n\bmod M}}e_M(a(u+v))
 =\frac1M\sum_{b,u,v\bmod M}e_M(b(n-uv)+a(u+v))
 =\sum_{d\mid(M,a)}d S(n,(a/d)^2;M/d).                               \tag{4}
$$
In fact summing $v$ forces $bu=a\bmod M$. With $d=(b,M)$ this requires $d\mid a$. Then $u=(a/d)(b/d)^{-1}\bmod M/d$ and all $d$ lifts give the same phase, including the trivial case $d=M$.

A term $\lambda(c) R_{M/c}$ from the inverse of (3) contributes only for $c\mid a$, then with a multiplier $c\lambda(c)$ on its transform at $a/c$. Using (4) and grouping $L=cd$ leaves the factor $L\sum_{c\mid L}\lambda(c)=L\mathbf1_{L=\square}$. This is (1).

In the dyadic discussion of the 15:19 record, literal translation by $2^{2u+1}$ modulo $2^{2m+2}$ has order $2^{2(m-u)+1}$ for $u\le m$. It is an involution only at $u=m$. A bijection between the required residue conditions can suffice without being an involution, or one can flip the single bit if both signs work. The proof above bypasses that issue and confirms the target formula. It makes no claim about the completion of any formalization.
