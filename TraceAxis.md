# Cancellation of the determinant-zero axis for full prime symmetric-power basic functions

26 December 2026

## 1. The axis and the result

Work in the unramified holomorphic trace formula over $\mathbb Q$, central character one, even weight $2h\ge4$, with normalized Hecke operators $T_n$. Fix an odd prime $k$, in particular $k=5$. Use the entire basic coefficient
$$
 \mathcal D_k(p^e)\longleftrightarrow [z^e]\prod_{j=0}^k
                    (1-z U^{k-2j})^{-1},\qquad
             T_{p^e}\longleftrightarrow\sum_{j=0}^e U^{e-2j},          \tag{1}
$$
multiplicative on coprime integers. Insert any fixed finite linear combination $P$ of the $T_D$. Let $W\in C_c^\infty((0,\infty))$. Consider
$$
             \sum_{n\ge1} W(n/X)\,\mathrm{tr}_{2h}(P\mathcal D_k(n)).
                                                                         \tag{2}
$$
First use the elliptic trace-variable Poisson formula of Altuğ, [*Beyond endoscopy via the trace formula III*, arXiv:1512.09249](https://arxiv.org/abs/1512.09249), with the unit discriminant theta split specified below. **Keep every nonzero trace frequency**. Then perform a second Poisson summation in the free variable whose $k$-th power enters the determinant. For the full basic function the choice of this free variable matters. We specify it in §4 by separating the powerful part and applying the ordinary squarefree sieve. Denote by $\mathcal A_{k,h,P,W}(X)$ the sum of the terms at **zero frequency in the second Poisson summation**.

**Theorem.** For every such input we have
$$
             \boxed{\ \mathcal A_{k,h,P,W}(X)
                          \ll_{k,h,P,W} X/\log(2X)\quad(X\ge1).\ }        \tag{3}
$$
The estimate uses no automorphy of any symmetric power. It includes all finite moduli, all powers at the bad primes of the transformed sum, all nonzero first frequencies, all shells in (1), and fixed finite Hecke insertions. The absolute sum of the bounds for the separate contributions in §4, before cancellation between different shells or frequencies, still satisfies (3). Cancellation **in the modulus** is essential.

This is a higher-degree counterpart of one part of a second Poisson analysis, compare Y. Cheng, [*Beyond endoscopy for the symmetric square representation*, arXiv:2607.25383v1](https://arxiv.org/abs/2607.25383), §§3,5,6. In the square case the discriminant computation gives ordinary multiplicativity at good primes. Our nonzero trace, zero determinant frequency here is a primitive Gauss-square problem, with interactions between coprime conductors. The bound removes a size-$X$ term on this entire axis for symmetric powers of odd prime degree. Other parts of (2), especially the mixed nonzero frequencies, are outside the assertion.

We use two companion papers. The first is *All frequencies of the grouped elliptic character sum*, equation (1). The second is *Joint equidistribution of root numbers in prime-order twist families over number fields*, Theorem B. We need only the latter's nonzero interaction case over $\mathbb Q$, where its proof uses finite order Hecke characters, a bilinear argument, and a sieve. No estimates for prime Gauss sums are needed.

## 2. The complete local mean, including bad primes

For a positive integer $D$ and any nonzero integer $a$ put
$$
 \begin{split}
 H_c(D,a)&=\frac1c\sum_{x\bmod c} S(Dx^k,a^2;c),\\
 S(u,v;c)&=\sum_{z\bmod c}^*\exp(2\pi i(uz+v/z)/c).
 \end{split}                                                            \tag{4}
$$
The notation $H_c$ includes division by $c$ throughout this paper. We prove, for every $\epsilon>0$,
$$
 \sum_{c\le Y} H_c(D,a)
             \ll_{k,\epsilon}|a|(D|a|)^\epsilon\,Y/\log(2Y)
                  \qquad(Y\ge1).                                        \tag{5}
$$

### The good factors

Take $(c,kDa)=1$. Substituting $y=a^2/z$ gives the phase $y+Da^2 x^k/y$. Then
$$
 H_c(D,a)=\frac1c
        \sum_{\substack{\chi\bmod c\ {\rm primitive}\\\chi^k=1}}
                          \overline{\chi(Da^2)}\,\tau_c(\chi)^2.          \tag{6}
$$
For any unit residue $w$ in place of $Da^2$ the same formula holds. At a prime, count $k$-th roots of a nonzero element by the sum of the characters of exponent dividing $k$. Substitute $v=wx^k/y$ after collecting the roots to obtain the two Gauss sums. The trivial character contribution $+1$ before normalization is cancelled by the $x=0$ term. At $p^e$ for $e\ge2$, varying $x$ by multiples of $p^{e-1}$ kills the sum when $x$ is a unit. Otherwise varying $y$ does so. No primitive character on the right can then occur. At coprime moduli each local phase is scaled by the inverse of the complementary modulus. Restoring the linear term in $y$ divides $w$ by the **square** of that modulus. These are exactly the cross factors in the squares of the Gauss sums, proving (6).

For any fixed nonzero rational $w$ with all its prime divisors deleted, the good sum (6) admits the bound $O_k(Y/\log(2Y))$ through $Y$, also after restricting away from further primes and multiplying by **any** multiplicative function of $c$ bounded by one in modulus. The constant is uniform even in these choices. This is Theorem B of the second companion with order $k$, dimension one, exponent 2 on the first root number. The factor $\overline{\chi(w)}$ and all the restrictions are products of allowed individual weights. The trivial modulus costs at most 1.

### The bad factors

Write $c=gb$ with $g$ supported on primes of $kDa$ and $(b,kDa)=1$. Chinese remaindering gives the good factor at $b$ with $w=Da^2/g^2$, times
$$
        B_g(b)=\frac1g\sum_{x\bmod g}
              S(\bar b D x^k,\bar b a^2;g),\qquad b\bar b\equiv1\bmod g.
$$
The Weil bound for classical Kloosterman sums, with the gcd of both arguments and the modulus (the Weil–Estermann bound), gives
$$
                         |B_g(b)|\le |a|\tau(g)\sqrt g.                  \tag{7}
$$
Here $\tau(g)$ is the divisor count. Substituting $z=\bar b z'$ inside the sum leaves the arguments $\bar b^{\,2}D x^k$ and $a^2$. Thus $B_g$ as a function of $b$ on the units is invariant under multiplication by a $k$-th power, **even when $a$ or $D$ is a nonunit**. The group of units modulo $g$ modulo its $k$-th powers has size at most $k^{\omega(g)}$ by the usual structure of prime-power unit groups, since $k$ is odd. By Parseval and Cauchy the sum of the absolute values of the coefficients in the character expansion of $B_g$ is at most
$$
                         k^{\omega(g)/2}|a|\tau(g)\sqrt g .
$$
Every character of $b$ is allowed in the good estimate. Consequently the left side of (5) is bounded in absolute value by
$$
 \ll_k |a|Y\sum_{\substack{g\le Y\\g\mid(kDa)^\infty}}
       \frac{k^{\omega(g)/2}\tau(g)}
                           {\sqrt g\log(2Y/g)} .
$$
For $g\le\sqrt Y$ use the logarithm. In the rest save $Y^{-1/8}$ by replacing $g^{-1/2}$ with $g^{-1/4}$. At exponent $1/4$ the product over the bad primes is
$\prod_{p\mid kDa}(1+O_k(p^{-1/4}))\ll_{k,\epsilon}(D|a|)^\epsilon$,
which proves (5). In particular no factor growing like the conductor of a variable Dirichlet twist is lost.

## 3. Both transforms and the archimedean estimate

Write $e(x)=\exp(2\pi i x)$ and
$$
 \theta_h(y)=(-1)^h\cos((2h-1)\arcsin y)/\pi,\qquad
        f(v)=e^{-v^2}+v\Gamma(1/2,v^2).
$$
Here $\Gamma(\ ,\ )$ is the upper incomplete gamma function. These are the weight-$2h$ elliptic factor and the unit splitting of the discriminant theta series. Specifically at determinant $n$, the elliptic sum over $t^2<4n$ is weighted by $\theta_h(t/(2\sqrt n))L(1,t^2-4n)$. With $\Delta=t^2-4n<0$ write
$$
 L(1,\Delta)=\sum_{f_0^2\mid\Delta}'\sum_{l\ge1}
       \frac{(\Delta/f_0^2\,/\, l)}{f_0 l}\,
             f\!\left(\frac{\sqrt\pi\,l f_0^2}{\sqrt{|\Delta|}}\right).
$$
The prime requires a discriminant after division. This splitting follows from the functional equation of the completed discriminant series at $s$ and $1-s$, or see *Removing the complementary geometric terms in symmetric-power beyond endoscopy*, §§2–3 for the Mellin calculation. Periodic Poisson on $t$ modulo $4lf_0^2$ and the change $t=2\sqrt n\,y$ give the nonzero part
$$
  2\sqrt n\sum_{m\ge1}\frac1{m^2}\sum_{\nu\ne0} K_m(\nu,n)
      \int_{-1}^1 \theta_h(y)
       f\!\left(\frac{\sqrt\pi\,m}{2\sqrt{n(1-y^2)}}\right)
                       e\!\left(-\frac{\nu\sqrt n\,y}{2m}\right)dy ,
$$
where $K_m$ is one fourth of the sum of the original finite character transforms with weights $f_0$ for $lf_0^2=m$. This grouping uses $f_0^{-3}l^{-2}=f_0/m^2$. By (1) of the first companion the nonzero surviving frequencies are $\nu=4d^2a$ with $m=d^2 c$, summed over all $d^2\mid(m,\nu/4)$, each with coefficient $d^2 S(n,a^2;c)$. Thus the expression is exactly
$$
 2\sqrt n\sum_{d,c\ge1}\sum_{a\ne0}
    \frac{S(n,a^2;c)}{d^2c^2}
    \int_{-1}^1\theta_h(y)f\!\left(\frac{\sqrt\pi\,d^2 c}
      {2\sqrt{n(1-y^2)}}\right)e(-2a\sqrt n\, y/c)\,dy.                \tag{8}
$$
For fixed determinant the cutoff gives absolute convergence, by exponential decay in the modulus and integrations by parts in $y$ at each frequency. The cutoff extends flatly at both endpoints.

Now sum (8) at $n=D x^k$ with weight $W(x/T)$, $x$ positive integral, $D\ge1$, $T>0$, and put $R=\sqrt D T^{k/2}$. Poisson in $x$ modulo $c$, at frequency zero, replaces the arithmetic function by (4) and the smooth part by its integral in $x$. Equivalently one could use period $m$ instead, since the mean is unchanged. After $x=Tu$ this gives the axis
$$
 \mathcal B(D,T)=2TR\sum_{d\ge1}\sum_{a\ne0}\frac1{d^2}
               \sum_{c\ge1}\frac{H_c(D,a)}{c^2}
                                  \Phi(d^2c/R,aR/c),                  \tag{9}
$$
where
$$
 \Phi(v,z)=\int_0^\infty\int_{-1}^1 W(u)u^{k/2}\theta_h(y)
       f\!\left(\frac{\sqrt\pi\,v}{2u^{k/2}\sqrt{1-y^2}}\right)
                                  e(-2zu^{k/2}y)\,dy\,du .
$$
The full second Poisson identity can first be used for fixed $c,d,a$. The zero portion is absolutely summable by the estimate below, even with the trivial bound for $H_c$. For fixed $T,D$ the rest can also be summed absolutely after transformation. Indeed for each derivative of the smooth summand in $u$ one gains rapid decay in the first frequency by integrations by parts in $y$, with polynomial losses in $d,c$ and $1/T,R,1/R$ harmless against the Gaussian decay as $d^2 c\to\infty$. Integrating twice in $u$ against the second frequency after this step makes its sum convergent as well.

The key estimate, also for the first scaled derivative in each variable, is
$$
  \left|(v\partial_v)^i(z\partial_z)^j\Phi(v,z)\right|
       \ll_{A,i,j,k,h,W}(1+v)^{-A}(1+|z|)^{-A}                          \tag{10}
$$
for arbitrary $A,i,j\ge0$ and $v>0$. Partition smoothly in $y$. On $|y|<3/4$ integrate by parts in $y$. On $|y|>1/2$ integrate by parts in $u$ since $\partial_u(u^{k/2}y)$ is bounded away from zero on the support there. This last step avoids losses as $v\to0$ at the endpoints in $y$. Every scaled derivative $(w\partial_w)^i f(w)$ is bounded at zero and rapidly decreasing at infinity by the defining formula. Additional powers of $z$ are absorbed by more integrations.

Apply (5) by partial summation on $C\le c<2C$ for dyadic $C\ge1$. The bound for the block including all prefactors of (9), for each $a,d$, is
$$
 \ll_{A,\epsilon,k,h,W}
 T D^\epsilon\,\frac{|a|^{1+\epsilon}}{d^2}
 \frac{R/C}{\log(2C)}
      (1+d^2 C/R)^{-A}(1+|a|R/C)^{-A}.                                  \tag{11}
$$
For $R\ge1$, the sum is
$$
                 \mathcal B(D,T)\ll_{\epsilon,k,h,W}
                           D^\epsilon T/\log(2R).                      \tag{12}
$$
Indeed the product of the two denominators before taking powers dominates $(1+d^2|a|)$ and dominates each of $1+C/R$ and $1+R/C$. Allocate enough powers for absolute summability in $d,a$, and use the remaining two-sided geometric decay in $C/R$. For $C\ge\sqrt R$ the logarithm suffices, while smaller $C$ give a power saving. For $R<1$ the same bound holds with $\log(2+R)$ in place of $\log(2R)$. No condition that $T$ grow is needed.

## 4. The whole basic coefficient

We define precisely the second transform for (2). By linearity let $P=T_M$ with $M$ fixed. In the **index** of (2) write uniquely $n=b x$ with $x$ squarefree, $(x,bM)=1$, and with every prime of $b$ not dividing $M$ occurring to exponent at least two. Namely include the full prime powers at primes of $M$ in $b$ as well as the powerful part outside $M$. At any prime of $x$ the basic coefficient is exactly $T_{p^k}$, so
$$
         T_M\mathcal D_k(n)=\sum_{D_0} C_b(D_0) T_{D_0 x^k}.
$$
Here $C_b$ is the finite normalized Hecke expansion of $T_M\mathcal D_k(b)$, $D_0\le Mb^k$, supported on primes of $bM$. For every $\eta>0$,
$$
                       \sum_{D_0}|C_b(D_0)|\ll_{M,k,\eta} b^\eta .
$$
Indeed each local polynomial in (1) is the character of a finite-dimensional representation of $\mathrm{SL}_2(\mathbb C)$, the $e$-th symmetric power of its $k$-th symmetric power of the standard representation. Its dimension is $\binom{e+k}k$. Multiplication by $T_M$ introduces only the fixed additional dimension $\tau(M)$. Summing constituent multiplicities costs at most the product of the dimensions, bounded as claimed by the divisor estimate.

To free $x$, use the exact identity
$$
 \mu^2(x)\mathbf1_{(x,bM)=1}
     =\sum_{\substack{l^2\mid x\\(l,bM)=1}}\mu(l)
                                 \sum_{e\mid(x,bM)}\mu(e).
$$
Set $L_0=l^2e$ and $x=L_0 y$. Retain terms with $b L_0\le U X$, where the support of $W$ is contained in $(0,U]$ and $U$ is fixed. These are all the terms that could contain an integer point. In each of the resulting unrestricted positive $y$ sums use (9) with
$$
      D=D_0 L_0^k,\qquad T=\frac{X}{b L_0},\qquad
                     R=\sqrt{D_0}(X/b)^{k/2}.
$$
This is the definition of $\mathcal A_{k,h,P,W}$ in (3), with the indicated coefficients $C_b(D_0)\mu(l)\mu(e)$. It is precisely the sum of the zero frequencies of the second transform in this decomposition.

By (11)–(12), even taking absolute values after the dyadic modulus estimates, its size is at most a constant times
$$
 X\sum_b\frac{b^{-1+\eta+k\epsilon}}{\log(2+(X/b)^{k/2})}
             \sum_{e\mid bM} e^{-1+k\epsilon}
                  \sum_{l\ge1} l^{-2+2k\epsilon}.                      \tag{13}
$$
Choose $\eta,\epsilon>0$ small enough that $2\eta+k\epsilon<1/4$ and $2k\epsilon<1$. The $e$ sum costs $O_{M,\eta}(b^\eta)$. The series over the permitted $b$ with weight $b^{-\sigma}$ converges for every $\sigma>1/2$ by its Euler product. Thus the part $b>\sqrt X$ saves a power of $X$ in (13), and the rest gives (3) by the logarithm. In particular the bound is insensitive to the fixed upper support cutoff used in this decomposition.

The result pertains to an actual specified decomposition of (2). An assertion of independence of every possible decomposition or a deduction of automorphy from the zero axis would require additional arguments.
