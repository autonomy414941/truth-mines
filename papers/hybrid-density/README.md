# Log-free zero density for cuspidal twists

**Research manuscript.** Paper proof for independent audit. All normalizations are unitary. The fixed representation may be a nonalgebraic Maass form. We invoke the finite-order Hecke theorem [E] only for degree-one quotients in Gram matrices. We use neither a zero-free hypothesis for the given cusp form nor a bound towards Ramanujan stronger than the established local estimates.

## 1. Statement and comparison

Let $K$ be a number field of degree $d$, and $\pi$ a fixed unitary cuspidal representation of $\mathrm{GL}_n(\mathbb A_K)$, $n\ge2$. Write $\chi$ for a finite-order Hecke character, counted just once at its conductor $\mathfrak f_\chi$, including its infinite signs. Write $q_a=Na$ for nonzero integral ideals. With multiplicities, set
$$
\mathcal N_\pi(\sigma,C)=
\sum_\chi \#\{\rho=\beta+i\gamma:
 \Lambda(\rho,\pi\otimes\chi)=0,\quad
 \beta\ge\sigma,\quad q_{\mathfrak f_\chi}(1+|\gamma|)^d\le C\}.
$$
Here $\Lambda$ is the primitive completed standard function with all local factors. A repeated isomorphism class coming from a self-twist is counted for each distinct $\chi$.

**Theorem.** For every $\sigma_0>3/4$ and $\epsilon>0$, uniformly for $C\ge 2$ and $\sigma_0\le\sigma\le 1$,
$$
\boxed{\displaystyle
\mathcal N_\pi(\sigma,C)\ll_{K,\pi,\sigma_0,\epsilon}
 C^{(n+\epsilon)(1-\sigma)}.} \tag{1}
$$
The same proof applies to $n=1$ if $\pi$ has infinite order modulo norm powers. For finite order times a norm power the assertion follows directly from [E] and the classical line theorem, with the poles excluded.

In particular, simultaneously for **all** primitive finite-order twists of conductor norm at most $U$ and **all** ordinates of absolute value at most $T$, one can use $C=U(1+T)^d$ in (1). There is no factor counting the twists. For every fixed holomorphic or Maass cuspidal representation on $\mathrm{GL}_2/\mathbb Q$ the untwisted bound is
$$
N_\pi(\sigma,T)\ll_{\pi,\sigma_0,\epsilon}
(1+T)^{(2+\epsilon)(1-\sigma)} .
$$
This gives the density hypothesis in the indicated open range, including a log-free estimate approaching the edge. In a strip of width $A/\log C$ at the right edge the entire hybrid family contributes $O_{\pi,K,\sigma_0,\epsilon}(\exp((n+\epsilon)A))$, for $A$ within the range of (1). A bounded count still permits isolated zeros. The constant is allowed to depend on $\pi$. No estimate in the varying spectral parameters of the base representation is implicit.

**Comparison.** Chen, Debruyne and Vindas [CDV] prove the density hypothesis with an additive $\epsilon$ in the exponent for their holomorphic forms when $\sigma\ge1407/1601$. Cossaboom [C, Theorem 1.1 and (15)] gives slope $5/2$ throughout $7/10\le\sigma\le4/5$ and $2/\sigma$ above $4/5$ for fixed cuspidal $\mathrm{GL}_2/\mathbb Q$, as part of an estimate on the full strip. For example, at $\sigma=0.78$ the exponent here is $0.44+o(1)$ in place of $0.55+o(1)$, even after summing over the characters and heights in the single budget $C$. Our range does not include $\sigma=3/4$. Lemke Oliver and Thorner [LOT, Corollary 1.4] give log-free averaged estimates over $\mathbb Q$ with an absolute constant times the fourth power of the degree in the exponent. The universal family in Humphries and Thorner [HT, Theorem 1.1] varies the base representation, a different uniformity.

For $K=\mathbb Q(\sqrt{-3})$ and $n=2$, (1) beats the required density slope $c<6$ isolated in [S, §5.3], even with all finite-order characters. In the sextic row count, for $\sigma$ a little above $3/4$ one uses (1), and below that threshold the trivial count of the rows, $O(U)$, suffices for the numerical comparison. This settles the density input alone. The separate mean square in [S, Problem 5.1] and the local calculation needed there are outside the theorem.

Liu [L, Lemma 4.3] proves $C^{1-\sigma+\epsilon}$ in degree one for fixed $\sigma>3/4$. The fixed-distance argument below adapts that detection method. Its subpower loss would be fatal in the strip of width $1/\log C$. The main new step is a second detector in which a Fourier variable of a smoothed inverse determines the **positive multiplicative weight in the Gram matrix**. The same local difference controls a hook Schur polynomial sum in the norm and produces a ratio of finite-order functions in the correlation. The residue of this ratio compensates exactly for the logarithmic length of the detector.

## 2. Analytic preliminaries

Put $L=\log C$ and take $C$ large. All constants may depend on the fixed data. Let $S$ be the fixed finite set of finite primes ramified for $\pi$. Extend $\chi$ on ideals by zero at its own ramified primes. On ideals prime to $S$, write $\lambda,\mu$ for the coefficients of $L^S(s,\pi)$ and its reciprocal, respectively. Thus, for $\Re s>1$,
$$
 F_\chi(s)=L^S(s,\pi\otimes\chi)=\sum_{(a,S)=1}\lambda(a)\chi(a)q_a^{-s},\qquad
 1/F_\chi(s)=\sum_{(a,S)=1}\mu(a)\chi(a)q_a^{-s}. \tag{2}
$$
Indeed an unramified standard parameter twisted by a ramified character has zero inertia invariants. The deleted reciprocal local polynomials, denoted together by $P_{\chi,S}(s)$, satisfy $F_\chi(s)=P_{\chi,S}(s)L(s,\pi\otimes\chi)$. The polynomials are bounded on each fixed vertical strip uniformly in the twist. Their reciprocals are uniformly bounded on $\Re s\ge 1/2$. These statements use the fixed set $S$ and the uniform bound $|\alpha_j(\mathfrak p)|\le q_{\mathfrak p}^{\vartheta_n}$ for some $\vartheta_n<1/2$ [HT, (3.2)–(3.3)]. The archimedean parameters range over a fixed finite set and have real parts at least $-\vartheta_n$. Thus at $\Re s>3/4$ the zeros under consideration coincide with those of (2).

We recall precisely the standard analytic facts used here, following [HT, §§3.1–3.3]. One can shift a fixed unitary norm twist throughout these facts. Each $F_\chi$ is entire for our choice of $\pi$. Their primitive completions are entire of order one with the usual contragredient functional equation. The analytic conductor at $\gamma$ is
$$
 \mathcal C(\pi\otimes\chi,\gamma)
 \ll_{\pi,K} \big(q_{\mathfrak f_\chi}(1+|\gamma|)^d\big)^n
 \ll C^n \tag{3}
$$
by the conductor inequality [HT, (3.10)] with the second representation of degree one. Write
$$
 F_\chi(s)=R_\chi(s)F^\vee_{\bar\chi}(1-s),\qquad
 F^\vee_{\bar\chi}(s)=L^S(s,\tilde\pi\otimes\bar\chi).
$$
On any fixed closed real interval of $u<1/2$ the ratio $R_\chi(u+i\gamma+iv)$ is holomorphic in that strip and
$$
 |R_\chi(u+i\gamma+iv)|\ll C^{n(1/2-u)}(1+|v|)^{B}. \tag{4}
$$
In fact the archimedean numerator has arguments with positive real parts, the inverse gamma functions are entire, and the finite correction is $P_{\chi,S}(s)/P^\vee_{\bar\chi,S}(1-s)$. Stirling's formula and (3) give (4). The growth needed for shifts of $F_\chi$ between the lines of absolute convergence and (4) follows by the strip principle from the functional equation and finite order.

Use $A(a)=\lambda_{\pi\times\tilde\pi}(a)$ away from $S$. At $\mathfrak p\notin S$, with Satake multiset $\alpha$ and $k\ge1$, the Cauchy identity gives
$$
 A(\mathfrak p^k)=\sum_{\nu\vdash k}|s_\nu(\alpha)|^2,\qquad
 \lambda(\mathfrak p^k)=h_k(\alpha),\qquad
 \mu(\mathfrak p^k)=(-1)^k e_k(\alpha).
$$
Here $s_\nu,h_k,e_k$ are Schur, complete homogeneous and elementary symmetric polynomials. In particular $|\lambda(a)|^2,|\mu(a)|^2\le A(a)$. Write $D(s)=L^S(s,\pi\times\tilde\pi)$. Its Euler logarithm has nonnegative coefficients (squared absolute power sums divided by $k$), and $D$ has a simple pole at 1. The local deletions have no zero there by the local parameter estimates for pairs. Hence for any $\nu>0$
$$
 \sum_{q_a\le H,(a,S)=1}(|\lambda(a)|^2+|\mu(a)|^2)\ll_\nu H^{1+\nu},\qquad
 \sum_{q_a\le H,(a,S)=1}(|\lambda(a)|+|\mu(a)|)\ll_\nu H^{1+\nu}. \tag{5}
$$
This also proves absolute convergence of (2) on its asserted half-plane.

**Local counts.** Put $\Delta=1-\sigma$ and $K_0=\Delta L$. For a fixed $\chi$ each interval of length $1/L$ contains at most $O(1+K_0)$ ordinates counted in (1), including repeats. To see this put $r=\Delta+1/L$, and evaluate the real part of the logarithmic derivative of the primitive completion at $s=1+r+it$ with $t$ the midpoint. Hadamard factorization and unitary reflection give
$$
 \sum_\rho \frac{1+r-\beta}{|s-\rho|^2}
 =\Re\frac{\Lambda'}{\Lambda}(s,\pi\otimes\chi)
 \ll L+1/r.
$$
Indeed the real constant in the symmetrized logarithmic derivative vanishes by evaluation at a nonzero point of the critical line, pairing $\rho$ with $1-\bar\rho$. The real parts of the resolvent terms converge absolutely. The conductor and gamma terms cost $O(L)$ by (3). For the finite logarithmic derivative outside $S$, Cauchy–Schwarz gives the bound
$$
 \left(-\frac{D'}{D}(1+r)\right)^{1/2}
 \left(-\frac{\zeta_K'}{\zeta_K}(1+r)\right)^{1/2}\ll 1/r
$$
by the prime-power formula, and $S$ costs $O(1)$. All summands in the zero sum are nonnegative and each specified zero contributes $\gg 1/r$. This proves the count. Consequently in any shifted interval of length $1/L$ the same bound holds, with no loss for multiplicity.

**Finite-order input.** Let $\psi$ be a product $\chi_j\bar\chi_k$ with zeros retained at the union of the ramified primes and at $S$. Let $Z(s,\psi)$ be the corresponding incomplete degree-one $L$-function. For each fixed $a>1/2$ and $\nu>0$, on $\Re s\ge a$ both this function and its reciprocal are
$$
 \ll_{a,\nu} (C(3+|\Im s|))^\nu \tag{6}
$$
after removing a principal pole by multiplying the function by $(s-1)/(s+1)$ and taking the reciprocal of that regularized function. Indeed the primitive finite-order quotient has conductor norm $\le C^2$. Theorem [E, Corollary 1.2] and classical nonvanishing on the line one give a holomorphic logarithm of the regularized primitive function on $\Re s>1/2$. For $1/2<a<3/2$, on discs about $2+it$ of radius strictly below $3/2$, its real part is bounded above by $O(\log(C(3+|t|)))$ by the polynomial strip bound. Normalize at the center by the absolutely convergent Euler logarithm and the pole correction. Borel–Carathéodory on a smaller disc and three circles from radius $1/2$ to a radius strictly between $2-a$ and $3/2$ give a bound $O((\log(C(3+|t|)))^\theta)$, $\theta<1$, on the desired part of the strip. To the right of $3/2$ use absolute convergence. The deleted factors and their inverses cost $C^{o(1)}$ since their primes have product norm $O_S(C^2)$ and each logarithm is $O_a(q_{\mathfrak p}^{-a})$. Only $\chi_j=\chi_k$ gives a principal quotient, by uniqueness of the primitive character.


## 3. A weight for the logarithmic scale

For $t\in\mathbb R$ define $h=(1+|t|)/L$ and the positive multiplicative function
$$
 w_h(a)=\prod_{\mathfrak p\mid a}(1-q_{\mathfrak p}^{-h}),\qquad w_h(1)=1 .
$$
Two estimates will use **the same** $h$.

**Lemma 1 (coefficient norm).** Let
$$
 B_t(a)=\sum_{bc=a}\mu(b)q_b^{it/L}\lambda(c),\qquad (a,S)=1.
$$
For fixed $b_0>0$,
$$
 \sum_{q_a\le C^{b_0},(a,S)=1}\frac{|B_t(a)|^2}{q_a w_h(a)}
 \ll (1+|t|)^{B_0} . \tag{7}
$$
The constants including $B_0$ are independent of $C,t$.

*Proof.* Set $z=q_{\mathfrak p}^{it/L}$. For $k\ge 1$ the local convolution is exactly
$$
 B_t(\mathfrak p^k)=(1-z)
 \sum_{j=0}^{\min(k-1,n-1)}(-z)^j s_{(k-j,1^j)}(\alpha).
 \tag{8}
$$
Indeed the two hooks in $e_jh_{k-j}$ for $0<j<k$ are $(k-j,1^j)$ and $(k-j+1,1^{j-1})$ by Pieri, with zero for excessive length. The two endpoints have only one term. Collecting powers of $-z$ proves (8). Since $|1-z|\le\min(2,h\log q_{\mathfrak p})\le4w_h(\mathfrak p)$, Cauchy gives
$$
 \frac{|B_t(\mathfrak p^k)|^2}{w_h(\mathfrak p^k)}
 \le16n\,w_h(\mathfrak p) A(\mathfrak p^k).
$$
Put $s_0=1+1/L$. Rankin's trick and the Euler product bound (7)'s left side by
$$
 \exp\left(b_0+16n\sum_{\mathfrak p\notin S}\sum_{k\ge1}
 \frac{(1-q_{\mathfrak p}^{-kh}) A(\mathfrak p^k)}{q_{\mathfrak p}^{ks_0}}\right).
$$
The sum is $\sum_{\mathfrak p}(D_{\mathfrak p}(s_0)-D_{\mathfrak p}(s_0+h))$ outside $S$. Each local value is between $1$ and a common constant by $\vartheta_n<1/2$. Thus the sum is at most a constant times $\log D(s_0)-\log D(s_0+h)\ll 1+\log(1+|t|)$ by the simple pole and $D(s)\ge1$ for real $s>1$. This proves (7). In particular the estimate requires no prime-power form of Hypothesis H. $\square$

**Lemma 2 (logarithmic Gram bound).** Fix $0<a_0<b_0$ and a smooth function $W$ supported in $[a_0,b_0]$. Take a sublist of $J$ zeros from (1), respecting multiplicities. For each entry form the row
$$
 v_j(a)=\sqrt{\frac{w_h(a)}{q_a}}\,
 \chi_j(a)q_a^{-i\gamma_j} W(\log q_a/L)
 \frac{q_a^{1-\beta_j}}{C^{b_0\Delta}},\qquad (a,S)=1 .
$$
The Gram matrix of the rows has operator norm
$$
 \ll (1+K_0)^B\left(1+|t|+J C^{-a_0/8}\right). \tag{9}
$$

*Proof.* For a pair put $\tau=\gamma_j-\gamma_k$ and
$$
 f(v)=|W(v)|^2 \exp\big(L((2-\beta_j-\beta_k)v-2b_0\Delta)\big).
$$
The exponential is at most one on the support. Every fixed derivative of order $m$ costs $O_m((1+K_0)^m)$. For $\Re s>1$ one has the exact identity
$$
 \sum_{(a,S)=1} w_h(a)\psi(a)q_a^{-s}
 =\frac{Z(s,\psi)}{Z(s+h,\psi)} .
 \tag{10}
$$
Here $\psi=\chi_j\bar\chi_k$ with the same omissions as in (6). This follows by summing a geometric series at each prime. In particular, if the quotient is principal the residue at $s=1$ is at most
$$
 \frac{\operatorname{Res}_{s=1}\zeta_K(s)}{\zeta_K(1+h)}
 \prod_{\mathfrak p\ \mathrm{omitted}}\frac{1-q_{\mathfrak p}^{-1}}
 {1-q_{\mathfrak p}^{-1-h}}
 \ll \min(1,h).
$$
For $\mathcal M f(z)=L\int f(v)e^{zLv}\,dv$, Mellin inversion expresses the row product as the integral of
$$
 \mathcal M f(z)\frac{Z(1+i\tau+z,\psi)}
 {Z(1+i\tau+z+h,\psi)}
$$
with measure $dz/(2\pi i)$ on $\Re z=1/L$. Move to $\Re z=-1/4$. The pole of a principal denominator gives a removable zero of the ratio. The reciprocal of the denominator is regular there. On the new line (6) gives $O_\nu(C^\nu(3+|\Im z|)^\nu)$ for every $\nu>0$, uniformly in $h$, since $|\tau|\le 2C^{1/d}$. For the pole corrections the numerator stays a fixed horizontal distance from its pole, and the inverse correction for the denominator is bounded on $\Re s\ge3/4$. Integration by parts gives
$$
 |\mathcal M f(-1/4+iv)|\ll_M
 L(1+K_0)^M C^{-a_0/4}(1+|v|)^{-M}.
$$
Thus the integral is $O((1+K_0)^B C^{-a_0/8})$, absorbing $L$ by taking $\nu$ small. The only residue, for equal characters, is bounded by
$$
 \ll_M (1+|t|)(1+K_0)^M(1+L|\tau|)^{-M},
$$
because $L\min(1,h)\le1+|t|$. Its absolute row sum is $O((1+|t|)(1+K_0)^{M+1})$ for $M>1$ by the local counts. The absolute row-sum bound for Hermitian matrices proves (9). $\square$

## 4. The log-free estimate at the edge

It suffices to take $0<\epsilon<1$. Choose
$$
 \eta=\epsilon/8,\quad b_0=n/2+\eta,\quad a_0=\eta/32,\quad
 \xi=\eta/(16(n+1)).
$$
Choose a fixed $\Delta_*>0$ with $2b_0\Delta_*<a_0/16$ and $\Delta_*<1/8$. For now take $\Delta\le\Delta_*$. Let $P$ be smooth of compact support, one on $[0,2a_0]$ and zero on $[3a_0,\infty)$. Choose a smooth function $V$ equal to one on $(-\infty,b_0-a_0]$ and zero on $[b_0,\infty)$. Define
$$
 M_\chi(s)=\sum_{(b,S)=1}\mu(b)\chi(b)q_b^{-s}P(\log q_b/L),\qquad
 b_C(a)=\sum_{bc=a}\mu(b)\lambda(c)P(\log q_b/L).
$$
The coefficient $b_C(1)$ is one and $b_C(a)=0$ for $1<q_a\le C^{2a_0}$ by (2).

At each zero $\rho$ in our count,
$$
 \sum_{(a,S)=1} b_C(a)\chi(a)q_a^{-\rho}V(\log q_a/L)=o(1) . \tag{11}
$$
To verify this let $V_C(y)=V(\log y/L)$. Its Mellin transform for $\Re z>0$ continues as
$$
 \widehat V_C(z)=-\frac1z\int V'(v)e^{zLv}\,dv .
$$
Move the integral of $F_\chi(\rho+z)M_\chi(\rho+z)\widehat V_C(z)$ from $\Re z=2$ to $\Re z=-\beta-\xi$. The zero kills the only potential pole. On the final line the transform is
$\ll_M C^{-(\beta+\xi)(b_0-a_0)}(1+|\Im z|)^{-M}$ by integrations by parts, and (5) gives $|M_\chi(-\xi+iv)|\ll C^{3a_0(1+2\xi)}$. By (4) the total exponent is at most
$$
 n(1/2+\xi)+3a_0(1+2\xi)-(\beta+\xi)(b_0-a_0)
 \le -\eta+4a_0+b_0\Delta_*+(n+6a_0)\xi<-\eta/2 .
$$
All shifts here are for fixed $C$ with arbitrary transform decay. This proves (11) uniformly.

Take $W$ in Lemma 2 equal to $V$ for $v\ge2a_0$, cutting off smoothly below $2a_0$. By (11) and the vanishing of the small coefficients,
$$
 \left|\sum_{(a,S)=1}b_C(a)\chi_j(a) q_a^{-\rho_j} W(\log q_a/L)\right|\ge1/2 .
$$
Fourier inversion in $P$ writes $b_C=\int_{\mathbb R}\widehat P(t)B_t\,dt/(2\pi)$ with $\widehat P(t)=\int P(v)e^{-itv}\,dv$. At fixed $t$ apply Lemma 2 to the column with entries $B_t(a)/\sqrt{w_h(a)q_a}$ cut off at $C^{b_0}$. The norm squared of a matrix equals the norm of its row Gram operator. Minkowski's inequality in the list of zeros, (7) and rapid Fourier decay give
$$
 J\ll C^{2b_0\Delta}(1+K_0)^{B'}(1+J C^{-a_0/8}).
$$
The coefficient of $J$ on the right tends to zero by our choice of $\Delta_*$. Absorb it and use $(1+K_0)^{B'}\ll_{\epsilon,B'}\exp((\epsilon-2\eta)K_0)$. This proves (1) throughout the edge range, with no subdivision of the conductor or the height.


## 5. The remaining range

We supply the fixed-distance argument, including the dual at bad places. For every $\zeta>0$ we show, uniformly for $\sigma_0\le\sigma\le1$,
$$
 \mathcal N_\pi(\sigma,C)\ll_\zeta C^{n(1-\sigma)+\zeta}. \tag{12}
$$
The argument in this section alone would leave an unbounded error factor at the edge.

Choose $0<\kappa<\min(1/100,(\sigma_0-3/4)/10)$ and then $\ell=\kappa/1000$. Set $Y=C^{n/2}$ and $X=C^{1/8}$. Let $V$ now denote a smooth cutoff on the positive reals equal to one through 1 and zero from 2 on. For a zero put
$$
 M=\sum_{a}\mu(a)\chi(a)q_a^{-\rho}V(q_a/X),\qquad
 S_\rho=\sum_b\lambda(b)\chi(b)q_b^{-\rho}V(q_b/Y),
$$
with ideals prime to $S$ understood. We use a fixed smooth dyadic partition of unity on $[1,\infty)$ with scales $D=1,2,4,\ldots$ and annuli $[D/2,2D]$. A function on such an annulus is uniformly smooth if it has uniformly bounded derivatives of each fixed order in $q_a/D$, with support in the common compact annulus.

**Detection.** For each zero there is a sum
$$
 \left|\sum_{a} c(a)\chi(a) q_a^{-i\gamma} W_j(q_a/D)\right|
 \ \ge\ D^{\sigma-\kappa},\quad
 c=\lambda\ \text{or}\ \mu,\quad C^\ell\le D\le Y C^\kappa, \tag{13}
$$
with uniformly smooth weights. The weights are allowed to vary with the zero.

Here are the details ensuring uniformity of this assertion. Suppose all the candidate sums are smaller. In $MS_\rho$, the additional factor $V(2q_a q_b/X)$ gives exactly 1 by inversion, since the two original cutoffs are one wherever the additional factor is nonzero. The remainder has $q_aq_b>X/2$. On dyads of scales $D_1,D_2$, separate $1-V(2q_aq_b/X)$ in the sum of the two log coordinates by a Fourier series on a fixed longer interval with a smooth cutoff. Its coefficients decay faster than every inverse power of $1+|m|$ uniformly in $D_1D_2/X$ since all derivatives at a transition are uniformly bounded. We make the uniformity in the Fourier index explicit. For a fixed smooth compactly supported cutoff equal to one on the relevant log interval, the family of periodic separated kernels has coefficients $a_m$ with $\sup |a_m|\ll_B(1+|m|)^{-B}$ for every $B$. Use a common positive rapidly decreasing sequence $u_m=(\sup |a_m|)^{1/4}+\exp(-\sqrt{1+|m|})$ in each of the two weights. The coefficients $a_m/u_m^2$ are absolutely summable uniformly. Include all these weighted modes and the single-factor dyadic weights in the candidate list. All their derivatives of fixed order are now uniformly bounded.

On $D\ge C^\ell$, after extracting $D^{-\beta}$ and including the bounded annular power in the weight, each normalized factor is $O(D^{-\kappa})$. Shorter factors are $O(C^{2\ell})$ by (5). There is at least one long factor, and if one is short the other has scale $\gg C^{1/8-\ell}$. Thus the total direct remainder is $o(1)$, since $2\ell-\kappa(1/8-\ell)<0$. Also $M\ll C^{2\ell}\log C$. In particular $MS_\rho=1+o(1)$.

On the other hand, Mellin inversion for $S_\rho$ and a shift to $\Re(\rho+z)=-2$ with no residue, followed by the functional equation, give dyadic terms from the series with coefficients $\bar\lambda(b)\bar\chi(b)$. At scale $D$ their form is
$$
 \sum_b\bar\lambda(b)\bar\chi(b)q_b^{i\gamma}
 \varphi(q_b/D) q_b^{\beta-1}
 \frac1{2\pi i}\int_{(-2-\beta)}
 R_\chi(\rho+z)\widehat V(z)(Yq_b)^z\,dz ,
$$
where $\varphi$ is the dyadic weight. In this formula the ratio includes the fixed bad-place correction of (4), so the coefficients are common. For $D\le Y$ move the integral for each $b$ to $\Re(\rho+z)=u=3/8$ and for $D>Y$ use $u=-B$, with fixed $B>0$ as large as needed. There is no pole on the way, since $u<1/2<\beta$. By (4) the factor following $q_b^{i\gamma}$, including every fixed logarithmic derivative in $q_b/D$, is bounded by a constant times
$$
 D^{\beta-1}Y^{1-2u}(YD)^{u-\beta}
 =Y^{1-\beta-u}D^{u-1}. \tag{14}
$$
After dividing by this bound and conjugating, these are the remaining uniformly smooth weights in (13).

For $D>YC^\kappa$ the total is $O(C^{-10})$ by (5) and (14), increasing $B$ in terms of $\kappa,n$. For $D<C^\ell$ each dyad contributes $O(Y^{1-\beta-3/8} C^{2\ell})$. On the intermediate range the supposition on (13) bounds each dyad by
$$
 Y^{\sigma-\beta-\kappa}(D/Y)^{u-1+\sigma-\kappa}
 \le Y^{-\kappa},
$$
using the positive exponent when $D\le Y$ and a negative one otherwise. Hence $MS_\rho=o(1)$, a contradiction. This proves (13).

**Counting.** Group the zeros according to $D$ and the two choices of coefficients only. In a group of size $J$ the Gram matrix for the rows $\chi_j(a)q_a^{-i\gamma_j} W_j(q_a/D)$ has norm
$$
 \ll_\nu D\log C+J D^{1/2} C^\nu
$$
for every fixed $\nu>0$. Indeed, Mellin inversion of $W_j\overline W_k$ and (6) on $\Re s=1/2+\nu'$ with sufficiently small $\nu'>0$ give the second entry bound, since the scales are polynomial in $C$. A principal residue for identical characters is $O_M(D(1+|\gamma_j-\gamma_k|)^{-M})$. For the absolute row sum here one needs the unit-interval count $O(\log C)$, obtained from the same local-count proof with $r=1$. No spacing or character- or weight-dependent partition is needed.

The common coefficient norm squared on the dyad is $\ll_\nu D C^\nu$ by (5). It follows that
$$
 J D^{2\sigma-2\kappa}\ll_\nu D^2 C^\nu \log C+J D^{3/2} C^{2\nu}.
$$
Taking $2\nu<\ell(2\sigma_0-2\kappa-3/2)$ absorbs the second term. Therefore
$$
 J\ll C^\nu\log C\,(YC^\kappa)^{2-2\sigma+2\kappa}.
$$
Sum over the $O_n(\log C)$ groups. Taking $\kappa$ and then $\nu$ sufficiently small proves (12). For $\Delta\ge\Delta_*$ use (12) with $\zeta=\epsilon\Delta_*/2$. Together with §4 this proves (1). Bounded $C$ causes only bounded counts by finiteness of ray class groups and discreteness of the zeros. $\square$

## 6. Scope and references

For the cuspidal theorem, the finite-order result is used in (6). Without that input, the above argument is an implication from finite-order ERH. The unconditional status here rests on the existing proof of that theorem, via Dedekind zeta functions and abelian factorization. No claims about algebraic Weil parameters, elliptic curves, general motives or quasi-RH for $\mathrm{GL}_2$ are used. The numerical and algebraic checks accompanying this text are supplementary. They cannot certify the analytic estimates.

* [E] *The extended Riemann hypothesis for Dedekind zeta functions*, December 2026, Theorem 1.1 and Corollary 1.2. [Public manuscript](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf). The repository also contains the Dedekind theorem in Core, ExtendedRiemannHypothesis, Main.
* [HT] P. Humphries and J. Thorner, [Zeros of Rankin–Selberg $L$-functions in families](https://arxiv.org/abs/2103.05634), §§3.1–3.3, particularly (3.3), (3.10) and (3.14).
* [L] B. Liu, [Prime factors in sextic averages and a zero-free half-plane for unitary Hecke $L$-functions](https://hexagonmath.org/abs/2612.04836v3), §4.2, Lemma 4.3. The zero-free half-plane asserted there is not an input.
* [S] K. Sono, [Criteria for the quasi-Riemann hypothesis for automorphic $L$-functions](https://arxiv.org/abs/2612.41354), §§5.3 and 7.2.
* [C] C. H. Cossaboom, [Zero density estimates for $\mathrm{GL}_2$ automorphic $L$-functions](https://arxiv.org/abs/2609.27715), Theorem 1.1 and (15).
* [CDV] B. Chen, G. Debruyne and J. Vindas, [On the density hypothesis for $L$-functions associated with holomorphic cusp forms](https://doi.org/10.4171/RMI/1481), Rev. Mat. Iberoam. 40 (2024), 2179–2202.
* [LOT] R. J. Lemke Oliver and J. Thorner, [Effective log-free zero density estimates for automorphic $L$-functions and the Sato–Tate conjecture](https://arxiv.org/abs/1505.03122), Theorem 1.3 and Corollary 1.4.

