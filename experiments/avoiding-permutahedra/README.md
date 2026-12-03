# A smaller threshold for real roots of the Ehrhart numerator

**Theorem.** Let $P_d$ be the convex hull of the permutations of $1,\ldots,d$ avoiding both 132 and 213. For every integer $d\ge 2^{32}$, every zero of its Ehrhart $h^*$-polynomial is real and negative.

The parameter $d$ counts entries of the permutations. The polytope has dimension $d-1$. De Castro proved the assertion for $3\le d\le1000$ and $d\ge2^{62}$. The theorem below lowers the latter cutoff by a factor of $2^{30}$. The interval from 1001 to $2^{32}-1$ is outside the combined results. The proof uses the signed coefficient identity in that paper. We change the coupling of the Bernoulli sums in that identity and use the logarithmic derivative of the absolute majorant to bound its large coefficients. [De Castro, v2, Section 6 (Corollary 16) and Sections 8–9](https://arxiv.org/html/2609.06096v2)

## Inputs from the coefficient identity

Write $a_{d,j}$ for de Castro's refined Eulerian coordinates. Proposition 20 gives positivity of the lower-index weighted tails for $d\ge4096$. For each larger tail index $r>\lfloor d/4\rfloor$, $r\le d-2$, the tail is a sum of $a_{d,d-1-m}$ for $1\le m\le d-1-r$ with strictly positive weights. The endpoint coordinates satisfy $a_{d,0}=1$ and $a_{d,d-1}>0$ for $d\ge3$, as established immediately before Corollary 16. Since $d\ge4$, these endpoint inequalities and positivity of all the tails imply the asserted root property by Corollary 16. Fix
$$
  1\le m\le d-2-\lfloor d/4\rfloor,\qquad d\ge D=2^{32}.
$$
We prove $a_{d,d-1-m}>0$. Define the kernel and its divisor corrections by
$$
 \mathfrak P_n(z)=\frac{\prod_{q=1}^{n-1}(2n-q+qz)}{n^2(n-1)!},\quad
 J_n(z)=\sum_{h\mid n}\frac{\varphi(h)}{h^2}(z-1)^{n-n/h}\mathfrak P_{n/h}(z),\quad
 \sum_{s\ge0} H_s(z)u^s=\exp\left((z-1)\sum_{n\ge1}J_n(z)u^n\right).
$$
The marked identity (29) reads
$$
 a_{d,d-1-m}=[z^m]\sum_{s=0}^{d-1}\frac{d-s}{d} J_{d-s}(z)H_s(z).
$$
Let $X_n$ be a sum of independent Bernoulli variables with parameters $p_{n,q}=f(q/n)$, $1\le q<n$, where $f(t)=xt/(2+(x-1)t)$. Denote its mean and variance by $\mu_n,V_n$. Use the unique $x>0$ such that $\mu_d=m$. The mean estimate at the start of the proof of Proposition 24 gives $x<15$ for this index range whenever $d>1000$. Put $p_*=f(1)=x/(1+x)$, $R=\exp(-1-\int_0^1\log(2+(x-1)t)\,dt)$ and $\kappa=[z^m]\mathfrak P_d>0$. Multiplication of the Bernoulli generating functions gives
$$
 [z^j]\mathfrak P_n(z)x^j=\mathfrak P_n(x)\Pr(X_n=j).
$$
For $\|F\|_x=\sum_k |[z^k]F|x^k$ write $h_{s,k}=R^s x^k[z^k]H_s$ and $\widehat h_s=\sum_k|h_{s,k}|$. Lemmas 21 and 22 give
$$
 \mathfrak P_n(x)R^n=\frac{e^{\delta_n}n^{-5/2}}{\sqrt{4\pi(1+x)}},\quad -1/n<\delta_n<0\quad(n\ge2),\qquad
 R^n\|J_n-\mathfrak P_n\|_x\le (4/5)^{n/2},
$$
$$
 \sum_s\widehat h_s<16,\quad \sum_s s\widehat h_s<176,\quad
 \sum_{s,k}k|h_{s,k}|\le176p_*,\quad
 \sum_n nR^n\|J_n\|_x<11/(1+x),\quad H^\star=\sum_{s,k}h_{s,k}>2/3.
$$
We will bound the distance of the normalized marked identity from $H^\star$. All estimates imported here are uniform for $0<x<15$. [De Castro, Sections 8–9](https://arxiv.org/html/2609.06096v2#S9)

## Comparing the Bernoulli sums

For $n\ge 17$ we have $V_n\ge np_*/34$. In fact there are $\lfloor n/2\rfloor$ indices with $q\ge n/2$. For them $a=2n/q-1\in[1,3]$ and
$$
 \frac{p_{n,q}(1-p_{n,q})}{p_*}=\frac{a(1+x)}{(a+x)^2}\ge\frac1{16}.
$$
As a function of $a$ the minimum is at an endpoint, since its derivative has the sign of $x-a$. At $a=1$ the inequality uses $x\le15$. At $a=3$ it uses $48(1+x)-(3+x)^2=39+x(42-x)>0$. Thus $V_n\ge (n-1)p_*/32\ge np_*/34$ for $n\ge17$. Also $V_n\le \mu_n\le(n-1)p_*$.

We use three bounds on an integer-valued Bernoulli sum $Y$ of variance $V$. Its adjacent masses differ by at most $2/(1+V)$ by the Fourier bound in the proof of Lemma 23. Its maximum mass is at most $2/\sqrt{1+V}$: for $V>0$, Fourier inversion and $|\mathbb E e^{itY}|\le\exp(-2Vt^2/\pi^2)$ on $[-\pi,\pi]$ give an upper bound of $\sqrt{\pi/(8V)}$ by Gaussian integration. Take the minimum with $1$, which also covers $V=0$.

Conversely, any integer-valued law of variance $V$ and maximum mass $M$ satisfies $M\ge(12V+1)^{-1/2}$. Adding an independent uniform variable on $[-1/2,1/2]$ gives a density bounded by $M$ and variance $V+1/12$. For this new variable, an interval of radius $t$ about the mean has mass at most $2Mt$. Integrating the complementary bound against $2t\,dt$ from 0 to $1/(2M)$ gives $V+1/12\ge1/(12M^2)$. Darroch's theorem makes the integer mean $m$ a mode of $X_d$, so $Q=\Pr(X_d=m)\ge1/(4\sqrt{1+V_d})$. [Darroch, Theorem 4](https://doi.org/10.1214/aoms/1177703287)

Put $n=d-s$. Delete the first $s$ parameters of $X_d$ and pair $p_{d,q+s}$ with $p_{n,q}$ for $1\le q<n$. Each change decreases a parameter because $f$ is increasing and $q/n\le(q+s)/d$. Writing a deletion as replacement by zero, the sum $L$ of all absolute changes is exactly $\mu_d-\mu_n$. Pairing at the other end gives $p_{n,q}\ge p_{d,q}$, whence $L\le\sum_{q=n}^{d-1}p_{d,q}\le sp_*$. These two comparisons are used for different purposes.

Suppose $s\le d/256$. Then $L\le (34/256)V_d<V_d/4$. The function $p(1-p)$ is 1-Lipschitz on $[0,1]$. Thus after any subset of replacements, omitting the single parameter being changed leaves variance $V'\ge V_d-L-1/4$. In particular $1+V'\ge3(1+V_d)/4$. This bound also holds for the final law without an omission. A replacement changes one point mass by its parameter difference times an adjacent mass difference of the law with that summand omitted. Telescope over the replacements and then over $k$ adjacent shifts of the final law (with zero masses outside its support). For $k\ge0$ this proves
$$
 \chi_{s,k}=\frac{\Pr(X_{d-s}=m-k)}{Q},\qquad
 |\chi_{s,k}-1|\le \frac{32}{3}\frac{sp_*+k}{\sqrt{1+V_d}}.                 \tag{1}
$$

## Coefficients of the absolute majorant

Let $b_j$ be the coefficient of $u^j$ after replacing $z-1$ by $1+z$ in both explicit factors in $(z-1)\sum J_n(z)u^n$, then substituting $z=x$ and $u\mapsto Ru$. Equivalently,
$$
 b_j=(1+x)R^j\sum_{h\mid j}\frac{\varphi(h)}{h^2}(1+x)^{j-j/h}\mathfrak P_{j/h}(x).
$$
Write $e_s=[u^s]\exp(\sum_{j\ge1}b_j u^j)$. Thus $\widehat h_s\le e_s$ and $(1+x)R^j\|J_j\|_x\le b_j$. The proof of Lemma 22 gives $\sum_s e_s<16$, $\sum_j jb_j<11$, $e_s\le2^{16}s^{-5/2}$ for $s\ge1$, and
$$
 j^{5/2}b_j\le 6/5+(18/5) j^{3/2}(4/5)^{j/2}.
$$
For $j\ge1024$ this is at most $5/4$. The square of the decaying term $j^{3/2}(4/5)^{j/2}$ has successive ratio at most $(1025/1024)^3(4/5)<1$ and its value at 1024 is less than $1/72^2$.

Formal differentiation gives $s e_s=\sum_{j=1}^s j b_j e_{s-j}$. For $s\ge 2^{31}$, split at $j=15s/16$. In the upper range, $jb_j\le(5/4)(16/15)^{3/2}s^{-3/2}$, and the sum of all $e_{s-j}$ is less than 16. In the lower range use $e_{s-j}\le2^{16}16^{5/2}s^{-5/2}$ and $\sum jb_j<11$. Consequently
$$
 e_s\le \left(20(16/15)^{3/2}+11\cdot 2^{16}16^{5/2}/s\right)s^{-5/2}
 <24s^{-5/2}.                                                        \tag{2}
$$

## Error in the marked identity

For $s\le d/2$ define $\omega=(1-s/d)\mathfrak P_{d-s}(x)R^{d-s}/(\mathfrak P_d(x)R^d)$. The normalized primitive summand is $\omega\sum_k h_{s,k}\chi_{s,k}$. Equation (43) in de Castro’s paper, equivalently the ratio of the two kernel estimates above, gives $\omega<4$ and $|\omega-1|<32(s+1)/d$. For $s\le d/256$ we also have
$$
 \omega=(d/(d-s))^{3/2}\exp(\delta_{d-s}-\delta_d)
 \le(256/255)^{3/2}d/(d-1)<9/8
$$
using $e^t\le(1-t)^{-1}$ at $t=1/d$.

* **Short shifts, $s\le d/256$.** In $|\omega\chi-1|\le |\omega-1|+\omega|\chi-1|$, sum the former term with weights $|h_{s,k}|$. It costs $32(176+16)/d=6144/d$. For the latter term, (1) and the moment bounds give $(9/8)(32/3)352p_*/\sqrt{1+V_d}$. Since $p_*/\sqrt{1+V_d}\le\sqrt{34/d}<6/\sqrt d$, the cost is at most $25344/\sqrt d$.
* **Middle shifts, $d/256<s\le d/2$.** Here $V_{d-s}\ge dp_*/68$ and $V_d\le dp_*$. The point-mass upper bound divided by $Q$ gives $\chi\le 8\sqrt{68}<72$. Hence $|\omega\chi-1|\le289$. The total weight is at most $256\cdot176/d$, giving cost $289\cdot256\cdot176/d$.
* **Full terms, $d/2<s<d$.** We have $(\mathfrak P_d(x)R^d)^{-1}<4\sqrt{1+x}\,d^{5/2}$ by $\pi<22/7$, $e^{1/d}\le d/(d-1)$, and $Q^{-1}\le4\sqrt d$ since $V_d\le d-1$. Taking the coefficient norm, using (2), and retaining the factor $n/d$, the sum of the magnitudes of these normalized terms is at most
$$
 \frac{16\cdot24\sqrt{1+x}}{\sqrt d}
 \sum_{1\le n<d/2} \left(\frac d{d-n}\right)^{5/2} nR^n\|J_n\|_x.                 \tag{3}
$$
For $n\le d/4$ the power is at most $(4/3)^{5/2}<21/10$. For $n>d/4$ it is below $6$ and $n(1+x)R^n\|J_n\|_x\le(5/4)n^{-3/2}$. Integration from $\lfloor d/4\rfloor\ge d/5$ shows that this latter sequence sums to at most $(5/2)\sqrt{5/d}<6/\sqrt d$. Using the full first moment for $n\le d/4$ and $(1+x)^{-1/2}\le1$ gives a bound on (3) of $384((21/10)11+36/\sqrt d)/\sqrt d$.
* **Remaining terms.** The omitted tail $\sum_{s>d/2,k} h_{s,k}$ in $H^\star$ costs at most $2^{18}d^{-3/2}$ by integrating the bound $2^{16}s^{-5/2}$. For $s\le d/2$, the $J_{d-s}-\mathfrak P_{d-s}$ terms cost at most $2^{12}d^3e^{-d/20}$. Indeed the reciprocal normalized kernel and mode give at most $16\sqrt{1+x}\,d^3\le64d^3$, and $\sum\widehat h_s<16$. The divisor bound contributes $(4/5)^{d/4}<e^{-d/20}$, using $\log(5/4)>1/5$.

These terms exhaust both sides of the comparison. Summing and rounding upward gives
$$
 \left|a_{d,d-1-m}/\kappa-H^\star\right|
 < \frac{35000}{\sqrt d}+\frac{14000000}{d}+\frac{2^{18}}{d^{3/2}}+2^{12}d^3e^{-d/20}.
$$
All four terms decrease for $d\ge D$. At $D$, the last is less than $1/64$ since $e>2$ and $D/20>114$. The other three sum to less than $0.538$ by exact arithmetic. Their total is below $2/3$. This proves strict positivity for every required reverse coefficient, and hence the theorem.

## Reproduction and search scope

Run `python3 verify.py` in this directory. It checks the new rational constant inequalities at $D=2^{32}$ and exercises the Bernoulli comparisons on small exact distributions. It takes the cited bounds of de Castro and the elementary estimates $\pi<22/7$, $e>2$, and $\log(5/4)>1/5$ as inputs. The proof supplies the uniform quantifiers and identities. The script does not compute roots at dimension $2^{32}$.

The accompanying prior-work report records the repository-wide venue search by title phrase and arXiv identifier. The arXiv and OpenAlex results in the report include the original article. Direct searches by title and pattern, and inspection of the author's supplement, identified the finite certificate and the eventual bound in v2. A different research project mentions the folder `decastro-2609.06096-conj1` in the novelty check for an unrelated Castro-Silva paper. The mention identifies them as separate papers and states no result about these permutahedra. The named target folder is absent from the complete public tree at commit `206038907d`. No earlier proof of the range above was located in the searches. [Original article](https://arxiv.org/abs/2609.06096v2) · [Author's computational supplement](https://github.com/tashimir/ehrhart-132-213-polytopes) · [Indexed target mention](https://github.com/kolinhuang0427/open-math-results/blob/206038907d0e7a6c2652c219252f6df44bc34de4/targets/castrosilva-2611.22621-ew-fpc/TARGET.md)

Claude Opus 5.5 independently rederived the probability and coefficient estimates, checked the reduction against the source, and ran the rational verifier. Its final verdict on the revised proof and verifier was **ACCEPT**. The verifier reported 898 point-mass comparisons and 48 strict counterexamples to monotonicity with the opposite alignment.
