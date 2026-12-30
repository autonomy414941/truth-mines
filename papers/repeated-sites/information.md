# From local packets to a lower bound

[Statements](README.md) · [Fixed network list and cost](aggregation.md)

We use (4) and (5), $b$ even, $16\le b\le d/64$, $h\le d/2$. All logarithms except $\ln$ are in bits. In the presence of an additive test use $D$ for the information deficit of the **masked** nonempty support. Set
$$
 W=\sqrt{4\pi\ln(64b+1)},\qquad
 W_*=\min\{W,\sqrt{4\pi\ln(2+2d/b)/b}\}.
$$
The normalized cost $F$ of the test of range $P$ is at most $W_*\log_q P$. Without a test take $F=0$. Indeed every supplier lies in the convex hull of the origin and the unit vectors, with norm at most $1/\sqrt b$. There are at most $2+2d/b$ sites on the common test. Both bounds follow by the exponential moment estimate on the maximum of finitely many normal variables. Independence is unnecessary. The output width is at most $W$.

## 1. A finite comparison

**Proposition.** With $a=\log_q s\le\sqrt b/64$, in all three models we have
$$
 \frac{d}{8b}\le
 \frac{3h}{\sqrt b}+\frac{d(2+\ell_b)}w+\frac{W H}w+2D+F .         \tag{6}
$$
The optional test in this proposition applies to models 1 and 2.

**Transfer.** Fix an assignment of the repeated sites to the positions, to be selected below. By ZR Lemma 2.3 for every $N$ there is an array over a prime field whose support $S_N$ is a subset of $S^N$ of cardinality at least $|S|^N/2$, where $S$ is the actual support used for $D$. We work with the price system of ZR Theorem 2.1. Normalize by $Nw$. ZR Proposition 2.4 bounds the price from above by (5) plus
$$
 F+W H/w+o_N(1).
$$
The possibly large polynomial factor from the transfer disappears because we take $N\to\infty$ at fixed circuit and network parameters. No regularity or factorization of the vertex tables across repeated copies is assumed.

**Entropy after transfer.** Let $X$ be uniform on $S$ and $Z$ uniform on $S_N$, with copies grouped by output position. For every subset $A$ of positions,
$$
 H(Z_A)=N H(X_A)+o(N).                                           \tag{7}
$$
Indeed write $p$ for the law of $X_A$ and $\nu$ for that of $Z_A$. We have $\nu\le2 p^{\otimes N}$. The cross entropy $\mathbb E_\nu[-\log p^{\otimes N}]$ differs from $N H(p)$ by at most $2\sqrt{N\operatorname{Var}_p(-\log p)}$ by domination and Cauchy–Schwarz. The relative entropy subtracted from this cross entropy is between zero and one bit. The variance is finite and there are only finitely many $A$. This proves (7) uniformly, even if $S_N$ and the prime depend on the chosen colouring.

**Choice of sites.** List $\lfloor d/J\rfloor$ full rounds of the $J=64b$ coordinate vectors and one partial round of distinct vectors if necessary. Its size is even. Use a uniform random assignment of the $d$ positions to this list. For standard normal $G$ let $z_i$ be the heights in decreasing order, with ties broken by a fixed order of the list slots. Write
$$
 T=\sqrt{2\pi}\,\mathbb E\sum_{i=1}^r z_i .
$$
The sum of the first $r$ is at least the sum of the top halves chosen within the individual rounds. Heights within each round are independent standard normals. By ZR Lemma A.1,
$$
 d\ge T\ge d-\frac{\pi}{4}\left\lceil\frac d{64b}\right\rceil
       \ge d-\frac d{32b}.                                       \tag{8}
$$
The upper bound follows by summing positive parts. There is no independence across rounds.

**Lower price.** For a fixed assignment the support entropy lower bound of ZR Theorem 5.1 is the expected ordered sum of the entropies of successive positions conditional on earlier ones, weighted by their heights and multiplied by $\sqrt{2\pi}$. Formula (7) allows us to use $X$ for the limiting normalized bound, dividing the ordered sum by $w$. The change is $o_N(1)$ since the expected absolute heights are finite at fixed $d$. Ties have identical weights and the chain rule makes their internal order irrelevant.

Average this limiting lower bound over assignments. The induced order of positions, with the tie convention above, is uniform independent of the ordered heights. Let $a_i$ be the expected conditional entropy increment in that uniform order. This sequence is nonincreasing. Dropping the immediate predecessor from the conditioning and exchanging adjacent positions proves the inequality. By the rearrangement inequality for similarly ordered lists on each half, the lower bound averaged over assignments is at least
$$
 \frac{T}{rw}
 \left(\sum_{i\le r}a_i-\sum_{i>r}a_i\right)
 =\frac{T}{rw}\mathbb E_A I(X_A;X_{A^c})
 =T(1-D/r).
$$
Here the sum of the expected bottom heights is the negative of the top sum. The **halves** lemma proves the finite submodularity comparison. Thus one fixed assignment, chosen using $S$ before transfer, gives a limiting price lower bound at least $d-d/(32b)-2D$. Adaptive choice of the transferred support cannot invalidate this step.

Comparing with the upper bound, the gate cost is at most $d/(16b)$ by hypothesis. The remaining saving is at least $(1/4-1/32-1/16)d/b\ge d/(8b)$. This proves (6).

## 2. Proof of Theorem A

Choose $b=2\lfloor cB/2\rfloor$ for a sufficiently small fixed $c>0$. Eventually it is at least 16 and at most $d/64$. We have
$$
 \frac{h\sqrt b}{d}\le\sqrt c,\qquad
 \frac{bD}{d}\le c,\qquad
 \frac{bL_b}{w}\le c\big(1+\log(2/c)\big).                        \tag{9}
$$
For the last inequality, $b\ge cB/2$ and $\ell_b\le\ell_B+\log(2/c)$, whether the minimum for $\ell_B$ was attained at $64B$ or at the other argument. Also $W=O(\sqrt{\log(1+b)})$ and $W/\sqrt b=O(1)$. In particular whenever $h=O(d/\sqrt b)$,
$$
 W H=O(d L_b).
$$
Divide (6) by $d/b$. With $F=0$, (9) makes the right side strictly smaller than $1/8$ for small enough $c$. So $a>\sqrt b/64$ and Theorem A follows.

## 3. Screening additive codes

Let $C$ be as in Theorem B with prime characteristic $p$ for its alphabet. In the additive quotient by $C$ take $\lceil\log_p(d^2R)\rceil$ independent uniform linear forms to $\mathbb F_p$. Retain words giving all zeros. By the [screening argument](../sparse-table-screening/README.md), every hit is retained and at most $M/d^2$ errors survive for some choice. Indeed each nonzero coset survives with probability $1/P$ for the range $P\le p\,d^2 R$. Each form is a sum of individual letter functions. The local realization in [Section 5](aggregation.md#5-imposing-a-common-test) applies. Thus
$$
 D\le \theta+1/d+\log_q(1+d^{-2}),\qquad
 F\le W_*(3+\log_q R).                                            \tag{10}
$$
The bound on $D$ follows by conditioning on membership as in the statement. This avoids using a distribution that ignores spurious entries of the masked tensor.

For the first part of Theorem B in models 1 and 2, suppose $\log_q(sR)=o(\sqrt B)$ along a subsequence. Use the same $b$ as in Section 2 with $D=0$ in (1). The gate condition holds. The bounded $D$ in (10) costs $O(c)$ after dividing by $d/b$. At fixed $c$, writing $v=d/b\ge1$,
$$
 \frac{F}{d/b}\le
  \frac{\sqrt{4\pi\ln(2+2v)}}{v}\,\frac{3+\log_q R}{\sqrt b}=o(1).
$$
The factor involving $v$ is bounded uniformly. The remaining terms give the same contradiction.

For (3) choose a fixed even $b\ge16$ with $\sqrt b\ge128A$. Then $a\le2A$ implies the gate condition. As $w\to\infty$, $H=O_b(d)$ and the two terms with denominator $w$ in (6) are $o(d)$. Under $h\le\delta d$, $\theta\le\delta d$ and $\log_q R\le\delta d$, the other terms are bounded by
$$
 (3/\sqrt b+2+W)\delta d+O_b(1).
$$
Choose $\delta>0$ small enough for a contradiction. The constants do not depend on $q$ or the computation field.

## 4. Extending the screen to one-hot values

The general information test already applies to values. For a mask, a missing position of a monomial may still enter the test. Use [the anchor reduction](../functional-screening/README.md#5-only-one-hot-inputs-are-needed) to avoid charging a distant test label. Here are the details needed for the parameters.

Let $A$ be the table of one-hot values and for a word $z$ define
$$
 A_{S,z}(x)=\sum_{J\subseteq S}(-1)^{|S|-|J|} A(x_J,z_{[d]\setminus J}).
$$
Subset inversion gives $A=\sum_S A_{S,z}$. Under uniform independent $x,z$, each hybrid is uniform. Hence some $z$ satisfies $\sum_S|\operatorname{supp} A_{S,z}|\le3^d MR$. Some component has at least $M/2^d$ hits. With primes denoting its parameters, we obtain
$$
 \theta'\le\theta+d/w,\quad R'\le6^d R,\quad
 t=d-|S|\le2\log_q R'.
$$
The last bound holds because each accepted cylinder has $q^t$ words but at most $q^{\max(0,t-r)}\le q^{t/2}$ hits. For positions outside $S$ substitute the fixed vector $e_{z_i}$ into the circuit. In $S$ use the affine vector $e_{z_i}+\sum_a X_{i,a}(e_a-e_{z_i})$. Multiply by the sum of the variables of each missing block. The mixed difference of the resulting polynomial is $A_{S,z}$ with size $s+O(d)$ and excess at most $h+t$. The same containment holds in closure since the transformation on tables for fixed $S,z$ is linear.

Under the hypothetical $\log_q(sR)=o(\sqrt B)$, keep $b$ from Section 3. Then $t=O(d/w)+o(\sqrt B)$, so $t\sqrt b/d=o(1)$, using $b\le B\le\min\{w,d\}$. The gate cost condition still holds. Relative to (10), the new information loss adds $O(d/w)$, and the new test cost adds at most $O(Wd/w)$. After division by $d/b$ these are $O(c(1+\log(2/c)))$ by (9). Thus small $c$ again gives a contradiction. For (3), use the fixed-exponent result of Section 3 at $A+1$, then take $\delta_A$ less than a quarter of its tolerance. The terms proportional to $1/w$ vanish, and the new degree, hit loss and logarithmic inflation are within the allowed ranges. This completes Theorem B.
