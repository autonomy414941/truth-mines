# An explicit balance increment for finite posets

**Theorem.** Let $P$ be a finite partially ordered set which is not a chain. Choose a linear extension $f$ uniformly, and write $\delta(P)$ for the largest, over distinct $x,y$, of the smaller of $\Pr[f(x)<f(y)]$ and $\Pr[f(y)<f(x)]$. Then

$$
\delta(P)>\frac{5-\sqrt5}{10}+10^{-10^{385}}.
$$

Our main estimate is that $\delta(P)\le 7/25$ forces every element to be incomparable with fewer than $10^{380}$ elements. We connect two existing arguments by bounding the standard deviation of a **discrete rank** directly from reversal probabilities in the order polytope. The bound is linear in the largest gap between expected ranks. This avoids the exponentially small rank atom obtained by intersecting comparison events over a width-sized pair of antichains. We give finite estimates for the subsequent two-chain argument. The improvement concerns the size of the increment above the infinite-poset barrier. It is still much smaller than the gap to $1/3$.

Aires, Chan, Pak and Panova (ACPP) stated $\varepsilon=3^{-3^{16\cdot10^{18}}}$ after their main theorem in the September version. The September version omits the derivation. The October version retains the existence theorem and omits the numerical choice. We use Theorem 1.3 of the October version for bounded range. Our comparison is with the explicit September witness. [September paper](https://arxiv.org/pdf/2609.30888v1) · [October paper](https://arxiv.org/pdf/2609.30888v2)

## From height gaps to rank variance

Assume throughout this section that $\delta(P)\le7/25$. Put $t=1/12$. Since $e<11/4$, we have $7/25<e^{-1}-t$. Write $h(x)=\mathbb E f(x)$, list the elements in increasing height, and let $G$ be the larger of 1 and the greatest internal gap of this list. Let $Z_x=(n+1)F_x$ where $F$ is uniform in the order polytope, so the order of its coordinates is a uniform linear extension and $\mathbb E Z_x=h(x)$. Write $\Delta=|h(y)-h(x)|$ and $s_{xy}=\operatorname{sd}(Z_y-Z_x)$. ACPP Lemmas 5.1–5.4 give
$$
\Delta\ge t s_{xy},\qquad s_{xy}\ge 1/\sqrt3,\qquad
s_{xz}^2\le s_{xy}^2+s_{yz}^2.
$$
Indeed their one-dimensional log-concave balance estimate is $\delta(P;x,y)\ge e^{-1}-\Delta/s_{xy}$ and their window bound is $s_{xy}\ge a_x/\sqrt3$ with $a_x\ge1$. Summing the squared adjacent gaps gives $s_{xy}^2\le G\Delta/t^2$. Their log-concave tail bound then gives, for $h(x)<h(y)$,
$$
p_{xy}:=\Pr[f(y)< f(x)]\le \exp(1-t\sqrt{\Delta/G}).
\tag{1}
$$
These deductions only use the displayed deficit $t$. [ACPP, §§5–6](https://arxiv.org/pdf/2609.30888v2)

### An absolute gap bound

We specialize the conditioning argument of ACPP §6 using a polynomial cutoff. Suppose $G\ge10^{12}$. Take a consecutive pair $u,v$ attaining this gap, $I=\{z:h(z)\le h(u)\}$ and $J=P\setminus I$. Set $\ell=G^2/2000$. Add $z<u$ for $h(z)\le h(u)-\ell$ and $v<z$ for $h(z)\ge h(v)+\ell$. The comparisons follow the height order and preserve the ideal $I$. Let $Q$ be the resulting poset and $E$ the event that the comparisons hold. The conditional distribution of $F$ on $E$ is uniform on the order polytope of $Q$.

Partition the differences from each endpoint into intervals $[jG,(j+1)G)$. Each contains at most $1+24G$ heights because consecutive heights are separated by $t/\sqrt3$. Each added comparison has $j\ge J_0=\lfloor G/2000\rfloor\ge G/4000$. By (1) and $e^z\ge z^{12}/12!$, its failure probability is at most $C_0 j^{-6}$, where $C_0=3\cdot12!\cdot12^{12}$. The integral test gives $\sum_{j\ge J_0} j^{-6}\le 2J_0^{-5}$. Thus
$$
q=\Pr[E^c]\le100 C_0\,4000^5 G^{-4}<1/577=t^2/(4+t^2).
$$
For $x\in I$, $y\in J$, put $\Delta=h(y)-h(x)\ge G$. Cauchy–Schwarz shows that conditioning changes the mean of $Z_y-Z_x$ by at most $s_{xy}\sqrt{q/(1-q)}\le\sqrt{G\Delta}/2$. The height gap across this cut in $Q$ is therefore at least $G/2$.

By the Haqi–Kahn ideal inequality in ACPP Lemma 5.5, the larger of $\max_Q I$ and $\min_Q J$ gives an antichain of size at least $G/4$. It is also an antichain in $P$, and its height span **in $P$** is at most $\ell$ by the added comparisons. Applying ACPP Proposition 6.2 in $P$ gives $\delta(P)\ge e^{-1}-4\sqrt3\,\ell/(G/4)^2>e^{-1}-t$, a contradiction. Hence $G<10^{12}$. [ACPP, Lemma 5.5 and Proposition 6.2](https://arxiv.org/pdf/2609.30888v2)

### Summing reversals

For the element $v_i$ of height index $i$, counting its predecessors in the extension gives
$$
f(v_i)-i=\sum_{j>i}\mathbf 1_{f(v_j)<f(v_i)}
          -\sum_{j<i}\mathbf 1_{f(v_i)<f(v_j)}.
$$
An element $k$ indices away has height distance at least $kt/\sqrt3$. With $\alpha^2=t^3/(\sqrt3 G)$, (1) bounds the $L^2$ norm of each indicator by $\sqrt e\,e^{-\alpha\sqrt k/2}$. Minkowski's inequality, at most two elements per distance, and comparison to the integral starting at zero give
$$
\operatorname{sd} f(v_i)\le\|f(v_i)-i\|_2
\le 2\sqrt e\sum_{k\ge1} e^{-\alpha\sqrt{k}/2}
\le 16\sqrt{3e}\,G/t^3<10^{18}.
\tag{2}
$$
In particular the bound applies to every original rank, even when the poset has arbitrarily many elements.

## From rank variance to range

We give a quantitative form of the rectangle argument of Aires and Kahn (AK). We use the Graham–Yao–Yao correlation theorem as stated there and their two elementary one-point bounds. In a poset on chains $x_1<\dots<x_m$, $y_1<\dots<y_n$ whose only cross relations point from $X$ to $Y$, put $g_i=\#\{j:f(y_j)<f(x_i)\}$. Thus $f(x_i)=i+g_i$. Adding further relations from $X$ to $Y$ makes each $g_i$ stochastically smaller (Graham–Yao–Yao). If $i<a j$ then $\Pr[g_i=j]<a$. For two chains with no cross relations, $m<a n-1$ implies $\Pr[g_i=j]<a$ for every $i,j$. We refer to these as the one-point bounds. Conditioning on $g_i=j$ separates the extension into a prefix on $i-1$ elements of $X$ and $j$ elements of $Y$, followed by $x_i$ and a suffix. Given such a cut, each segment is uniform on its induced poset. The same statement holds between two specified cuts. [AK, §4, cut observation and one-point bounds](https://arxiv.org/pdf/2510.26134v1)

Use the following integer and rational constants:
$$
S=10^{19},\quad a=10^{-21},\quad B=10^{32},\quad
K=10^{47},\quad C=10^{86}.
$$

### A point bound between two cuts

In a two-chain poset of the preceding type suppose $m>i$, $j,n-j\ge K$ and
$$
\frac{n-j}{m-i}\le(1+1/K)\frac ji .
$$
Then $\Pr[g_i=j]\le a/4$. The case $\Pr[g_i\le j]=0$ is immediate. Otherwise condition on $g_i\le j$, an event necessary for equality. This amounts to adding $x_i<y_{j+1}$. Given this condition, the probability of equality is the probability of $g_i\ge j$, an increasing event in $g_i$. Graham–Yao–Yao bounds it above by the corresponding probability for two free chains conditioned only on $g_i\le j$. In that distribution the adjacent mass ratio for $1\le l\le j$ is
$$
\frac{p_{l-1}}{p_l}=\frac{1+(m-i)/(n-l+1)}{1+(i-1)/l},
$$
by counting shuffles. Put $b=8/a$. For $l=j-d$, $0\le d<b$, this ratio is at least
$$
\frac{1-d/j}{(1+1/K)(1+(d+1)/(n-j))}
\ge 1-\frac{2b+2}{K}\ge1-\frac1{4b}.
$$
The first inequality for the ratio follows by bounding the numerator from below by $1+(i/j)/[(1+1/K)(1+(d+1)/(n-j))]$ and the denominator from above by $(1+i/j)/(1-d/j)$. Bernoulli's inequality gives $p_{j-d}\ge(3/4)p_j$ for $0\le d\le b$. Summation proves the point bound.


### A large incomparable rectangle forces diffuse ranks

Consider such a one-directional two-chain poset. Suppose $A\subset X$ and $H\subset Y$ have no comparisons between them, $|H|\ge |A|/2$, and every cross-incomparable pair of sets in the poset has product of sizes at most $4|A||H|$. We prove that if $|H|\ge10^{189}$, then
$$
\sum_{x_i\in A}\operatorname{Var}(f(x_i))> |A|S^2/2.
\tag{3}
$$
Write $m-M+1$ for the first index in $A$, and $N$ for the last index in $H$. The last $M$ elements of $X$ and the first $N$ of $Y$ are cross-incomparable. In fact any cross relation between them would force one between the first member of $A$ and the last member of $H$. Consequently $|A|\ge M/4$ and $N\ge M/8$, for which we use the weaker $N\ge M/16$.

Call $i$ good if $x_i\in A$ and $\operatorname{Var}(g_i)\le S^2$. For each such $i$, Chebyshev gives mass at least $3/4$ in the interval of radius $2S$ about $\mathbb E g_i$. Choose an atom $j_i$ in that interval with mass $>a$, possible since it contains at most $4S+1$ integers. A second application gives
$$
|\mathbb E g_i-j_i|\le2S,\qquad
\Pr[|g_i-j_i|>B]\le S^2/(B-2S)^2<a/16.
\tag{4}
$$
We show that fewer than $|A|/2$ indices are good.

Put $l=\max(0,m-32M)$, with the deterministic cut $g_0=0$ before both chains. We have $g_l\le N/4$. Indeed if $l>0$ and $x_l$ did not precede $y_{\lfloor N/4\rfloor}$ in the poset, the last $32M$ elements of $X$ and the first $\lfloor N/4\rfloor$ of $Y$ would be cross-incomparable, with product greater than $4MN$. All numerical estimates below use $N\ge10^{189}$.

First suppose $N\ge256M/a$. For an index $i$ in $A$ and an atom $j>N/2$, condition on $g_l=d\le N/4$. In the suffix, $i-l\le32M<a(j-d)$, so the first one-point bound gives mass $<a$. For $j\le N/2$, expose $g_{m-M}=d$ and the number $i'$ of $X$ elements preceding $y_N$. A fiber admitting $g_i=j$ has $d\le j$ and $i'\ge i$. Between the two exposed cuts lie two free chains of lengths $i'-(m-M)\le M$ and $N-1-d\ge N/2-1$. The second one-point bound applies. Fibers excluding the atom give zero. Thus no index is good in this case.

It remains to consider $N<256M/a$. Choose a maximal $C$-separated set of good indices in increasing order. For consecutive chosen indices $u<v$ define the slope $r=(j_v-j_u)/(v-u)$. We first show
$$
c:=10^{-4}\le r<3/a.
\tag{5}
$$

* If $j_v\ge N/2$, expose $g_v=d'$ within $B$ of $j_v$ and $g_l=d\le N/4$. On each feasible fiber, the segment has $v-l-1$ elements of $X$ and $d'-d$ of $Y$. Its only cross relations point from $X$ to $Y$. In a free shuffle the mean number of $Y$ elements before the $k$th $X$ is $kn/(m+1)$ for chain lengths $m,n$ (the $m+1$ slots are exchangeable). By Graham–Yao–Yao, $\mathbb E[g_v-g_u\mid d',d]\ge(d'-d)(v-u)/(v-l)\ge N(v-u)/(160M)$. The event $|g_v-j_v|\le B$ has mass at least $1-a/16$, and $g_v-g_u\ge0$ everywhere.
* If $j_v<N/2$, then $j_u\le j_v+4S$ by monotonicity of $\mathbb E g_i$. Expose $g_u=d$ within $B$ of $j_u$, so $d\le N/2+4S+B\le 3N/4-1$. In the suffix, further conditioning on $x_m<y_N$ can only lower the expected $g_v$ by Graham–Yao–Yao. This condition is feasible by taking all remaining $X$ before all remaining $Y$. Conditional on it, the segment preceding $y_N$ is a free shuffle of $m-u$ and $N-1-d$ elements. The conditional lower bound for $\mathbb E[g_v-g_u\mid d]$ is $(v-u)(N-1-d)/(m-u+1)\ge (v-u)N/(4M)$. Use (4) to average.
* In either case $j_v-j_u\ge (1-a/16)(v-u)/2560-4S\ge c(v-u)$, since $v-u\ge C$. For the upper bound suppose $r\ge3/a$. Whenever $g_u=d$ lies within $B$ of $j_u$, $v-u<(a/2)(j_v-d)$. The first one-point bound on the suffix gives $\Pr[g_v=j_v\mid g_u=d]<a/2$. With (4) this contradicts $\Pr[g_v=j_v]>a$.

For three consecutive marks $u<v<w$ let $r_1,r_2$ be the two slopes and $d_1=v-u$, $d_2=w-v$. We claim $r_2>(1+1/(8K))r_1$. Otherwise expose $g_u=d$, $g_w=d'$ within $B$ of their respective marked atoms. For every feasible such fiber the intermediate segment has chain sizes $m'=d_1+d_2-1$, $n'=d'-d$. The target for its $i'=d_1$ element is $j'=j_v-d$. Both $j'$ and $n'-j'$ are at least $cC-B>K$, and
$$
\frac{(n'-j')/(m'-i')}{j'/i'}
\le \left(1+\frac1{8K}\right)
\frac{1+B/(cC)}{(1-B/(cC))(1-1/C)}
\le 1+\frac1K .
$$
The point bound between two cuts gives conditional probability at most $a/4$ for the middle atom. The excluded fibers have total probability at most $2a/16$. This contradicts (4) and the choice of $j_v$.

If there are $s\ge2$ marks, (5) and Bernoulli's inequality now give $c(1+(s-2)/(8K))<3/a$. Thus $s<10^{74}$, which holds also for zero or one mark. Maximality covers every good index by a distance $<C$ from a mark. If at least $|A|/2$ are good, then $M/8\le2Cs$ and $N<256M/a\le4096 Cs/a<10^{189}$, a contradiction. This proves (3).

### Transfer to an arbitrary poset

Suppose an element of the original poset is incomparable with at least $10^{380}$ elements. Maximize $|A_0||H_0|$ over pairs of nonempty sets with every cross pair incomparable, labeling them so $|H_0|\ge|A_0|$. The singleton witness shows $|H_0|\ge10^{190}$. We spell out the two conditionings in AK §3 to transfer (3).

Let $L$ consist of the elements outside $A_0\cup H_0$ below a member of the union, and let $U$ be the rest of its complement. Every relation between different parts of $(L,A_0,H_0,U)$ starts in $L$ or ends in $U$. Indeed, $U$ has no element below the other parts. If $a\in A_0$ were below $z\in L$, then $z$ would be below another member of $A_0$ (it cannot be below $H_0$). Between these two members of $A_0$, $z$ is incomparable to all of $H_0$ and could be adjoined to $A_0$, contrary to maximal product. The same argument works with the two sets exchanged.

Expose the internal linear orders on all four parts. On each fiber they are chains, with no comparisons between $A_0,H_0$ created by transitivity. Choose a middle member of each of these two chains, so each inclusive half has at least half the elements. Pass to the dual of the conditional poset, reversing all four chains, if necessary to ensure that the middle $H_0$ element precedes the middle $A_0$ element with probability at least $1/2$. Reversal preserves every rank variance. In the reversed orientation interchange the roles of $L,U$, retaining the labels $A_0,H_0$. Denote the upper inclusive half of $A_0$ by $A$ and the lower inclusive half of $H_0$ by $H$.

Now expose the internal orders on $X=L\cup A_0$ and $Y=H_0\cup U$. All cross relations run from $X$ to $Y$. If the middle elements occur in the specified reverse cross order in the sampled extension, they remain incomparable in the resulting two-chain poset. They cannot acquire a relation from $Y$ to $X$, and a relation from $X$ to $Y$ would forbid that sample. Accordingly with probability at least $1/2$ the middle elements remain incomparable. On every such fiber $A,H$ are cross-incomparable, and
$$
|H|\ge |H_0|/2\ge10^{189},\qquad |H|\ge |A|/2,\qquad
|A||H|\ge |A_0||H_0|/4.
$$
Every incomparable rectangle in this fiber was incomparable in the original poset, also after dualizing. Its product is at most $|A_0||H_0|$. Thus (3) applies. On each first-stage fiber sum the conditional variance inequality over the **fixed set $A_0$**, dropping nonnegative summands outside $A$ only on the favorable second-stage fibers. This gives a sum of variances at least $|A_0|S^2/8$. Average over the first-stage fibers and apply the law of total variance again. Some original element has variance at least $S^2/8>10^{36}$, contradicting (2). [AK, reduction to one-directional width two](https://arxiv.org/pdf/2510.26134v1)

## Finishing the bound

When $\delta(P)\le7/25$, the preceding argument gives range at most $D=10^{380}$. ACPP Theorem 1.3 therefore gives $\delta(P)>(5-\sqrt5)/10+(D+1)^{-3(D+1)}/12$. Since $D+1<10^{381}$ and $3\cdot381(D+1)+2<10^{385}$, this increment exceeds the asserted one. When $\delta(P)>7/25$ the result follows directly from $(5-\sqrt5)/10<277/1000$ and $10^{-10^{385}}<1/1000$. [ACPP, Theorem 1.3](https://arxiv.org/pdf/2609.30888v2)

To compare the two witnesses, put $L(\varepsilon)=\log_{10}\log_{10}(1/\varepsilon)$. The new witness has $L=385$. The September witness has $L=(16\cdot10^{18})\log_{10}3+\log_{10}(\log_{10}3)$. Since $3^3>10$, its value exceeds $(16\cdot10^{18})/3-1>385\cdot10^{16}$. The proof still uses ACPP's finite-poset bounded-range theorem, where finiteness distinguishes the result from the infinite Fibonacci poset.

## Related records

Schubr's November preprint gives a bounded-range increment of order $4^{-D}$ using sharp probabilities for orders of marked vertices. This sharpens the bounded-range input for a given $D$. A uniform numerical bound on $D$ in the low-balance case is the separate step established here. The displayed theorem uses the ACPP version of the bounded-range input. [Schubr, bounded-range refinement](https://doi.org/10.5281/zenodo.24408120)

A search through December 2, 2026 found October work on seven- and eight-thin posets, November bounds for nested pairs, width-two and series-parallel posets, and December results on finite enumeration and two-arm branches. Each has a restriction on the poset, the pair, or the number of elements. The repository and database queries are recorded in [prior-work.md](prior-work.md). [Eight-thin posets](https://doi.org/10.5281/zenodo.23442786) · [Nested pairs](https://doi.org/10.5281/zenodo.24649797) · [Width two and series-parallel](https://doi.org/10.5281/zenodo.24671918) · [Finite enumeration](https://doi.org/10.5281/zenodo.24730109) · [Two-arm branches, December 2](https://doi.org/10.5281/zenodo.24741704) · [Width-three census](https://github.com/joshers22/pengec)


## Reproduction and audit

Run both standalone verifiers from this directory with Python 3.

```sh
python3 -B verify.py
python3 -B independent.py
```

The [primary verifier](verify.py) checks 29 numerical inequalities by rational arithmetic and rejects 14 changes at the designated inequalities. It also counts 75 conditional shuffle means exactly. In each case the alternative formula that includes the forced terminal element fails. A singleton beside a three-element chain gives a separate check on the variance argument. Its rank has variance $5/4$, while summing the individual reversal variances would give $5/8$.

Claude Opus 5.5 audited the two-chain conditioning and the transfer of variance to the original poset against the cited sources. It identified the forced terminal element in the second slope estimate. The numerator there is $N-1-d$. The [independent verifier](independent.py) was written from the mathematical argument without access to the primary verifier. In the published copy, the seeded test generator uses integer draws to choose edges. The proof above supplies the universal quantifiers. The finite tests exercise the identities on explicit posets and the scalar checks certify the constants used in the proof.

The corrected proof received an ACCEPT verdict. The independent run passed 39 scalar checks, rejected all 19 designated parameter changes, and passed 16 finite-test groups. It checked the two slope estimates on 68,144 and 38,725 conditional fibers, respectively, and the transfer argument on 516 maximum-product incomparable pairs. Reversing the allowed cross-relation direction, omitting the slope hypothesis, counting the terminal element, and dropping maximality each produced a counterexample in the corresponding finite test.
