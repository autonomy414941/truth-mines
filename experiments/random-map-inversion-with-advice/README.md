# How much of a random map can advice invert?

Let $F:[N]\to[N]$ have independent uniform entries. An encoder sees the entire map and sends one of $M$ messages before the challenge arrives. Given the message and $Y=F(X)$ for an independent uniform input $X$, the decoder names one preimage without querying $F$. We determine the optimal probability of success to first order throughout the range of growing advice. With one word ($M=N$), even the $N$ ordinary cyclic shifts attain the optimum
$$
             (1+o(1))\frac{\log N}{N\log\log\log N}.
$$
We also determine the Gaussian transition window for simultaneously answering **every** challenge in the image of the same map. Its width in advice bits is of order $\sqrt N\log N$.

## Reusable core & next barrier

Conditioning on the labeled fiber sizes turns any required set of correct answers into a sampling-without-replacement probability. This gives a moment bound for partial coverage and an explicit conditional covering probability for complete coverage. At small advice sizes, intermediate-size fibers supply enough independent chances of a high score. At large sizes one can prescribe the decoder on the heaviest fibers by polynomial interpolation. An online query can make a guess depend on a newly revealed entry of the map, invalidating the fixed-guess counting argument. Positive-query tradeoffs and the existence of efficiently computable one-way functions remain open questions beyond these results.

## Results and model

Write $b=\log M$ in nats. All logarithms are natural. A codebook $\mathcal C$ contains at most $M$ maps $d:[N]\to[N]$, fixed before $F$ is sampled. Put
$$
 L_y=|F^{-1}(y)|,\quad I_y(d)=\mathbf1_{\{F(d(y))=y\}},\quad
 Z_d=\sum_y L_y I_y(d),\quad H_d=\sum_y I_y(d).
$$
The optimal number of successful inputs in expectation is $V=\max_{\mathcal C}\mathbb E\max_{d\in\mathcal C}Z_d$. The encoder can select the best message for each realized table. Fixing all random tapes reduces any randomized protocol to a mixture of deterministic ones, so the same optimum applies with randomness. Computational cost and public description length are unrestricted. The success probability is $V/N$.

**Theorem 1 (planted challenge).** As $N\to\infty$ and $b\to\infty$, the following first-order equivalents hold. Write $K=b/\log N$, $D=\log(N/K)$ when $K<N$.

| Advice regime | $V$ |
| --- | --- |
| $\log b=o(\log N)$ | $(1+o(1))b/\log\log b$ |
| $\log b/\log N\to\theta\in(0,1)$ | $(1+o(1))(1-\theta)b/\log\log N$ |
| $\log b/\log N\to1,\ K=o(N)$ | $(1+o(1))KD/\log D$ |
| $K/N\to r\in(0,\infty]$ | $N(\mathcal L(r)+o(1))$ |

For $P$ of Poisson law with mean one,
$$
 \mathcal L(r)=\sum_{j\ge1}\min\{r,\Pr(P\ge j)\}
 =\inf_{h\in\mathbb Z_{\ge0}}\{hr+\mathbb E(P-h)_+\}.
$$
For $r=\infty$ use $\mathcal L(\infty)=1$. In the second row $KD/\log D$ is also an equivalent. The alternatives describe oscillating sequences along their corresponding subsequences. The curve first reaches one at $r=1-e^{-1}$.

**Theorem 2 (one word).** For $M=N$, *every* Latin square book attains the first-row equivalent. These are books of $N$ bijections such that for each $y$ the $N$ values $d_s(y)$ are distinct. In particular $d_s(y)=y+s\bmod N$ suffices. Its maximum score divided by $\log N/\log\log\log N$ converges to one in probability as well as in mean.

**Theorem 3 (all labels simultaneously).** Let $A_N(M)=\max_{|\mathcal C|\le M}\Pr_F[\exists d\in\mathcal C:\ F(d(y))=y\ \forall y\in\mathrm{im}(F)]$. Each book is fixed before the random map is drawn. Write $J=|\mathrm{im}(F)|$, $(N)_j=N!/(N-j)!$, and
$$
 q(L)=\frac{\prod_{y:L_y>0} L_y}{(N)_J}.
$$
Then, at every $N,M$,
$$
 \mathbb E[1-(1-q)^M]\le A_N(M)\le \mathbb E\min(1,Mq).
 \tag{1}
$$
Put $\rho=1-e^{-1}$, $\sigma^2=(e-2)/e^2$, $B_N\sim{\rm Bin}(N,1/N)$, and
$$
 a_N=\log (N)_{\lfloor\rho N\rfloor}-N\mathbb E\log(B_N\vee1).
$$
If $(b-a_N)/(\sigma\sqrt N\log N)\to z\in[-\infty,\infty]$, then $A_N(M)\to\Phi(z)$, where $\Phi$ is the standard normal distribution function. In particular, knowing only the leading threshold $\rho N\log N$ loses a correction of order $N$.

For comparison, if the challenge is an **independent uniform label** (an empty fiber counts as failure), the optimal expected score uses $H_d$. For both a uniform map and a uniform permutation this score is $(1+o(1))b/\log b$ when $b\to\infty$ and $K=o(N)$. At $K/N\to r>0$ the limiting fractions are $\min(r,\rho)$ and $\min(r,1)$, respectively. Czumaj, Kontogeorgiou and Paterson (ICALP 2021, Theorems 5, 6 and 22) prove the permutation one-word equivalent $\log N/(N\log\log N)$ and the upper bound $(1+o(1))\log M/(N\log\log M)$ for an alphabet of $M$ hints. Their §7.2 introduces Latin-square strategies for permutations. For a random function, the optimal average probability in Theorem 2 exceeds the permutation equivalent by a factor asymptotic to $\log\log N/\log\log\log N$. This is a distributional gain from the fiber weights. [Permutation result](https://drops.dagstuhl.de/storage/00lipics/lipics-vol198-icalp2021/LIPIcs.ICALP.2021.58/LIPIcs.ICALP.2021.58.pdf)

Golovnev, Guo, Peters and Stephens-Davidowitz (2022 ECCC report, PDF p. 8) describe a zero-query scheme for any fixed function $f$ and uniform input $X$. With a shared random map $h$ and one advice word $s\in[N]$, the decoder answers $h(f(X))+s\bmod N$. This gives a success lower bound of $\Omega(\log N/(N\log\log N))$. Theorem 2 determines the optimum for a uniformly random $F$, which has larger order than that lower bound and is attained by a fixed Latin square. In the 2023 conference version, §1.2 recalls Fiat and Naor's use of representatives of high-load outputs. Theorem 4 there gives an advice lower bound for nonadaptive guess-and-check inversion of permutations with success at least 3/4, where the output must be among the online queries. [Original report, PDF p. 8](https://eccc.weizmann.ac.il/report/2022/145/download/#page=8), [conference manuscript](https://par.nsf.gov/servlets/purl/10428119)

De, Trevisan and Tulsiani (2010, Corollary 6.2) give an algorithmic time-space tradeoff for arbitrary functions. Dodis, Guo and Katz (2017) analyze salting in the auxiliary-input random oracle model. Corrigan-Gibbs and Kogan (2019) relate stronger time-space lower bounds to circuit complexity. The equivalents here resolve the zero-query random-table model down to iterated logarithms, and distinguish success on one random image from simultaneous coverage. [Time-space tradeoffs](https://www.ias.edu/sites/default/files/math/De_Trevisan_Tulsiani.pdf), [salted random oracles](https://www.cs.umd.edu/~jkatz/papers/salt.pdf), [circuit implications](https://people.eecs.berkeley.edu/~henrycg/pubs/function-inversion/), [further primary sources](sources.md)

## Counting hits

For fixed labeled loads the map is a uniformly shuffled list with these multiplicities. For $S\subseteq[N]$ of size $s$,
$$
 \Pr(I_y(d)=1\ \forall y\in S\mid L)
 =\mathbf1_{\{d|_S\ {\rm injective}\}}\frac{\prod_{y\in S} L_y}{(N)_s}.
 \tag{2}
$$
In particular every fixed decoder has $\mathbb E H_d=1$ and $\mathbb E Z_d=2-1/N$. Given a hit at one label, its other $N-1$ possible occurrences have mean $(N-1)/N$. Thus permutations simultaneously maximize all the mixed hit moments for a single decoder. Since $(N)_s\ge(N/e)^s$ (average the first $s$ terms of the decreasing list $\log N,\ldots,\log1$ and use $\log N!\ge N\log N-N$), expansion of the product yields, for $w_y\ge0,\ t>0$,
$$
 \log\mathbb E[\exp(t\sum_y w_y I_y(d))\mid L]
 \le (e/N)\sum_y L_y(e^{tw_y}-1).
 \tag{3}
$$
The weights may depend on $L$. For any bound $C$ on the log moment, the expected maximum over a book is at most $(b+C)/t$, by summing exponentials and Jensen. This argument applies conditionally when $C=C(L)$. The same sum bounds the upper tail at level $v$ by $\exp(b+C-tv)$.

For the unweighted $H_d$, without conditioning, the joint hit probability on $S$ is at most $N^{-s}$ for a random map, and at most $1/(N)_s$ for a permutation. Thus $\mathbb E\binom{H_d}{s}\le1/s!$ in either experiment, and $\log\mathbb E e^{tH_d}\le e^t-1$. Taking $t=\log b-2\log\log b$ gives
$$
            \mathbb E\max_d H_d\le (1+o(1))b/\log b
 \tag{4}
$$
uniformly over books of size $M$.

There is also an unconditional bound for $Z_d$. Write $u=e^t$. Expand $\prod_y[1+I_y(d)(u^{L_y}-1)]$. For a set $S$ of $s$ labels on which $d$ is injective, fixing its $s$ guessed entries has probability $N^{-s}$. Its total load given these hits is $s+{\rm Bin}(N-s,s/N)$. Bounding each $u^{L_y}-1$ by $u^{L_y}$ in the subset term gives
$$
 \mathbb E u^{Z_d}
 \le\sum_{s=0}^N\binom Ns N^{-s}u^s\exp[s(u-1)]
 \le \exp[u\exp(u-1)] .
 \tag{5}
$$
In particular $u=(\log b)/2$ bounds $V$ by $(1+o(1))b/\log\log b$ uniformly in $N$ as $b$ diverges, and the probability of exceeding this equivalent by a fixed positive relative amount tends to zero. Formula (3) will improve on (5) when atypically large fibers would dominate the unconditional moment.

## Occupancy estimates

If $m$ independent entries are exposed, with $m=N$ or $m=\lfloor N/2\rfloor$, let $U_j$ count labels of load $j$. For $j=O(\log N)$ the one-label probability and the two-label probability for two specified different labels are
$$
 p_j=\frac{(m)_j}{j!N^j}(1-1/N)^{m-j},\qquad
 p_{jj}=\frac{(m)_{2j}}{(j!)^2N^{2j}}(1-2/N)^{m-2j}.
$$
Writing $\lambda=m/N$, one has $p_j=(1+O((1+j)^2/N))e^{-\lambda}\lambda^j/j!$ and $p_{jj}/p_j^2=1+O((1+j)^2/N)$. Indeed, in each falling factorial the sum of the logarithms of the corrections $1-i/m$ is $O(j^2/N)$; expanding $\log(1-a/N)$ for $a=1,2$ gives the other errors. Consequently $U_j/(Np_j)\to1$ in probability whenever $Np_j\to\infty$, by the second moment.

Write $T_k$ for the sum of the $k$ largest full loads. If $k\to\infty$ and $k=o(N)$, put $D_k=\log(N/k)$, $\ell=D_k/\log D_k$. Then
$$
                     \mathbb E T_k\sim k\ell .
 \tag{6}
$$
Indeed, for fixed $0<\delta<1$, $j=\lfloor(1-\delta)\ell\rfloor$ has $Np_j/k=\exp[(\delta+o(1))D_k]$. With high probability at least $k$ labels have that load. Conversely for $h=\lceil(1+\delta)\ell\rceil$,
$\mathbb E\sum_y L_y\mathbf1_{\{L_y>h\}}\le N\sum_{j>h}j/j!\le 2N/h!=o(k)$, since $\log(h!)=(1+\delta+o(1))D_k$. This proves (6) by letting $\delta\downarrow0$.

If $k/N\to\tau\in(0,1]$, layer counting gives
$$
 T_k/N=\sum_{j\ge1}\min(k/N,\,N^{-1}\#\{y:L_y\ge j\}).
$$
For fixed $j$ the fraction tends in probability to $\Pr(P\ge j)$, by the finite complement of load classes $0,\ldots,j-1$. Truncating at $h$ has expected error at most $2/h!$ for $h\ge2$. This proves $\mathbb E T_k/N\to\mathcal L(\tau)$. Splitting the decreasing Poisson tails where they cross $\tau$ gives the displayed infimum expression.

## Proof of the advice curve

For small advice, sample each public decoder independently, with independent uniform values at all labels. For fixed $F$, among $m_0$ labels of common load $\ell_0$ the number of hits of one decoder has distribution ${\rm Bin}(m_0,\ell_0/N)$. Here take
$$
 \ell_0=\left\lfloor\min\left(\log b,\frac{\log N}{3\log\log N}\right)\right\rfloor,\qquad
 k=\left\lceil\frac{(1-\delta)b}{\ell_0\log\log b}\right\rceil .
$$
When $\log b=o(\log N)$, $\ell_0\to\infty$, $\log \ell_0\sim\log\log b$, and $\log b=o(\ell_0\log\log b)$. For the capped choice these follow from $\log\log b\sim\log\log N$ and $\log b=o(\log N)$; for the uncapped choice they follow from $\ell_0\sim\log b$. With high probability $m_0\ge cN/\ell_0!$, with an absolute $c>0$, by the occupancy estimates. In particular $m_0\ge N^{1/2}$ eventually on this event, while $k=N^{o(1)}$ and $k\to\infty$. Using $\binom{m_0}k\ge(m_0/k)^k$, the probability of at least $k$ hits is at least
$$
           e^{-2\ell_0}\left(\frac{m_0\ell_0}{Nk}\right)^k.
$$
Its negative log is at most $2\ell_0+k(\log k+\log(\ell_0!)+O(1))\le(1-\delta+o(1))b$. Here $k\log k=o(b)$ and $k\ell_0\log \ell_0\sim(1-\delta)b$. With $M$ independent tries the conditional success probability tends to one. Averaging gives a deterministic book with expected score at least $(1-\delta-o(1))b/\log\log b$. Equation (5) gives the reverse inequality.

For the remaining lower bounds, take the least power of two $Q\ge N$, embed $[N]$ in the field of order $Q$, and use polynomials of degree less than $k=\min(N,\lfloor b/\log Q\rfloor)$. Decode a value outside the embedded set to a fixed input. Interpolation allows any $k$ distinct labels to be assigned arbitrarily chosen representatives in their fibers whenever occupied. There are at most $Q^k\le M$ decoders, so $V\ge\mathbb E T_k$. Since $Q<2N$, (6) and the extensive-load limit give all three stated lower bounds.

Suppose now $\log b/\log N\to\theta\in(0,1)$. Set $h=\lceil(1-\theta+\eta)\log N/\log\log N\rceil$. The expected total load above $h$ is at most $2N/h!=o(K)$ for fixed $\eta>0$. In (3) put $w_y=L_y\mathbf1_{\{L_y\le h\}}$ and $t=a\log\log N$, where $1<a<1/(1-\theta)$. The expectation of the conditional log-moment bound is at most
$$
 e\sum_{j=1}^h j e^{tj}/j!\ \le\
 N^{(a-1)(1-\theta+\eta)+o(1)}.
$$
Indeed consecutive terms increase up to $h$, since $e^t/h\to\infty$; use $h$ times the last term and $\log(h!)=h\log h+O(h)$. Choose $\eta>0$ small enough that the exponent is strictly below $\theta$. The sum is $o(b)$. Conditional log-sum-exp now bounds $V$ by $(b+o(b))/t+o(K)$. Letting $a\uparrow1/(1-\theta)$ proves row two.

For row three, $b/\log b\sim K$. Pointwise $Z_d\le hH_d+\sum_y L_y\mathbf1_{\{L_y>h\}}$. Use (4) and $h=\lceil(1+\delta)D/\log D\rceil$ as in (6). For finite positive $r$ in row four use instead $Z_d\le hH_d+\sum_y(L_y-h)_+$ for each fixed integer $h\ge0$. Inequality (4) and the occupancy limits yield $\limsup V/N\le hr+\mathbb E(P-h)_+$. Take the infimum. For $r=\infty$ the full map fits eventually.

For the uniform-label comparison, (4) and the cap by image size give the upper bounds. At positive storage ratio interpolation recovers $\min(k,J)$ labels. At subextensive storage and diverging $b$, a positive fraction of labels have load one with probability tending to one (all labels for a permutation). Of these $m_0\ge cN$ labels, a random decoder hits at least $k=\lceil(1-\delta)b/\log b\rceil=o(N)$ with probability at least $e^{-2}(c/k)^k$. The independent-book argument again gives the equivalent.

## A public Latin square attains the one-word optimum

Partition the inputs into a set $B$ of $\lfloor N/2\rfloor$ rows and its complement $A$. First expose the values on $B$. Let $j=\lfloor\log\log N\rfloor$, $U$ the set of labels with $B$-load exactly $j$, and $u=|U|$. With probability tending to one, $u\ge N\exp(-j\log j-O(j))$, by the occupancy estimate. For shift or Latin-square message $s$, let $u_s=|\{y\in U:d_s(y)\in A\}|$. Then $\sum_s u_s=u|A|$ and $0\le u_s\le u$, so at least $N/3$ messages have $u_s\ge u/4$: if $v$ do, then $Nu/2\le u|A|\le vu+(N-v)u/4$.

For each such message the number $C_s$ of correct guesses among those $u_s$ labels is ${\rm Bin}(u_s,1/N)$ on the fresh rows. Every hit gives at least $j$ units of score. Put $k=\lceil(1-\delta)\log N/(j\log j)\rceil$. The lower bound $e^{-2}(u_s/(Nk))^k$ on the hit tail is $\ge N^{-1+\delta-o(1)}$, since $\log k=O(j)$ and $k(j\log j+O(j))=(1-\delta+o(1))\log N$.

For distinct messages $s,r$, the events $C_s\ge k$ and $C_r\ge k$ have nonpositive conditional covariance given $F|_B$. Indeed expose the vector of success indicators for message $s$ on its eligible rows in $A$. These indicators are independent. On a row eligible for both messages the two required labels are distinct by the Latin property. A success for $s$ makes $r$ impossible there; a failure makes its probability $1/(N-1)$. Other rows used by $r$ are unaffected. The residual rows remain independent, hence the conditional probability of $C_r\ge k$ decreases in every indicator. An increasing and a decreasing function of independent bits have nonpositive covariance, by the one-bit covariance identity and induction. Therefore the number of successful messages has conditional variance at most its conditional mean, which tends to infinity on the specified event for $B$. With probability tending to one some message earns at least $jk$. The upper-tail and expected-value bounds from (5) prove Theorem 2 (and yield convergence in $L^1$, since the normalized nonnegative variables converge in probability to one and their means converge to one).

## Simultaneous inversion and the Gaussian window

For the upper bound in (1), apply (2) to the full set of occupied labels, then sum over the messages. For the lower bound choose $M$ independent uniform permutation decoders. For each *fixed* map, the chances of simultaneous success are independent and equal to $q$, by sampling distinct representatives without replacement. Averaging over books proves (1).

Set $W=-\log q=\log(N)_J-\sum_y\log(L_y\vee1)$. The time at which $k$ labels have first appeared in an infinite sequence of independent uniform draws is the sum of $k$ independent geometric waiting times (counting their success trials), with respective success probabilities $1-i/N,\ 0\le i<k$. Having $J\ge k$ after $N$ draws is precisely the event that this sum is at most $N$. For $k=\rho N+x\sqrt N+O(1)$ with fixed $x$, summing the means and variances by Riemann sums gives
$$
 \sum_{i<k}(1-i/N)^{-1}=N+ex\sqrt N+O(1),\qquad
 \sum_{i<k}\frac{i/N}{(1-i/N)^2}=N(e-2)+O(\sqrt N).
$$
Here the integrals up to $\rho$ are $1$ and $e-2$, and the summands have bounded derivatives near that interval. The third absolute centered moments are uniformly bounded, so Lyapunov's central limit theorem applies. It follows that $(J-\rho N)/\sqrt N$ converges in distribution to $\mathcal N(0,\sigma^2)$.

Changing one map entry changes $\sum_y\log(L_y\vee1)$ by at most $2\log2$. Revealing the $N$ entries one by one gives orthogonal martingale increments bounded by $2\log2$, hence centered fluctuations $O_{\Pr}(\sqrt N)$. Its exact mean is $N\mathbb E\log(B_N\vee1)$. For $k_0=\lfloor\rho N\rfloor$,
$$
 \log(N)_J-\log(N)_{k_0}=(J-k_0)\log N+O_{\Pr}(\sqrt N),
$$
since on $|J-k_0|\le C\sqrt N$ for fixed $C$ each added or removed term is $\log N+O(1)$. Thus $(W-a_N)/(\sigma\sqrt N\log N)$ converges to a standard normal. More explicitly,
$$
 a_N=\rho N\log N-
 N\big[1-2/e+\mathbb E\log(P\vee1)\big]+O(\log N).
$$
The factorial term follows by summing $\log(1-i/N)$. For the other term, couple $N$ independent Poisson variables of mean $1/N$ to Bernoulli variables of mean $1/N$ one at a time. Replace a positive Poisson count by one and randomly promote a zero to make the Bernoulli mean exact. Each pair then has expected absolute difference $2(1/N-1+e^{-1/N})=O(N^{-2})$. Since $j\mapsto\log(j\vee1)$ is Lipschitz, the aggregate expectation error in $a_N$ is $O(1)$.

Finally take any $h_N\to\infty$ with $h_N=o(\sqrt N\log N)$. Below $W=b-h_N$ the lower integrand in (1) is at least $1-\exp(-e^{h_N})$; above $W=b+h_N$ its upper integrand is at most $e^{-h_N}$. The normal limit and its continuity give Theorem 3, including the limits at both infinities.

## Verification

Run the two standard-library programs in this directory with optimized Python. They check finite identities and give counterexamples to independence assumptions. For example, when $N=3$ and $M=2$, exhaustive search gives optimal success $22/27$ on a planted challenge, $14/27$ on an independently sampled label, and $17/27$ for full coverage. These are different objectives on the same 27 equally probable tables. The limiting arguments are proved above.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```
