# What fails if every star is charged separately?

[Main results](README.md) · [Local summation that avoids this obstruction](aggregation.md) · [Eight finite lemmas](../../TruthMines/Results/RepeatedSites/README.md)

A decomposition can have too many summands even if its cost is estimated by a sum of exponentials instead of a worst term times the count. We prove an obstruction for the full family of stars used in a possible application of [Zhu and Ren, v2](https://arxiv.org/abs/2612.29936v2) (ZR), Lemma 3.3 and Proposition 6.2. The argument permits every encoding in Section 6, repeated output sites and separate optimal positions of all suppliers for every partition.

## 1. The criterion being tested

Let $d=2r$, let $w=\log_2 q$, and fix a list of share positions. Their Gaussian width is $W>0$, with ZR's normalization $\sqrt{2\pi}\,\mathbb E\max_x\langle G,x\rangle$. For fixed $G$ let $h_i$ be the threshold at which the shares of letter $i$ qualify in descending height order. Our proof only uses that the $h_i$ lie between the extreme heights of the output list and are common to the whole comparison. For an unencoded letter $h_i$ is its site's height.

A star has one centre $y_0$ and $m$ suppliers $y_j$ for disjoint groups $U_j$ covering all the letters. The cost of its centre-to-supplier labels is at least $a\sum_j\|y_j-y_0\|$ with $a>0$, for instance $a=\log_q s$ for labels of size $s$ or $s+s^2$. Put $l_j=\langle G,y_j\rangle$ and $j(i)$ for the group of $i$. Define
$$
 g(\mathcal P)=\sqrt{2\pi}\,\mathbb E_G\left[
       \operatorname{Top}_r(h)-\sum_i \max\{h_i,l_{j(i)}\}
                     \right]-a\sum_j\|y_j-y_0\|.
$$
This upper-bounds the gain in the comparison if some label costs are higher. To refute membership by ZR (32) the full list of terms must give a sum **strictly below** one. In particular, on every sublist of these stars one needs
$$
 \sum_{\mathcal P} 2^{-w\,g(\mathcal P)/W}<1.                      \tag{7}
$$
The claim is solely about this certificate. A different upper bound on the price, a smaller network class, an identity between terms or additional restrictions on vertex tables can evade it.

**Theorem.** For an arbitrary fixed shape with $m$ nonempty parts of total size $d$, let $\mathcal P$ range uniformly over the distinct unordered partitions of those sizes. For any choices of placement, even depending on $\mathcal P$,
$$
 \mathbb E_{\mathcal P}\,g(\mathcal P)/W
 \le\min\{d/(4a),\sqrt{dm}\}.                                     \tag{8}
$$
For any $2\le b\le d$, write $m=\lfloor d/b\rfloor$. Take the shape with $m-1$ parts of size $b$ and the last of size $d-(m-1)b$. If $m\ge2$ and
$$
 w\min\{d/(4a),\sqrt{dm}\}\le d\log_2 m/8,                        \tag{9}
$$
a list containing all partitions of this shape cannot satisfy (7). If $m=1$ it fails automatically.

In particular, if $w\le K\log_2 d$ for any fixed $K>0$ and $a\ge4K$, failure holds for all sufficiently large $d$, **simultaneously for every** $b$. When $m\ge\sqrt d$ use the first term of (9). For $2\le m<\sqrt d$ the ratio $w\sqrt{m/d}$ tends uniformly to zero. The tested shape meets the leaf-size and leaf-count bounds of ZR Lemma 3.3, including when $m=1$. A proof allowing the full list of all families meeting those bounds therefore cannot prove superpolynomial size at a polynomial alphabet. This does not assert that every actual circuit uses every family.

## 2. Slicing at a height

For a real threshold $t$, put $x_i=\mathbf1[h_i>t]$, $k=\sum_i x_i$, $b_j=\mathbf1[l_j>t]$, $c=\mathbf1[l_0>t]$. The surplus at this height is
$$
 A=\min(k,d/2)
    -\sum_i\big(x_i+b_{j(i)}(1/2-x_i)\big)
    -\frac a2\sum_j |b_j-c|.                                      \tag{10}
$$
Integrate in $t$ and take $\sqrt{2\pi}$ times the Gaussian expectation. This gives exactly $g$. Indeed, layer integration of the first term represents the top half sum. In the second term the summand is the indicator of the maximum less half the supplier indicator. The extra linear heights have mean zero. For a difference of two linear heights the normalized mean absolute value is twice the distance. One may integrate first over a finite interval containing all heights since the combined integrand vanishes outside. The coefficients of a common additive shift cancel.

Write $\bar x=k/d$ and $Z_j=\sum_{i\in U_j}(x_i-\bar x)$. Replacing the $x_i$ by their mean in the subtracted sum gives at least $d\min(\bar x,1/2)$. Since $\sum_j Z_j=0$, subtracting the centre flag from each supplier flag in the residual gives
$$
 A\le\sum_j\left[(b_j-c)Z_j-\frac a2|b_j-c|\right]
 \le\sum_j (|Z_j|-a/2)_+
 \le\min\left\{\sum_j Z_j^2/(2a),\sum_j|Z_j|\right\}.              \tag{11}
$$
The last bound uses $(|Z|-a)^2\ge0$. In particular $A\le0$ outside the output height range even when some suppliers are outside it. One group always gives nonpositive surplus.

Generate the partition by a uniform permutation of the letters into fixed slots. This is uniform on the unordered orbit, by symmetry. For fixed $G,t$ the population of indicators is fixed. Distinct centred draws without replacement have nonpositive covariance, as their sum vanishes and the off-diagonal covariances agree. Thus $\mathbb E_{\mathcal P}\sum_j Z_j^2\le d/4$. Cauchy–Schwarz also gives $\mathbb E_{\mathcal P}\sum_j |Z_j|\le\sqrt{dm}/2$. These estimates never condition on the supplier decisions, which may depend on the draws. The **adaptive** lemma proves this even for all flags and profiles in $[0,1]$.

Integrate only over the output range for an upper bound. By symmetry its normalized expected length is $2W$. This proves (8). All the finite cut patterns across all assignments can also be grouped by their joint indicator vector. The induced mixture, after division by $W$, has total mass two. This explains why the finite **obstruction** lemma allows arbitrary weighted profiles with total mass at most two.

## 3. Counting, pruning and a sharp example

If the orbit has size $M$, the sum in (7) is at least
$$
 M\,2^{-w\mathbb E_{\mathcal P}g(\mathcal P)/W}
$$
by convexity. For the shape in (9), place $b$ rows of $m$ fixed letters into $m$ parts and fix the first row to name the parts. Each of the other $b-1$ rows can be permuted independently. Put the extra positions in the last part. This gives at least $(m!)^{b-1}$ different unordered partitions. Pairing $j$ with $m+1-j$ gives $(m!)^2\ge m^m$, and $m(b-1)\ge d/4$. This proves (9).

**How much pruning is allowed?** For a retained fraction $\alpha>0$ of any orbit, (7) is still impossible if
$$
 w\left(\min\{d/(4a),\sqrt{dm}\}
           +\sqrt{8d\ln(1/\alpha)}\right)\le\log_2(\alpha M).       \tag{12}
$$
To see this take as a majorant $F(\pi)$ of $g/W$ the integral of the middle sum of positive parts in (11), in the same normalized units. It has the mean bound (8). A transposition of two letters changes at most two group sums by at most one apiece. Thus $F$ changes by at most four. Expose the random permutation one entry at a time. Conditional expectations for two possible next entries differ by at most four, by coupling the completions by that transposition. The martingale increments therefore lie conditionally in intervals of length at most four. The exponential moment bound for such an increment of conditional mean zero is $\exp(2\lambda^2)$. For instance, the second derivative of the log moment generating function is a variance in the same interval, at most four. Integrate twice and iterate over the $d$ entries.

Jensen on the retained event now shows its conditional mean exceeds the unconditional mean by at most $2d\lambda+\ln(1/\alpha)/\lambda$ for any $\lambda>0$. Optimizing gives (12) with the same convexity argument as before. Thus for $w\le K\log_2 d$, $a\ge 16K$ and the shape in (9), one can retain as little as
$$
 \alpha\ge \exp\left(-c_K d(\log_2 m/\log_2 d)^2\right)
$$
for a sufficiently small $c_K>0$ and still have failure for every $2\le m\le d/2$. The first term in (12) times $w$ is at most $d\log_2 m/32$ for large $d$ by the same split at $\sqrt d$. The square-root term and the log loss in $M$ can each be bounded by another $d\log_2 m/32$.

**Two groups show the scale matters.** Take $d$ a power of two, $q=d$, $a$ fixed positive and $m=2$ with equal halves. Put half the letters at $+1$ and half at $-1$ on a line. Retain only the partitions where one group contains $d/4+u$ positive letters, with $u=\lceil d/w+a\rceil$. Put that supplier at $+1$, the other at $-1$ and the centre at zero. Now $W=2$ and the top-half contribution is $d$. The output distances sum to $d-4u$ and the label toll is $2a$ for labels of price $a$ each, giving $g/W=2u-a$. Thus even the entire retained sum is at most $2^{d-w(2u-a)}<1$.

Its fraction of all unordered half partitions is exactly
$$
 \frac{2\binom{d/2}{d/4+u}^2}{\binom d{d/2}}
   =\exp(-\Theta(d/w^2)).
$$
For example, divide the binomial by the central one, take logs of the ratios $(d/4-j+1)/(d/4+j)$ for $1\le j\le u=o(d)$ and sum. The lost logarithm is $\Theta(u^2/d)$ and the central coefficients contribute only $O(\log d)$ by the binomial sum bound. For fixed sufficiently large $a$ this matches the order of the pruning exponent just proved. It demonstrates why a claim about arbitrary exponentially thinned families would be false. It supplies no decomposition of a circuit restricted to that subfamily.
