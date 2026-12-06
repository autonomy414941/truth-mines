# A batch-size phase transition for sign-invariant sparse PCA

How many consecutive samples must retain their relative coordinate signs to detect a sparse covariance spike? For a real flat spike of strength $\beta>0$ on $k$ coordinates, the threshold in the sparse PCA sample gap $k\log(d/k)\ll n\ll k^2$ is **$k/\beta^2$ samples per batch**. Below any fixed fraction of this threshold, even unlimited computation on the batchwise sign orbits loses the signal. Above it by a fixed fraction, an exhaustive scan over coordinate sets detects the spike, and scoring individual coordinates on fresh batches recovers the entire support. The impossibility extends through the threshold and into a shrinking interval above it. This is a restriction on observations or statistics. General polynomial-time sparse PCA on fully observed samples remains open.

## Reusable core & next barrier

Randomizing the coordinate signs of each batch independently turns a fixed-support Wishart spike into independent signed spikes on the **same** support. In the likelihood second moment the two supports overlap once, while the sign overlap is redrawn every batch. Conditioning the latent Gaussian factors on typical lengths bounds the single-batch likelihood second moment uniformly on each fixed support below threshold for every fixed $\beta>0$. Conditional on a candidate support, the usual spiked-covariance outlier provides the opposite direction. An overlap entropy bound also gives the exact first-order cost in signed side information of recovering a prescribed support fraction. The next questions are the optimal shrinking window above threshold and the cost of retaining signed information when the encoder itself is limited to online memory or polynomial time. The theorem permits arbitrary computation and memory on the retained observations. An algorithm that keeps signed cross-batch correlations lies outside the lower bound.

## Experiment and results

There are $n=Bb$ independent rows in $\mathbb R^d$. Under the null each has law $N(0,I_d)$. Under the alternative each has law $N(0,I_d+\beta vv^\top)$, where $v$ has $k$ nonzero entries of magnitude $1/\sqrt k$ on a set $S$. Each of the $B$ prescribed batches has $b$ rows. A statistic is invariant if multiplying any column of any batch by $-1$ preserves its value. Independent randomization of the statistic is allowed. The entire orbit can be retained, equivalently the outer product of each length-$b$ column with itself. This includes all functions of these matrices, including searches over data-dependent candidate supports. Recovery means estimating the support; the original signs are unidentifiable on the orbits.

Assume $k\to\infty$, $k^2=o(d)$, $\log(d/k)=o(k)$, and fixed $\beta>0$. Write $a\ll b'$ for $a/b'\to0$ and let $r=\beta^2 b/k$. Detection impossibility means total variation from the null tends to zero for uniform $S$ on the orbit experiment. Thus the minimax sum of testing errors is at least $1-o(1)$. Recovery impossibility means every size-$k$ estimate has $|\widehat S\cap S|/k\to0$ in probability under the uniform prior. Positive results hold uniformly for every fixed support and sign pattern.

**Theorem (sample orders on either side).** Take $b/k\to c\in(0,\infty)$ with $\beta^2c\ne1$. Below each sample order in the table by a diverging factor, detection is impossible or the recovered support fraction vanishes, respectively. Above the corresponding order by a diverging factor, detection is consistent or the entire support is recovered with probability tending to one.

| Batch size | Detection | Support recovery |
| --- | --- | --- |
| $\beta^2c<1$ | $k^2\log(d/k^2)$ | $k^2\log(d/k)$ |
| $\beta^2c>1$ | $k\log(d/k)$ | $k\log(d/k)$ |

In particular subcritical and supercritical sign-invariant observations give opposite conclusions throughout $k\log(d/k)\ll n\ll k^2$. The constant in the batch threshold is exact for fixed limiting ratios. The entries determine the orders in $n$ up to constants. For example, at $d=\lceil k^2\log k\rceil$ with subcritical batches the detection and recovery orders separate as $k^2\log\log k$ and $k^2\log k$.

**Boundary.** For $k\log(d/k)\ll n\ll k^2$, if $r\to1$ and
$$
             n(r-1)_+^2=o\big(k\log(d/k)\big),                                      \tag{1}
$$
the total variation distance tends to zero and every size-$k$ estimate has overlap $o_P(k)$ under the uniform prior. This includes $b=\lfloor k/\beta^2\rfloor$. We give a one-sided bound in the shrinking window.

**Adaptive resets.** Suppose a stream reveals signed rows in a coordinate system with fresh independent hidden coordinate signs at each reset. The observer may reset before the next row based on the whole transcript, must reset after at most $m$ rows, and may remember everything it saw. If $\limsup\beta^2m/k<1$, the lower bounds in the first row of the table hold for every such policy. A policy attains the supercritical upper bounds whenever $\liminf\beta^2m/k>1$.

## Sign averaging and the overlap kernel

Independently flip every coordinate of every batch by a uniform sign. The null law is unchanged. Conditional on $S$, the alternative now has independent batches with independent uniform signs on $S$. This operation preserves every invariant statistic. Conversely a random representative of each orbit can be generated uniformly from the orbit alone, under either sign-averaged law. Bounds for the randomized full matrices therefore apply to the orbit experiment. In the positive direction all the statistics used below are themselves invariant.

There is also a consequence for unrestricted tests. Couple the original planted matrix $X$ to its independently batch-sign-randomized version $DX$. Whenever the sign-averaged mixture is $o(1)$ in total variation from the null, every binary test with false positive probability $o(1)$ and power $1-o(1)$ on the original planted prior satisfies $\Pr(\varphi(X)\ne\varphi(DX))=1-o(1)$. Indeed it accepts the alternative on $X$ with probability tending to one and on $DX$ with probability tending to zero. This necessary sensitivity applies even when the test uses all signed entries.

A randomized batch can be generated as
$$
  X=Z+\sqrt\beta\, u v_t^\top ,
$$
where $Z$ has independent standard normal entries, $u\sim N(0,I_b)$ and $v_t$ is the flat spike with fresh signs. All the draws are independent conditional on $S$. For $0<\delta\le1$ replace each $u$ by its law conditional on $\|u\|^2\le(1+\delta)b$. The resulting joint law, including $S$, is within $B\exp(-b\delta^2/8)$ in total variation of the original. This follows by coupling and the chi-square Chernoff bound. The conditioning preserves independent uniform directions and independent radii across batches.

For two independent support draws let $H=|S\cap S'|$. For $h=0,\ldots,k$ write $J_h$ for the sum of $h$ independent fair signs. Let $u,u'$ be independent truncated factors, independent of $J_h$, and define
$$
 K(h)=\mathbb E\exp\big\{\beta J_h\langle u,u'\rangle/k\big\}.
$$
The null cross moment of two likelihood ratios for Gaussian means $M,M'$ equals $\exp\langle M,M'\rangle_F$. Applying this entrywise and then integrating gives the exact truncated mixture identity
$$
               1+\chi^2(P_{\rm mix}\|P_0)=\mathbb E_H K(H)^B .                      \tag{2}
$$
For a **fixed** support $S$, the null second moment of the sign-mixture likelihood is $K(k)^B$. Importantly, the power $B$ is taken before averaging over $H$.

If $U$ is uniform on the unit $(b-1)$-sphere, then $\mathbb E e^{tU_1}\le e^{t^2/(2b)}$. Indeed the odd moments vanish and the $2j$-th moment is $(2j-1)!!/[b(b+2)\cdots(b+2j-2)]$, from the independent radius and direction of a Gaussian vector. Apply this at fixed radii and $J_h$, using $\|u\|\|u'\|\le (1+\delta)b$. With $\rho=(1+\delta)^2r$ one obtains
$$
 K(h)\le\mathbb E e^{\rho J_h^2/(2k)}
       \le(1-\rho h/k)^{-1/2}\quad\text{if }\rho h/k<1.                             \tag{3}
$$
The second inequality follows by introducing a standard Gaussian $G$: the first expectation equals $\mathbb E_G\cosh(\sqrt{\rho/k}\,G)^h$, and $\cosh x\le e^{x^2/2}$.

## Strictly subcritical batches

Choose fixed $\delta>0$ small enough to have $\rho\le\rho_0<1$ eventually. Convexity gives $-\log(1-\rho h/k)\le -(h/k)\log(1-\rho_0)$. With $C=-\frac12\log(1-\rho_0)$, equations (2)–(3) yield
$$
 1+\chi^2(P_{\rm mix}\|P_0)
 \le \exp\!\left\{\frac{k^2}{d}\big(e^{CB/k}-1\big)\right\}.                       \tag{4}
$$
Indeed for $x\ge0$, expand $(1+x)^H$ in factorial moments. The probability that $j$ fixed members of the first support belong to the second is $(k)_j/(d)_j\le(k/d)^j$ with falling factorials. Thus $\mathbb E(1+x)^H\le(1+kx/d)^k$. If $n\ll k^2\log(d/k^2)$, the exponent in (4) tends to zero. The truncation costs $o(1)$ since $b\asymp k$ and $B$ is polynomially bounded here under $\log(d/k)=o(k)$.

For recovery, in the truncated experiment,
$$
 I(S;X)\le \mathbb E_S D(P_{X|S}\|P_0)\le B\log K(k)\le CB.                       \tag{5}
$$
The first bound follows by subtracting the nonnegative divergence of the mixture; the second follows from Jensen under $P_{X|S}$. Under independent draws of $S$ and a size-$k$ estimate, the probability of overlap at least $\epsilon k$ is at most $\binom{k}{j}(k/d)^j$ with $j=\lceil\epsilon k\rceil$, by a union bound. For fixed $\epsilon>0$ this is at most $\exp[-\Omega_\epsilon(k\log(d/k))]$. Applying relative entropy data processing to this binary event, its true probability is at most $(I(S;X)+\log2)/\log(1/p)$ if $p$ is its probability under independence. This proves vanishing overlap when $n\ll k^2\log(d/k)$. Transfer the event probability back by the same joint total variation coupling.

**Matching diagonal tests.** Set $V_i=n^{-1}\sum_s X_{si}^2$. For each active coordinate $nV_i/(1+\beta/k)\sim\chi_n^2$, and for each inactive one $nV_i\sim\chi_n^2$. Inactive coordinates are mutually independent and independent of the active columns. With threshold $1+\beta/(2k)$, the null exceedance probability $p_0$ and the active miss probability are each at most $\exp(-c_\beta n/k^2)$ for large $k$, by the chi-square Chernoff bound. For detection compare the exceedance count to $dp_0+k/2$. If $n\gg k^2\log(d/k^2)$, then $dp_0=o(k^2)$, $p_0=o(1)$, and the expected active miss fraction tends to zero. Under the null the count has variance at most $dp_0$. Under the alternative the inactive count differs from its mean by $o_P(k)$, and Markov bounds the active misses, without independence between them. Both errors vanish. For recovery at $n\gg k^2\log(d/k)$ the expected inactive exceedances and active misses are each $o(k)$. In fact $\log d\le 2\log(d/k)$ eventually, so a union bound at the same sample order gives zero misses and zero false positives with probability tending to one. The $k$ largest $V_i$ recover the whole support.

## The critical batch and a one-sided window

Take $\delta=A\sqrt{\log k/b}$ with $A$ a sufficiently large fixed constant. In the gap $B=o(k)$, so the truncation error vanishes. When $r\to1$, $\rho\to1$. For $h\le k/2$, (3) gives $\log K(h)\le C_1 h/k$ for a numerical constant. The contribution from $0<H\le k/2$ to (2) is $o(1)$: the expectation of $e^{C_1 BH/k}$ tends to one by the factorial-moment bound and $\Pr(H=0)\to1$.

For $h>0$, the Chernoff bound for fair signs gives $\Pr(J_h=j)\le \exp[-h I(j/h)]$, where $I(x)=((1+x)\log(1+x)+(1-x)\log(1-x))/2$, with the endpoint values obtained by continuity. Since $I(x)\ge x^2/2+x^4/12$ on $[-1,1]$, summing over the $h+1$ possible values in (3)'s first bound yields
$$
 \log K(h)\le \log(h+1)+\tfrac34 h(\rho h/k-1)_+^2 .                              \tag{6}
$$
Indeed the supremum over $y\ge0$ of $a y/2-y^2/12$ is $3(a_+)^2/4$. Thus uniformly for $h\le k$,
$$
 B\log K(h)\le B\log(k+1)+O\!\left(n(r-1)_+^2+n\log k/k\right)
                 = o(k\log(d/k)) .
$$
Here $B=o(k)$, $\log(d/k)\ge\log k$ eventually, and (1) applies. The probability $H>k/2$ is $\exp[-\Omega(k\log(d/k))]$ by the subset union bound used after (5). Its contribution to (2) vanishes. This proves detection impossibility. The bound at $h=k$ in (5) proves the recovery claim.

## A spectral scan above the transition

For each $k$-subset $T$ define
$$
 F(T)=\frac1{B\sqrt b}\sum_{t=1}^B\|X_{t,T}\|_{\rm op}.
$$
The norm is invariant under separate column signs. If $|T\cap S|=h$, the restricted population covariance has one eigenvalue $1+\beta h/k$ and the rest equal to one. Put $\gamma=1/c$. For spike increment $a\ge0$ the limiting largest singular value divided by $\sqrt b$ is
$$
 f_\gamma(a)=
 \begin{cases}
 1+\sqrt\gamma,& a\le\sqrt\gamma,\\
 \sqrt{(1+a)(1+\gamma/a)}, & a>\sqrt\gamma .
 \end{cases}                                                                       \tag{7}
$$
This is the spiked sample-covariance eigenvalue limit, with the square root taken for singular values. It holds for arbitrary fixed population spike direction by Gaussian rotation invariance. [Baik and Silverstein, Theorems 1.1–1.3](https://jack.math.ncsu.edu/spike.pdf)

For fixed $a$, convergence also holds in mean: a fixed-radius net of both unit spheres and the one-dimensional Gaussian tail bound give a uniform second moment of $\|Z\|_{\rm op}/\sqrt b$ for $k/b$ bounded. In detail, $1/4$-nets of sizes at most $9^b,9^k$ bound the norm by twice the maximum bilinear form on the nets. The same bound up to $\sqrt{1+\beta}$ applies after the covariance deformation. The expected norm is nondecreasing in $a$: in a rotated column basis the row Gram matrix before normalization is $ZZ^\top+a Z_1 Z_1^\top$, with $Z_1$ the first column. For each fixed $\epsilon>0$, the expectations at $h=k$ and all $h\le(1-\epsilon)k$ are therefore separated eventually by a fixed positive amount, since $f_\gamma(\beta)> f_\gamma((1-\epsilon)\beta)$ when $\beta>\sqrt\gamma$.

For a fixed $T$, $F(T)$ is a Lipschitz function of the underlying independent Gaussian noises with constant $\sqrt{(1+\beta)/n}$. This follows from the operator-to-Frobenius norm bound and Cauchy–Schwarz over the $B$ independent sample blocks, using the covariance square root for each. Equivalently one may condition on all batch signs; the conditional mean depends only on $h$. Gaussian concentration and a union bound over $\binom dk\le(ed/k)^k$ imply that all $F(T)$ are within $o_P(1)$ of their means when $n\gg k\log(d/k)$. Hence any maximizer recovers a $1-o_P(1)$ fraction. Testing its value at the midpoint between $f_\gamma(0)$ and $f_\gamma(\beta)$ gives consistent detection.

**Exact support from fresh batches.** Use the scan on half the batches to obtain a pilot set $T$ with $|T\cap S|/k\to1$ in probability. The remaining number of batches is of order $B\gg\log d$, since $k^2=o(d)$ implies $\log d\le 2\log(d/k)$ eventually. For each coordinate $i$ and each fresh batch, take a unit top left singular vector $w$ of the columns indexed by $U=T\setminus\{i\}$. Score the coordinate by the fraction of these batches with $|w^\top X_i|>1$. The rank-one projection $ww^\top$ can be chosen using only the row Gram matrix, so the score is invariant. Output the $k$ largest scores.

Condition on the pilot and on any fixed signs. If $i\notin S$, its score is an average of independent Bernoulli variables of mean $p_0=\Pr(|N(0,1)|>1)$. If $i\in S$, put $a=\beta|U\cap S|/k$. Choose a fixed $\sqrt\gamma<a_1<\beta$. With probability tending to one over the pilot, $a\ge a_1$ simultaneously for all active $i$. Rotate the columns in $U$ so that the restricted spike is in the first direction. In that basis the first column is $\sqrt{1+a}\,Z_1$, and the other columns are independent standard Gaussian columns. The row Gram matrix is $G(a)=ZZ^\top+aZ_1Z_1^\top$. By the variational principle,
$$
 a(w^\top Z_1)^2\ \ge\ \lambda_{\max}(G(a))-\lambda_{\max}(G(0))
 \ \ge\ \lambda_{\max}(G(a_1))-\lambda_{\max}(G(0)).
$$
By (7) the last difference divided by $b$ converges in probability to $f_\gamma(a_1)^2-f_\gamma(0)^2>0$. The bound is uniform over good pilots and active coordinates because the reference Gaussian matrix has only two possible column counts, $k$ and $k-1$.

By Gaussian regression, conditionally on the columns in $U$, $w^\top X_i$ is normal with mean $\pm\sqrt{\beta a/[k(1+a)]}\,w^\top Z_1$ and variance $1+\beta/[k(1+a)]$. Indeed, in the rotated basis the only cross covariance of coordinate $i$ with $U$ is $\pm\sqrt{\beta a/k}$ with its first column. The absolute conditional mean exceeds a fixed positive constant with probability tending to one, since $b/k\to c>0$. The conditional variance tends uniformly to one. At every mean the exceedance probability is at least its value at zero mean, which is at least $p_0$ because the variance is at least one. By continuity in variance and strict increase with absolute mean at fixed variance, the active score has expectation at least $p_0+\eta$ for some fixed $\eta>0$ on every good pilot, eventually. Hoeffding's inequality across the independent fresh batches and a union bound over all $d$ candidates now separate every active score from every inactive score with probability tending to one. This uses the eigenvalue limit (7) alone.

The fixed-margin conclusions in the sample gap also hold without convergence of $b/k$. For $\liminf r>1$, fix $1/\beta^2<c_0<\liminf b/k$. Cut each original batch into complete subbatches of length $\lceil c_0k\rceil$ and discard the remainder. At least half the rows survive, and each subbatch column outer product is a principal submatrix of the original column outer product. Thus the supercritical scan can be run on these orbits. For $\limsup r<1$, take the deterministic reset policy with cap $m=b$ in the comparison below.

**Lower bounds even with all signs available.** Draw one uniform support and flat random signs, fixed over all $n$ rows. In the table $n\ge b\asymp k\to\infty$. Truncate the single latent $n$-vector at squared radius $2n$ with an $o(1)$ error. The sphere bound preceding (3), using $|J_h|\le h$, bounds the cross moment at overlap $h$ by $\exp(2\beta^2 n h^2/k^2)$. Write $D=d/k^2\to\infty$. For $1\le h\le k$, $\Pr(H=h)\le(e/(Dh))^h$. The function $\log(Dh/e)/h$ decreases for $1\le h\le k$ eventually. If $n\ll k\log(d/k)$, then $2\beta^2nh/k^2\le\frac12\log(Dh/e)$ throughout this range. Summing the nonzero-overlap terms bounds them by $\sum_{h\ge1}(e/D)^{h/2}=o(1)$. For recovery, giving the full signed spike to the likelihood comparison gives $I(S;X)\le n(\beta-\log(1+\beta))/2$ from the Gaussian divergence to the null and convexity. Equation (5)'s binary-event argument applies. The orbits are a function of the signed data, and their law given the support is the same for every fixed sign pattern. These lower bounds thus imply the second row's converse.

## Corollary on additional signed bits and partial recovery

For $k\log(d/k)\ll n\ll k^2$, take deterministic batches with $b/k\to c\in(0,1/\beta^2)$ or the boundary regime (1). Write $Y$ for the batch sign orbits of the original signed data $X$, and $N=\binom dk$. Give the decoder $Y$ and one of at most $2^t$ messages computed from **all** of $X$. The encoder and decoder may use unlimited computation. If $t/\log_2 N\to\alpha\in[0,1]$, the supremum of $\mathbb E|S\cap\widehat S|/k$ over such schemes tends to $\alpha$, for uniform $S$. In particular, retaining the orbits still requires $(1-o(1))\log_2 N$ extra bits to recover an asymptotically full fraction. This is a budget for unrestricted preprocessing at the encoder. One bit can already convey a binary detection decision.

For the converse take the event $E$ that all latent sample factors pass the radius cutoff used for (5) or (6). It is independent of $S$, has probability $1-o(1)$, and $I(S;Y\mid E=1)=o(\log N)$ by those bounds and data processing. The event and the orbits can be formed from the same latent realization of the fully signed data, since multiplying columns by signs preserves the orbits. On $E^c$ the entropy of $S$ is at most $\log N$. Thus $I(S;Y)\le I(S;Y,\mathbf1_E)=o(\log N)$. A $t$-bit message can add at most $t\log 2$ nats, even conditionally on $Y$ and independent shared randomness.

Put $J=k-|S\cap\widehat S|$. Given $\widehat S$ and $J=j$, the number of possible supports is $\binom{k}{j}\binom{d-k}{j}$. Its logarithm is at most $j\log(d/k)+O(k)$ uniformly in $j$, by $\binom{k}{j}\le 2^k$, $\binom{d-k}{j}\le(ed/j)^j$ for $j>0$, and $j\log(k/j)\le k/e$. Specifying $J$ costs at most $\log(k+1)$ more nats. Consequently
$$
 I(S;\widehat S)\ge\mathbb E|S\cap\widehat S|\log(d/k)-O(k),
 \qquad \log N=k\log(d/k)+O(k).
$$
The message bound and data processing give the claimed upper bound on expected overlap.

For achievability the fully informed encoder repartitions the signed rows into deterministic batches of a supercritical length $b'\asymp k$. Dropping the final incomplete batch costs only $O(k)$ rows. The spectral scan then recovers a set with $o_P(k)$ misses uniformly over all supports and signs. Take the largest $j\le k$ with $\binom dj\le 2^t$, encode any $j$ members of this estimate by their subset index, and fill the remaining positions at the decoder. For every fixed $0<q\le1$, $\log\binom d{\lfloor qk\rfloor}/\log N\to q$, so $j/k\to\alpha$, including the endpoints. At most $o_P(k)$ of the sent members are false. Boundedness gives the lower bound on expected overlap.

## Adaptive choice of reset times

An online policy chooses before each row whether to start a fresh independent uniform mask, and never sees the masks. It may use private coins and choose its final statistic from the entire transcript. For integers $L\ge m$, this experiment with $n$ rows is simulated, under **each** support and under the null, by at most $\lceil n/(L-m+1)\rceil$ independent length-$L$ batches conditional on the support, each with its own hidden mask.

At the beginning of each requested run, use the remaining rows of the current physical batch if at least $m$ remain. Otherwise retire it and open the next one. Multiply the rows in the new run by a fresh, independently chosen uniform coordinate mask, discarding that extra mask from the simulated transcript. A retired batch has served at least $L-m+1$ rows, and the final batch serves at least one. Conditional on the support, physical masks and preceding history, unused Gaussian rows have fresh independent randomness. Multiplying the current physical orientation by the new uniform mask makes the logical orientation uniform independently of the past. Exposing rows one at a time in this orientation gives the stipulated law even if the policy decides the length from their values. This is a randomized transformation of the physical data, independent of the parameter.

With $\limsup\beta^2m/k<1$, pick $L/k$ tending to a constant strictly between $\limsup m/k$ and $1/\beta^2$. The simulator uses $O(n+k)$ physical rows. Apply (4)–(5) to these deterministic batches. Conversely for a cap strictly above threshold one may take a fixed supercritical $b\asymp k$ and discard a last incomplete batch. No comparison for repeated access to previously masked rows is asserted.

[Primary sources and live literature search](prior-work.md) · [Independent derivations and verification](audit.md)
