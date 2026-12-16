# Cluster tests of degree-four color moments

This note continues [the disk-based local construction](three-point-obstruction.md), using its notation. The construction which scales all three complementary-pair maxima by a common factor matches the all-distant limit, but not the limits with some positions fixed. No choice of a common factor, even depending on the four-point set, can pass degree-four positive semidefiniteness with the prescribed triple marginals. A split-dependent allocation passes those three cluster limits but fails a fourth test using two short pairs widely separated from each other.

## Two fixed points

Keep distinct \(x,y\) fixed and let \(z,w\) be independent uniform in a growing square. Set \(p=k a_{\{x,y\}}\), the fixed pair's probability of sharing a color. Any degree-four positive-semidefinite extension must have the following mean two-pair partition probabilities in the limit:
\[
 t_{xy|zw}=d(1-d)p,\qquad
 t_{xz|yw}=t_{xw|yz}=d^2(1-p).
\]

To prove this, replace sampling \(z,w\) by independent draws from a large independent sample in the square, incurring a vanishing collision error as in the preceding note. In its notation, \(\|D_i^2-dD_i\|_{\mathcal E}\) tends to zero in sample mean. Also
\[
 \|(D_i-d)X_{x,i}\|_{\mathcal E}^2
 =\mathcal E[(D_i-d)^2X_{x,i}]\ \longrightarrow\ 0
\]
in sample mean. After Boolean reduction this uses only the known single-color triple moments. In the actual disk process the event \(X_{x,i}=1\) requires the pattern to be active, and the sample density tends uniformly in box mean and sample variance to \(d\) on active patterns. The same argument applies at every fixed point. For a crossed pairing, replace each factor \(D_iX_{x,i}\) by \(dX_{x,i}\), and \(D_jX_{y,j}\) by \(dX_{y,j}\) for distinct \(i,j\), using Cauchy–Schwarz on degree-two vectors. Sum over distinct labels. For the direct pairing, the summand for fixed equal label \(i\) is \(\mathcal E[X_{x,i}X_{y,i}\sum_{j\ne i} D_j^2]\). Replace the squares by \(dD_j\), use \(\sum_{j\ne i}D_j=1-D_i\), and then replace \(D_iX_{x,i}\) by \(dX_{x,i}\). Summing over \(i\) gives the direct formula.

For comparison, the limits of the complementary-pair maxima \(m_{ab|cd}=\min(\pi_{\{a,b\}},\pi_{\{c,d\}})\) are
\[
 m_{xy|zw}\longrightarrow\min\{p(1-d)^2,\ d(1-2d+dp)\},\qquad
 m_{xz|yw},m_{xw|yz}\longrightarrow d(1-d)(1-p).
\]
Here convergence in mean follows by the two-independent-pattern calculation of the preceding note: for a fixed pattern at \(x,y\), insert its corresponding bounded indicator in the first mean and the two independent indicators in the second mean. The generic product-torus spatial limit for the remaining sample points is unchanged. Equivalently, the limiting four-point membership statistics come from the active fixed pair, with probabilities \(dp,d(1-p),d(1-p),1-2d+dp\), and independent Bernoulli-\(d\) remote memberships; divide the resulting exact-block probabilities by \(d\).

If \(d<p<1\), the crossed probabilities require any common multiplier \(\alpha\in[0,1]\) to have mean tending to \(d/(1-d)\), since the crossed maximum tends in mean to a positive constant. The same multiplier would then give the direct pairing a mass smaller than its required limit by
\[
 \frac{d}{1-d}(1-2d)(p-d)>0.
\]
This hypothesis is realized by \(|x-y|=1/2\): only the unshifted lens contributes and \(p=(\pi/4)^{-1}\ell(1/2)=2/3-\sqrt3/(2\pi)\), approximately \(0.3910\), while \(d\) is approximately \(0.2267\).

## Three fixed points and a split-dependent allocation

Keep a triple \(T\) fixed and let the fourth point be a remote uniform draw. In any degree-four extension, conditional on a labeled partition of \(T\) of positive probability, the remote point must join each present label with probability \(d\). This is the same null-vector test: place \((D_i-d)X_{x,i}\) at one fixed point \(x\) carrying the designated label, and pair with the product of the other two fixed indicators. The remaining mass is distributed among absent labels by label symmetry: if there are \(b\) present labels, each absent label receives probability \((1-bd)/(k-b)\). This is a genuine conditional probability distribution since \(b\le3\). Its single-label moments are the required cluster limits: a fixed subset with the remote point gains a factor \(d\) (the active pattern has spatial density \(d\)), and the remote marginal is uniform. In particular the split pairing a fixed pair \(\{x,y\}\subset T\) together and the last fixed point with the remote point must have limiting probability \(kd(a_{\{x,y\}}-a_T)\).

All three regimes (four remote points, a fixed pair and two remote points, a fixed triple and one remote point) can be matched by the following alternative allocation on every four-point set. For each complementary pair of blocks \(B,B'\) of size two, let \(r_B,r_{B'}\) be their internal lengths and put
\[
 \omega=\frac{1+r_{B'}^2}{2+r_B^2+r_{B'}^2},\qquad
 w^0_{B|B'}=\min\!\left(m_{B|B'},\,\frac{d}{1-d}(\omega\pi_B+(1-\omega)\pi_{B'})\right).
\]
If \(F_0-\sum w^0>1\), distribute exactly \(F_0-\sum w^0-1\) extra mass among the three splits, proportionally to the remaining capacities \(m-w^0\); otherwise leave them unchanged. This is feasible from the earlier inequality \(F_0-\sum m\le1\). The resulting masses define a valid four-point law by allocating the remaining one-pair and singleton partitions as before.

For four remote points the two exact-block masses in each complementary pair approach the same constant, yielding the earlier all-distant split limit. For a fixed pair and two remote points, \(\omega\) selects the fixed pair in the direct split in probability; in either crossed split the two masses have the same limit. The clipping never cuts below the required limits: for the direct split, \(d(1-d)p\) is at most each of \(p(1-d)^2\) and \(d(1-2d+dp)\) for \(0\le p\le1\); for the crossed split use \(d<1/2\). The limiting mass used by nonsingleton partitions is \(5d-6d^2+p(1-5d+6d^2)\le1\). This follows by expanding the limiting membership probabilities; its coefficient of \(p\) is \((1-2d)(1-3d)>0\), and the value at \(p=1\) is \(1\).

For a fixed triple and a remote point, one block in each split is a fixed pair. Its exact-block mass tends to \(k(1-d)(a_{\{x,y\}}-a_T)\). The candidate allocation before clipping therefore tends to the required mass \(kd(a_{\{x,y\}}-a_T)\); clipping does not reduce it because the conditional labeling rule proved above is already feasible with those exact-block limits. The convergence of exact-block probabilities with one remote point follows by the same first- and second-mean argument for the two independent patterns. In every regime the added mass in the final correction tends to zero, since the limiting initial assignment has total nonsingleton mass at most one. These statements impose no positive-semidefinite guarantee beyond the indicated cluster limits.

## A two-cluster test defeats this allocation as well

Fix a pair \(x,y\) of separation \(1/2\), and take the second pair \(z,z+u\) with \(|u|=1/2\) and \(z\) uniform in a growing square. If degree-four positivity holds **and all single-color moments through four points equal those of the disk process**, the direct split of the two pairs has limiting probability \((1-d)p^2\), where \(p=2/3-\sqrt3/(2\pi)\) as above.

Indeed, the spatial average \(\overline A_i(u)\) of \(X_{z,i}X_{z+u,i}\) satisfies \(\|\overline A_i(u)-p D_i\|_{\mathcal E}\to0\) in sample mean. Its squared seminorm involves only single-color moments through four, so is evaluated in the actual disk process. On the empty event both fields average to zero. For an active pattern, the average of its two-point indicator is \(dp\) independently of its orientation, since a displacement of length \(1/2\) overlaps only the corresponding disk, and the one-point average tends to \(d\). The growing-box and sample variance bounds apply to both averages. Therefore for each fixed-pair label \(i\), one may replace \(\sum_{j\ne i}\overline A_j(u)\) by \(p(1-D_i)\) in its expectation against \(X_{x,i}X_{y,i}\), by Cauchy–Schwarz. Using again the null-vector identity at \(x\) gives \(p(1-d)a_{\{x,y\}}\) per color. Summing yields the claimed limit.

For the split-dependent allocation, put \(a=1-2d+dp\). The exact-block limits come from two independent pair membership distributions \((a,d(1-p),d(1-p),dp)\), with the resulting pattern probabilities divided by \(d\). The independence here follows by translation averaging for the second pair conditional on the active pattern and the fixed pair; mean-square concentration again follows from taking two independent patterns. In their product period tori the joint local pair membership averages factor, with each conditional marginal independent of orientation because \(|u|=1/2\). The direct split capacity is \(pa\), the other two are \(d(1-p)^2\), and the limiting \(F_0\) is \(2p+d(2-p)(2-3p)\). In each split the two complementary block masses have the same limit, so all the initial weights are \(d/(1-d)\) times their capacities. With \(0.226<d<0.227\), \(0.390<p<0.392\), one checks that \(F_0-\sum w^0<0.97\), hence the final mass correction tends to zero. The allocation's limiting direct split probability is thus \(dpa/(1-d)\), approximately \(0.07282\), instead of the positive-semidefinite requirement \((1-d)p^2\), approximately \(0.11822\). Their difference is \(p(1-2d)(p-d)/(1-d)>0\). This rules out the proposed rule, but not other four-point completions with the disk-based single-color moments.

There is an independent constraint on the crossed split joining the first points of the two parallel pairs, using only the single-color triple data. In a large sample of centers define \(H_{ij}=\operatorname{avg}_z X_{z,i}X_{z+u,j}\) for \(i\ne j\), and \(D_i=\operatorname{avg}_z X_{z,i}\). Put \(\mu=(1-p)/(k(k-1))\). Then \(\mathcal E H_{ij}=\mu\), and \(\mathcal E[H_{ij}D_i]\) and \(\mathcal E[H_{ij}D_j]\) both tend in sample mean to \(d\mu\). For \(i\), pair the null vector \((D_i-d)X_{z,i}\) with \(X_{z+u,j}\) and average. For \(j\), use the null vector at \(z+u\) with the same density \(D_j\). In both cases its expected squared norm tends uniformly to zero, by the same active-pattern variance argument (the point at which one conditions need not be inside the sample). Use an independent center sample for the \(D\) averages if the two sets of averaged indices would otherwise coincide; collision terms then vanish or have error \(O(1/n)\). From the two-point data and one-hot identity, the variance of \(D_i+D_j\) tends to \(2(kd-1)(k-2)/(k^2(k-1))\), and its mean is \(2/k\). Positive semidefiniteness after projecting \(H_{ij}\) onto \(1,D_i+D_j\) therefore gives
\[
 \liminf \mathbb E_F\mathcal E[H_{ij}^2]\ \ge\
 \mu^2\left(1+\frac{2(k-1)(kd-1)}{k-2}\right).
\]
One way to justify taking the limit is to use the limiting optimal projection coefficient as a fixed real number, expand the resulting square before taking sample averages, and use the limits just derived. Summing over ordered distinct \(i,j\) bounds the oriented crossed split probability by
\[
 \liminf \Pr\bigl(\{x,z\}\mid\{x+u,z+u\}\bigr)
 \ \ge\
 \frac{1+2(k-1)(kd-1)/(k-2)}{k(k-1)}(1-p)^2 ,
\]
with \(x,z\) sampled independently in the large square and the probability taken over both coordinates and the local labels. Distinct sample-index restriction has vanishing error. This lower bound is \((d/2-1/20)(1-p)^2\) for six colors. The proposed split-dependent rule gives \(d^2(1-p)^2\), strictly smaller since \(0.226<d<0.227\). In applying the preceding two-cluster calculation when both centers are random, its convergence is uniform over the choice of the first center: translation invariance reduces to a translated square for the second center, and the product-torus character bounds are uniform over the translation of that square. This is a second reason the rule fails, independent of the direct-split constraint based on preserving the single-color fourth moments.
