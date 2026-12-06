# Logarithmic Hausdorff measures of infinite satellite tuning angles

For the quadratic Mandelbrot set, take an infinite chain of immediate satellite bifurcations starting at the main cardioid. We measure the limits of the two characteristic **external angles** in turns, with the usual angular distance. The union of these angles has ordinary Hausdorff dimension zero, as follows also from Bruin–Schleicher’s Proposition 2.10. The finer gauges $h_s(r)=(\log_2(1/r))^{-s}$ distinguish the following sets. Write $D(F)=\inf\{s>0:\mathcal H^{h_s}(F)=0\}$, and $P_n=q_1\cdots q_n$ for the absolute period after rotations $p_i/q_i$ in lowest terms. Each row denotes the angle set arising from the specified addresses. An eventual restriction gives a countable union over finite initial addresses. The covers include both endpoint limits. The lower estimates already hold for the lower limit alone. [Bruin–Schleicher, Proposition 2.10](https://arxiv.org/pdf/1205.2544)

**Theorem (satellite angle measures).**

| Infinite satellite addresses | $D$ | Measure at the indicated exponent |
| --- | --- | --- |
| All addresses | $\sigma$, where $\zeta(\sigma-1)=2\zeta(\sigma)$, $2.47<\sigma<2.48$ | zero |
| $q_n\le B$ at every step, $B\ge3$ | $\sigma_B$, where $\sum_{q=2}^B\varphi(q)q^{-\sigma_B}=1$ | positive and finite |
| $\limsup q_n=\infty$ | $\sigma$ | zero |
| $q_n\to\infty,\ p_n\le q_n^\beta$ eventually, $0\le\beta\le1$ | $1+\beta$ | infinite, also on the subset of landing rays |
| $p_{n+1}\in\{1,q_{n+1}-1\},\ q_{n+1}\ge P_n^\tau$ eventually, $\tau>0$ | $1/(1+\tau)$ | infinite |
| $p_{n+1}\in\{1,q_{n+1}-1\},\ q_{n+1}\ge q_n^a$ eventually, $a>1$ | $1/a$ | infinite |

In particular the one-entry subclass of Cheraghi–Shishikura’s quadratic-growth class, with $q_1\ge N$ and $q_{n+1}\ge q_n^2$ throughout, has logarithmic dimension exactly $1/2$, infinite critical measure and zero logarithmic capacity. Their parameter rigidity theorem supplies the dynamical significance of this class. At the opposite extreme, already the escaping rotations $1/q_n$ carry a finite-energy probability on landing angles and have infinite $h_1$-measure on those angles.

## Reusable core & next barrier

Two length-$P$ binary cylinders cover every continuation of an address. Children of relative denominator at most $Q$ have distinct rational wake endpoints and gaps greater than $2^{-2PQ}$. In the cusp direction, *all* children $1/q,\ q\ge L$, fit in one cylinder of length $2^{-P(L-2)}$. These three facts convert the period count into upper covers, probability bounds on arbitrary short intervals, and a strict saving at the critical gauge. For the relative-growth class the appropriate branch weight is $(Pq^a)^{-1/a}$, which depends on the last denominator $q$ as well as the absolute period $P$.

The estimates concern angles. To deduce new cases of local connectivity one needs control of parameter-plane impressions or a shrinking parameter nest. In particular the fast classes have zero logarithmic capacity, so a capacity-almost-everywhere landing theorem gives no information on their individual rays. Dudko's Problem 4.3 asks for geometric bounds in the remaining unbounded satellite cases. [Dudko, §4.4, Problem 4.3](https://arxiv.org/pdf/2512.24171)

## The angular model

Work in $[0,1]$. Identifying its endpoints preserves the measures in the table, by splitting at $1/2$ into two isometric arcs. A reduced internal angle $u=p/q\in(0,1)$ specifies a child of relative period $q$. Write $A_u,B_u$ for the $q$-bit words of its two characteristic angles, in increasing order, expressed by periodic repetition. At the empty word take $A=0,B=1,P=1$. To append $u$ to $w$, replace each 0 and 1 of $A_u,B_u$ by $A_w,B_w$, respectively. The resulting words $A_{wu},B_{wu}$ have length $P(w)q$. Douady's tuning theorem identifies their repetitions with the actual characteristic angles of the finite satellite. [Douady, §§6–7, Theorems 1–2](https://websites.umich.edu/kochsc/douady.pdf)

Let $K_w$ be all binary values obtained by concatenating $A_w,B_w$ indefinitely. This compact set has extremal points $. \overline{A_w},.\overline{B_w}$ and contains $K_{wu}$. For an infinite path write $w_n$ for its length-$n$ prefix. Define its angles to be $\bigcap_n K_{w_n}$. They are precisely the limits of the lower and upper characteristic angles. Indeed the extrema are monotone, and each $K_w$ is contained in two dyadic intervals of length $2^{-P(w)}$, one meeting each extremum. As $P(w_n)\ge2^n$, the intersection contains at most two points. We denote the union of these intersections by $E$. Selecting the lower limiting angle gives a measurable map from paths to $E$, as a pointwise limit of finite-prefix functions. In all lower bounds below we push the specified path probability forward by this map.

Here are the two geometric estimates needed in addition to the binary cover.

* **Separation.** Different first-level satellite wake intervals are strictly disjoint. In Douady's Theorem 1 the jump at $p/q$ is $1/(2^q-1)$. The interval between any two jumps contains another positive jump. Substitution by ordered equal-length blocks preserves strict lexicographic order, hence strict order of these periodic endpoint angles. All endpoints at children of relative denominator $q$ of $w$ have denominator dividing $2^{P(w)q}-1$. If all the children under consideration have $q\le Q$, the gap between any two of their closed wake intervals is greater than $2^{-2P(w)Q}$, by subtraction of distinct rationals.
* **Clustering.** For $1/q$ the two words are $0^{q-1}1$ and $0^{q-2}10$. Indeed Douady's lower angle sums $2^{-k}$ over pairs $0<j/k<1/q$, counting unreduced pairs. Summing first over $k>jq$ gives $\sum_{j\ge1}2^{-jq}=1/(2^q-1)$. Adding the jump gives the upper angle. All continuations through $1/q,\ q\ge L\ge3$, therefore share the prefix of $L-2$ copies of $A_w$, of binary length $P(w)(L-2)$.

In particular, short prefix intervals are available even when the entire interval between the two characteristic angles is long. No uniform shrinking of those wake intervals is required.

## Passing from addresses to arbitrary intervals

**Interval lemma.** Consider a finitely branching probability tree, possibly with different allowed denominators at every node. Let $Q(w)$ bound all its child denominators, let $m(w)$ denote prefix probability, and put $T(w)=2P(w)Q(w)$. Let $\mu$ be the image of the path probability under the lower-angle selection. For $t>0$ and a selected angle $x$, follow its path to the first prefix $w$ with $T(w)\ge t$. Every $K_{wu}$ lies in its closed wake interval. Different paths therefore yield disjoint angle sets, by separation at their first disagreement. At every earlier split an interval of diameter at most $2^{-t}$ containing $x$ cannot reach another allowed child. Consequently every such interval $I$ has
$$
                 \mu(I)\le m(w),\qquad t\le 2P(w)Q(w).
$$
The same reasoning applies to intervals meeting the image by choosing a point in the intersection. The depth of this first prefix tends to infinity uniformly as $t\to\infty$, since each bounded number of levels contains only finitely many nodes. This also works below a fixed initial prefix. Thus a uniform bound $\mu(I)\le C t^{-s}$ gives positive $h_s$-measure by summing over any cover. A uniform $o(t^{-s})$ bound gives infinite $h_s$-measure on every set of full $\mu$-mass. All covers below have arbitrarily small maximal diameter.

## All satellites and sporadically large denominators

Write $F(s)=\sum_{q\ge2}\varphi(q)q^{-s}$. For $s>2$, the divisor identity $\sum_{d\mid n}\varphi(d)=n$ and absolute convergence give $1+F(s)=\zeta(s-1)/\zeta(s)$. As $s$ decreases to 2, $F(s)$ tends to infinity, and $F(3)<1$ since $\zeta(2)<2$ and $\zeta(3)>1$. Strict decrease gives the unique root $F(\sigma)=1$. The exact verifier tightens the bracket to $(2.47,2.48)$ by summing $(n-2)n^{-s}$ and enclosing its decreasing tail between two integrals. The finite-alphabet roots increase to $\sigma$ by monotone convergence. Single letters have multiplicity $\varphi(q)$, as in D'Souza's formula for fixed-period component counts. [D'Souza, Corollary 2.2 and Theorem 2.3](https://arxiv.org/pdf/2112.08446)

The two intervals at each level-$n$ word give cover cost at most $2F(s)^n$, with the corresponding truncated sum for a finite alphabet. For $q\le B$, assign each letter probability $q^{-\sigma_B}$. Then $m(w)=P(w)^{-\sigma_B}$, and $Q=B$ in the interval estimate gives $\mu(I)\le (2B)^{\sigma_B}t^{-\sigma_B}$. Thus the critical finite-alphabet measure is positive and finite. At every $s<\sigma_B$, $h_s/h_{\sigma_B}\to\infty$ at zero, giving infinite measure. Exhausting the alphabets yields $D(E)=\sigma$.

At $s=\sigma$, assign each unrestricted letter weight $q^{-\sigma}$. Fix $L\ge4$, and mark the letters $1/q$ for $q\ge L$, of total probability $b=\sum_{q\ge L}q^{-\sigma}$. Start testing for a mark after any depth $N$. At each surviving prefix $w$, cover all marked continuations by the *single* interval from clustering, of cost $m(w)(L-2)^{-\sigma}$. After $k$ steps cover the unmarked remainder by the two ordinary intervals per prefix. The total cost is at most
$$
        (L-2)^{-\sigma}\sum_{j=0}^{k-1}(1-b)^j+2(1-b)^k .
$$
All diameters are at most $2^{-2^N}$. Let $k,N\to\infty$. Since $b\ge L^{1-\sigma}/(\sigma-1)$, the bound is $O(1/L)$. This proves $\mathcal H^{h_\sigma}(E)=0$.

For $\limsup q_n=\infty$, fix $B\ge3$ and use its finite-alphabet law except that the generation $j^2$ has the single letter $1/(j+2)$. Through depth $n$ the forced factors contribute $O(\sqrt n\log(n+2))$ to $\log P_n$. Since $P_n\ge2^n$, the prefix mass is $P_n^{-\sigma_B+o(1)}$ uniformly. Here $Q(w)\le B+n+3=P(w)^{o(1)}$ at large depth, so the interval estimate gives every exponent $s<\sigma_B$. Taking $B\to\infty$ proves the third row.

## Persistent escape and landing rays

Suppose $q_n\to\infty$ and eventually $p_n\le q_n^\beta$, with $0\le\beta\le1$. Write $d=1+\beta$. For $s>d$, choose $J$ so large that $\sum_{q\ge J}q^{\beta-s}<1$. Below any prefix after which both restrictions $q\ge J,\ p\le q^\beta$ hold, the two-interval covers now decay geometrically in total cost. A countable union over prefixes gives the upper bound.

For the lower bound use windows $j\le q<Kj$, $p\le q^\beta$ at successive generations $j=j_0,j_0+1,\ldots$. We can fix $K$ and $j_0$ so that the sum $S_j$ of $q^{-d}$ over all allowed reduced letters is at least 2 in every window. Indeed for $b\le q<2b$ count $1\le p\le M=\lfloor b^\beta\rfloor,\ p<q$. At most one boundary pair has $p=q$. The number of noncoprime pairs is at most
$$
 \sum_{k=2}^{M}(b/k+1)M/k\le bM(\zeta(2)-1)+O(M\log(2M)).
$$
As $\zeta(2)<2$, a fixed positive fraction of $bM$ pairs survives for large $b$, including when $M=1$. Each dyadic band contributes at least a fixed positive constant to $S_j$. Concatenating enough dyadic bands gives the asserted window.

Normalize the weights $q^{-d}$ at each generation. At depth $n$, $m(w)\le2^{-n}P(w)^{-d}$, and $Q(w)\le K(j_0+n)$. The interval estimate gives
$$
             \mu(I)\le C\,2^{-n}(j_0+n)^d\,t^{-d}.
$$
It implies infinite critical measure. It also gives finite logarithmic energy, even when $d=1$. Indeed $t\le 2P(w)K(j_0+n)$ implies $\log t=O((n+1)\log(n+2))$, so $n\ge c\sqrt{\log t}$ for large $t$. In a ball of radius $2^{-t}$ replace $t$ by $t-1$ to account for its diameter. The bound for ball masses is $C t^{-d}\exp(-c'\sqrt{\log t})$, integrable in $t$ near infinity. Layer-cake integration gives $\iint\log^+(1/|x-y|)\,d\mu(x)d\mu(y)<\infty$. For circular distance one can fix the first letter throughout this construction, so its support is in a compact subinterval of $(0,1)$. All estimates change by constants only. Chord distance on the unit circle is comparable to circular turn distance, so their logarithmic kernels differ by a bounded term.

The parameter uniformizing map has radial limits outside a set of logarithmic capacity zero (Beurling's theorem, in precisely this application in Smirnov's proof of Theorem 4). Every set of positive $\mu$-mass supports a normalized restriction with finite energy. Hence $\mu$-almost every constructed ray lands. The same uniform small-interval bound proves infinite $h_d$-measure on the landing subset. [Smirnov, pp. 348–349](https://www.unige.ch/~smirnov/papers/symbolic-j.pdf)

## Two fast cusp laws

Throughout this section each constrained rotation is $\pm1/q$ modulo one. Symmetry about $1/2$ exchanges the two first-level characteristic angles of $1/q$ with the reflected pair of $(q-1)/q$. The negative cusp therefore shares a prefix of $L-2$ copies of $B_w$ after tuning. Grouping the two signs uses at most two intervals, and summing over signs multiplies a one-generation weight sum by at most two. Every lower bound below uses only the positive sign. We may fix any finite initial prefix. Whenever a lower bound needs the current period or last denominator large, we choose such a prefix. In particular all uses of clustering below have $L\ge3$.

**Growth relative to the absolute period.** Let $q_{n+1}\ge P_n^\tau$, $\tau>0$, eventually. At a prefix of period $P$ the entire allowed next generation fits by clustering in at most two intervals of binary prefix length $P(\lceil P^\tau\rceil-2)$. At large $P$ the $h_s$-cost is $O(P^{-(1+\tau)s})$. For $(1+\tau)s>1$ take $J$ with $2\sum_{q\ge J}q^{-(1+\tau)s}<1$. Periods diverge, so after a countable choice of prefix all subsequent $q$'s exceed $J$. Summing these grouped intervals at depth $n$ gives a geometrically decaying bound. For the reverse estimate take a finite window $\lceil P^\tau\rceil\le q<K\lceil P^\tau\rceil$ and weights $1/q$. Fix $K$ so that their sum exceeds 2 at large $P$, by the integral comparison with $\log K$. After normalization $m(w)\le C2^{-n}/P(w)$, while $t\le C_K P(w)^{1+\tau}$ at the first prefix in the interval estimate. The critical measure is therefore infinite.

**Growth relative to the last denominator.** Suppose $r=q_{n+1}\ge q_n^a$, $a>1$, eventually. At a prefix of period $P$ and last denominator $q$, grouping the whole next generation costs at most $C_s V_s(P,q)$, where $V_s(P,q)=(Pq^a)^{-s}$. For one sign the child-to-parent sum of these weights is
$$
 \frac{\sum_{r\ge\lceil q^a\rceil}V_s(Pr,r)}{V_s(P,q)}
       =q^{as}\sum_{r\ge\lceil q^a\rceil} r^{-(a+1)s}.
$$
For $s>1/a$ it is $O(q^{a(1-as)})$, so even its double is less than $1/2$ for large $q$. Below each fixed prefix the cover cost decays geometrically with depth. The countable union over prefixes gives the upper bound. At $s=1/a$, restrict the sum to $\lceil q^a\rceil\le r<K\lceil q^a\rceil$. Integral comparison gives the limit $a(1-K^{-1/a})$ as $q\to\infty$. Choose $K$ so that this exceeds 1. Normalize these child weights at each parent. Their sum before normalization exceeds $c V_{1/a}(P,q)$ with $c>1$ uniformly for large $q$, so $m(w)\le Cc^{-n}V_{1/a}(P,q)$. The interval estimate gives $t\le C_K Pq^a$ and the resulting $o(t^{-1/a})$ proves infinite critical measure. This argument allows any fixed sufficiently large starting denominator and keeps the growth constraint at *every* later step.

For $a=2$ choose $q_1$ above both the construction threshold and the absolute constant $N$ in Cheraghi–Shishikura's Theorem D. Theorem D gives $\operatorname{diam} M(w_n)\le C\lambda^n$, $0<\lambda<1$, for every address in their class $QG_N$, where $M(w_n)$ is the parameter locus with the indicated finite satellite renormalizations. The paragraph following the theorem specializes its modified continued fractions to one entry per rotation. These one-entry types are precisely the signed rotations $\pm1/q_i$ with the stated initial threshold and $q_{i+1}\ge q_i^2$ throughout. This gives the claimed sharp size within the class with their shrinking parameter nests. Both fast laws have $D<1$, hence $\mathcal H^{h_1}=0$ and logarithmic capacity zero. Indeed any finite-energy probability has bounded logarithmic potential on a subset of positive mass. Restricting to that subset gives a mass bound $C/\log(1/r)$ on small intervals meeting it, contradicting zero $h_1$-measure. [Cheraghi–Shishikura, §1, Theorem D and the following paragraph](https://www.ma.imperial.ac.uk/~dcheragh/Research/2015-2.pdf)

## Sources and verification

[Primary-source comparisons and independent mathematical audit](audit.md) · [Uncached venue checks](prior-work.md) · [Exact finite verifier](verify_satellite_angles.py). The dimension and energy conclusions follow from the arguments above. The verifier exercises the finite identities and geometric inputs.
