# Tolerant Radon partitions and the range of the generalized McMullen formula

Every set of 117 points in affine 38-space admits a bipartition whose two convex hulls still meet after any two points are removed. More generally, the tolerant Radon number satisfies $N(d,2,t)=(2+o(1))d$ whenever $2\le t=o(d)$. The same counting argument disproves the formula in Hernández-Ortiz, Knauer and Montejano's Question 1.5 for uniform oriented matroids. At rank 78 and neighborliness 2 their proposed value is 116, whereas 117 is guaranteed even without realizability. At large rank we locate the entire interval of neighborliness degrees $k\ge2$ on which their formula holds. [Original question, §1.1](https://arxiv.org/pdf/2306.00414)

## Reusable core & next barrier

Deleting up to $t$ points from an affine two-coloring is equivalent, for strict separation, to changing up to $t$ signs. In a uniform oriented matroid the missing tope signs are exactly the dual topes. Counting Hamming balls around those signs controls low tolerance. At the opposite end, the covering radius of a rank-three dual tope set is determined by a signed halfplane discrepancy, up to an exact affine change of scale. This gives a transition of order $r^{1/4}$ for the published formula. The location within that window, McMullen's classical question at $k=1$, and the planar three-part value $N(2,3,1)$ remain open here.

## Statements

Write $N(d,b,t)$ for the least size guaranteeing a partition into $b$ labeled parts whose hulls have common intersection after deletion of any set of at most $t$ points. The intersection point may depend on the deletion. Write $\nu(r,k)$ for the largest size at which **every** uniform oriented matroid of rank $r$ has a $k$-neighborly reorientation. In such a reorientation each signed circuit has at least $k+1$ elements of each sign. Write $\nu_{\mathbb R}$ when the quantifier ranges over realizable matroids. We use $V(m,a)=\sum_{j=0}^a {m\choose j}$, with out-of-range binomial coefficients zero.

**Theorem 1 (finite guarantees).** If
$$
2V(n-1,d)V(n,t)<2^n, \tag{1}
$$
then $N(d,2,t)\le n$. If $d=n-r-1\ge0$, the same inequality gives $\nu_{\mathbb R}(r,t)\ge\nu(r,t)\ge n$ for every admissible $1\le t\le\lfloor(r-1)/2\rfloor$ (with $\nu(r,0)=+\infty$ by acyclicity). In particular,

| $d$ | $t$ | $n$ guaranteed | Soberón–Strausz upper bound $(d+1)(t+1)+1$ |
|---:|---:|---:|---:|
| 15 | 3 | 64 | 65 |
| 38 | 2 | 117 | 118 |
| 1000 | 2 | 2236 | 3004 |
| 1000 | 5 | 2387 | 6007 |

The first two rows give $\nu(48,3)\ge64$ and $\nu(78,2)\ge117$. Question 1.5 asks whether $\nu(r,k)=r+\lfloor(r-1)/k\rfloor$. Its proposed values in these two cases are 63 and 116. For the 64-element example the left side of (1) is exactly 15,173,182,817,085,562,880, strictly below $2^{64}=18,446,744,073,709,551,616$.

**Theorem 2 (growing dimension).** For every fixed $\epsilon>0$ and every sequence $2\le t=o(d)$, eventually
$$
2d+t+1\ \le\ N(d,2,t)\
\le\left\lceil2d+(2+\epsilon)\sqrt{dt\log(d/t)}\right\rceil .
$$
For $2\le k=o(r)$, eventually
$$
\left\lfloor2r-(2+\epsilon)\sqrt{rk\log(r/k)}\right\rfloor
\le\nu(r,k)\le\nu_{\mathbb R}(r,k)\le 2r-k .
$$
The lower bound on $N$ and the upper bound on $\nu_{\mathbb R}$ are prior results. In particular both versions of $\nu(r,k)/r$ tend to 2 in this regime, while the proposed ratio for fixed $k$ tends to $1+1/k$.

**Theorem 3 (where the proposed equality holds).** For every sufficiently large $r$ there is an integer $K(r)$ such that, over $2\le k\le\lfloor(r-1)/2\rfloor$,
$$
\begin{cases}
\nu(r,k)>r+\lfloor(r-1)/k\rfloor & k<K(r),\\
\nu(r,k)=r+\lfloor(r-1)/k\rfloor=r+2 & k\ge K(r).
\end{cases}
$$
There are positive absolute constants $a,b$ with
$$
a r^{1/4}\le r/2-K(r)\le b r^{1/4}.
$$
The same assertions hold for $\nu_{\mathbb R}$ with its own transition integer $K_{\mathbb R}(r)$. In particular the exponent $1/4$ is sharp in both settings.

## Separation and counting

For a finite labeled point configuration $P$ in $\mathbb R^d$, let $T$ consist of the full sign vectors of affine real functions nonzero everywhere on $P$. A coloring $z$ fails tolerance $t$ precisely if its Hamming distance to $T$ is at most $t$. Indeed, discard the mismatches with a nearest separating function. Conversely, disjoint nonempty finite hulls after a deletion are strictly separated. A small perturbation of the separator avoids all deleted points while preserving the strict inequalities on survivors. A constant function works when one surviving color is empty. Thus all bad colorings are covered by $|T|$ balls of size $V(n,t)$, including when points repeat.

In the affine parameter space of dimension $d+1$, the vanishing equations are central hyperplanes. At most $2V(n-1,d)$ chambers occur. In general position this count is exact: insertion splits the chambers cut by the new hyperplane, in bijection with chambers in the induced arrangement on it. The recurrence adds the counts for $(n-1,d+1)$ and $(n-1,d)$, with one hyperplane or dimension one giving two chambers. Degeneracies can only lower the count, since one strict witness per realized sign survives a small generic perturbation. This is the classical function-counting theorem of Cover. The union bound now proves the affine assertion. [Cover, Theorem 1](https://doi.org/10.1109/PGEC.1965.264137)

Here is the oriented-matroid counterpart. Write $T(M)$ for the full covectors (topes) of a uniform rank-$r$ matroid $M$ on $n>r\ge1$ elements. Their number is $2V(n-1,r-1)$. The usual tope deletion–contraction count has the same recurrence as above: among deletion topes, those which extend with both signs are precisely the topes of the contraction (eliminate two opposite signs at the deleted element, and conversely compose a zero there with topes of either sign). Uniformity preserves the ranks for the induction, with the free matroid giving $2^n$ and rank one giving two. Orthogonality of primal and dual covectors excludes a common full sign vector. The binomial counts for ranks $r$ and $n-r$ sum to $2^n$, so
$$
\{-,+\}^n\setminus T(M)=T(M^*). \tag{2}
$$
A full sign is a tope precisely when it is orthogonal to every circuit. By the signed-circuit description of neighborliness, $z$ specifies a $t$-neighborly reorientation precisely when every sign within $t$ flips of $z$ is a tope. Indeed the minimum number of flips to make a circuit conformal is its smaller sign count after reorientation. These are also the orthogonality and metric characterizations of Hernández-Ortiz–Knauer–Montejano. By (2) the bad signs form the $t$-neighborhood of $T(M^*)$. This proves Theorem 1. [Propositions 3.1 and 3.3](https://arxiv.org/pdf/2306.00414)

For comparison, in the realizable setting Donoho and Tanner's expected face count for projections of the orthant also applies to a fixed generic matrix with independent random column signs. The expected number of missing $k$-faces is ${n\choose k}2^{-(n-k-1)}V(n-k-1,n-r-1)$. One can see this by contracting a fixed set of $k$ columns and counting its acyclic reorientations. A first moment below one suffices because the number of missing faces is a nonnegative integer. This already gives the leading growing-rank lower asymptotic for realizable configurations by the binomial estimate below. It exceeds one for both small examples in Theorem 1. Counting missing sign vectors instead of missing faces gives (1) and applies directly to abstract oriented matroids. [Donoho–Tanner, Remark 1.3 and §§2.3, 3.1](https://arxiv.org/pdf/0807.3590)

## Growing rank and small tolerance

For $m\ge2a$, the symmetric binomial tail satisfies
$$
2^{-m}V(m,a)\le\exp[-(m-2a)^2/(2m)].
$$
Indeed the Laplace transform of the sum of $m$ independent symmetric signs is $(\cosh u)^m\le\exp(mu^2/2)$, and exponential Markov with $u=(m-2a)/m$ gives the claim. Also $V(n,t)\le(en/t)^t$ for $1\le t\le n$, by weighting the binomial expansion of $(1+t/n)^n$.

Set $n$ equal to the proposed ceiling in Theorem 2. Then $n/d\to2$ since $(t/d)\log(d/t)\to0$. In (1) the negative logarithm supplied by the tail, $(n-1-2d)^2/(2(n-1))$, is asymptotic to $(2+\epsilon)^2 t\log(d/t)/4$. The ball-volume logarithm is at most $t\log(en/t)\sim t\log(d/t)$. The inequality is strict eventually. For the matroid bound take $n$ equal to the proposed floor and $d=n-r-1$. Now $n-1-2d=2r+1-n$ and the same argument applies. The opposite bounds are García-Colín–Larman's Lawrence bounds, with the rank conventions and upper-bound correction for $\nu_{\mathbb R}$ given in Remark 1.6 of the source question. The lower bound $2d+t+1$ in the affine convention is recorded in García-Colín–Raggi–Roldán-Pensado, p. 1. One can also recover this side of the estimate directly from Remark 1.6 when $d\ge t+1$: use its obstructing realizable matroid of rank $d+t$ on $2d+t+1$ elements. Its dual has rank $d+1$. Divide each dual column by its value under a linear functional nonzero on every column; this is a reorientation and a positive rescaling to a common affine hyperplane. By (2), failure of every $t$-neighborly reorientation means that every coloring of the resulting configuration is within $t$ flips of a separator. Thus even $2d+t+1$ points can fail, which suffices for the stated lower bound throughout our regime. This proves Theorem 2. [Corrected Lawrence bound](https://arxiv.org/pdf/2306.00414) · [Affine bound](https://arxiv.org/pdf/1606.01559)

## The transition at the largest neighborliness degrees

For fixed corank $q\ge3$ let $n=r+q$. Given $T=T(M^*)$, set
$$
D(T)=\min_{z\in\{\pm1\}^n}\max_{s\in T}\langle z,s\rangle.
$$
The largest neighborliness degree obtainable on $M$ is exactly the integer $(n-D(T))/2-1$ by (2) and $\langle z,s\rangle=n-2d_H(z,s)\equiv n\pmod 2$ (so $D(T)\equiv n\pmod 2$). We claim that the **maximum** of $D(T)$ over all uniform rank-$q$ duals, as well as the maximum over just the realizable ones, has order
$$
\Theta_q(n^{1/2-1/(2(q-1))}). \tag{3}
$$

Let $\mathcal H=\{\{i:s_i=+\}:s\in T\}$. On any $m\ge1$ coordinates this set system has at most $2V(m-1,q-1)=O_q(m^{q-1})$ distinct traces, by restriction of topes. Matoušek's primal-shatter discrepancy theorem gives a coloring $z$ with $\max_{H\in\mathcal H}|\sum_{i\in H}z_i|=O_q(n^{1/2-1/(2(q-1))})$. The inner product for $H$ is the difference of its sum and its complement's sum, and both are ranges. This proves the upper bound also for nonrealizable matroids. [Matoušek, Theorem 1.2](https://doi.org/10.1007/BF02574066)

For the lower bound put $d'=q-1$. Take $n$ distinct points of the integer grid of side $\lceil n^{1/d'}\rceil$ in $\mathbb R^{d'}$ and perturb each by less than $1/10$ in Euclidean norm into affine general position. The diameter divided by the minimum pair distance is $O_q(n^{1/d'})$. By the well-spread-set lower bound of Chazelle, Matoušek and Sharir, every coloring has some halfspace $H$ with $|\sum_{i\in H}z_i|\ge c_q n^{1/2-1/(2(q-1))}$. A boundary containing input points can be translated a small distance to give the same trace by a strict halfspace. In the homogenized rank-$q$ configuration the sign $s_H$ and the all-positive sign are topes. Since $2\sum_{i\in H}z_i=\langle z,s_H\rangle+\langle z,\mathbf1\rangle$ and negatives of both signs are also topes, the maximum in $D(T)$ is at least this discrepancy in absolute value. Taking the minimum over $z$ proves (3) for every sufficiently large $n$. [Chazelle–Matoušek–Sharir, §3](https://www.cs.princeton.edu/~chazelle/pubs/ElementApprLBGeomDisc.pdf) · [Lopez–Soberón, Theorem 9](https://arxiv.org/pdf/2609.24775)

For $n=r+3$, (3) gives two absolute constants $A>a>0$. All matroids have a $k$-neighborly reorientation when $r/2-k\ge A r^{1/4}$. Some realizable matroid has none when $r/2-k\le a r^{1/4}$, for large $r$. Indeed the exact cutoff on each matroid is the integer $(r+1-D(T))/2$ (since $D(T)\equiv r+3\pmod 2$, with $k$-neighborliness holding at equality), so additive constants can be absorbed by shrinking $a$ and enlarging $A$. A bad realizable example on $r+3$ elements extends to every larger size: add generic real columns to its rank-$r$ realization. The signed circuits on the original elements survive. Conversely all rank-$r$ uniform matroids on $r+2$ elements are, up to relabeling, reorientations of the alternating matroid, which is $\lfloor(r-1)/2\rfloor$-neighborly. Thus throughout the upper window $\nu=\nu_{\mathbb R}=r+2$. [Hernández-Ortiz–Knauer–Montejano, Remarks 1.3 and 2.2](https://arxiv.org/pdf/2306.00414)

It remains to exclude any earlier crossings of the proposed formula. First, for all large $r$ and **every** $2\le k\le (r-1)/3$ we have $\nu(r,k)>r+\lfloor(r-1)/k\rfloor$. Otherwise take an infinite sequence of exceptions, passing to a subsequence where $k/r\to\beta\in[0,1/3]$. At $\beta=0$, Theorem 2 gives $\nu(r,k)/r\to2$ while the proposed ratio is at most $3/2$. At $\beta>0$ put $n=r+\lfloor(r-1)/k\rfloor+1$. Then $n-r=O(1)$, so $V(n-1,n-r-1)$ grows at most polynomially in $r$. The fraction $2^{-n}V(n,k)$ is exponentially small by the binomial tail bound, since $k/n\le1/3$. Theorem 1 again gives $\nu(r,k)\ge n$, a contradiction.

On the remaining interval $(r-1)/3<k\le\lfloor(r-1)/2\rfloor$, the proposed value is the constant $r+2$. Both $\nu$ and $\nu_{\mathbb R}$ are nonincreasing in $k$ by the circuit definition, and both are at least $r+2$. Thus equality holds on an upper interval, with initial integer $K(r)$ or $K_{\mathbb R}(r)$ respectively. The rank-three dual bounds locate these initial integers to the asserted order, absorbing integer rounding into the constants. This finishes the proof of Theorem 3.

## Reproduction

Run `python3 -E -B -O verify.py` from this directory. It checks the finite inequalities with exact integers and independently compares Hamming distances with deletion and signed-circuit tests. The asymptotic theorems are proved above. See [sources.md](sources.md) for the literature boundaries and [audit.md](audit.md) for the referee record.
