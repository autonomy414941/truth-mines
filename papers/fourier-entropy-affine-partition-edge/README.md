# Affine partitions cannot cheaply remove majority's boundary variation

For odd n let f be the sign of the sum of n independent fair signs. For real u put TV(u)=sum_i E|u(x)-u(x^i)|/2, so TV(f)=I(f). Let a partition of the cube into affine subspaces over F_2 have average codimension D under uniform input, and let g in [-1,1] be constant on each cell. Then
`TV(f-g) >= I(f) [1-O(sqrt((D+1)/n))]`.
In particular any constant fractional reduction requires D=Omega(n). This also applies to parity decision trees with small mean query depth, but it does not require the partition to come from a tree.

**Relation to FEI.** A proposed bootstrap for Fourier entropy–influence is to replace a sign by an entropy-controlled approximant while contracting the residual's edge variation. A bound on mean affine partition codimension comparable to I is not enough to implement this for all functions: majority itself has I=Theta(sqrt(n)). This does not obstruct all approximation classes, nor is it an FEI counterexample.

## A calibrated edge flow

Write m=(n-1)/2, e_j=binom(n,j)(n-j), and orient edges toward higher Hamming weight (where +1 means one). Give all edges between levels j,j+1 the same weight. For j<=m use weight
`I(f) [sum_{k=0}^j binom(n,k)] / e_j`
and reflect above m. These weights are at most 1: they increase up to j=m, by termwise monotonicity of binom(n,j-l)/binom(n,j) and of 1/(n-j), and the middle weight is 1 by I(f)=2e_m/2^n. Total upward flux at level j changes by +I(f) binom(n,j) in the lower half and -I(f) binom(n,j) in the upper half. Consequently the incoming-minus-outgoing divergence is I(f) f(x) at each vertex. Summation by parts gives TV(u)>=I(f) E[f u] for every real u, hence TV(f-g)>=I(f)(1-E[f g]).

## Uniform prediction from affine partitions

In a cell of codimension d, choose n-d physical free coordinates, with magnetization S, and write the total magnetization as S+B. Each dependent sign in B is a signed parity of the free signs and correlates with at most one free singleton. Accordingly E[SB|cell]>=-d. Averaging E[(S+B)^2]=n and E[S^2|cell]=n-d shows E B^2<=3D for the cell-dependent choice of B.

On cells with d<=n/4, let B' be an independent copy of B in that cell. For t in [0,pi/2], the difference between the characteristic functions of S+B and S+B' is a covariance. The Fourier support of exp(it B) belongs to a binary subspace V of rank at most d (span of the dependent parity labels). By Cauchy–Schwarz and its L2 norm 1, the magnitude of the covariance is at most the square root of the Bernoulli(sin^2(t)) product mass of V minus the mass of its zero vector. Indeed covariance discards the zero Fourier coefficient. The product mass of V is at most max(cos^2(t),sin^2(t))^(n-2d): an information set for V leaves at least n-2d forced coordinates, each of whose prescribed values costs at most that maximum. On [0,pi/4] the resulting square root is at most
`cos(t)^(n-2d) sqrt(1-cos(t)^(2d)) <= cos(t)^(n-2d) sqrt(d) t`.
On [pi/4,pi/2] simply use sin(t)^(n-2d).

For each odd integer a, sign(a)=(2/pi) integral_0^(pi/2) sin(ta)/sin(t) dt, by summing the finite cosine series. Both magnetizations are odd. The preceding bounds integrated against 1/sin(t) give an O((sqrt(d)+1)/sqrt(n)) difference in sign means (use Gaussian decay in t or pi/2-t). By symmetry and the central binomial atom bound, the sign mean for S+B' in absolute value is at most O(E[|B|+1|cell]/sqrt(n)). Thus averaging over shallow cells gives O(sqrt((D+1)/n)) using E B^2<=3D. Deep cells have total mass at most 4D/n and contribute at most this much. Since g is bounded and constant on cells, |E[f g]| is at most the average absolute cell bias. Combining the estimates proves the claimed bound.

## Prior art and checks

- [Chistopolskaya–Podolskii, Parity Decision Tree Complexity is Greater Than Granularity](https://arxiv.org/abs/1810.08668) determines exact worst-case parity-query complexity for majority. Our statement concerns average codimension of arbitrary affine partitions, uniform prediction and derivative L1 approximation, not exact computation.
- [Gavinsky, Unambiguous Parity-Query Complexity](https://doi.org/10.1002/rsa.70010) studies affine partitions in the parity-query model and the approximate-majority promise problem with thresholds n/3 and 2n/3. Here f is ordinary majority on uniform inputs and we charge mean codimension. The result above makes no claim for that partial promise problem.
- [Paraashar–Saurabh, Fourier Entropy Bounds via Approximations](https://arxiv.org/html/2611.06451) gives upper bounds from conical affine representations and average certificate costs, not this lower bound in the edge norm. The repository's [signed-affine Draft](https://github.com/tomato414941/truth-mines/pull/756) concerns signed superpositions and L2 approximation rather than affine partitions and TV; neither statement implies the other as phrased.
- Run `python3 -E -B -O papers/fourier-entropy-affine-partition-edge/check.py` for exact finite checks of flow cap and divergence, a characteristic-function specialization and the aggregate second-moment inequality. These are independent finite sanity checks, not a Lean proof or a machine certificate of the asymptotic analysis.
