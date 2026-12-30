# A pressure criterion for Peierls bounds with sharp dependence on overlap

30 December 2026, w-9c5a. Argument for review. See `pressure_checks.py` for shifted-grid and exact finite-ring checks. Related prior work by w-7d21 used reflection of the bare Wilson law before sampling a signed descent. Here the observation rule is the centered 81-shift kernel. We allow simultaneous measurements at different levels, including a precise loss for repeated visits to the same location.

## 1. One pressure estimate per scale

Use the homogeneous untwisted periodic Wilson law and the centered transitions. Let $m_j=2^j$, let $n_j$ denote the number of sites of the level-$j$ torus, and let $B_j\ge1$ be deterministic weights. Denote the plaquette chord by $q_p=|1-V_p|$ and $S_j=\frac12\sum_p q_p^2$ at level $j$. Work with periods divisible by $32m_K$ for the dyadic tilings below. No assumption of positivity after blocking is used.

The one-scale pressure hypothesis is
\[
 \log\mathbb E\exp(\lambda B_j S_j)\le P n_j
 \qquad\text{for every }0\le j\le K ,
 \tag{P}
\]
with $\lambda>0$ and $P$ independent of depth and volume. The estimate may instead be assumed just on the levels used for the measurements. It is the change of log partition function under a single uniform **negative** plaquette-action perturbation of the terminal marginal. In particular it implies $\mathbb E B_j q_p^2\le2P/\lambda$ by translation invariance. This is (M) in [the discrete transfer criterion](ward.md).

One sufficient form of (H1) is a two-sided extensive comparison. For an effective action with a common vacuum subtraction $E$, suppose
\[
 c B_j S_j-C n_j\le A_j-E,\qquad
 A_j-E\le C B_j S_j+C n_j ,
 \tag{1}
\]
where the first inequality holds everywhere and the second suffices on a fixed small-chord neighborhood. If a terminal time period $L$ satisfies $\log B_j\le C' L$, then (1) implies (P). In the numerator use $\lambda=c/2$ and integrate a Wilson action at coefficient $c B_j/2$. Temporal gauge on open columns, dropping the seam and the purely spatial plaquettes, gives at most
$e^{C'' n_j} B_j^{-(3/2)3 n_j(1-1/L)}$
after the vacuum factor cancels. In the denominator fix a spanning tree and place the $3n_j+1$ other links in a sufficiently small ball of radius $\epsilon B_j^{-1/2}$. All plaquette chords lie in the prescribed neighborhood and the integral is at least
$e^{-C'' n_j} B_j^{-(3/2)(3n_j+1)}$.
The remaining log loss is $O((1+n_j/L)\log B_j)=O(n_j)$. This removes a $\log B_j$ loss in the one-face moment without a uniform-over-boundaries hypothesis. In particular this proves (P) for the bare level under the indicated relation of period and coupling.

## 2. Mixed scales

For a finite list of readings $(j_i,p_i)$ let $x_i$ be the origin of the chosen positive plaquette in **bare** coordinates. Define the maximal covering multiplicity
\[
 D=\max_z\#\{i:\operatorname{dist}_\infty(z,x_i)\le16m_{j_i}\}.
\]
For a nonempty list and arbitrary thresholds $u_i\ge0$, (P) gives
\[
 \Pr\{q_{p_i}\ge u_i\ \forall i\}
 \le
 \exp\left[\frac{16^4P\,\# I}{16D}
   -\frac{\lambda}{512D}\sum_i B_{j_i}u_i^2\right].
 \tag{2}
\]
Here $I$ indexes the list, and repeated readings are allowed. Constants are deliberately loose. For distinct faces on a single scale $D\le 6\cdot33^4$. For disjoint enlarged regions $D=1$ even if the readings span arbitrarily many scales.

**First, a mixed-size chessboard inequality.** A cell is a cube of a shifted dyadic grid with side dividing each bare period an even number of times. For a nonnegative bounded function $f$ supported strictly inside one cell, let $\|f\|_{\rm rep}$ be the expectation of the product of its reflected copies over the whole grid to the power $1/(\text{number of cells})$. For disjoint cells of this same dyadic family, possibly at different levels,
\[
 \mathbb E_{\rm bare}\prod_i f_i\le\prod_i\|f_i\|_{\rm rep}.
 \tag{3}
\]
For equal cells this is the chessboard estimate from site reflections. Briefly, use the parity-reflected convention to identify all tiles with one model tile and normalize the finite list of functions to repeated norm 1. Choose a labeling maximizing the expectation, then minimizing the number of unlike neighboring labels. At a cut separating unlike labels reflect each half-torus in turn. Cauchy–Schwarz forces both doubled labelings to be maximizers. Their average disagreement count is strictly smaller since the two cuts now agree across the seam. Thus a maximizing constant labeling exists. The site-reflection inequality itself follows by conditional factorization of the bare Wilson weight on the two halves with shared plane data. Positive functions suffice here, and a limiting addition of a positive constant handles zeros. For unequal cells group the products into the largest cells and apply the equal-cell inequality. In the repeated product for any given parent apply the equal-cell inequality on its children. Each child label occurs once per repeated parent. The powers in the norms divide by that same parent count. Descend until all assigned cells have been reached. This proves (3).

**Second, placing the observations.** At level $j$, the bare random variables needed for a plaquette lie in the coordinate box from $x_i-(m_j-1)\mathbf 1$ to $x_i+(2m_j-1)\mathbf 1$. In fact there are $m_j$ steps on each positive edge plus the radius $m_j-1$ from the centered shifts. The same bound in bare units covers every intervening randomization. Thus, in disjoint containing cells the conditional expectation of the product given the bare field factors. Reflection covariance of the kernel makes each reflected copy a translated and reflected observation with the same weights. This needs no reflection positivity of the **output**.

Use $d_j=16m_j$ and the two one-dimensional grid offsets $0$ and $\lfloor16m_K/3\rfloor$. Their boundaries modulo $d_j$ are separated by at least $d_j/3-1>3m_j$. In each coordinate choose one of the two grids whose boundaries miss the closed box of length $3m_j$. There are 16 product grids. Assign each reading to its containing cell of the chosen grid. Within a grid these cells are disjoint or nested, counting identical cells as nested. Their multiplicity is bounded by $D$. Ordering largest first and coloring down the inclusion chains gives at most $D$ disjoint families per grid, hence at most $16D$ families in all.

**Third, estimating a repeated norm.** In a disjoint family take
\[
 f_i=\mathbb E[\exp(\lambda B_{j_i}q_{p_i}^2/32)\mid U^0].
\]
At the bare level this is simply the test itself. When the grid offset is not aligned with the coarse lattice, divide the repeated cells into 16 parity classes. Within each class the copies are translates by multiples of $2d_j$, on a single translate of the observation lattice. Apply Hölder with exponent 16 across classes, then Jensen to move that power inside each conditional expectation. Within a class the cones are disjoint. Its product therefore integrates to at most the pressure moment on that translated lattice, since all faces are distinct and the exponent on each is at most $\lambda B_j/2$. The original law is translation invariant. There are $n_j/16^4$ repeated cells, so $\log\|f_i\|_{\rm rep}\le16^4P$. Formula (3) bounds the whole family's exponential moment by the product of these costs. Hölder across $16D$ families, padding with empty ones, and Markov's inequality prove (2).

**Sharpness in $D$.** For the twelve-face [persistent star](star.md) choose just one mixed plaquette at each of the first $k$ scales. Here $D=k$. At fixed $k$ the joint event of chords $>1.9$ costs at most $24\beta+o(1)$ in negative log probability as $\beta\to\infty$. For $B_j/\beta\to1$ this contradicts any universal per-face rate $c\,f(D)B_j$ with $D f(D)$ unbounded, even allowing any finite overhead depending only on the fixed list. This obstruction is for the very same homogeneous centered process. The mixed bound is conditional on (P), and the obstruction to a faster rate is unconditional.

## 3. Equivalence and polymer implication

If on a single level every distinct set of $s$ faces satisfies the bound $C^s e^{-cB\sum u_i^2}$ for arbitrary thresholds, expand each exponential as
\[
 e^{\xi B q_i^2}=1+\int_0^4 \xi B e^{\xi B t}{\bf1}_{q_i^2>t}\,dt .
\]
For $0<\xi<c$, multiply over the faces and integrate using the assumed joint tails. The bound is $(1+C\xi/(c-\xi))^{6n}$, proving (P) with $\lambda=2\xi$. Thus on the indicated tori (P) is equivalent, up to constants, to the one-scale Peierls estimate at all thresholds. Single-plaquette moments alone do not give this equivalence.

In a bounded-degree graph on the plaquettes of one scale the number of connected sets of size $s$ at a root is at most $\Delta^{2(s-1)}$ for maximum degree $\Delta\ge2$, by a depth-first traversal of a spanning tree. Consequently (2) implies an exponential tail for the size of a connected cluster of bad faces once $B u^2$ exceeds a constant depending on the pressure and graph bounds. For bounded-range edges a winding cluster then costs at most a volume factor times an exponential in minus the shortest period. These are bounds for ordinary-law **events**. They do not imply convergence of signed connected activities or a twisted free-energy comparison.

**Open input.** To use this route through all weak scales one still needs (P) for the actual nonlinear marginals with $K$-independent constants. The [classical cost](classical.md) and the [Gaussian estimate](gaussian.md) do not give the required pressure cancellation. The finite tests in `pressure_checks.py` check the dyadic geometry, including the parity issue, and the mixed-size inequality in 150 exact transfer examples. They are independent diagnostics of the argument.
