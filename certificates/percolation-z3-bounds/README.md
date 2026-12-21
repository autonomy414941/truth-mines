# Deterministic Lower Bound for Cubic-Lattice Bond Percolation

Exact integer and directed-rounding dyadic transfer-matrix certificates proving $p_c^{\mathrm{bond}}(\mathbb{Z}^3) > 22553/100000 = 0.22553$, via an 11-step lookback geodesic transfer matrix over 881,147 symmetry-reduced self-avoiding walk states (41,934,150 oriented walks) and 4,177,905 directed extensions.

**Theorem.** For independent nearest-neighbor bond percolation on the simple cubic lattice,
$$
  \frac{22553}{100000}=0.22553 < p_c^{\rm bond}(\mathbb Z^3)
  \le 2\sin(\pi/18)=0.3472963553\ldots .
$$
The lower endpoint is the result proved here. Proposition 9 gives $\theta_{\mathbf T}(p,p,p)\le\theta_{\mathbb Z^3}(p,p,p)$. Thus the triangular-lattice bond threshold $2\sin(\pi/18)$ gives the upper endpoint. [Gomes, Pereira and Sanchis, Proposition 9](https://arxiv.org/html/2106.10388v2#S3)

## Claims

1. **`cubic-bond-percolation-cpp-and-cube` (`standard`)**:
   - `unit-cube-exhaustive-bounds` (positive): `check_cube.py` checks 444 individual path probability bounds on all 4,096 bond configurations of the unit cube.
   - `cpp-certify-22553-and-controls` (positive): builds the independent C++17 62-bit dyadic verifier (`independent.cpp`). Exit 0 requires the contraction certificate $\rho(M) \le 99999/100000$ at $p = 22553/100000$ and the spectral-growth certificates $\rho(M) \ge 100001/100000$ at $p = 113/500$ and $p = 1/2$.
   - `cpp-reject-contraction-at-113-500` (negative): `independent --check-contract 113 500` must fail to certify $\rho(M) \le 99999/100000$ at $p = 113/500$ and exit 1.
2. **`cubic-bond-percolation-exact-rational` (`heavy`, ~141s wall time on standard hardware)**:
   - `python-exact-rational-certificate` (positive): the exact rational Python verifier (`verify.py`) reproduces all three exact certificates in the table below, namely contraction $\rho(M) < 1$ at $p = 22553/100000$ and spectral growth $\rho(M) > 1$ at $p = 113/500$ and $p = 1/2$.
   - `python-reject-contraction-at-113-500` (negative): `verify.py --check-contract 113/500` must exit 1 with `contraction rejected: p=113/500`.

The spectral-growth certificates at $113/500$ and $1/2$ are part of the positive checks. The negative `--check-contract` checks are registered only at $p = 113/500$.

## Files

- `independent.cpp`: C++17 symmetry-reduced transfer-matrix builder and 128-bit integer verifier.
- `verify.py`: pure-Python exact-`Fraction` transfer-matrix verifier.
- `check_cube.py`: exhaustive 4,096-configuration unit-cube path-bound audit.

## Reproduce the certificate

From the repository root, run every registered check with

```sh
python3 -E -B -O tools/verify_certificates.py certificates/percolation-z3-bounds --tier all
```

The verifiers can also be run directly from this directory. The primary verifier needs Python 3.9 or later. It constructs the matrix from the six lattice directions, produces the vectors, and checks every coordinate using integers. It needs no downloads or saved numerical tables.

```sh
python3 -E -B -O verify.py
python3 -E -B -O verify.py --check-contract 113/500  # expected to exit 1
```

There are 881,147 states and 4,177,905 directed extensions, counting multiplicities. The three runs give the following bounds for the spectral radius of the transfer matrix.

| Density | Iteration (initial vector is 0th) | Exact certificate |
| --- | ---: | --- |
| $22553/100000$ | 14 | $\rho(M)\le71593346171911206101565327970524551543/71593650579479928200000000000000000000<1$ |
| $113/500$ | 9 | $\rho(M)\ge7794829608754163119151197/7789930180046388050000000>1$ |
| $1/2$ | 2 | $\rho(M)\ge84226190476190476113/80000000000000000000>1$ |

The last two rows are spectral-growth certificates, used as controls showing that the contraction criterion fails above the proved endpoint. The density $0.226$ tests the other side of the matrix criterion. The density $1/2$ also exceeds the rigorous percolation upper bound.

A second implementation builds the same matrix in C++17. From this directory, using GCC or Clang with 128-bit integer support, run

```sh
c++ -std=c++17 -O2 independent.cpp -o independent
./independent
./independent --check-contract 113 500  # expected to exit 1
```

This checker explicitly enumerates signed permutations and uses a three-dimensional occupancy grid. It recovers 41,934,150 oriented 11-step walks and 198,842,742 oriented extensions. The 171 distinct local weights are enclosed in dyadic rationals with 62 fractional bits. A floating-point iteration proposes vectors. The checker then certifies $\rho(M)\le99999/100000$ at $22553/100000$ and $\rho(M)\ge100001/100000$ at both controls using integer arithmetic alone. For these fixed densities each witness entry is at most $2^{56}$, each dyadic numerator at most $2^{62}$, and each row has at most five summands.

For a small exhaustive check, run `python3 -E -B -O check_cube.py`. On the unit cube at $p=1/4$, this enumerates all 4,096 bond configurations. In each configuration it uses graph distances to enumerate shortest paths to each target and averages their priority orders exactly. It compares the individual path probabilities against the window bound with four choices of lookback, checking 444 inequalities. A vertex outside the cube has at most one neighbor inside it, so omitting exterior edges in this finite test introduces no two-edge shortcut between cube vertices.

### Independent audit

Claude Opus 5.5 used the mathematical specification to implement the transfer independently, before seeing the primary program. Its separate Python implementation built the same graph and certified all 881,147 rows at $22553/100000$ with an upper bound of $0.999974578540$ for the spectral radius. The C++ checker above uses the auditor's independently implemented state enumeration and local weights, with a fixed-density driver that also tests growth at both control densities. A separate proof review checked the conditioning, the allocation of chord costs and the averaging of orders. It also tested the conditional star inequality on 224,694 configurations and compared the local weights at 16,329 centers without a discrepancy.

## Geodesics and the independent edge sets

Write $q=1-p$. Give each vertex an independent uniformly random order of its six neighbors, independent of the percolation. For each reachable vertex choose the lexicographically first shortest open path from the origin. To compare paths, use the order at their first differing step. If the origin lies in an infinite cluster, that cluster contains a vertex at each intrinsic distance $n$ from the origin, since balls of finite radius in a graph of degree six are finite. It therefore suffices to show that the expected number of selected paths of length $n$ tends to zero. Averaging over the auxiliary orders leaves the probability of an infinite cluster unchanged.

Fix a candidate self-avoiding path $x_0,\ldots,x_n$ from the origin. It can be selected only if all $n$ path edges are open and every *chord*, a lattice edge joining two nonconsecutive path vertices, is closed. A chord would give a shorter open path. For each vertex $w$ outside the path, consider its edges to all path vertices. Call this set the star at $w$. If $w$ is adjacent to $x_i,x_j$ with $i<j$, the two edges cannot both be open whenever

1. $j-i>2$, or
2. $j-i=2$ and the order at $x_i$ prefers $w$ to $x_{i+1}$.

The detour through $w$ would give a shorter path in the first case and an earlier path of the same length in the second. Distinct exterior stars, the set of chords and the path edges are pairwise disjoint sets of Bernoulli trials. Conditional on the orders, the probability of selection is at most $p^n q^C$ times the product of the exterior-star acceptance probabilities, where $C$ is the number of chords and acceptance means that all the indicated pair restrictions hold.

### Bounding one exterior star

Fix the orders. Reveal a star's incidences in increasing path index. At an incidence $w\sim x_t$, let $a$ be the number of its earlier incidences with indices in $[\max(0,t-L),t-1]$, where $L=11$. Let $b$ count those among the $a$ that form forbidden pairs with the current incidence. Two neighbors of $w$ have the same lattice parity, so their path indices differ by an even number. Only the incidence at $t-2$ can be compatible with the current one.

Condition on acceptance through the preceding incidence. If any edge older than the window is open, opening the new edge violates a restriction. If all older edges are closed, the recent edges have their product Bernoulli law conditioned on acceptance among themselves. For $a>0$, the empty set and the $a$ singletons have total unconditioned probability $q^a+apq^{a-1}$. Exactly $b$ singletons contain an incompatible edge. Every accepted subset of size at least two contains an incompatible edge. Adding such subsets to the denominator and numerator can only increase the fraction of configurations containing an incompatible edge. Thus this conditional probability is at least $bp/(q+ap)$. The new edge is independent of all prior exposures. The conditional probability of accepting it is at most $1-bp^2/(q+ap)$, also valid when $a=0$. In the older-open case the acceptance probability is $q$, which satisfies the same bound since $bp\le ap\le q+ap$. The conditional acceptance probability given the preceding acceptances is a weighted average of the older-open and older-closed cases, so the bound applies to that probability as well.

Set $r=8/9$ and use the slightly larger upper bound
$$
 g(a,b)=\max\left\{r,1-\frac{bp^2}{q+ap}\right\}.
$$
Multiplying these bounds in chronological order bounds acceptance of the entire star. This multiplication uses conditional probabilities within each star.

### Recovering chord costs from local windows

At each center $x_t$, omit the predecessor and successor, when present. Define local weights for its remaining neighbors as follows, with the past window clipped at the start of the path.

- An adjacent earlier path vertex $x_s$ with $2\le t-s\le L$ is the other end of a *medium chord*. If there are $k$ such vertices, their combined weight at $x_t$ is $A(k)=q^k/r^{\max(k-1,0)}$.
- For every other neighbor $w$ use $g(a,b)$ from the same past window, even if $w$ belongs to the path elsewhere. Count its earlier incidences by adjacency to $w$. Evaluate the equal-length preference test using the same order as above.

Let $F_t$ be the product of these weights. The true exterior stars already have their required upper bounds. We claim that the remaining factors, which concern path vertices, have product at least $q^C$ if $q\le r^2$. To see this, fix a path vertex $x_j$ and classify its incoming chords by their earlier endpoints. Let $k$ have index gap at most $L$ and let $\ell$ have gap greater than $L$. At their earlier endpoints all $k+\ell$ factors pointing to $x_j$ are of type $g$. If this group is nonempty, its earliest factor equals one. Any even earlier adjacency to $x_j$ would itself be an earlier chord, and the ordinary predecessor $x_{j-1}$ comes later. The other factors are at least $r$. Multiplying their product by $A(k)$ gives at least $q^k r^\ell$, including when $k=0$. Each of the $\ell$ long chords also has a factor at least $r$ at its later end pointing back to its earlier vertex. These factors are distinct from the factors just counted. Multiplication over $j$ gives at least $q^{C_{\rm medium}}r^{2C_{\rm long}}\ge q^C$.

Consequently $p^n\prod_{t=0}^n F_t$ is an upper bound on the selection probability for the fixed orders. All local factors are at most one, including $A(k)$ since $q\le r^2<r$. Dropping the boundary factors leaves an upper bound using only the centers $L\le t<n$, each with one successor in view. The chord accounting was performed before discarding the boundary.

### Averaging the priority orders

At center $t$, a factor can depend on an order only if $w$ is adjacent to both $x_{t-2}$ and $x_t$. For two straight steps the unique common neighbor is the omitted predecessor. For a turn there are two common neighbors, one being the predecessor. Hence at most one factor uses the order at $x_{t-2}$. In that factor, let $b_0$ count gaps greater than two. Replace the factor by $(g(a,b_0)+g(a,b_0+1))/2$ since the two distinct directions are equally likely to be preferred. Distinct centers use orders at distinct vertices on the fixed self-avoiding path. Thus the expectation of the retained product equals the product of these local averages, denoted $\bar F_t$. This step is taken before extending the sum to walks with only local self-avoidance.

## The finite transfer and the strict endpoint

States are self-avoiding $L$-step words up to signed permutations of the three coordinate axes. A representative names the axes by order of first appearance, choosing its first step on each new axis positive. From a representative, try **each of the six physical directions**, omit an extension hitting one of the $L+1$ state vertices, and append the rest with weight $p\bar F_t$. The center is the penultimate vertex of the extended word. Drop the oldest step and recanonicalize to find the target state. Sum weights with the same target. The weights are invariant under translation and signed axis permutations, so every physical representative has the same weighted counts of outgoing transitions to each orbit.

The local factor $F$ named in `independent.cpp` is $\bar F_t$. Both verifiers reduce it to the number $k$ of medium chords at the center and, for each nontrivial $g$ factor, the triple $(a,b_0,\text{tie})$, where tie records an incidence at gap two (`signature` in `verify.py`, `classify` in `independent.cpp`).

Let $u$ count all oriented $L$-step self-avoiding prefixes by orbit, with weight $p^L$ per prefix. The expected number of selected paths of length $n\ge L$ is at most
$$
  u^{\mathsf T} M(p)^{n-L}\mathbf 1 .
$$
Every selected-path candidate is counted. Allowing intersections outside the retained windows adds only nonnegative terms. No independence of overlapping windows is required.

For the first row of the certificate table, the program constructs $v>0$ and checks $Mv\le\lambda v$ coordinatewise with the displayed $\lambda<1$. Then $M^m\mathbf1\le\lambda^m v/\min_i v_i$, so there is almost surely no infinite cluster at the origin. All matrix entries are continuous in $p$, and $1-p<r^2$ holds strictly at $22553/100000$. Finitely many strict inequalities $(Mv)_i<v_i$ persist for the same $v$ in a neighborhood of that point. Some larger density is therefore also subcritical, proving the strict lower endpoint.

The primary verifier starts with the all-$10^{18}$ vector, then replaces it by $\max(1,\lceil Mv\rceil)$ componentwise. All weights are computed as fractions and cleared to a common integer denominator. The rounding only proposes candidate vectors. For the growth controls the program checks $Mw\ge\lambda w$ with $w=v-\mathbf1\ge0$, $w\ne0$ and the displayed $\lambda>1$. Iteration of this inequality proves the spectral lower bound even when some entries of $w$ vanish.

## Comparison with previous bounds

We checked the literature through 2 December 2026. The following comparisons distinguish published estimates, preprints and consequences of results formulated for other models.

- **Closest bond result found.** Qiu, Jiang, Fang, Hao and Fan give the lower bound $25045900675317235712/112559386977227399375=0.222512767241567\ldots$ in a public manuscript. Its memory-14 transfer counts chords and groups competing turns at a shared midpoint. The construction here also uses independent random orders at vertices. It includes strictly shortening two-edge detours across longer portions of the path and bounds each exterior star one incidence at a time. We reproduced their exact certificate on 8,428,182 rows and 37,135,157 transitions. The increase in the lower endpoint is approximately $0.00301723$. [Manuscript and verifier at the cited revision](https://github.com/whyihaveyou/cubic-bond-percolation-lower-bound/tree/4aae6ff09b0b0fc55c303d6f5c5dbbd3cc0333e8)
- **Other recent bond work.** A public research preview dated 30 November 2026 proves a contraction at $138/625=0.2208$. It partitions bonds into stars centered on one lattice parity, tracks ratios for allowed two-edge detours, and uses two alternating nine-step transfer matrices. [Derivation and exact verifier](https://github.com/jh005479-sudo/open-math-agents/tree/9e94218e1d75cbaf4db074b6c95c29f44cfcb276/research-previews/physics/cubic-lattice-bond-percolation-threshold)
- **Connective constant.** For the number $c_n$ of $n$-step self-avoiding walks, $\mu=\lim c_n^{1/n}$. Summing $c_n p^n$ gives $p_c^{\rm bond}\ge1/\mu$. Pönitz and Tittmann give $\mu\le4.7387$ in Table 2. Qiu's November 2026 preprint gives $\mu\le4.73195$ in Proposition 5.1, yielding $p_c^{\rm bond}\ge0.21132936\ldots$. Qiu also identifies the often quoted $4.7114$ as an error in a different work. [Pönitz and Tittmann](https://doi.org/10.37236/1499) · [Qiu, Introduction and Proposition 5.1](https://arxiv.org/html/2611.31872v1)
- **Ising comparison.** We infer $p_c^{\rm bond}>0.21310355$ from Qiu's Theorem 1.1. Indeed write $s=1-e^{-2K}$. The single-edge conditional probabilities in the wired random-cluster measure with cluster weight 2 are $s$ and $s/(s+2(1-s))=\tanh K$. Sequential exposure therefore couples a Bernoulli$(\tanh K)$ process below the wired process. The wired connection probability to the boundary equals the plus-boundary Ising magnetization, which tends to zero for $K<K_c$. Letting $K$ increase to $K_c$ gives $p_c^{\rm bond}\ge\tanh K_c$. Inserting Qiu's strict lower bound for $e^{2K_c}$ gives the stated decimal. Qiu also uses selected shortest paths, chord costs and a finite-memory matrix for the Ising high-temperature expansion. [Qiu, Theorem 1.1 and Sections 3–4](https://arxiv.org/html/2611.31872v1) · [Grimmett, *Probability on Graphs*, Chapter 8](https://www.statslab.cam.ac.uk/~grg1000/books/USpgs-rev1.pdf)
- **Bond upper bound.** Yu and Wierman give $0.347297$. Gomes, Pereira and Sanchis compare the cubic lattice with the triangular lattice and attribute the homogeneous comparison to Benjamini and Schramm (1996). [Yu and Wierman](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/an-upper-bound-for-the-bond-percolation-threshold-of-the-cubic-lattice-by-a-growth-process-approach/C1FB01EDD1DB4B08DA84153F79FF2B20) · [Gomes, Pereira and Sanchis](https://arxiv.org/html/2106.10388v2#S3)
- **Site percolation.** Georgakopoulos and Panagiotis give $p_c^{\rm site}>0.2522$. Ashton's October 2026 computer-assisted work reports $0.275908\le p_c^{\rm site}\le0.4427$, with public certificates and a manuscript submitted for peer review. His site lower bound uses a canonical breadth-first path, forbidden shortcuts and a transfer inequality. Our argument assigns probabilities to the edges in each exterior star and accounts for chords with distant endpoints in the bond model. [Georgakopoulos and Panagiotis, Theorem 7.1](https://doi.org/10.1017/S0963548323000214) · [Ashton's description](https://kaust-a-laut.github.io/) · [Archived site certificates](https://doi.org/10.5281/zenodo.23489793)
- **Numerical context.** Torquato and Jiao give the bond Padé estimate $0.210084\ldots$ in Table IV and discuss the proof status of their higher-order approximants in Section III.C. Ball's narrower intervals are probabilistic confidence statements. Wang and coauthors' simulations locate the bond threshold near $0.248812$. The theorem above uses only finite enumeration, probability inequalities and integer arithmetic. [Torquato and Jiao](https://arxiv.org/pdf/1302.0332) · [Ball](https://arxiv.org/abs/1312.0961) · [Wang et al.](https://doi.org/10.1103/PhysRevE.87.052107)
