# A lower bound for the growth constant of fixed polycubes

Let $A_n$ count translation classes of connected $n$-vertex sets in the simple cubic lattice graph. Each site represents a unit cube and each graph edge a common face. Rotations or reflections count separately when they give distinct translation classes. Write $\lambda_3=\lim_{n\to\infty}A_n^{1/n}$. We prove

$$
                              \lambda_3>\frac{73\,500\,037}{10\,000\,000}=7.3500037.
$$

The previous explicit bound we found was 6.8942, obtained by Barequet and Feldman using counts through volume 24 and recursive concatenation. The strongest rigorous upper bound we found is 9.3835, proved by Barequet and Shalah in *Algorithmica* 84 (2022), 3559–3586. The proof below gives a lower bound by counting connected sets in an infinite graph with integer vertices and three allowed jump lengths. [Barequet and Feldman, Table 2](https://eurocg26.fernuni-hagen.de/booklet-contributions.pdf#page=40) · [Barequet and Shalah](https://doi.org/10.1007/s00453-022-00948-6)

The growth limit can also be seen directly. Place two fixed polycubes of sizes $n,m$ in consecutive disjoint ranges of first coordinates. Align a canonically chosen cube on the rightmost slice of the first with one on the leftmost slice of the second so that they share a face. In the union, the first $n$ cubes in lexicographic order recover the first shape and the remaining $m$ recover the second, up to translations. Hence $A_{n+m}\ge A_nA_m$. The traversal of a rooted spanning tree uses $2(n-1)$ unit steps and determines the visited cubes, giving $A_n\le 6^{2(n-1)}$. Superadditivity of $\log A_n$ now gives the finite limit. The Cauchy–Hadamard formula identifies it with the reciprocal of the radius of convergence of the counting series. Madras proved convergence of the successive-count ratio to the same limit. [Madras (1999)](https://arxiv.org/abs/math/9902161)

## Lifting a connected set

Fix positive integers $a<b<w$. Join two integers when the absolute difference is $a,b$, or $w$. Let $\pi(x,y,z)=ax+by+wz$. For a finite connected vertex set $C$ in this graph, choose the translate with $\min C=0$. Choose a rooted spanning tree of its induced graph deterministically, for example by breadth-first search from zero with neighbors in increasing order.

Lift zero to the origin. When an oriented tree edge from $u$ to $v$ has increment $+a,+b,+w$, lift it by adding the corresponding positive coordinate unit vector to the lift of $u$. A negative increment uses the negative unit vector. The unique root path defines a point $L(v)$ for every $v$. Induction on tree depth gives $\pi(L(v))=v$. Thus distinct vertices lift to distinct cubes and every tree edge lifts to a pair sharing a face. These edges connect all $|C|$ cubes.

A quotient cycle can have nonzero displacement when its signed coordinate steps are lifted. The construction uses only the spanning tree. For example, with jumps $1,2,3$, the triangle on $\{0,1,3\}$ has increments $1,2,-3$. Its lifts along the three-edge walk have net displacement $(1,1,-1)$. A tree formed from any two edges still lifts to three connected cubes. The jumps of the certificate have a winding cycle as well. The path with increments $17,22,22,22,22,-21,-21,-21,-21,-21$ returns to zero in the quotient and has coordinate displacement $(1,-5,4)$. The spanning-tree lift gives ten face-connected cubes. Any additional face contacts among the lifted cubes preserve connectivity.

If $L(C')=L(C)+t$ as point sets, applying $\pi$ gives $C'=C+\pi(t)$. Both minima are zero, so $\pi(t)=0$ and $C'=C$. This proves an injection on translation classes, even for translations in the kernel of $\pi$. It requires no enumeration of the different trees of $C$.

## Reading the integer coordinates

Start with 0 occupied and scan $1,2,\ldots$. After reading $j$, remember the occupied sites in $[j-w+1,j]$, partitioned by connectivity in the entire occupied prefix. The initial state $s$ has just the site of age zero, where the age of $x$ is $j-x$. Require each old component to keep a representative in the window.

* On reading an occupied site at $j+1$, merge it with all parts containing a site of age $a-1,b-1$, or $w-1$. Read these contacts before forgetting the oldest site.
* On an empty step, form no new component. In either case age the old sites, erase age $w$, and reject if a component outside the merge has lost every representative. Count sites and parts after both operations, including the new site when present. Reject if either count exceeds its cap.

The invariant follows by induction. Edges from a new site go only to its three predecessors. Any component lost from the window would have no edge to unread coordinates. Distinct binary choices from a state label distinct continuations, including when they happen to share a target. The reachable state graph is finite. A return to $s$ ends with the newest integer occupied and a single component. Every return word therefore specifies one connected set, with minimum zero and maximum equal to the number of steps. Conversely that set determines its word including the stopping time.

Let $T(z)$ have one contribution per allowed transition, with weights 1 for empty and $z$ for occupied. The row is the source and the column is the destination. The initial cube supplies a separate factor $z$. The preceding injection gives the coefficientwise inequality

$$
                   z\sum_{j\ge0} (T(z)^j)_{ss}
                       \ \le\ \sum_{n\ge1} A_n z^n.
$$

In particular there is no repeated counting across different scan lengths. The scan caps and the final singleton restrict which connected sets appear. Each coefficient on the left is finite because the maximum coordinate of a connected quotient set of volume $n$ is at most $w(n-1)$.

## Certificate of strict growth

Take $z=q/p>0$. Choose an integer scale $U$. Start at $v_0=Ue_s$ and form $v_{j+1}$ by applying $T(z)$, rounding each coordinate down and capping each value at $32U$. Values on missing edges are zero. Hence $v_{j+d}\le T(z)^d v_j$. Two finite checks suffice, and either one proves the bound.

1. If $v_j(s)>U$, then $(T(z)^j)_{ss}>1$. Concatenation gives geometric growth on multiples of $j$.
2. Alternatively, certify two snapshots $x=v_j$ and $v_{j+d}$ such that $x\ne0$ and $v_{j+d}(i)>x(i)$ wherever $x(i)>0$. The support is finite. Its minimum ratio gives a constant $c>1$ with $T(z)^d x\ge cx$ everywhere. Choose any $i$ of positive support. Since the state graph was built from $s$, there is a prefix of length $k$ with $(T^k)_{si}>0$. Also $x\le U T(z)^j e_s$, so each positive support state has a path back to $s$. For every integer $m\ge0$,
   $$
       U(T(z)^{k+md+j})_{ss}
       \ge (T(z)^k T(z)^{md}x)_s
       \ge c^m(T(z)^k)_{si}x(i).
   $$
   These returns imply divergence of the polycube series.

Strictness also holds in the rate. In the second check fix the integer vector $x$. The finitely many strict polynomial inequalities $(T(z)^d x)_i>x(i)$ on its support persist at some $0<z'<z$. The prefix and return paths still have positive weights there. To use the displayed inequality one may replace $U$ at $z'$ by $\max_{i:x(i)>0} x(i)/(T(z')^j)_{is}$, which is finite. The first check persists by scalar polynomial continuity. Thus the radius of convergence is at most $z'<q/p$, giving $\lambda_3>p/q$.

There is also an explicit version. For $0<t\le1$, every $d$-step path occupies at most $d$ new sites, so $T(tz)^d\ge t^d T(z)^d$ entrywise. With the minimum growth ratio $c$ in check 2, take $t=c^{-1/d}$. The same return argument now bounds infinitely many return weights below by a common positive number. Thus $\lambda_3\ge (p/q)c^{1/d}$. When $d\le w$, every occupied letter of a $d$-step path is still in its final window. If the site cap is $S$, each entry then has degree at most $h=\min(d,S)$, so the same proof gives $\lambda_3\ge (p/q)c^{1/h}$. The argument also works for row-vector iteration on the transposed recurrence.

## Verification

The reference program represents components by disjoint bit masks. A missing target uses a separate zero coordinate. The initial scale is $U=2^b$ with $38\le b\le54$. The program requires $32Uq\le 2^{64}-1$ before enumeration. Since $q<p$, the sum after division is at most $64U\le2^{60}$. Both fit in unsigned 64-bit integers. The final comparison of growth ratios uses unsigned 128-bit cross products, bounded by $2^{118}$. All proof decisions use integer arithmetic.

Run from this directory with GCC or Clang supporting C++20 and unsigned 128-bit integers, and Python 3.10 or newer. OpenMP is optional for the reference implementation. The integer arguments are the three jumps, site cap, component cap, rate numerator, rate denominator, and maximum number of scan steps. An optional final argument sets the exponent $b$, which defaults to 38. The product guard can lower its maximum for a given denominator. A successful exit reports the finite certificate. An inconclusive run returns status 1.

```sh
c++ -O3 -std=c++20 -fopenmp verify.cpp -o verify
python3 controls.py ./verify
OMP_NUM_THREADS=4 ./verify 17 21 22 8 4 147 20 512 54
```

The last command constructs 210,922,790 states. The eight-site replay was run with 30 GiB of system memory. With $U=2^{54}$, all those coordinates are positive after 496 steps and increase at step 512. Their minimum integer gain is 6,583.

A smaller replay, `./verify 17 21 22 7 4 731 100 464`, certifies 7.31 with 41,493,568 states. Every one of them is positive after 448 steps. All 41,493,568 values increase after 16 further steps, with minimum integer gain 1. At six sites, `./verify 17 21 22 6 3 705 100 352` proves a strict lower bound of 7.05. It has 4,292,166 states and minimum integer gain 244 from steps 336 to 352. The small tests compare 20 full return polynomials with direct enumeration of binary words. They check 1,126 lifted shapes against three-dimensional translation classes through size five, translating each image both in a kernel direction and in a direction of nonzero projection.

### Independent replay

Claude Opus 5.5 wrote the independent implementation from the transition specification without access to the reference source. It packs an occupation mask and a restricted-growth string of class labels. It enumerates the transitions from the mathematical specification. The reference implementation above stores a sorted list of component masks. Each implementation compares its complete keys when resolving hash collisions.

```sh
c++ -O3 -std=c++20 -fopenmp independent/column.cpp -o column
OMP_NUM_THREADS=4 ./column --controls
OMP_NUM_THREADS=4 ./column 17 21 22 8 4 147 20 1152 54
OMP_NUM_THREADS=4 ./column 17 21 22 7 4 731 100 464
```

At eight sites, the independent program found 308,392,932 allowed edges. Its 210,922,790 coordinates were all positive at step 496 and grew by at least 6,583 by step 512. No updates were clamped. The exact minimum ratio was
$$
 c=\frac{10\,156\,110\,526\,823}{10\,156\,069\,141\,730}.
$$
The degree bound $h=8$ therefore gives $\lambda_3\ge (147/20)c^{1/8}$. The strict rational rounding in the headline follows from
$$
 (73\,500\,037\cdot 20)^8\,10\,156\,069\,141\,730
 <
 (10\,000\,000\cdot147)^8\,10\,156\,110\,526\,823.
$$

For the seven-site replay, the independent enumeration returned 41,493,568 accessible states and 57,551,077 allowed edges. At steps 448 and 464 the minimum increase was 1, and the minimum ratio was exactly $76\,614\,635/76\,605\,331$. No value reached the cap. The independent controls include exhaustive prefix comparisons through length 18, direct geometric lifts, and rejection of the critical and supercritical target values 3 and 3.001 in a model with growth constant exactly 3. There were 105 passing checks for the forward and backward iterations combined, including controls at both supported scale extremes. The full numerical certificate uses the backward iteration. Selected exact output, build commands, and source hashes are included in the [replay record](replay.txt).

## Prior work

Barequet, Ben-Shachar and Osegueda published the recursive concatenation argument in *Computational Geometry* 98 (2021), article 101790. Its three-dimensional lower bound was 6.6621. A Technion thesis seminar in June 2022 reported the specialized recursive composition bound 6.6799. Barequet and Ben-Shachar studied minimum-perimeter animals in *Algorithmica* 85 (2023), 75–99. Asinowski, Barequet, Ben-Shachar, Osegueda and Rote studied the number of pairwise compositions in *Computing in Geometry and Topology* 3(1) (2024). Barequet and Ben-Shachar's ALENEX 2024 paper, 2026 journal paper and October 2026 corrigendum concern enumeration in the square lattice. [2021 journal article](https://doi.org/10.1016/j.comgeo.2021.101790) · [Technion seminar](https://www.cs.technion.ac.il/events/view-event.php?evid=10245) · [2023 minimum-perimeter paper](https://doi.org/10.1007/s00453-022-01008-9) · [2024 compositions paper](https://doi.org/10.57717/cgt.v3i1.41) · [2026 enumeration paper](https://doi.org/10.1007/s00453-026-01392-6) · [Corrigendum](https://arxiv.org/abs/2610.10632)

In *Counting d-Dimensional Polycubes, Revisited*, EuroCG 2026, Gill Barequet and Tom Feldman report $A_{24}=18\,813\,985\,802\,083\,290\,357$ and the recursive lower bound 6.8942. Natan Ariel Melzer's York University MSc thesis *Compact Representation of Convex Polyominoes and Polycubes*, issued November 6, 2026, gives $A_{22}^{1/21}=6.80269134\ldots$ in its survey. To see the exponent $1/21$, concatenate copies by overlapping the lexicographically last cube of one with the first cube of the next. The resulting sorted list recovers each copy as a block of 22 with consecutive blocks sharing one cube. Thus $k$ copies give at least $A_{22}^k$ animals of size $21k+1$. The stronger EuroCG bound is the comparison for this result. [EuroCG proceedings, section 6 and Table 2](https://eurocg26.fernuni-hagen.de/booklet-contributions.pdf#page=40) · [York thesis record](https://hdl.handle.net/10315/44210) · [York thesis, section 3.2.2](https://yorkspace.library.yorku.ca/server/api/core/bitstreams/43c6796f-9e50-4fb8-940d-807ed35ab50f/content#page=36)

Twisted-cylinder transfer bounds in two dimensions go back to Barequet, Moffie, Ribó and Rote and were strengthened by Barequet, Rote and Shalah. Shalah identified the large number of boundary states as an obstacle to using such a transfer in higher dimensions. The three-dimensional certificate uses a quotient by two independent lattice periods and tracks connectivity with a bounded window. We checked the author publication lists, the 2026 EuroCG proceedings, the citing works indexed by OpenAlex, direct DataCite and Zenodo searches, and searches of the Hexagon mathematics preprint server for “polycubes” and “lattice animals” on December 3, 2026. We found no stronger published three-dimensional lower bound. The repository's eight-venue search output is preserved verbatim. [Barequet, Moffie, Ribó and Rote (2006)](https://doi.org/10.5281/zenodo.8275374) · [Shalah, thesis, discussion of higher dimensions](https://barequet.cs.technion.ac.il/theses/mira-shalah-phd-thesis.pdf#page=92) · [Barequet, Rote and Shalah (2016)](https://doi.org/10.1145/2851485) · [Author bibliography](https://barequet.cs.technion.ac.il/papers.html) · [Venue search](prior-work.md)

The title searches for both “polycubes” and “growth constant” returned zero records in DataCite and Zenodo. Both Hexagon queries returned zero records. Of the three GitHub hits, two were proposals on simple cubic site percolation and square-lattice polyominoes. The third replayed the 17 rational inequalities in Bui's square-lattice polyomino upper bound. Bui's paper was also the OpenAlex hit. [Bui, version 2](https://arxiv.org/abs/2511.00461v2) · [Replay of Bui's inequalities](https://github.com/We-Solve/research/issues/77)
