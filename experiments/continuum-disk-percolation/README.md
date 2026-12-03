# A deterministic upper bound for planar Gilbert disk percolation

Let \(\lambda_c\) be the infimum of intensities for which a homogeneous planar Poisson process has positive probability of an infinite component when points at distance at most one are joined.

**Theorem.** \(\lambda_c<9/4\). Equivalently, for intersecting grains of radius one, the critical intensity is less than \(9/16\). The change of scale doubles distances and divides intensity by four. At unit Poisson intensity the critical connection distance is therefore less than \(3/2\), since rescaling a connection distance \(r\) to one multiplies point intensity by \(r^2\).

Hall's Theorem 4 gave \(0.843\) for grains of radius one, or \(3.372\) at connection range one. Philips, Panwar and Tantawi subsequently proved that the critical mean degree is below 10.526, or \(\lambda_c < 10.526/\pi \simeq 3.35053\). The present bound improves this latter upper bound by 32.85%. It is the smallest deterministic bound for which we found a valid proof in the literature search. [Hall (1985)](https://doi.org/10.1214/aop/1176992809) · [Philips, Panwar and Tantawi (1989)](https://doi.org/10.1109/18.42219) · [Ng, Mao and Anderson (2013), §V.B](https://www.guoqiangmao.com/ewExternalFiles/Ng13Critical.pdf)

Balister, Bollobás and Walters put the critical mean degree \(\pi\lambda_c\) between 4.508 and 4.515 at 99.99% confidence using random trials. The certificate below is deterministic. [Balister, Bollobás and Walters (2005)](https://doi.org/10.1002/rsa.20064)

## Hexagons and entrances

Tile the plane by regular hexagons of side \(a=39/100\). Their centers form the triangular lattice. Each cell is a clique because \(2a<1\). Cut each of its six equilateral sectors into \(N^2\) triangles of side \(a/N\), with \(N=48\). Boundaries have zero Poisson measure, even in the countable tiling. Write \(m=6N^2\), \(v=\sqrt 3(a/N)^2/4\) for one triangle's area, and \(\lambda=9/4\).

We embed an independent site field in these microtriangles. Let \(S=10^{14}\), \(s=1732050807/10^9<\sqrt3\),
\[
 x=\left\lfloor S\lambda s(a/N)^2/4\right\rfloor,\qquad
 z=\big(S-x+\lceil x^2/(2S)\rceil\big)/S .
\]
These parameters give \(x=6431760931\) and \(Sz=99993568445907\). In particular \(0<z<1\), and \(e^{-\lambda v}<e^{-x/S}\le 1-x/S+(x/S)^2/2\le z\). Thus \(\lambda'=-\log(z)/v<9/4\). At intensity \(\lambda'\) the microtriangle vacancy indicators are already independent with probability \(z\). We prove percolation at this one intensity. Every occupied triangle supplies a Poisson point.

Fix a forward center displacement. For source triangle \(i\), let \(A_i\) be the indices in the neighboring cell whose closed triangles are within unit distance of every point of \(i\), meaning that every cross-pair has distance at most one. These are precisely the pairs passing all nine vertex tests. Indeed a difference of two convex combinations is a convex combination of vertex differences. Rotations through multiples of 60 degrees give the other displacements.

We use the incoming direction of a cell as its forward axis. In oblique coordinates with basis vectors at 60 degrees and unit \(a/N\), the forward center displacement is \((N,N)\), rotation by 60 degrees is \(R(x,y)=(-y,x+y)\), and squared lengths in grid units are \(x^2+xy+y^2\). The reference sector has vertices \((0,0),(N,0),(0,N)\). All entrances below are in coordinates aligned with the step that discovers the cell.

## Exploration and the three-child comparison

Start a breadth-first search on the cell centers. Each accepted cell tests **all** its previously untested neighbors in one batch. Its predecessor and their two common neighbors are already tested or accepted. The only possible fresh directions relative to its incoming direction are therefore left by 60 degrees, straight, and right by 60 degrees. Each untested cell is approached just once, even when its test fails.

An accepted, unprocessed cell reached from source \(i\) has revealed only its entrance event \(E_i\), the presence of an occupied triangle in \(A_i\). At the start of its batch reveal its whole microtriangle configuration \(X\). In each fresh direction \(r\), select an occupied source triangle maximizing the integer score \(b_{jr}\) defined below. Use a deterministic tie rule. If \(g\) is the size of the entrance offered by \(j\) in that direction, choose
\[
 b_{jr}=\left\lfloor D(1-u_g)\right\rfloor,\qquad
 u_g\ge z^g,\quad 0\le b_{jr}\le D,\qquad D=96,
\]
using the upper endpoints in the certificate. In the child's forward coordinates the selected entrance type is \(R^{-r}j\), giving \(g=|A_{R^{-r}j}|\) for \(r=-1,0,1\). Write \(b_r(X)\) for the maximum score, with value zero for an empty configuration. Reveal just the hit indicator in the selected child entrance. On a hit, accept a provisional success with independent probability \(b_r(X)/(D(1-z^g))\). Rounding gives \(b_r(X)\le D(1-z^g)\), so the thinning probability is at most one. A zero score always gives failure. Conditional on \(X\), each provisional bit \(Y_r\) has success probability \(b_r(X)/D\), and these bits are independent since the fresh cells are disjoint. For a direction that is already tested, generate a dummy bit with the same conditional law using a fresh uniform variable. The dummy never tests the old cell again.

Let \(\mu_i\) be the joint law of the three bits after averaging \(X\) conditional on \(E_i\). A finite check below proves that each nontrivial increasing event \(V\subset\{0,1\}^3\) satisfies
\[
 \mu_i(V)-|V|/8\ \ge 172570636878/10^{14}.
\]
In particular \(\mu_i\) stochastically dominates three independent Bernoulli variables with parameter \(p=1/2+1/2000\). Coupling the product laws at \(p\) and \(1/2\) with the same three uniform variables changes any event probability by at most \(3/2000\). On a finite poset the increasing-event inequalities are equivalent to a coupling with coordinatewise order. Equivalently, the transportation network linking product atoms \(l\) to provisional atoms \(y\ge l\) satisfies the max-flow cut conditions: for any set \(B\) of product atoms, its mass is at most its upward closure's product mass, which is at most \(\mu_i(\uparrow B)\). [Strassen (1965)](https://doi.org/10.1214/aoms/1177700153)

At a batch boundary use this coupling's conditional kernel from \(Y\) to product bits \(L\), and enqueue just the fresh cells with \(L_r=1\). The kernel depends on the entrance type and the three provisional bits. Its random coins are independent of all point data. Conditional on the history **before** revealing \(X\), the new product labels have law \(\operatorname{Bernoulli}(p)^{\otimes3}\). The locations of the fresh neighbors are known at that boundary, so projecting out the dummy indices preserves independence.

Here is the conditional-law invariant justifying iteration. Given the exploration through a completed batch (also recording processed configurations, selected entrance masks, hit indicators, and labels), the configurations of queued cells are mutually independent, each conditioned only to hit its recorded entrance. Untested cells still have their original independent law. Given the current configuration, the mask chosen in each fresh cell is fixed. The only observation of that cell is its own hit indicator. Both thinnings use just the processed configuration, indicators, and extra randomness. Conditional on these data the unobserved configurations in distinct fresh cells retain their product of conditional laws. An enqueued cell necessarily had a hit, and every old queued cell was left untouched. This proves the invariant by induction. The product comparison uses the history at batch boundaries; fixing \(X\) first in that comparison would give a different distribution.

For initialization condition on every root microtriangle being occupied, and on each of its six neighbors hitting one specified nonempty entrance from the root. These finitely many events have positive probability and leave the neighbors independent subject only to their separate entrances. Declare the seven cells accepted, queue the six neighbors with the root as predecessor, and record the root as processed. Fix a deterministic queue and neighbor order. At each step the unseen locations to test are determined by the past, and their new labels have the same product law as unread sites in an iid field. Induction on the batch number identifies the law of every finite exploration prefix. Subsequent label tests thus explore exactly the triangular-lattice iid site cluster of the forced-open star. This cluster has positive probability of being infinite for \(p>1/2\), by the triangular site threshold and monotonicity under forcing finitely many sites open. Each discovery joins a parent point to a child point across its certified entrance. In-cell cliques connect all such edges, and infinitely many cells give infinitely many points. This proves the theorem. [Kesten, *Percolation Theory for Mathematicians* (1982)](https://doi.org/10.1007/978-1-4899-2730-9) · [Smirnov and Werner (2001), introduction](https://arxiv.org/abs/math/0109120)

## Integer certificate

For \(T\) a subset of the three directions, let \(J_T=\Pr(E_i,\ Y_r=0\text{ for all }r\in T)\) under the unconditioned current-cell field. For given independent thresholds \(k_r\in\{1,\ldots,D\}\), put \(U=\bigcup_{r\in T}\{j:b_{jr}\ge k_r\}\). The conditional failure probabilities given \(X\) allow the following exact evaluation:
\[
 J_T=D^{-|T|}\sum_{(k_r)_{r\in T}}
       \left(z^{|U|}-z^{|U\cup A_i|}\right).
\]
The difference is the probability of a void in \(U\) and a hit in \(A_i\). The empty threshold tuple gives \(J_\varnothing=1-z^{|A_i|}\).

For an increasing event \(V\), set \(f(s)=1_V(111\mathbin{\mathrm{xor}}s)\), with \(s\) the set of failure bits. The coefficient of the failure monomial on \(T\) is \(c_T=\sum_{s\subseteq T}(-1)^{|T|-|s|}f(s)\). Boolean Möbius inversion gives \(\Pr(E_i,Y\in V)=\sum_T c_TJ_T\). The verifier enumerates the 18 proper nonempty increasing events on three bits for each of the 13,824 entrances, bounding \(8\sum_T c_TJ_T-|V|J_\varnothing\) from below before dividing by \(8J_\varnothing\).

The intervals for \(S z^h\) start at \([S,S]\); multiply both endpoints by \(z\) and round down and up respectively. Interval subtraction and multiplication by signed coefficients are outward. The program groups uniform thresholds inducing identical sets. A three-dimensional cumulative histogram counts microtriangles outside \(U\), both in the full cell and inside \(A_i\). The two exponents in the displayed difference are \(m-\#U^c\) and \(m-\#U^c+\#(U^c\cap A_i)\). Omitted directions carry weight \(D\), so the common denominator for all moments is \(D^3\). The calculation uses signed 128-bit integers for scaled products and sums. For the supported \(D\le100\), each aggregated moment has magnitude at most \(2SD^3\); even multiplying by 8 coefficients of magnitude at most 72 and by \(S\) stays below \(2^{127}\).

Compile with a C++20 compiler that supports signed 128-bit integers and the `<bit>` header, such as GCC or Clang. An optimized single-process run of the positive case took 9.6 seconds with 28,196 KiB peak resident memory on a 64-bit Linux system.

```sh
c++ -std=c++20 -O3 verify.cpp -o verify
./verify 48 390 2250 96
python3 small_controls.py ./verify
./verify 48 390 2230 96  # exits 1, with a negative upper endpoint for one event
```

Expected output, in command order:

```text
PASS mesh=48 side=390/1000 intensity=2250/1000 resolution=96 entrances=13824 upsets=18 indexed_entrance=7006 indexed_upset=204 conditional_slack_lower=172570636878/100000000000000
Exact enumeration agrees on 432 event intervals across 4 cases; positive and negative controls both exercised.
FAIL mesh=48 side=390/1000 intensity=2230/1000 resolution=96 entrances=13824 upsets=18 indexed_entrance=4702 indexed_upset=204 witness_slack_upper=-83749666562/100000000000000
```

The small control enumerates all 64 parent configurations and all eight child outcomes with exact fractions for each of four one-hexagon meshes with \(N=1\). It checks 432 individual enclosures, including positive and negative cases. At intensity 2.23 the last command bounds one conditional slack above by \(-83749666562/10^{14}\). This failure concerns the chosen comparison and gives no lower bound on the physical critical intensity.

## Independent replay

A clean-room Python implementation received the mathematical specification and the rational parameters. It used a separate axial-coordinate enumeration of the triangles and a 123-bit outward enclosure for the moments. At intensity \(9/4\) it passed all 248,832 entrance/event pairs and verified 13,824 reflection identities. At intensity \(223/100\) it rejected 22 pairs. The C++ verifier above supplies a strictly negative upper endpoint for one pair at that intensity.

The independent verifier requires Python 3 and NumPy. It can be run from this directory with the following commands. The two full runs return exit codes 0 and 1 respectively.

```sh
python3 independent/verify.py --N 48 --a 39/100 --l 9/4 --D 96 --workers 4
python3 independent/verify.py --N 48 --a 39/100 --l 223/100 --D 96 --workers 4
python3 independent/controls.py
```

## The smaller bound claimed by Bagchi

Bagchi's Theorem 2.2 claims an upper bound of 1.568 in the same normalization. The author's full version defines a central disk \(C\) of radius \(1/2\). The relay definition is unnumbered in §2.1, immediately before Claim 2.1, and is illustrated in Figure 3. Writing \(C=C_0(t)\), \(t_r\) for the tile to the right and \(B(c,1)\) for the unit disk, the stated operation is
\[
 E_r(t)=\left(t\cap\bigcap_{c\in C_0(t)\,\cup\,E_l(t_r)} B(c,1)\right)\setminus C_0(t).
\]
The proof of Claim 2.1 explicitly gives unit length as the upper bound on each connecting edge. For a point \(z\) at distance \(t\) from the center of \(C\), the supremal distance to a point of \(C\) is \(t+1/2\). Thus the intersection of the unit disks is exactly \(C\). Subtracting \(C\) leaves an empty relay region, and requiring an occupied exterior relay has probability zero. A boundary convention can change only a null set. This issue concerns the construction proving Theorem 2.2. The numerical inequality itself remains possible. The author's bibliography identifies this version as the full version of the 2010 conference article. [Bagchi, §2.1, Figure 3 and Theorem 2.2, pp. 5–7](https://arxiv.org/pdf/0805.4060) · [IPDPS article](https://doi.org/10.1109/IPDPS.2010.5470372) · [Author's bibliography](https://www.cse.iitd.ernet.in/~bagchi/pub.html)
