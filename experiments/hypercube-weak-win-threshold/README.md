# The weak-win dimension of hypercube tic-tac-toe

The first dimension in which Maker can force a line on the board $[n]^d$ has order $n^2/\ln n$, for both geometric lines and combinatorial lines. This answers Beck's Open Problem 12.2 and rules out his proposed quadratic weak-win threshold. On the defensive side, the range of dimensions guaranteeing an ordinary draw improves by a factor of two in its leading coefficient. [Beck, Theorem 12.5 and Open Problem 12.2, pp. 186–187](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=201)

## Reusable core & next barrier

Restrict Maker to lines with the same number of fixed coordinates in each letter orbit. At every point of their union exactly one orbit is overrepresented, and choosing the moving coordinates from that orbit gives a large binomial degree. For Breaker, keep about half of each line and bound the number of ways a point on it can specify the *fixed* coordinates in its moving orbit. Both arguments use Beck's existing hypergraph criteria. The upper and lower asymptotic coefficients differ by a factor of four. Existence of a limiting coefficient remains open. The first winning dimension under ordinary play and the outcomes on the two boards $5^3$ and $6^3$ remain open.

## Statement and conventions

Let $[n]=\{1,\ldots,n\}$, with $n\ge2$. A combinatorial line is a set of $n$ words obtained by varying $t\in[n]$, with each coordinate either constant or equal to $t$, and at least one moving coordinate. A geometric line also allows moving coordinates $n+1-t$. Put $s=1$ for combinatorial lines and $s=2$ for geometric lines. The letter orbits are the singletons for $s=1$ and the orbits of reflection $t\mapsto n+1-t$ for $s=2$. Their number is $q=\lceil n/s\rceil$.

Maker and Breaker alternately claim unoccupied points, Maker first. Only Maker seeks to occupy a line. Let $w_s(n)$ be the least dimension giving Maker a winning strategy. A winning strategy on a subboard extends to the full board: treat an outside move of Breaker as a pass, charging it to an arbitrary unoccupied point of the simulated board. If Breaker subsequently claims a point already charged, charge a new point instead. Maker's simulated moves are always available, and a winning subboard strategy finishes by exhaustion. In particular the winning dimensions form an upper interval by embedding a coordinate face.

**Theorem.** For each $s\in\{1,2\}$,
\[
 \frac{\ln 2}{4s}
 \le \liminf_{n\to\infty}\frac{w_s(n)\ln n}{n^2}
 \le \limsup_{n\to\infty}\frac{w_s(n)\ln n}{n^2}
 \le \frac{\ln 2}{s}.
\]
For geometric lines, ordinary tic-tac-toe is a draw for all sufficiently large $n$ and all $d\le c n^2/\ln n$ whenever $0<c<(\ln2)/8$. Beck's Theorem 12.5 gave the coefficient $(\ln2)/16$ on this side and a weak-win upper bound of order $n^2$. For combinatorial lines the corresponding draw coefficient increases from $(\ln2)/8$ to $(\ln2)/4$.

In ordinary play either player wins by completing a line first. A Breaker strategy prevents a first-player win. Strategy stealing excludes a forced second-player win: the first player could take an extra opening point and then play the purported second-player strategy, replacing any prescribed move already held with a free point. Extra points can only help to complete a line. Finiteness gives the claimed draw. A weak win for Maker, by itself, leaves the ordinary outcome undetermined.

## Two criteria of Beck

The line hypergraph is linear: two different edges meet in at most one point. Indeed two points fix the real affine line through them, and any moving coordinate spans the full interval $[1,n]$. Hence the intersection of that affine line with the board contains precisely the original $n$ points. Linearity persists when retaining a subset of each edge.

We use the following published sufficient criteria for a finite linear hypergraph $(V,\mathcal F)$.

* For $n$-uniform edges, Maker wins if $|\mathcal F|>2^{n-3}|V|$. This is the linear case of Beck's Weak Win Criterion. [Beck–Pegden–Vijay, p. 14](https://www.math.cmu.edu/~wes/pdfs/HalesJ.pdf#page=14)
* For $m$-uniform edges with maximum degree $D$, Breaker wins if some integer $k\ge8\log_2 m$, $k>2$, satisfies
\[
 |\mathcal F|^{m^2 2^{-k/4}}
 \max\!\left\{2^{7k/2}D,\ m2^{5k/2}D^{1+1/(k-2)}\right\}
 \le 2^m .
 \tag{1}
\]
This is the Strong Draw conclusion of Beck's Theorem 37.5. [Beck, p. 490](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=505)

## A dense subboard for Maker

**Finite sufficient condition.** For any positive integers $a,v$, Maker wins in dimension $d=qa+v$ if
\[
 B:=\binom{a+v}{a}>n2^{n-3}. \tag{2}
\]

Take all lines with $v$ moving coordinates and exactly $a$ fixed coordinates valued in each of the $q$ orbits. Let $V$ be their union. At a point $x$ on such a line exactly one orbit $C$ occurs $a+v$ times, and every other orbit occurs $a$ times. Conversely, at any word with this profile, choose $v$ of the $a+v$ positions in $C$ to move. Keep the remaining coordinates fixed at their values in $x$.

For a combinatorial line the choice determines the entire line. For a two-letter geometric orbit choose the smaller letter of $C$ as the parameter at $x$. Each selected position now has exactly one possible orientation. For the one-letter middle orbit on an odd geometric board, each of the $2^v$ choices of orientations works, and global reversal identifies pairs. The resulting $2^{v-1}$ lines are distinct, since their endpoint pairs recover their signs up to simultaneous reversal. Choices of different moving sets always yield distinct lines. Thus every point of $V$ has degree at least $B$, including at the middle letter. The family is nonempty by construction. Double counting gives $n|\mathcal F|\ge B|V|$, so (2) implies the Weak Win Criterion on $V$.

For any fixed $\epsilon>0$ take
\[
 a=\left\lceil\frac{(\ln 2+\epsilon)n}{\ln n}\right\rceil,\qquad
 v=\left\lceil\frac{n^2}{(\ln n)^2}\right\rceil .
\]
The product formula gives $B=\prod_{j=1}^a(1+v/j)\ge(v/a)^a$. Since $\ln(v/a)=\ln n-\ln\ln n+O_\epsilon(1)$, we have $\ln B\ge(\ln2+\epsilon+o(1))n$. This exceeds $\ln(n2^{n-3})$ eventually. Also $(qa+v)\ln n/n^2\to(\ln2+\epsilon)/s$. Letting $\epsilon$ decrease to zero proves the upper bound.

## Truncating lines for Breaker

We use Beck's truncation and reconstruction from Theorem 12.2 (pp. 176–178), retaining the binomial estimate in the degree bound. [Beck, pp. 177–178](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=192)

Fix $d$ and let $b=\lfloor 2sd/n\rfloor$. On each original line let $f_C$ count its fixed coordinates with values in orbit $C$. Discard every parameter position whose orbit has $f_C>b$. At most $\lfloor d/(b+1)\rfloor$ orbits can exceed $b$ because $\sum_C f_C\le d$. Each orbit contributes at most $s$ positions and $sd/(b+1)<n/2$. Also discard the middle position on odd geometric lines. At least $m=\lfloor n/2\rfloor-1$ positions remain. Keep any $m$ of them, using a fixed choice per line. For large $n$, $m\ge2$, so distinct edges stay distinct by linearity.

To count retained edges through a point $x$, first choose the parameter orbit $C$ in at most $q$ ways. Write $I_C(x)=\{i:x_i\in C\}$. Every moving index belongs to $I_C(x)$. The subset $J\subseteq I_C(x)$ of *fixed* indices inside this orbit has size $f_C\le b$. Specifying $J$ specifies the moving set $I_C(x)\setminus J$, while all other coordinates are fixed to their values in $x$. In the geometric case the surviving orbits have two letters, so the smaller parameter convention again determines every moving orientation. In the combinatorial case each moving coordinate is the parameter. This gives
\[
 D\le q\sum_{j=0}^b\binom dj,\qquad
 |\mathcal F|\le(n+s)^d. \tag{3}
\]
The second inequality counts line descriptions before truncation. The exceptional odd midpoint was discarded precisely because its orientations cannot be recovered from $x$ and $J$.

Fix $0<c<(\ln2)/(4s)$ and let $d=\lfloor c n^2/\ln n\rfloor$. Then $b=(2sc+o(1))n/\ln n$ and $\ln(d/b)=\ln n+O_s(1)$. For all sufficiently large $n$, $1\le b\le d/2$. The binomial sum is at most $(b+1)(ed/b)^b$, whence
\[
 \ln D\le (2sc+o(1))n,\qquad \log_2|\mathcal F|=O(n^2).
\]
In particular $\log_2 D\le m-\eta n$ for some fixed $\eta>0$. Apply (1) with $k=\lceil\sqrt m\rceil$, which eventually exceeds $8\log_2 m$. On taking binary logarithms its first factor contributes $m^2 2^{-k/4}O(n^2)=o(1)$. The two terms inside the maximum contribute at most $\log_2D+O(\sqrt n+\log n)$, since $\log_2D/(k-2)=O(\sqrt n)$. Thus (1) holds. Breaker prevents every truncated edge and hence every original line. Monotonicity in dimension extends the conclusion to all smaller boards, and taking $c$ up to $(\ln2)/(4s)$ proves the lower bound.

## Exact replay

Run **python3 -E -B -O verify.py** in this directory. The verifier enumerates endpoint pairs on small boards, checks both incidence arguments and the exceptional midpoint, and evaluates explicit finite Maker and Breaker certificates with integers. The general bounds follow from the proofs above. Primary-source locations and the search records are listed in [sources.md](sources.md).
