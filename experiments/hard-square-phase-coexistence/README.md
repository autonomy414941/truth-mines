# Phase coexistence for the square-lattice hard-core model

**Theorem.** For every real activity $\lambda\ge 949/200$, the nearest-neighbor
hard-core model on $\mathbb Z^2$ has at least two Gibbs measures.

Blanca, Chen, Galvin, Randall and Tetali (BCGRT) proved coexistence for
$\lambda>5.3506$. Their unweighted taxi-walk criterion cannot reach below
$4.8771$. We use the same contours. A concave corner forces a particular
occupied site to survive the shift used in their Peierls argument. Averaging
over the configurations produced by the shift pays for that occupation.
The local shape of the contour controls how many corners can claim the same
site. We also exclude signed turn patterns that would disconnect the
interior or the exterior of a large contour. [BCGRT, *Phase coexistence for the hard-core model on* $\mathbb Z^2$,
§§2–4](https://doi.org/10.1017/S0963548318000238).

## The contour and its exterior

Write $U_m=[-m,m]^2\cap\mathbb Z^2$. A configuration is an independent
set. It is $m$-odd if all odd sites of $U_m$ have all four neighbors vacant.
Write $O_m$ for this event. For a cardinal unit vector $s$ let $E_{m,s}$
be its translate by $s$: all even sites of $U_m+s$ have all four neighbors
vacant. Each of these cylinder events is preserved by deletion.
Use the finite free region $D_N=\{x:\|x\|_1\le N\}$, $N>2m+3$.
Outside it occupy all even sites and no odd sites. Give a legal configuration
$I$ weight $w(I)=\lambda^{|I\cap D_N|}$.

For $I\in O_m$, take all unblocked odd sites (all four neighbors vacant in $I$)
together with their neighbors. Let $R$ be the component containing $U_m$.
An odd site outside the diamond has an even neighbor outside the diamond,
and a neighbor of an unblocked odd site cannot be an occupied even site.
Thus $R\subset D_N$. Fill its finite holes to obtain $W$. The exterior
of the diamond is connected to infinity, so $W\subset D_N$ as well.
The boundary edges join an even $u\in R$ to an exterior odd $q$.
Here $u$ is vacant and $q$ is blocked, since otherwise its star would join $R$.
BCGRT draw a simple cycle $\Gamma$ through the midpoints of these boundary
edges. In a unit square $u,q,v,z$ in cyclic order, connect the midpoint
of $uq$ to that of $qv$ if $v\in R$, and to that of $uz$ otherwise.
This rule depends only on the two even vertices. A neighbor of exterior $q$
in $W$ belongs to $R$ since a hole cannot be adjacent to the infinite
complementary component. The only lattice edges crossed by the simple cycle
join $R$ to its infinite complementary component. That component connects
to infinity without crossing the cycle. The connected $R$ is on the other
side, and each finite hole attaches to $R$ by an uncrossed edge. Thus the
vertex interior is exactly $W$. BCGRT Lemmas 3.1–3.3 give
$n=|\Gamma|\ge 2\sqrt2\,m$. Their construction and
lemmas apply verbatim with reachability of infinity outside $R$ in place of
reachability of the outside of the box. The square $U_m$ in the definition
of homogeneity is unchanged.

For a cardinal direction $s$ shift all occupied sites in $W$ one step in
direction $s$ and retain the exterior. The shifted configuration $I_s$
has the same weight as $I$. The set $B_s=\{u\in W:u-s\notin W\}$
consists of even vacancies which can all be added simultaneously.
The four cardinalities sum to $n$. Fix a maximizing $s$ with deterministic
tie breaking. For each $S\subset B_s$, the image $J=I_s\cup S$ is
in $E_{m,s}$. Indeed, if $z$ is odd in $U_m$ and $u$ is its neighbor, then
$u$ is a vacant even site of $R$. We need $u+s$ vacant in the image.
If $u+s\in W$, its sole possible preimage under the shift is the vacant
$u$. If $u+s\notin W$, it is an exterior odd neighbor of $u$, hence
blocked by an occupied even site in $I$ and vacant by independence.
No added site is odd. This proves the assertion for the *translated*
window, including its corners. Given $\Gamma,s,J$, remove $J\cap B_s$ and undo the shift
inside $W$ to recover $I$. Independence and recovery are BCGRT Lemmas 3.5–3.6.
The shift and additions occur inside $W\subset D_N$ and hence preserve
the exterior condition and the claimed finite-volume weight ratio.

A fixed-window shift can move an occupied even site from a hole of $R$
to an odd site adjacent to $U_m$. The twelve shifts of three corner-hole
configurations checked in [controls.py](controls.py) exhibit this failure of
the fixed-window conclusion in BCGRT Lemma 3.7. The translated-window
argument above also applies to their original unweighted contour sum.

## The probability of a forced occupation

At an inward (interior angle $270^\circ$) turn of $\Gamma$, its two
incident segments cut around the same exterior odd site $q$. Indeed, at
the midpoint of $uq$ both adjacent segments lie either on the $q$ side
or on the $u$ side if there is a turn. The short sector contains the
corresponding endpoint, and it is the exterior sector precisely on the
$q$ side. The square rule therefore puts three even neighbors of $q$ in
$R$. All are vacant. The remaining neighbor $e$ is occupied, because
$q$ is blocked. It is in the exterior of $W$, being adjacent to $q$
and outside $R$. These three crossed edges give exactly one such turn at
$q$, at the midpoint opposite $e$. Call $q$ a leaf of $e$. Conversely
an exterior odd $q$ with three neighbors in $R$ gives this turn by the
square rule. If $\|q\|_1\ge N$, at least two neighbors of $q$ are outside
$D_N$, a contradiction. Thus $e\in D_N$ and its occupation is free
to change in the finite-volume ensemble. This is the reason for the
diamond-shaped outer volume.

Let $F(\Gamma)$ be the set of distinct sites $e$ so obtained. It is
determined by the contour and is occupied in every image $J$. For fixed
$\Gamma,s$, summing the weights of all images of each source gives
$w(I)(1+\lambda)^{|B_s|}$, with no collisions between different sources
for that $\Gamma,s$. Among the $E_{m,s}$ configurations the weight fraction
containing any specified set $F$ of free sites is at most
$t^{|F|}$, $t=\lambda/(1+\lambda)$. Indeed all deletions $J\setminus T$,
$T\subset F$, belong to $E_{m,s}$, and from each one we recover both $J$ and
$T$ by restoring $F$. Summing the weights multiplies the total weight of
the configurations containing $F$ by $(1+1/\lambda)^{|F|}$.
Consequently
\[
 \Pr^{\rm even}_{D_N}(O_m)
 \le \left(\sum_s \Pr^{\rm even}_{D_N}(E_{m,s})\right)
       \sum_{\Gamma\ {\rm possible}}(1+\lambda)^{-n/4}t^{|F(\Gamma)|}.                                      \tag{1}
\]
There is no independence assumption on the occupations of exterior sites.

## Counting distinct witnesses

Traverse the polygon in a fixed sense. A gap between turns counts its
edges. For each concave turn with incoming and outgoing gaps $a,b$,
give the turn charge $h=0$ if $b=3$, charge $1/2$ if $a=b=2$, and
charge $1$ otherwise. Convex turns have charge zero. We claim that
$g(\Gamma)=\sum h\le |F(\Gamma)|$.

To see this, translate a witness $e$ to $(0,0)$ and rotate a leaf to
$(1,0)$. Its three interior neighbors are $(2,0),(1,\pm1)$ and its turn
is at $(3/2,0)$. If the north neighbor $(0,1)$ is also a leaf of $e$, the
square rule joins $(3/2,0),(1,1/2),(1/2,1),(0,3/2)$ in order. The three
edges are collinear, with a concave turn at each end. Rotations and
reflections give the same fact for each adjacent pair of leaves.
In either traversal, each such pair discounts one unit of charge at the
earlier end. Distinct adjacent pairs have different directed gaps. For one
leaf, two adjacent leaves, three leaves, or four leaves, the respective
upper bounds on their total charge are $1,2-1,3-2,4-4$.

The remaining case consists of exactly the east and west leaves.
The even sites $(\pm1,\pm1)$ are interior. The exterior odd sites
$(0,\pm1)$ neighbor $e$. Neither $(0,2)$ nor $(0,-2)$ can belong to $R$,
since this would give a third leaf. For the east leaf the square rule
gives two straight steps from $(3/2,0)$ through $(1,1/2)$ to $(1/2,1)$,
where the path turns toward $(1,3/2)$ because $(0,2)\notin R$.
Reflection across either coordinate axis gives all four flanks of the
two leaves. Each leaf has both gaps two, so their total charge is one.
Here $(0,\pm1)$ lie outside $W$ because $e$ is in the infinite complement
and no neighbor of the occupied $e$ is an unblocked odd site.
This proves the claim for every group sharing a witness.

## Signed patterns on a large contour

[The catalogue](corners.txt) consists of words over straight ($0$),
concave ($1$) and convex ($2$). For the local geometry orient the interior
to the left, reflecting the entire plane if the traversal is clockwise.
In coordinates twice the lattice scale, a contour edge is a diagonal
vector $(\pm1,\pm1)$. Rotate the first edge to $(1,1)$. Its first
midpoint is either $(1,0)$ or $(0,1)$ modulo translations by twice
lattice vectors. A rotation and a lattice translation take every occurrence
to one of these two placements. An odd translation swaps the absolute
parity classes, but the checker uses only their relative parity.
Each occurrence of a word would include one more edge than letters.

At each midpoint the endpoint on the left is an even vertex in $R$ and
the endpoint on the right is an exterior odd vertex. Both incident
tangents must give the same endpoints. Two consecutive midpoints in a
square share either their interior endpoint or their exterior endpoint.
If they share the interior endpoint, the opposite even corner is outside
$R$ by the square rule and is exterior since it neighbors the exterior
odd endpoint. This initializes sets of forced interior even vertices
$A$, exterior even vertices $B$ and crossed exterior odd vertices $Q$.

[The finite geometry checker](templates.py) uses these implications.

* Every odd neighbor of $B$ is exterior. If it belonged to $R$ its star
  would include a vertex of $B$, and a hole cannot touch the exterior.
* Any exterior odd vertex adjacent to $A$ is blocked. Its blocker lies
  outside $A$; if there is only one candidate, that even site is occupied
  and exterior. Zero candidates are impossible.
* Each $u\in A$ has an unblocked odd star center in $R$ as a neighbor.
  Exterior odd sites are ineligible. A single candidate forces its full
  star into $R$; zero candidates are impossible. Conversely, if all
  four even neighbors of an odd site belong to $A$, they are vacant;
  its star joins $R$.

The checker stops after at most four rounds of these implications. The facts
derived by then suffice for all exclusions in this catalogue. Each forced exterior
vertex must escape every finite obstacle made of forced interior sites.
Each interior vertex must reach $U_m$ within the connected $R$. For
large $m$, $U_m$ cannot fit in the bounding rectangle of the forced
exterior sites of any placement in the finite catalogue. An interior
vertex trapped by them therefore also rules out the word. In the checker
a nearest-neighbor flood either leaves the bounding rectangle or
exhausts the component. A word is excluded only if both placements are
impossible. These tests apply uniformly once $m$ exceeds the maximum
span in this finite calculation. No classification of all impossible
words is needed.

## An exact weighted count

After cutting one edge at a vee of the polygon, BCGRT Lemmas 3.9–3.10
identify its remaining $n-1$ edges with a directed self-avoiding walk.
Compose their clockwise rotation and dilation with the reflection
$(x,y)\mapsto(x,-y)$ to use the following Manhattan convention: even
rows point east, odd rows west, even columns north and odd columns south. Consecutive turns are forbidden.
The turn sense repeats after an odd gap and reverses after an even gap.
This follows also by comparing the directed transverse streets at the
two ends of a straight run. Hence the concavity of the next turn can be
updated from the previous concavity and the parity of the gap. Once
the starting vee, initial heading and turn data are specified, the
straight/turn word determines the contour; there are $O(n^2)$ choices,
since it encloses the origin and has length $O(n)$.

Write $\lambda_0=949/200$, $r=90881/100000$ and $\sigma=77409/50000$.
Direct integer comparison gives $r^2\ge\lambda_0/(1+\lambda_0)$ and
$\sigma^4<1+\lambda_0$. Our automaton starts just after the first edge from
the vee, with gap one and both choices of concavity and of whether the
gap preceding the cut turn was two. A straight step has weight one; at
the next turn charge the *previous* turn by multiplying by $r^{2h}$.
Capping the gap at the two classes “even at least four” and “odd at
least five” loses none of its required information. One starting history
matches the polygon. All charges applied along that word refer to distinct
turns of the full contour, with their correct two gaps. Any omitted terminal
charges are nonnegative. Therefore the product of its edge weights is
at least $t_0^{g(\Gamma)}$, where $t_0=\lambda_0/(1+\lambda_0)$.

Forbid all words tracing a simple return of at most 48 edges, and two
consecutive turns. To generate the return words in [verify.cpp](verify.cpp),
take a first step east, branch by straight or turn on the directed lattice,
stop on first repetition and record a word if the repeated site is the
starting point. Each word has one fewer letter than edges. Any oriented
edge can be sent to the initial east edge by a Manhattan lattice automorphism
(BCGRT §4); equivalently a translation plus suitable coordinate reflections
and possibly a coordinate swap aligns the directed rows and columns.
Consequently a self-avoiding walk cannot contain any forbidden word.
For each signed pattern, the binary straight/turn word and the type of
its last turn determine every sign by the gap parity rule. The verifier
checks this consistency before tagging the terminal node with that type.
A suffix is rejected only when its tag matches the most recent turn;
an unsigned return rejects either type. The trie with failure links keeps the longest suffix that is a prefix of a
forbidden word and rejects a completed forbidden suffix. Its product with
the turn data above has a nonnegative weighted transition matrix $A$.
The sum over walks of $j$ decisions from a seed equals $(A^j{\bf1})_{\rm seed}$.

Start at $x_0=2^{42}{\bf1}$, and iterate $x_{i+1}=\lceil Ax_i/\sigma\rceil$
componentwise with integers. At $j=80$ the computation certifies
$x_{j+16}\le\alpha x_j$ for some $\alpha<1$: each positive component
decreases by at least 31,084, and each zero stays zero. On the finite
positive support take the maximum of the ratios. Thus $(A/\sigma)^{16}x_j
\le\alpha x_j$, and $(A/\sigma)^j{\bf1}\le 2^{-42}x_j$. Iteration in blocks
of 16 and bounding the 16 possible remainders proves exponential decay
of $(A/\sigma)^i{\bf1}$. The verifier computes using unsigned 128-bit
intermediates with 64-bit stored values; its parameter and range checks
make all integer operations in the recurrence exact.

In (1) replace $|F|$ by $g$. At $\lambda_0$ the weighted count for length
$n$ is bounded by a constant times $n^2\sigma^{n-2}$, which divided by
$(1+\lambda_0)^{n/4}$ is summable. For every individual contour,
\[
 \frac{d}{d\lambda}\log\big[(1+\lambda)^{-n/4}
                  (\lambda/(1+\lambda))^g\big]
       =\frac{g/\lambda-n/4}{1+\lambda}.
\]
Since $0\le g\le n$, this is nonpositive for all $\lambda\ge4$.
The same tail estimate therefore holds on the **entire half-line**
$\lambda\ge\lambda_0$, uniformly in $N$. Choose $m$ large enough for the signed tests and for the uniform
contour sum to be less than $1/4$. Take any subsequential limit $\mu$
of the even-exterior measures as $N\to\infty$; it is a Gibbs measure
by the finite-range specification. The events in (1) are cylinders.
If the Gibbs measure were unique, every translate of $\mu$ would
coincide with $\mu$ because the specification is translation invariant.
Then $\mu(E_{m,s})=\mu(O_m)$ for each of the four shifts. Inequality
(1) would imply $\mu(O_m)<\mu(O_m)$: the event has positive probability
since emptying $U_{m+1}$ has conditional probability at least
$(1+\lambda)^{-|U_{m+1}|}$. Thus uniqueness is impossible.

## Reproduction

Use a C++17 compiler with unsigned 128-bit integer support. Run the geometry
checker and the weighted counter on the same unchanged catalogue file.

~~~sh
python3 -B templates.py corners.txt
c++ -O3 -std=c++17 verify.cpp -o verify
./verify 48 90881 100000 77409 50000 176 42 corners.txt
python3 -B controls.py ./verify
~~~

The geometry checker accepts 2,582 signed words of up to 26 letters.
The counter enumerates 9,413,204 simple return words, 83,016,339 trie
nodes and 75,206,591 reachable product states. The contraction from
iteration 80 to 96 has minimum decrease 31,084. Without the signed
catalogue, the same verifier at $\lambda=4.87$ uses arguments
`48 9109 10000 15565 10000 176 42` and certifies a minimum decrease
of 10,027 from iteration 64 to 80 (over 109,522,556 reachable product states). See [the literature
comparison](literature.md) for the record search.

The [independent checks](audit.md) include a separate implementation of
the weighted count, geometric tests, and negative controls.
