# Certificate for hard-square uniqueness on the square lattice

The [theorem and reduction](../../TruthMines/Results/HardSquareMixing/README.md)
use the two finite objects described below. The family has one conclusion,
uniqueness for every $0<\lambda\le72/25$. All decisions in both replays
use integers or exact fractions.

## Shell tests from 2.75 to 2.88

Each text file in `bands` covers one **closed** activity interval.
`shell.py` checks consecutiveness, translates the observations to the
center and enumerates all independent sets of $K_3$. `annulus.cpp`
integrates the remaining four shells and tests all possible exterior
changes. There are 21,887,887 comparisons in each of four bands.

### Meaning of the observations

Number the sites in $B_k$ counterclockwise, starting at $(k,0)$.
Side zero consists of $(k-i,i)$ for $0\le i<k$. The next three sides
are successive quarter turns. Bit zero denotes the first site. A header
$l,h,d$ gives the interval $[l/100,h/100]$ and maximum degree $d$.
Use $s=(100\lambda-l)/(h-l)$. The following records specify $f$ for
`ShellTest`, with unlisted values zero. All sums over the dihedral group
use all eight elements, including repetitions of symmetric events.

* An `O` record gives a ten-bit pattern and a list of integer coefficients
  in ascending powers of $s$. Read the first five bits on $B_3$ at
  indices $-2,-1,0,1,2$ taken cyclically, and the next five at their
  images under $T(x,y)=(1-x,-y)$. Let $H$ be the resulting table lookup.
  Include $2(H+H\circ T)$ and sum over its dihedral images.
* An `E` record does the same for the window formed by the sites on
  $B_3$ with $x+y\ge-1$ followed by those on $B_1$ with $x+y=-1$, in
  shell order. Here $T(x,y)=(1-y,1-x)$ and the contribution is
  $2(H-H\circ T)$, again summed over dihedral images. Both windows
  are preserved by their respective involutions.
* A `B` record gives masks $d_7,b_3$ and an integer $c$. Let $J$ be the
  occupied subset of $B_8$, $D=N(J)\cap B_7$. Include $c$ times the
  indicator $D\cap d_7=\varnothing$ and $c$ times the indicator that
  $b_3$ is vacant, each summed over all eight images. The first event
  is precisely vacancy of $N(d_7)\cap B_8$. The Python check matches
  this set to $b_3$ by a signed permutation of the coordinates and a
  translation. The isometry necessarily swaps colors since both sets
  are nonempty and their parities differ.

These are `Balanced` terms. In the first two cases conjugating $T$ by
a dihedral element preserves its color action. In the last case the
two orbit sums can be paired using the same dihedral element on both
sets. All observations read only $K_8$. The outer dependence is through
$D$ alone. The origin belongs to $K_7$, and the even shell $B_8$
contains every exterior neighbor of $K_7$, as required by `ShellTest`.

### From the central sum to the boundary

Write $Z_k(D)$ for the partition sum on $K_k\setminus D$ for a blocked
subset $D\subseteq B_k$. Let $A_k(D)$ be the sum with the **central**
observations inserted, including the $b_3$ terms. For either sum $P$,

$$
P_k(D)=\sum_{W\subseteq B_k\setminus D}
     \lambda^{|W|} P_{k-1}(N(W)\cap B_{k-1}).
$$

Sites on one shell are nonadjacent. Conditioning on $W$ proves the
formula. At $k=3$ we enumerate the inner independent sets for each
occupied subset of $B_3$, then take subset sums over permitted occupations.
`shell.py` sends an enclosure of each pair to the compiled replay.

For the transfer from side length $k-1$ to $k$, each face mask is
one of the binary words with no isolated one strictly inside the word.
This includes every necessary mask. A single exterior site blocks
either a corner or a consecutive pair. In particular every isolated
one in the full cyclic mask must be at a corner.

For an occupied word $w$ on one face, the adjacent blocked word on the
inner face is

$$
((w\mathbin{\mathrm{OR}}(w\mathbin{\mathrm{shr}}1))
    \bmod 2^{k-1})\mathbin{\mathrm{OR}}u .
$$

Here $u$ is the last bit of the preceding occupied word. The high bit
of $w$ is passed to the next face. `Circuit` starts by summing over the
two incoming carries at the indicated inner indices. It then replaces
each of the low $k-1$ occupation bits by a blocked bit. The two outputs
of a step on vacant and occupied inputs $x,y$ are $x+\lambda y$ and $x$.
The high bit is kept as a carry with weight $\lambda$ if occupied,
and this choice is suppressed when it is blocked. Equal gates are
shared. A face changes one index of the four-dimensional tensor at a
time. `transfer` starts with each of the two possible incoming bits and
requires the same bit to leave the last face. Thus each cyclic choice
of the four occupied words occurs exactly once.

At $k=7$ only one representative of each dihedral orbit of legal masks
is needed. The input observation is group invariant and so is the
conditional distribution after relabeling. The replay covers all
1,429,516 representatives and all strict changes from adding a corner
or adjacent pair to the blocked set. These are precisely the changes
that need checking, allowing extra cases. Redundant flips preserve both
$D$ and the conditional test. Write $b(D)$ for the outer `B` terms.
The comparison required on every listed change $D\to D'$ is

$$
  A_7(D)/Z_7(D)+b(D) > A_7(D')/Z_7(D')+b(D').
$$

### Polynomial enclosures and integer sizes

Use $\lambda=(p+qt)/128$ where
$p=\lfloor128l/100\rfloor$ and $p+q=\lceil128h/100\rceil$.
The desired $t$ interval is
$[(128l-100p)/(100q),(128h-100p)/(100q)]\subset[0,1]$.
Here $q$ is `step` in the replay. Python substitutes this affine
expression exactly in $s$ and in each occupation weight, clearing
a common denominator $[128(h-l)]^d128^{25}$.
It multiplies $Z$ by a common power of two `scale`. Thus the desired
ratio before adding the exterior terms is `scale` times the ratio of
the represented polynomials.

A `Box` represents polynomials in $t$ with a common binary exponent.
In units of this exponent, `err` bounds the sum of absolute coefficient
errors separately in each polynomial, **including all degrees omitted**.
`bound` bounds the stored coefficient norm plus `err` for each.
Only degrees $0,\ldots,17$ are stored.

* The initial integer shift discards less than one unit per retained
  coefficient. The discarded tail is charged at its exact coefficient
  norm, rounded up.
* In `combine`, aligning exponents by a right shift rounds each
  coefficient down. Charge $L=18$ units to the error and $2L$ to the
  bound after rounding up the old radii at this scale. This also covers
  any shift above 60 bits, for which the shifted integers are already
  zero or minus one. The final normalization uses the same rule.
* For $x+\lambda y$ use integer coefficients $128x+(p+qt)y$ and
  decrease the exponent by seven. The new error before normalization
  is bounded by $128e_x+(p+q)e_y+qT$, where $T$ is the larger absolute
  degree-17 coefficient of the two aligned $y$ polynomials. This last
  term covers the new omitted monomial. Use the same estimate with
  the two input bounds in place of their errors. Ordinary addition
  uses multipliers $1,1$ and zero tail.
* Each input bound is at most $2^{53}$. Alignment, multiplication and
  tail charging therefore use at most
  $(128+384+32)(2^{53}+36)<2^{63}-1$. The last shift leaves at most
  52 bits before the extra 36 units, restoring the invariant. The
  initial exponent is at most 4096. Each path goes through fewer than
  128 successive operations, each changing the larger exponent by
  at most 11. The carry tensor has at most $65^4$ entries.
* Finally add $b(D)Z/\mathrm{scale}$ to the numerator with integer
  division toward zero. We checked $|b(D)|\le\mathrm{scale}\le2^{60}$
  by summing absolute values. Charge twice the old error plus $L$
  and twice the old bound plus $2L$. The denominator has nonnegative
  stored coefficients and its constant exceeds the error.
* In `positive` let $c$ be the stored cross difference $A_xZ_y-A_yZ_x$
  after this addition. In units of the sum of the exponents, the
  coefficient error is bounded by $2(e_x H_y+e_y H_x)$ using the
  respective bounds $H$. This follows by submultiplicativity of the
  coefficient norm. For a lower bound on $c(t)$, run Horner's rule,
  multiplying a nonnegative lower estimate by the left endpoint and
  a negative one by the right endpoint, rounding down. The answer
  must strictly exceed the error. All products here are signed 128-bit.
  Each final bound is below $2^{55}$, the cross difference has norm
  below $2^{111}$ and the endpoint denominator is at most 3200,
  leaving room for every intermediate.

The `bad-test` input has a genuine pair of congruent vacancy observations
but fails the strict test on the first orbit. It exercises the full transfer.

### Finding the upper witnesses

For a fixed activity the comparisons are linear in the two lookup tables
and exterior coefficients. The two windows are boundaries of the overlap
of $K_3$ with its translates by $(1,0)$ and $(1,1)$. We removed redundant
columns numerically, used a squared penalty for violated comparisons and
added constraints from the worst exterior changes. The coefficient vector
at an upper endpoint can fail very close to that endpoint. To continue it
in activity, we fit the centered conditional expectation on the fifth
shell by least squares at nearby activities, then interpolated the table
entries at Chebyshev nodes and rounded to integers. This construction is
only a search heuristic. The tests in the files are checked directly.

## Deletion grid through 11/4

`verify.py` reads `contraction.xz`. The first row is the number of types.
For each type the next row gives a hole count, that many coordinate pairs,
a zero-based order index and three child indices for forward, up and down.
Each type excludes the back neighbor. `-1` denotes a direction already
deleted. Orders are lexicographic permutations of the remaining directions.
For each slot, some signed permutation carries the child's holes, after
translation to its site, into the current deleted set including the center
and all earlier siblings.

To obtain the Lean `Geometry`, take all eight orientations of each row,
transport its ordered list and compose the chosen signed permutations.
Use one extra root type with no holes and all four neighbors, giving each
a rotated copy of row zero, whose only hole is the previous site. These
are exactly the recursive subset and terminal coverage tests of `Valid`.

The remaining input is the mesh $Q,m$, the scaled reference odds for
each segment and the knot values for each type. Use knots $k/Q$ and
copy the values to every orientation. The root has constant value $10^8$.
At segment $k$ choose the nonnegative integer $t$ suggested by the pooled
child increments. The slope in `Grid.test` is $Qt$. For every type $j$
one can take the intercept $\max_i(w_j(i)-ti)$, which is positive by the
value at zero. Only the intercepts of child slots are needed in the sum
$C$ and every knot of each such child is examined.

For $A=11/4$, reference odds $r$ and $x=y/Q$ at **both** endpoints,
the verifier bounds

$$
\frac{r+x-\log(1+r)}{1+r}\left(C+Qt\log(A/r)\right)
       -Qt(x-\log(1+r))
\le\frac{4999}{5000}w_{\rm parent}(y).
$$

This is exactly the Lean tangent check. The first factor is nonnegative
by $\log(1+r)\le r$, and $r\le A$. Use lower log bounds in its numerator
and upper log bounds in the other two occurrences. The log bounds follow
from range reduction to $1\le z\le2$ and the odd series for
$2\operatorname{atanh}((z-1)/(z+1))$ through degree 35 with a geometric
remainder starting at 37. The same enclosure checks the last knot. All
2,826,496 endpoint inequalities are replayed. The two negative inputs
exercise a false child deletion and a failed tangent inequality.
