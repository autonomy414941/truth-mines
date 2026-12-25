# A binary lower bound for avoiding several states

For every $1\le k\le n-3$ there is a **strongly connected synchronizing**
complete deterministic automaton on $n$ states, with two letters and an
avoidable set of exactly $k$ states, such that every word avoiding that
set has length at least

$$
k\left(3\left\lfloor\frac{n-k-1}{2}\right\rfloor+2\right).
$$

For two targets this gives $3n-5$ for odd $n$ and $3n-8$ for even $n$.
More generally, for $k=o(n)$ the lower bound is asymptotic to $3kn/2$.
The formal statement `Claim.binary_family` lives in [Statement.lean](Statement.lean)
and is proved as `TruthMines.Results.AvoidingLower.binary_family` in
[Solution.lean](Solution.lean) with state type `Fin n` and alphabet `Bool`.
It includes existence of an avoiding word.

## Comparison

[Ferens, Szykuła and Vorel, *Lower Bounds on Avoiding Thresholds*,
MFCS 2021, §5, Conjecture 15](https://doi.org/10.4230/LIPIcs.MFCS.2021.46)
and [Szykuła, *Synchronizing Automata: Open Problems*, §2.2,
Conjecture 5](https://doi.org/10.4204/EPTCS.451.3) ask for an $O(kn)$
upper bound in synchronizing automata. This construction raises the
lower bound within that scale. The conjecture remains open.

* Ferens, Szykuła and Vorel report binary synchronizing experiments
  through ten states for pairs. Their $2n-3$ series treats one target,
  and their higher-order lower bounds for several targets use
  nonsynchronizing automata. The one-target bound remains better for
  $k=1$.
* Their discussion of Conjecture 15 points to Rystsov's sink family
  with reset threshold $n(n-1)/2$ for $k=n-1$. The construction here
  focuses on sparse forbidden sets and also requires strong connectivity.
* A direct benchmark for arbitrary $k<n$ is $kn$ in the
  [Černý family](https://doi.org/10.4204/EPTCS.451.3). Number states
  cyclically, with a forward rotation and a letter sending $0$ to $1$
  and fixing the rest. Start from the forbidden interval ending at
  $n-1$ and take inverse images. Until empty or full, it stays a cyclic
  interval. Only the second letter can shorten it, by one at the right
  endpoint $0$. The right endpoint moves back one position per inverse
  rotation and also when the interval shortens. Extension at the left
  end cannot help. Each shortening therefore costs $n$ letters, including
  the first, and this is attainable. For $2\le k=o(n)$ our leading
  coefficient is 50% larger than this benchmark.

## The two letters

Let $m=n-k-1$ and $L=\lfloor m/2\rfloor$. Use a path with positions
$0,\ldots,m$ and $k$ further states, which are the targets. Denote the
entry at position $0$ by $x$ and the point at position $L$ by $y$.

* Letter $a$ advances along the path, fixes its last point and fixes
  all the targets.
* Letter $b$ rotates the cycle consisting of $x$ followed by all $k$
  targets. Among the remaining path points it sends positions $L$
  through $2L-1$ to $y$ and all others to the successor of $x$.

These rules give [Machine.lean](Machine.lean). A block $a^r b$ rotates
the targets injectively into the cycle away from the successor of $x$.
Only the two additional inputs $x,y$ matter for the lower bound.

| Run length | Image of $x$ | Image of $y$ | Maximum weight loss |
| --- | --- | --- | --- |
| $r<L$ | successor of $x$ | $y$ | $0$ |
| $L\le r<2L$ | $y$ | successor of $x$ | $L+1$ |
| $2L\le r$ | successor of $x$ | successor of $x$ | $2L+1$ |

## Counting the cost

[Weight.lean](Weight.lean) assigns each occupied cycle point weight
$3L+2$ and the occupied midpoint $y$ weight $2L+1$. Other points have
weight zero. In the middle row the largest loss occurs when $x$ is
occupied and $y$ is empty. In the last row it occurs when both are
occupied. Other path points can only add to the output weight.
Each block loses at most its length. A trailing run of $a$ cannot
clear any target. At the last block boundary of an avoiding word all
$k$ targets are therefore empty. The loss from the full state set is
at least $k(3L+2)$.

[Connectivity.lean](Connectivity.lean) verifies the hypotheses. A long
block maps the whole machine into the cycle. From there one can rotate
to $x$ and reach any point. To merge two different cycle points, rotate
one to $x$ and apply the middle row. This leaves one point at $y$ and
one on the cycle. Letter $b$ fixes $y$, so rotate the latter to $x$
and apply the last row. Thus every pair merges, which forces an image
of minimum cardinality to be a singleton.
