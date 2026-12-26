# The binary Eulerian reset lower bound at every odd order

For every odd $n\ge3$ there is a strongly connected synchronizing
Eulerian automaton on $n$ states with two letters and reset threshold
**$(n^2-5)/2$**. On $\mathbb Z/n\mathbb Z$ use

$$
a(x)=\begin{cases}0&x=0,\\1-x&x\ne0,\end{cases}
\qquad
b(x)=\begin{cases}1&x=-1,\\-1-x&x\ne-1.\end{cases}
$$

[Threshold.lean](Threshold.lean) proves
`TruthMines.Results.EulerianBinary.binary_eulerian_threshold` for this
specific automaton, with the equality $2\,\mathrm{rt}+5=n^2$.
[Machine.lean](Machine.lean) uses `Bool` as alphabet, with `false`
for $a$. The letters have complementary exceptions to permutations,
so every state has exactly two incoming transitions, with multiplicity.
A forward closed set is closed under both preimages by balance, so
synchronization implies strong connectivity.

## Comparison

[Volkov, item A6](https://arxiv.org/abs/2508.15655) records the
conjectural odd-order binary series of P. Martyugin as unpublished,
the general formula as unproved and the best proved binary lower
bound at odd order as Gusev's $(n^2-3n+4)/2$. The new value gains
$3(n-3)/2$ letters. It realizes the binary upper bound proposed by
[Szykuła and Vorel, Conjecture 19](https://arxiv.org/abs/1604.02879)
at every odd order. The upper bound for **all** binary Eulerian
automata remains open here.

The construction was reconstructed from small binary extremizers by
ordering the states along the path of reachable two-point fibers and
closing it into a circle. Szykuła and Vorel report uniqueness at
$n=5,7,9,11$. The result proves the conjectured lower bound with an
explicit transition rule. It requires no identification of the
unpublished family at other orders. The four-letter construction in
the same paper gives $(n^2-3)/2$ at orders $4m+1$ and concerns a
different alphabet size.

## Proof by inverse intervals

Starting with one possible output, prepend letters to the word.
A fiber stays a circular interval. Represent it by integer cuts $l,r$
and take the residues in $[l,r)$. The order of cuts reverses under
each inverse step, with the following actions on a cut $x$:

$$
A(x)=2-x-\mathbf1_{x\equiv1},\qquad
B(x)=-x+\mathbf1_{x\equiv1}.
$$

Thus the new interval is $[A(r),A(l))$ or $[B(r),B(l))$.
[Arcs.lean](Arcs.lean) proves this using decreasing lifts. For instance
the lift of $a$ is $1-y-\mathbf1_{y\equiv0}$, and its value is
strictly below $x$ exactly when $y\ge A(x)$. The exceptional cut
is $1$ for both letters, and both take that cut to $0$ modulo $n$.

### A path at each length

Fix a length $2\le d<n$. Choose the reference interval $[0,d)$
when $d$ is even and $[-d,0)$ when $d$ is odd. Track a signed position
$k$ starting at zero. At even $k$, ordinary reflection by $A$ increments
$k$ and reflection by $B$ decrements it. At odd $k$ the directions
reverse. The left cut is given by the following table.

| | $k$ even | $k$ odd |
| --- | --- | --- |
| $d$ even | $-k$ | $k+1-d$ |
| $d$ odd | $-d-k$ | $k+1$ |

The allowable path extends from $d-n$ to $n-1$ for even $d$, and
from $-d$ to $n-1$ for odd $d$. Substitution shows that a cut hits
residue $1$ exactly at the two ends of the path. At either end it
is the left cut for even $d$ and the right cut for odd $d$.
[Track.lean](Track.lean) proves these assertions including the parity
and modular boundary cases.

At an end one letter grows the interval by one and the other shrinks
it by one. Both options return to the reference position for the new
length. On the very first expansion from a singleton the two-point
interval can instead start at position $2$, since $[-2,0)$ is also
possible. These are all the cases in [LengthChange.lean](LengthChange.lean).

### Time to reach full length

The price in letters of passing from length $d$ to $d+1$ is the
distance to the nearer end plus one, allowing both initial options
at length two. This gives

$$
p_2=n-2,\qquad
p_d=\begin{cases}
d+1 & d\ge3\text{ odd},\\
n-d+1 & d\ge4\text{ even}.
\end{cases}
$$

For the lower bound, [Timing](Timing.lean) and [Lower](Lower.lean)
track twice the earliest arrival time plus twice the distance from
the allowed starting positions. At length two this distance is
relaxed to the distance from the interval $[0,2]$. An ordinary move
increases the account by at most two. A length change must pay the
current price and starts the next stage at zero distance. Shrinking
cannot save time since the arrival times are increasing. This proves
the bound for arbitrary words, including words with repeated losses.
An empty fiber stays empty.

For equality, [Upper.lean](Upper.lean) starts at output $1$ and
prepends $b$, giving position $2$ at length two. Walk right at that
length and left at every later length, always choosing growth at
the end. Consecutive prices starting at odd $d\ge3$ sum to $n+1$.
Including the first letter, the total is

$$
1+(n-2)+\frac{n-3}{2}(n+1)=\frac{n^2-5}{2}.
$$

The resulting interval of length $n$ covers every residue, so the
word resets the automaton.
