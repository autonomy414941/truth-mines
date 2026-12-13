# How small can the neighborhoods of a truncated Nikodym set be?

Write $Q=[0,1]^2$. At each $p=(x,h)\in Q$ choose a line with
horizontal velocity $z(p)$. Put

$$
N = \{p+t(z(p),1):p\in Q,\ 0<t\le1\}, \qquad
N_\varepsilon = \{p+t(z(p),1):p\in Q,\ \varepsilon\le t\le1\}.
$$

Assume $z$ is Lebesgue measurable on $Q$ and $N$ has area zero.
Use open Euclidean neighborhoods $E(\delta)$ and set

$$
L_\varepsilon(z,\delta)
  = \log(1/\delta)\, |N_\varepsilon(\delta)|.
$$

**The rescaled area diverges, with no universal rate.**

* For every such field and $0<\varepsilon<1$,
  $L_\varepsilon(z,\delta)\to\infty$ as $\delta\downarrow0$.
* For every real function $G(\delta)\to+\infty$ as $\delta\downarrow0$,
  there exist a Borel field $z$ satisfying the full nullity requirement,
  with $|z|\le2$, and a strictly decreasing positive sequence
  $\delta_j\to0$ such that for every fixed $\varepsilon>0$,
  $L_\varepsilon(z,\delta_j)/G(\delta_j)\to0$.

Thus even a proposed lower gain tailored to a single fixed
$\varepsilon\in(0,1)$ can fail. The same example and the same radii work
for all fixed positive truncations. The second assertion concerns a
subsequence. It leaves open the behavior of the upper envelope over
all sufficiently small radii.

## Relation to previous bounds

[Iqra Altaf, *On the measure of Neighborhoods of Kakeya and Truncated
Nikodym Sets*, Theorem 1.2](https://arxiv.org/abs/2611.30622) proves a
lower limit at least $c/\varepsilon$ for $0<\varepsilon\le1/2$.
There is a short route from her proof to divergence. Her separation
step takes rows more than $\varepsilon$ apart and uses nullity of the
truncation. Using the full punctured null set in that step lets one
separate arbitrarily many distinct good rows. The argument below
instead averages over a positive-area family of points.

The main new result here is the **upper construction** showing that
no prescribed divergent factor is available. The upper theorem for
Kakeya sets in the same paper has a different incidence requirement,
one segment in each direction. Here a line must go through **every**
point of $Q$, and its entire forward segment after deleting just the
base point must lie in a common null set.

## Constructing the field

Represent a line by $(b,m)$, so its horizontal position at height $y$
is $b+ym$. At stage $k$ a finite family $S$ of approximations and a
budget $0<A\le1$ give each point $p=(x,h)$ a line to its left at
horizontal distance at most $A/(k+1)$. Group the heights so that
within each group there is one starting height $B$ with
$1/(k+1)\le B-h\le2/(k+1)$.

For an integer $n$ chosen after $S,A,k$ are fixed, run $3n$ binary
decisions. At step $i$, starting at zero, add

$$
A 2^{-i-1}(B+i/n,-1)
$$

to the line parameters if this keeps the approximation on the left
at the base point. The two candidate lines meet at height $B+i/n$.
The residual after $i$ decisions lies between zero and
$A2^{-i}(B+i/n-h)$. The change in slope is bounded by $A$.
Consequently the next stage can use budget $\delta=2^{-2n}\le A/2$
for large enough $n$. The limiting slope is Borel and differs from
the new slope by at most $2\delta$.

If $\varepsilon\ge3/(k+1)$, a point at height $y$ in the
$\delta$-neighborhood from that group must satisfy $B\le y\le B+1$.
Take $j=\lfloor n(y-B)\rfloor$. Choices after step $j$ change the
projected position at height $y$ by at most $2\cdot 2^{-j}/n$,
by summing the errors from the moving meeting height. Thus for each
initial line there are at most $2^j$ prefixes and it suffices to cover
their projections by intervals of radius $10\cdot 2^{-j}/n$.
This includes the neighborhood and all later changes of slope.
The resulting area is at most $80(k+2)\#S/n$.

Choose $n$ so this bound tends to zero and the rescaled bound is at
most $G(\delta)/(k+1)$. Every fixed truncation is then null. Their
countable union over $\varepsilon=1/(k+1)$ gives full punctured nullity.

## Why the rescaled area diverges

Discard the full punctured null set from the base square. Two remaining
points with the same line parameters must have the same height, since
otherwise the higher would be reached by the lower. Take a positive-mass
compact piece of the graph of points and parameters. Work only where
a Borel representative agrees with the given slope, so the tubes used
for the lower bound always come from the original union.

On that graph, parameters within $r$ of one another force a height
difference at most $\eta$ for all sufficiently small $r$. The base
points are then in a strip of horizontal width $4r$ and vertical
height $2\eta$. The induced parameter measure of balls of radius $r$
is uniformly $o(r)$ on the family.

At $\delta=2^{-n}$ thicken each truncated segment horizontally by
$\delta$. Two such tubes with parameters distance $r>0$ apart have
intersection area at most $\min(2\delta,64\delta^2/r)$. Summing over
dyadic annuli, the preceding density estimate gives total pair mass
$o(n\delta^2)$. By Tonelli this is the second moment of the tube
count, whose first moment is a positive constant times $\delta$.
The inequality $t\le1+t^2$ on the union applied to a multiple of the
count now gives $n|N_\varepsilon(2^{-n})|\to\infty$. Adjacent dyadic
radii suffice for the full limit.

## Lean entry points

All declarations are in `TruthMines.NikodymNeighborhoods`.

| Statement | File | Declaration |
| --- | --- | --- |
| Slope hypothesis and point sets | [Basic](Basic.lean) | `IsNikodym`, `punctured`, `truncated` |
| Upper construction in the maximum metric | [Upper](Upper.lean) | `sharp` |
| Lower bound in the maximum metric | [Lower](Lower.lean) | `divergence` |
| Both results with Euclidean disks | [Euclidean](Euclidean.lean) | `euclidean_sharp`, `euclidean_divergence` |

The slope is defined on the plane and only its restriction to $Q$
enters the sets. The general measurability hypothesis is almost
everywhere measurability for Lebesgue measure restricted to $Q$.
Areas are extended nonnegative reals. The logarithm is mapped into
that type by taking its nonnegative part, which agrees with the stated
quantity for $0<\delta<1$. The divergence target is the neighborhood
filter of infinity. The Euclidean comparison is proved in Lean.
