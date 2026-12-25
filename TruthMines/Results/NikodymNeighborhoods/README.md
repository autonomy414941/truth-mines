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
for all fixed positive truncations. This freedom to choose $G$ is
proved along a subsequence.

## Uniform control at all small radii

A different construction puts an upper bound on the growth even
**between** selected scales. It works with entire lines. Define

$$
P = \{p+t(z(p),1):p\in Q,\ t\ne0\},\qquad
P_{a,R}=\{p+t(z(p),1):p\in Q,\ a\le |t|\le R\}.
$$

Put $X=\log(1/\delta)$. For every $0\le\alpha<1$ and $q>1$ there is
one Borel $z$, with $|z|\le4$ and $|P|=0$, such that for every
$\varepsilon>0$ and $0\le R<\infty$,

$$
\left|P_{\varepsilon/X^\alpha,R}(\delta)\right|
 = o\!\left(\frac{(\log X)^q}{X^{1-\alpha}}\right)
 \qquad (\delta\downarrow0).
$$

For example, $\alpha=0$ makes the earlier $L_\varepsilon$ grow more
slowly than any **prescribed** power $q>1$ of the iterated logarithm.
For $\alpha=1/2$ one may shrink the central gap like $1/\sqrt X$
and the area still tends to zero. The field can depend on $\alpha,q$.
The theorem also allows replacement of $(\log X)^q$ by $G(\log X)$
for any positive nondecreasing $G$ on $[0,\infty)$ with
$\sum_{k\ge0}1/G(k)<\infty$.

The general bound uses any two nondecreasing functions $U\ge1$
and $F>0$ on $[1,\infty)$ satisfying

$$
\sum_{k\ge0}\frac{U(64\cdot4^k)}{F(4^k)}<\infty,\qquad
\sum_{k\ge0}\frac{U(64\cdot4^k)}{4^k}<\infty.
$$

One can achieve $X|P_{\varepsilon/U(X),R}(\delta)|=o(F(X))$
for every fixed $\varepsilon,R$ as above. These summability
conditions are sufficient. Whether the all-radii bound can approach
the full flexibility of the subsequential bound remains open.

## Relation to previous bounds

[Iqra Altaf, *On the measure of Neighborhoods of Kakeya and Truncated
Nikodym Sets*, Theorem 1.2](https://arxiv.org/abs/2611.30622) proves a
lower limit at least $c/\varepsilon$ for $0<\varepsilon\le1/2$.
There is a short route from her proof to divergence. Her separation
step takes rows more than $\varepsilon$ apart and uses nullity of the
truncation. Using the full punctured null set in that step lets one
separate arbitrarily many distinct good rows. The argument below
instead averages over a positive-area family of points.

The upper constructions address the sharpness and the behavior at
intermediate scales. The upper theorem for
Kakeya sets in the same paper has a different incidence requirement,
one segment in each direction. Here a line must go through **every**
point of $Q$, and its entire forward segment after deleting just the
base point must lie in a common null set.

## Constructing the subsequence example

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

## Reaching all sufficiently small scales

**Block lengths and orientations.** In block $k$, put $n=4^k$ and
$r=2^{-(n-1)}$. There were $n-1$ earlier decisions. Make $3n$ more,
so the new binary scale at the end of the block is $r'=r2^{-3n}$.
Alternate orientation $\sigma=+1,-1$ between successive blocks.
The next block can therefore cover the other half of the same line.
In one band the ancestry of earlier bands is fixed by nesting, so
the first $j$ decisions of this block give at most $2^{n-1+j}$ prefixes.

**Choosing band widths.** Put $u_k=U(64n)$ and
$w_k=1/F(n)+1/n$. We need nested dyadic height bands of width $c_k$
and numbers $1\le v_k\le n$ such that

$$
u_k/v_k\to0,\qquad w_k/c_k\to0,\qquad \sum_k v_k c_k\le1/20.
$$

First choose a positive summable sequence $b_k$ with
$u_k w_k/b_k\to0$. For this, take the successive differences of the
square roots of the tails of the series. Round $b_k/u_k$ down to a
dyadic width and take running minima. Monotonicity of $w_k$ preserves
the vanishing ratio. Use the same majorant argument again on $u_k c_k$
to increase $u_k$ to $v_k$. Clipping at $n$ works since $u_k/n\to0$.
Finally shrink every width by the same dyadic factor to meet the budget.

**Placement of the lines.** Take the origin $H$ one width behind
the band in the chosen orientation and put $d=\sigma(y-H)$ at
observation height $y$. For $s=i/n$ and $a=1/\sqrt{v_k}$, the
horizontal change offered by bit $i$ is

$$
A 2^{-i-1}\left(1-d\left(\frac{(1-s)_+}{a+s}\right)^2\right).
$$

It is affine in $y$, so it changes a line into another line.
At the base height, $c_k\le d\le 2c_k$. The expression in parentheses
is nondecreasing in $i$ and lies between $1-2v_kc_k$ and $1$.
Let $B_k=1+4\sum_{i<k} v_i c_i$ and take $A=B_{k+1}r$.
Then $A(1-2v_kc_k)\ge B_k r$. The greedy decision used for the
subsequence construction keeps the horizontal residual between zero
and $B_{k+1}r'$ at the end of the block. The slope changes by at most
$2nr$, and the limit defines the claimed Borel field.

**Horizontal sections.** For the oriented part of a truncated line,
a neighborhood of radius at most $r'$ has $1/v_k\le d\le R+3$
once the inner cutoff is at least $2/v_k$. Stop the prefix at

$$
j=\left\lceil n\,\frac{\sqrt d-a}{1+\sqrt d}\right\rceil\le n.
$$

At every $i\ge j$ the absolute value of the parenthesis in the
offered change is at most
$2(1+\sqrt d)^2(i+1-j)/(n\sqrt d)$.
Summing the remaining binary weights, counting prefixes and allowing
for the limiting slope and neighborhood gives width
$O_R((1+d^{-1/2})/n)$ for the contribution of the band. The
singularity has a summable discrete majorant. Here $d\ge c_k$, so

$$
\frac1{\sqrt d}\le
2\frac{\sqrt d-\sqrt{d-c_k}}{c_k}.
$$

The differences telescope across bands in either orientation, with
square roots of negative numbers interpreted as zero. The total width
of a horizontal section is $O_R(1/(nc_k))$. This also bounds the
area since the heights lie in $[-R-1,R+2]$.

**Pairing the bounds.** Use blocks $k-1$ and $k$ whenever
$2^{-(16n-1)}\le\delta\le2^{-(4n-1)}$. Then $n\le X\le16n$,
so in both blocks the required speed is at most the corresponding
$u_i$. Both inner cutoffs are eventually reached. Nesting gives
$X|P_{\varepsilon/U(X),R}(\delta)|=O_R(1/c_k)=o(F(X))$.
Also $1/(nc_k)\to0$, giving nullity for fixed two-sided truncations.
A countable exhaustion proves nullity of the entire punctured lines.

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

Formal claim specifications (`Claim.*`) live in [Statement.lean](Statement.lean) and their proofs in [Solution.lean](Solution.lean), under namespace `TruthMines.Results.NikodymNeighborhoods`.

| Statement | File | Declaration |
| --- | --- | --- |
| Slope hypothesis and point sets | [Statement](Statement.lean) | `IsNikodym`, `punctured`, `truncated` |
| Upper construction in the maximum metric | [Solution](Solution.lean) ([Upper](Upper.lean)) | `sharp` (`Claim.sharp`) |
| Lower bound in the maximum metric | [Solution](Solution.lean) ([Lower](Lower.lean)) | `divergence` (`Claim.divergence`) |
| Both results with Euclidean disks | [Solution](Solution.lean) ([Euclidean](Euclidean.lean)) | `euclidean_sharp`, `euclidean_divergence` (`Claim.euclidean_*`) |
| Full lines and two-sided truncations | [Statement](Statement.lean) | `Uniform.whole`, `Uniform.both`, `Uniform.scaledLines` |
| General all-radii bound | [Solution](Solution.lean) ([AllScales](AllScales.lean)) | `all_scales` (`Claim.all_scales`) |
| Shrinking gaps and log powers | [Solution](Solution.lean) ([Powers](Powers.lean)) | `shrinking`, `powers` (`Claim.shrinking`, `Claim.powers`) |

The slope is defined on the plane and only its restriction to $Q$
enters the sets. The general measurability hypothesis is almost
everywhere measurability for Lebesgue measure restricted to $Q$.
Areas are extended nonnegative reals. The logarithm is mapped into
that type by taking its nonnegative part, which agrees with the stated
quantity for $0<\delta<1$. The divergence target is the neighborhood
filter of infinity. The Euclidean comparison is proved in Lean.
