# A uniform zero-error gap for the erasure MAC

The receiver learns the common symbol when the two senders agree.
Every disagreement produces the same erasure. For **every** finite
alphabet of size $q\ge2$ and **every** block length $n$, if all
ordered message pairs from two arbitrary codebooks of sizes $M_1,M_2$
have different outputs, then

$$
\log_2(M_1 M_2)\le 1.49991\,n.
$$

See [Solution.lean](Solution.lean) (claims in [Statement.lean](Statement.lean)), `uniform_erasure_gap` and
`sum_rate_bits`. In particular there is a uniform gap below the
single-use entropy ceiling of $1.5$ bits even if $q$ grows with $n$.

## Connection to separable codes

[D’yachkov, Polyanskii, Vorobyev and Shchukin](https://arxiv.org/pdf/1701.06085#page=4)
study the erasure MAC in Sections II.D.3 and III.C. Their Definition 2
requires one codebook to distinguish unordered sets of $s$ distinct
messages. For $s=2$, split the messages into two disjoint halves.
Every cross pair is uniquely decodable, with its order determined by
the halves. The product of their sizes is at least $M^2/6$ for $M\ge2$.
[Solution.lean](Solution.lean), `erasure_design_gap`, therefore gives

$$
2\log_2 M\le 1.49991\,n+\log_2 6.
$$

In the paper's natural-log convention this implies
$R^{(\mathrm{eras})}(2,q)\le 0.749955\ln 2$ in equation (13).
The entropy bound in [equation (18)](https://arxiv.org/pdf/1701.06085#page=5)
is $0.75\ln 2$ by the [capacity theorem](../ErasureMAC/README.md).
The general combinatorial bound in equation (19) gives
$(2/3)\ln q$, which exceeds the entropy bound for every $q\ge3$.
For $q=2$ this channel is equivalent to the binary adder, with
stronger known [two-codebook](../AdderRate/README.md) and
[one-codebook](../../BinarySidon/README.md) bounds. The new point is a
strict separation over arbitrary larger alphabets. The exact zero-error
rate remains open.

## Why nearly optimal rows are nearly binary

Use nats for the proof. Draw messages independently and uniformly.
In one coordinate write $a_i,b_i$ for the letter probabilities,
$g_i=\sqrt{a_i b_i}$ and $d=1-\sum_i g_i\ge0$. Agreement on $i$
has probability $g_i^2$ and the remaining probability is erased.
Write $H$ for this output entropy and $C=(3/2)\ln 2$. Put

$$
U=\sum_i g_i^2,\quad V=\sum_i g_i^3,\quad
W=\sum_{g_i>1/2}(1-2g_i)^2,\quad
D=\frac d4+\sum_i g_i(g_i-1/2)^2=\frac14-U+V.
$$

[Moment.lean](Moment.lean) proves

$$
1-5U+4V+2U^2-W\ge0.
$$

Completing a subprobability with three equal atoms of mass $d/3$
can only decrease the left side. For a probability vector, merging
two atoms of combined mass at most $1/2$ can also only decrease it.
Merge the two smallest until three remain. If the largest exceeds
$1/2$, merge the other two once more and evaluate the binary expression.
Otherwise, writing $x$ for the smallest atom and $t$ for the difference
of the other two, twice the expression is

$$
t^4+(6x^2-10x+3)t^2+x^2(3x-1)^2\ge0
$$

since $x\le1/3$.

[Tangent.lean](Tangent.lean) applies
$u\ln u-u+1\ge (u-1)^2/3$ on $[0,2]$, with coefficient $1/2$
on $[0,1]$, to $2g_i$ and to twice the erasure probability.
Setting $A=1-2U$ and $\beta=1-\ln 2$ gives

$$
C-H\ge 2D+\frac d2-\frac{\beta A}{2}+\frac{A^2}6-\frac W6.
$$

The moment inequality reads $4D-A/2+A^2/2-W\ge0$. Substitution gives
$C-H\ge (2-4\beta)D\ge0.768D$.

[Concentration.lean](Concentration.lean) proves that the two largest
entries $x\ge y$ of $g$ satisfy $t=1-x-y\le12D$. Indeed every other
entry is at most $\min(y,t)$, so

$$
D\ge x(x-1/2)^2+y(y-1/2)^2+t(1/2-\min(y,t))^2\ge t/12.
$$

The last constant is sharp at three equal masses.
By AM–GM, the sum of the two senders' probabilities of using any
other letter is at most $2t\le31.25(C-H)$.
See [Stability.lean](Stability.lean). If $L=\ln(M_1M_2)$ then
injectivity and entropy subadditivity give $L\le\sum_i H_i$.
Consequently the expected total number of exceptions $E$ across
both words obeys $E\le31.25(nC-L)$ by [Budget.lean](Budget.lean).

## Counting exceptions without paying for the alphabet

Group each sender's messages by the set of coordinates where it uses
a letter outside the designated pair. For fixed sets $u,v$, a position
in exactly one set always produces erasure. At a position in both,
[Rectangle.lean](Rectangle.lean) extracts a constant-output rectangle
retaining at least $1/8$ of the message pairs. If a left letter has
mass at least $1/4$, keep that letter and the larger of the matching
and nonmatching right classes. Otherwise partition the alphabet so
each side has left mass at least $1/4$, and use opposite sides for
the two senders, keeping at least half the right messages.

Iterate on the intersection. After discarding the fixed coordinates,
the remaining rectangle is decodable through a binary adder. Write
$b=\exp(1.025793168)$. The [binary adder converse](../AdderRate/Solution.lean)
bounds the number of original pairs with these two sets by

$$
8^{|u\cap v|} b^{n-|u\cup v|}.
$$

With $z=e^{-6}$, multiply this bound by $z^{|u|+|v|}$ and sum. Each
coordinate contributes $b$, $z$, $z$ or $8z^2$ according to its two
membership bits. [MaskPrice.lean](MaskPrice.lean) and
[Weights.lean](Weights.lean) give, by Jensen's inequality,

$$
L-6E\le n\ln(b+2z+8z^2)\le 1.02765\,n.
$$

Combining with the entropy bound on $E$ gives
$188.5 L\le(1.02765+187.5 C)n$, which implies the stated rate.
