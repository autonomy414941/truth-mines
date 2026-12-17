# The Stanley depths of ordinary powers need not converge

There is a single nonzero proper monomial ideal $I$ in a polynomial
ring on finitely many variables and an integer $d$ such that, for
every sufficiently large $k$,

$$
\operatorname{sdepth}(I^k)\ge d\qquad\Longleftrightarrow\qquad k\text{ is odd}.
$$

This disproves Herzog's Conjecture 59 as stated in [Seyed Fakhari,
Conjecture 2.7](https://arxiv.org/pdf/1906.00262#page=4) and
[Conjecture 1.1 here](https://arxiv.org/pdf/1812.03742#page=3).
It concerns the **ideals themselves**. The [quotient
counterexample](../StanleyOscillation/README.md) addresses a distinct
sequence. In particular its two-plane argument uses the fact that a
standard monomial cannot grow into the ideal along a free coordinate.
All coordinates can grow on the ideal side, so a different obstruction
is needed.

## Construction

Take a squarefree monomial ideal $J$ on $N$ variables with Stanley
depth $r$ whose quotient has Stanley depth at least $r+3$. Such a $J$
exists by the [reverse comparison theorem](../HerzogComparison/README.md).
Use two copies $J_A,J_B$ in disjoint sets of variables, called the
markers. Adjoin four variables $u,v,a,b$. Set

$$
\begin{aligned}
 I={}&(u,v)^4(ab,a^2 J_A)+(u^4,u^2v^2,v^4)a^2\\
     &+uv(u,v)^2 b^2 J_B+(u^3v,uv^3)b^2,\\
 d={}&r+N+3.
\end{aligned}
$$

Here $(ab,a^2J_A)$ denotes the sum of the principal ideal $(ab)$
and the ideal $a^2J_A$. The threshold and the ideal are fixed before
the power varies.

## Computing the power

Write $i,j,s,t$ for the exponents of $u,v,a,b$, respectively.
[Model](Model.lean) uses the following membership test at $k=1$ to
define $I$. At arbitrary $k$ the four inequalities are

$$
 i+j\ge 4k,\qquad s+t\ge 2k,\qquad i+s\ge k,\qquad j+s\ge k.
$$

At $i+j=4k$ impose two further implications.

* If $t=0$ and $i$ is odd, require membership in $J_A$.
* If $s=0$ and $i\not\equiv k\pmod 2$, require membership in $J_B$.

At $k=1$ these are precisely the generator products above. When both
$s,t$ are positive use the mixed term. Otherwise an even choice for
the $u$ exponent of the anchor factor works for $a^2$ and an odd choice
works for $b^2$. The latter requires both anchors positive. For either
term, slack in the anchor sum permits the specified parity. At equality
the corresponding marker allows the missing parity.

[Power](Power.lean) proves the test for ordinary powers. It is
preserved by multiplication, since a parity failure at minimum anchor
degree must already occur in at least one factor. For the converse use
the [nine-variable factorization](../StanleyOscillation/Power.lean).
Put the scalar counts in the first coordinates of its two blocks.
Use one auxiliary variable to exponent one if a marker is required
and zero otherwise. Any factor using that variable can require only
the specified marker. Indeed if the first marker is required, the
entire monomial has $t=0$, so no factor can have $s=0$ as well.
The second case is symmetric. Substitute the original marker monomial
for the auxiliary variable. This gives a product dividing the original
monomial, as checked in [Tokens](Tokens.lean).

## Odd powers reach the threshold

At minimum anchor degree fix $j$. For odd $k$ the two failures require
opposite parities of $j$. Enlarge the two exceptional regions as follows.

| Region | Fixed $j$ | Remaining scalar requirements |
| --- | --- | --- |
| First | odd, $0\le j\le 4k$ | $i\ge 4k-j$, $s\ge 2k$ |
| Second | even, $k\le j\le 3k$ | $i\ge 4k-j$, $t\ge 2k$ |

Each row satisfies the four inequalities and leaves three scalar
variables free. Inside the first region, take the whole row when the
first marker belongs to $J_A$. This gives $r$ free variables from its
decomposition, $N$ from the unrestricted second marker and three
from the row. When the first marker is outside $J_A$, omit the
exceptional scalar points. Now the quotient on the first marker and
the free second marker alone give at least $r+3+N$. Use the symmetric
partition in the second region. At all remaining points satisfying
the four inequalities, both markers are unrestricted, so they give
$2N\ge d$. The scalar sets where no free variables are required admit
finite partitions by clamping at $4k+1$. See [Regions](Regions.lean),
[Rows](Rows.lean) and [Odd](Odd.lean).

## Large even powers fall short

For positive even $k$, take the $k$ pairs

$$
  i=k+1+2h,\qquad j=3k-1-2h,\qquad 0\le h<k.
$$

At each pair consider the point $(s,t)=(2k,0)$ with the second marker
zero, varying the first marker. The slice is exactly $J_A$. At
$(0,2k)$ with the first marker zero the slice is exactly $J_B$.

Suppose a decomposition attains $d$. On each side of each pair choose
a space meeting that slice with at most $r$ free variables in its
active marker and covering a **squarefree** point there. To see why
this is possible, [restrict](Slice.lean) the partition to that marker.
If every space meeting its Boolean cube had more than $r$ free variables,
the induced interval partition would lift to a decomposition of $J$
of depth above its optimum. This is the [marker lemma](Marker.lean).

For each pair one of its two chosen spaces must free **both** $u$ and
$v$. Otherwise, to reach $r+N+3$, each must free $a,b$ and every variable
of its opposite marker. They would intersect at the coordinatewise
maximum of the two points and hence coincide. But then their minimum
would be present too, with $s=t=0$, contradicting $s+t\ge 2k$.
See [Pair](Pair.lean).

Record a side freeing both anchors and the squarefree marker it covers.
This code is injective on the $k$ pairs. A repetition would put the two
chosen points in spaces that meet by increasing just $u,v$. Their
minimum would have $i+j<4k$. Thus [Even](Even.lean) gives $k\le 2\cdot 2^N$.
This contradicts the assumed threshold at every larger even power.

## Formal scope

[Theorem ideal_oscillation](Counterexample.lean) quantifies over one
fixed finite variable set, one nonempty upward exponent family excluding
zero, and one fixed threshold and starting index. It proves existence
of finite partitions at every power and the parity equivalence above.
The auxiliary ideal is constructed in Lean. No bound on the size of a
smallest example is claimed.

The external dictionary is the usual fine multigrading over a field.
The monomials of an ideal are a basis and each nonzero homogeneous
generator is a scalar multiple of one of them. Multiplication adds
exponents, as in [ordinary](../Core/Combinatorics/StanleyDecomposition.lean). A Stanley
space is a translate of a coordinate orthant. Containment in the family
and unique coverage are precisely the two conditions of
[Decomposes](../Core/Combinatorics/StanleyDecomposition.lean). The maximum over partitions
of the minimum number of free variables is an integer. It cannot
converge while alternating across a fixed threshold.
