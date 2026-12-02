# A Hamiltonian cycle and its complementary 2-factor

Let $G$ be a simple graph, let $C$ be a Hamiltonian cycle, and let
$D$ consist of the edges outside $C$, on the same vertex set.
If $G$ is 4-regular, then $D$ is a disjoint union of cycles.

## A matching outside a consecutive interval

**Proposition.** Let $I$ be an interval of consecutive vertices along
$C$, possibly empty, with at least four vertices outside it.
If $D[V(G)\setminus I]$ has a perfect matching, then $G$ has a second
Hamiltonian cycle.

Let $P$ be the path along $C$ on the vertices outside $I$, with endpoints
$x$ and $y$. For $I=\varnothing$, obtain $P$ by removing any one edge
from $C$. Let $H$ be the union of $P$ and the perfect matching.
The endpoints have degree two in $H$, and every other vertex has degree
three.

Form a finite graph whose vertices are the Hamiltonian paths in $H$ that
start at $x$, written in order from $x$. From a path ending at $t$, you
can rotate around any neighbour $p$ of $t$ other than its predecessor.
Keep the path through $p$, follow the edge $pt$, then traverse the rest
of the original path in reverse. The old successor of $p$ becomes the
new endpoint. Rotating back around $p$ is the inverse move, and different
choices of $p$ give different endpoints. Thus the degree of each path in
this graph is $\deg_H(t)-1$.

The odd-degree vertices are precisely the paths that end at $y$, so their
number is even. There is one such path $P$, so there is another. Join it
to the fixed $x$-to-$y$ path along $C$ through $I$ to obtain a second
Hamiltonian cycle. This is the path-rotation parity argument behind Smith's
theorem for cubic graphs. [Thomason, Corollary 1.2](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf#page=3)

## Consequences for even order

At even order at least six, a unique Hamiltonian cycle in a 4-regular
graph forces the following conditions on $D$.

- $D$ has an even, positive number of odd cycles. If every cycle were
  even, they would give a perfect matching for $I=\varnothing$.
- If $D$ has exactly two odd cycles, no edge of $C$ joins them.
  Otherwise remove the endpoints of such an edge as $I$. Each odd cycle
  loses one vertex and becomes a path with an even number of vertices.
  Both paths and all remaining even cycles have perfect matchings.
- $D$ has at least three components. With only two odd components and
  no others, the spanning cycle $C$ must cross between the components.

At odd order at least five, a unique Hamiltonian cycle requires at least
three odd cycles in $D$. If there were just one, remove a single vertex from
it. The remaining path has an even number of vertices, so it and all
remaining even cycles have perfect matchings.

## Triangle-free order 22

Suppose an order-22 counterexample is triangle-free. Then $D$ has no
triangle. If $D$ contained a quadrilateral $Q$, the graph $C\cup Q$
would also be triangle-free. The
[four-chord quadrilateral certificates](certificates/quadrilaterals.csv)
rule out that case. Thus all cycle lengths in $D$ are at least five.

The partitions of 22 into at least three parts, each at least five, with
a positive even number of odd parts are

$$
(5,5,12),\quad (5,6,11),\quad (5,7,10),\quad (5,8,9),\quad
(6,7,9),\quad (7,7,8),\quad (5,5,5,7),\quad (5,5,6,6).
$$

In seven of the eight partitions there are exactly two odd components,
so the crossing restriction applies. The triangle cases of the order-22
search can have chord cycles of length three or four.

## Find an alternate cycle from a matching

`interval_matching.py` accepts the order and the chord IDs of a 4-regular
graph in the numbering of `verify_exchanges.py`. It tries consecutive
intervals and prints an interval, a matching, and an alternate cycle when
it succeeds. Exit status 1 means that no such interval was found.

For example, take the 6-cycle and add the chord triangles on
$\{0,2,4\}$ and $\{1,3,5\}$.

```sh
python3 -B interval_matching.py 6 1 3 4 6 7 9
```

The script removes the interval `0 1`, matches `2–4` and `3–5`, and
returns the second Hamiltonian cycle `2 4 3 5 0 1`.
