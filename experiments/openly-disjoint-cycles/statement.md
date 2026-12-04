# Statement to check

## Definitions

A digraph is finite, has no loops and no parallel arcs. A pair of opposite arcs u -> w, w -> u is
allowed and forms a directed cycle of length two. A digraph is r-regular when every vertex has
out-degree r and in-degree r.

Directed cycles C_1, ..., C_n through a common vertex v are openly disjoint when any two of them
have only v in common. c_v(D) is the largest number of openly disjoint cycles through v, and
c(D) is the maximum of c_v(D) over all vertices v.

## The digraphs D(b, l)

Parameters: integers b >= 1 and l >= max(2, 3b - 1) such that 2b divides l(l+1) + b(b-1). Put

    r = (l(l+1) + b(b-1)) / (2b),   k = r - l,   p = ceil(l / (2b)),   G = 2bp.

Vertices. There are two stages c in {0, 1}. Each stage has 2p sides q in {0, ..., 2p-1}. The
partner of side q is the side q' obtained by flipping the lowest bit of q (0 <-> 1, 2 <-> 3, ...).
Side (c, q) consists of

    heads   K(c, q, h)   for h in {0, ..., k-1},
    a chain L(c, q, i)   for i in {1, ..., l},
    joints  O(c, q, g)   for g in {0, ..., b-1}.

So D(b, l) has 4p(r + b) vertices.

For i in {1, ..., l} put

    d_i = l - i + 1 + max(0, min(b - 1, i - (l - b) - 1)),
    D_i = d_1 + ... + d_{i-1}        (so D_1 = 0),
    X_i = (i - b - 1)(i - b) / 2     (used only when i > b).

The joint O(c, q, g) has index b*q + g, a number in {0, ..., G-1}.

Arcs. There are eight rules. In every rule, c ranges over the stages and q over the sides, and
q' is the partner of q. Each rule lists the further indices it ranges over, and it produces one
arc for every choice of all the indices listed for it.

    A1  L(c,q,i) -> L(c,q,j)
        for every i in {1, ..., l} and every j with i < j <= l - max(0, b - i)
    A2  L(c,q,i) -> K(c,q,(X_i + e) mod k)
        for every i in {b+1, ..., l} and every e with 0 <= e < i - b
    A3  L(c,q,i) -> K(c,q',h)
        for every i in {1, ..., l} and every h in {0, ..., k-1}
    A4  L(c,q,i) -> O(c,q,g)
        for every i in {1, ..., l} and every g in {0, ..., b-1}
    A5  K(c,q,h) -> L(c,q,i)
        for every h in {0, ..., k-1} and every i in {1, ..., l}
    A6  K(c,q,h) -> K(c,q',(h + e) mod k)
        for every h in {0, ..., k-1} and every e with 1 <= e <= k - b
    A7  K(c,q,h) -> O(c,q,g)
        for every h in {0, ..., k-1} and every g in {0, ..., b-1}
    A8  J -> L(c,q,i), where J is the joint of stage 1 - c with index (b*q + n) mod G,
        for every i in {1, ..., l} and every n with D_i <= n < D_i + d_i

There are no other arcs.

## Claims

1. D(b, l) is a simple r-regular digraph: no loop, no arc is produced twice by the rules, and
   every vertex has out-degree r and in-degree r.
2. c(D(b, l)) <= max(r - l + 2b, 2b * ceil(l / (2b))).

Examples: (b, l) = (1, 3) gives r = 6 with bound 5; (1, 4) gives r = 10 with bound 8;
(2, 6) gives r = 11 with bound 9; (3, 12) gives r = 27 with bound 21.
