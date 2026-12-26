# Binary Eulerian synchronization at every even order

For each even $n\ge 4$, `even_eulerian_threshold` gives a strongly connected
synchronizing automaton on $n$ states with two letters, total indegree two
at each state and exact reset threshold

| Order | Threshold |
| --- | --- |
| $n\equiv 0\pmod 4$ | $n^2/2-3$ |
| $n\equiv 2\pmod 4$ | $n^2/2-5$ |

[Szykuła and Vorel, Conjecture 19](https://arxiv.org/abs/1604.02879)
predict the binary upper bound $\lfloor(n^2-5)/2\rfloor$. They report
attainment at 8 and nonattainment at 6 and 10. Our family attains this
value at **every multiple of four** and is within two of it at every
other even order. The upper bound for the whole binary class remains open.
The odd construction in [EulerianBinary](../EulerianBinary/README.md)
uses rotation $-2$, which is never a unit at even orders.

## Construction

Fix $u\ge 1$ with $2u+2\le n$ and $\gcd(u,n)=1$. Set $s=u^{-1}$ modulo
$n$. On the residues modulo $n$ use the two maps

* $a(x)=1-x$, except $a(0)=0$,
* $b(x)=1+s-x$, except $b(1+s)=1$.

The exceptions exchange one incoming edge at 0 and 1. In `rot` the
second map is implemented by precomposing the second letter of
`EulerianBinary.machine` by translation by $-s-2$. The theorem
`rotation_threshold` proves the exact formula $2(u+1)(n-u-1)-3$.
For the table take $u=n/2-1$ or $n/2-2$, respectively. Both choices
are odd and any common divisor with $n$ divides 2 or 4.

## Shortest words

Trace the preimage of a single state backwards through a word. It stays
a circular interval. For an interval of length $1\le d<n$ with left
boundary $l$, use the coordinate $t=u(l-1)$ modulo $n$ and put
$D=ud\bmod n$. Away from $t=0,-D$, the letters act by $-t-D$ and
$1-t-D$. These are unit steps on a list indexed by $0,\ldots,2n-1$,
where $t(2j)=-j$ and $t(2j-1)=j-D$. The exceptional positions split
the list into the paths $[0,2D-1]$ and $[2D,2n-1]$. At either end of
the first path only $b$ grows the interval. On the second path only
$a$ grows it.

Every growth lands at index $2u$ or $2u+1$ for the next length, on the
same path in either case. Hence consecutive growth steps fix the next
entry site from the old length alone. At length two both sites are
possible, and $2u+1$ is optimal. A growth costs the distance to the
nearer end plus one. The proof in `Lower` also covers arbitrary shrinks.
After a shrink from length $d$, the suffix has already paid for arrival
at $d$ plus one extra step. Even if the next growth starts off the
usual path, the extra step covers the distance between either landing
site and the expected one. The proof in `Upper` realizes every price
by walking to the nearer end and growing there.

Finally $D$ visits every nonzero residue once. Reordering the prices by
$D$ gives a piecewise arithmetic sequence whose sum is evaluated in `Sum`.
