# Odd cycles of cliques in Hedetniemi's problem

[Tardif's question in Zhu, Question 6.5](https://arxiv.org/abs/2502.16078)
asks whether, for an odd cycle of length $2d+1$ with $d\ge 2$, some
$J=C_{2d+1}[K_m]$ and $n$ satisfy both

$$\chi(J)>n,\qquad \chi(K_n^J)>n.$$

Here each cycle vertex becomes an $m$-clique. Two assignments of
$n$ colors to $J$ are adjacent in the exponential graph if they
never agree across an edge of $J$. Zhu explains why a counterexample
must have $n=2m+k$ with $0<dk<m$. The known clique exclusion stops
at $2m$.

## Result

The theorem `TruthMines.Combinatorics.OddCycleBlowups.tardif` in `Statement.lean` / `Theorem.lean`
proves for **every** $d\ge2$ and $k>0$ with $(2d-1)k\le m$ that

$$\chi(J)>2m+k,\qquad \chi(K_{2m+k}^J)\le 2m+k.$$

Thus a counterexample would require
$m/(2d-1)<k<m/d$. This eliminates an asymptotic fraction
$d/(2d-1)$ of the candidate values of $k$ for each fixed $d$ as
$m$ grows. For example, for the five-cycle the remaining window
is $m/3<k<m/2$. Existence in the remaining window is open.

The exponential bound follows from `blowup_bound` in
`Statement.lean` / `Theorem.lean`. It applies to any base graph on $p\ge 2$
vertices ordered so each vertex after the first has an earlier
neighbor, under $(p-2)k\le m$ and $\chi(J)>2m+k$. Here $J$ is the
corresponding clique blowup. In particular every connected base
admits such an ordering by listing vertices along a spanning tree
with parents first.

## Proof

View an assignment as one row of $m$ entries per base vertex.
For two adjacent assignments any label appearing in both copies
of a row must appear at the same position. Call a row clean if it
is injective and its labels avoid every adjacent row of that
assignment. If a row fails either test, it has an entry whose label
is absent from the same row of every neighboring assignment.

* **Compress.** A clean earlier neighbor of the current row makes
  it possible to encode current labels in $m+k$ colors. Remove
  the earlier row's labels one at a time. To remove label $a$,
  replace the last palette label by $a$ and shorten the palette.
  For two adjacent assignments the deleted labels can differ.
  Equal outputs still imply equal inputs because both retained
  inputs avoid both deleted labels. This also applies to the
  remaining positions of the earlier row, so the operation iterates.
* **Extend.** Suppose a row of $a$ positions has compatible labels
  in a palette of size $b$. With $r\ge b$ colors available, color
  each failing assignment by its blocking entry. To extend a
  coloring of the surviving assignments with $a+r-b$ colors,
  route its first $a$ colors through the corresponding row
  positions and leave $r-b$ separate colors. On any edge, equality
  of two routed labels forces equality of the positions, while a
  blocking entry conflicts with no choice on the other side.
* **Sweep.** Start with two adjacent rows as one clique. They give
  $2m$ positions in $2m+k$ colors, leaving $2m$ colors for the
  survivors. Each additional row uses compression and extension
  with $a=m$, $b=m+k$, costing just $k$ colors. There are $p-2$
  such steps. The bound ensures every step starts with at least
  $m+k$ colors. No assignment survives them all, since clean rows
  everywhere would give an $n$-coloring of $J$.

For the odd cycle the Lean proof also checks the obstruction to
coloring $J$ directly. Two rows two steps apart must avoid the
same intermediate $m$-set, so each move loses at most $k$ labels.
After $d$ such moves one reaches a neighbor of the starting row,
which requires losing all $m$ labels.

## Concept layout

The original compression, extension, row and sweep proof fragments are co-located in `Proof/ColoringSweep.lean` as four separate lexical sections. Their declarations and proof bodies are unchanged. This keeps proof dependencies internal without public proof-to-proof re-exports. `Theorem.lean` privately imports this proof file and publicly imports only `Statement.lean`.
