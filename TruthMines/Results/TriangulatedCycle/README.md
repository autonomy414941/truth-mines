# A lower bound for triangulated fillings of cycles

[Briggs and Wells, Question 1.3 and Theorem 2.1](https://arxiv.org/abs/2602.17859)
ask for the asymptotic minimum number of vertices of an abstract
triangulation isometrically filling an $m$-cycle. They prove a leading
lower bound of $1/8$ and ask whether this constant can be improved.
[He](https://arxiv.org/abs/2605.08909) gives the upper bound $1/6$.

**Theorem.** Let $12k\le m$ with $k$ a nonnegative integer. Suppose every
walk between boundary vertices has length at least $12k/m$ times their
distance along the shorter boundary arc. Then the number $V$ of vertices
satisfies

$$5V\ge 91k^2.$$

This is `Claim.vertex_bound` in [Statement.lean](Statement.lean) (proved as `vertex_bound` in [Solution.lean](Solution.lean)). For a filling
with lower distance ratio $\delta\in(0,1]$, take
$k=\lfloor\delta m/12\rfloor$. Dividing the finite theorem by $5m^2$
and taking the lower limit gives at least $91\delta^2/720$. In particular
the isometric lower bound and He's near-isometric density $D^*$ both
improve to $91/720>1/8$. The optimal constant remains open. This concerns
the graph metric and vertex count.

## Model

Use the 1-skeleton as the simple graph, the cycle in either direction
as the closed rim walk, and index the triangles by their faces with
vertices ordered arbitrarily. In [Model.lean](Model.lean),
`Triangle.value (unitEdge x y)` counts occurrences of the unoriented
edge $xy$ among three sides. For a boundary edge this is one in total,
as is its rim count. For an interior edge the totals are two and zero.
For an absent edge both vanish. These cases imply `Filling.incidence`.
The theorem permits additional generality such as a nonsimple rim.
It uses no genus bound, link condition, or orientation.

## Proof

1. [Heights.lean](Heights.lean) compresses the rim to a circle of length
   $12k$ by rounding down scaled positions. The compressed distance never
   exceeds the length of a walk joining the original endpoints. Extend
   distances from the six anchors $ik$, $0\le i<6$, to integer functions
   $H_i$ changing by at most one on edges. Set $H_{i+6}=6k-H_i$.
2. [Slice.lean](Slice.lean) cuts at an intermediate integer level $s$ of
   $H_i$. Two rim positions $ik\pm s$ lie on it. For each integer
   threshold between the corresponding values of another function $W$,
   color the vertices strictly above the level with one color and split
   the rest into two colors by the threshold. Exactly one rim edge joins
   the first color to the upper threshold class. Parity forces a
   tricolored triangle. Its base lies on level $s$ and straddles the
   threshold, and the third vertex has height $s+1$. The same argument
   works on the other side.
3. [Representatives.lean](Representatives.lean) uses $H_0,H_3$ to obtain
   $18k^2$ distinct grid points and retain one representative per point.
   Write $B=V-18k^2$. Select triangles containing an edge on which $H_0$
   is constant and which touches a representative. Between representatives
   orient such an edge by increasing $H_3$, giving at most one choice per
   initial vertex. From a nonrepresentative there are at most three
   representative endpoints. Each edge occurs at most twice. Thus at
   most $2V+4B$ triangles are selected. Every other triangle has at
   most one representative, since two of its $H_0$ values agree.
4. Put $W_i=5(H_{i+1}+H_{i+5})+3H_{i+3}$. Its change on an edge is at
   most 13. At level $s$ the difference between the two rim values is
   $20\min(s,6k-s,k)+6\min(s,6k-s)$. Summing over levels and both
   sides gives $308k^2$ thresholds per anchor in [Waves.lean](Waves.lean).
   A selected face pays its absolute determinant in $(H_i,W_i)$, since
   it has only one possible base when nonconstant in $H_i$. On other
   faces the base contains a nonrepresentative. Each such vertex pays
   at most 26 thresholds per side, regardless of its degree. This gives
   the inequality in [Area.lean](Area.lean).
5. [Local.lean](Local.lean) checks that the six absolute determinants
   sum to at most 48 per face. Each height has seven possible ordered
   pairs of differences from the first corner. The Lean kernel checks
   all $7^6$ choices. Summing gives
   $1848k^2\le48(2V+4B)+312B$, which yields the theorem.
