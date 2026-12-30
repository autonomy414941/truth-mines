# Replacing small tests by cuts in the original graph

[Statements](README.md) · [Lean declarations](../../TruthMines/Results/LocalCarving/Statement.lean) · [Computational checks](check.py)

## 1. From labels to imbalance

Write a loopless multigraph of degree at most $\Delta$ as a union of $D$ matchings. For example $D\le2\Delta$ suffices by greedy edge colouring. At each edge, at most $2(\Delta-1)$ colours are excluded by earlier incident edges. Each matching gives an involution $s_i$ of the vertex set $V$, fixing unmatched vertices. In this note $D$ denotes the number of matchings.

Given vertex records $\tau:V\to C$, require adjacent vertices to have different records. Label each edge by its matching and unordered pair of records, with direction from the smaller to the larger record according to a fixed order. Put the outgoing and incoming ends at opposite coordinate vectors, positive at the smaller record. Write $a_v$ for the sum of the port vectors at $v$, $a_U=\sum_{v\in U} a_v$ and
$$
 p_i(A,B)=\#\{v\in U:\tau(v)=A,\ \tau(s_i v)=B\}.
$$
The recorded imbalance is
$$
 B(U)=\|a_U\|_1=\sum_{i,A,B}(p_i(A,B)-p_i(B,A))_+ .
$$
A fixed point contributes no discrepancy. Actual internal edges cancel. Since the coordinates are integers,
$$
 |\partial U|\ge B(U),\qquad \|a_U\|_2^2\ge B(U).
$$
There can be strict loss. What matters is whether the remaining imbalance still witnesses a real obstruction.

**Cut resolution.** For every $D,k$ there is a finite record set $C$, independent of the size of the graph. Every such graph has one record assignment such that for **all** $|U|\le k$ there are genuine vertex sets $W_j$, possibly overlapping, with
$$
 \sum_j|W_j|=|U|,\qquad \sum_j|\partial W_j|\le B(U).                \tag{2}
$$
The sets $W_j$ need not be subsets of $U$. Thus, if no connected component has order at most $k$, every nonempty test has $B(U)\ge1$. If every small set has boundary at least $\epsilon$ times its size, the same is true of the imbalance.

**Approximate version.** Fix integers $m\ge1$, $r\ge0$ with $k m^r<(m+1)^r$. One may use at most
$$
 \left((D+1)^{2(r+1)}+1\right)^{(D+1)^r}                           \tag{3}
$$
records if one allows $t=|U|-\sum_j|W_j|$ lost vertices, $0\le mt\le|U|$, and adds $Dt$ to the boundary bound. Thus for small-set expansion $\epsilon\le1$, choosing $m\ge2(D+1)/\epsilon$ gives $B(U)\ge\epsilon |U|/2$. Here $r$ need grow only logarithmically in $k$. Both conclusions above, including (3), are checked by the **resolution** and **approximation** theorems.

## 2. Realizing opposite pairs

Start with a base colouring $\chi$ injective on every ball of radius $r+1$. One may take $(D+1)^{2(r+1)}+1$ colours by greedy colouring. At most $(D+1)^t$ vertices are reached in $t$ choices among the matchings and staying put. Two vertices in a common ball lie within twice its radius. At depth zero a record is the base colour. At depth $j+1$ record the preceding record and the list of preceding records after each matching. This gives (3). Equal depth-$r$ records agree on the final base colour after any word of at most $r$ matching steps. The Lean proof uses $r=k$ for exact resolution.

On the **tested set** draw a relation of colour $i$ between $u$ and $v$ when
$$
 \tau(s_i u)=\tau(v),\qquad \tau(s_i v)=\tau(u).
$$
Allow the relation to have many neighbours of the same colour, and include self-pairs when these equations hold. If a collection $T$ lies in a relation ball of radius $r$ about a root, it admits representatives $f(u)\in V$ satisfying
$$
 s_i f(u)=f(v)                                                     \tag{4}
$$
for every related pair within $T$.

Indeed, follow a path of length $l\le r$ from the root, taking its **actual** matching steps in the graph to get an image for its endpoint. The initial image is the root. After $l$ steps the image and endpoint agree on all words of length at most $r+1-l$ in the sense of final base colours. This follows by induction using the first relation equality at each step. At depth zero the root agrees with itself on all words. After a new step intersect the remaining agreement with the guaranteed $r$-step agreement from the relation. In particular images chosen along any such paths have the right base colour and agree with their endpoints for at least one further step. Both sides of (4) have the same base colour and lie in the actual ball of radius $r+1$. Hence they are equal. This realizes all possible pairings simultaneously, with no requirement that $f$ be injective.

For (2) use one root per component of the relation. Each radius is at most $k$. In the approximate version, work on the current remaining relation. Starting at any root, grow balls until the added outer layer has size at most the current ball size divided by $m$. Such a step occurs within radius $r$ since greater growth would exceed $k$. Retain the inner ball, discard the outer layer and remove both before continuing. The inner balls have no relations between them. The total discarded count $t$ satisfies $mt\le|U|$. Apply (4) independently to all retained balls. Call their union $T$.

## 3. Transport and level sets

For the retained set put $h(x)=|\{v\in T:f(v)=x\}|$. Fix a matching $s_i$ and an arbitrary set $X$ of actual vertices. For each directed record pair $(A,B)$, count the vertices of $T$ in that class with $f(u)\in X$. Compare this with the reverse class counted with $s_i f(v)\in X$. If the first count is nonzero, choose a witnessing $u$. Every member $v$ of the reverse class satisfies $s_i f(v)=f(u)$ by (4), so the second count is the entire reverse class. In either case the difference in counts is at most $(p_i(A,B)-p_i(B,A))_+$, now computed on $T$.

Sum over all directed pairs and take $X=\{x:h(x)>h(s_i x)\}$. Since $s_i$ is an involution we obtain, on summing over $i$,
$$
 \sum_{i,x}(h(x)-h(s_i x))_+\le B(T).
$$
Deleting one vertex of the test can increase the imbalance by at most $D$, so $B(T)\le B(U)+Dt$. Finally use $W_j=\{x:h(x)>j\}$, $0\le j<|U|$. Their total cardinality is $|T|$, and their total boundary is the left side of the display, by counting the levels crossed by each directed edge. This proves both versions.

## 4. Sharp depth for this local rule

In the exact version, depth $\lfloor k/2\rfloor$ in fact suffices. Take a spanning tree of each component of the relation and a centre of that tree. A tree on $s\le k$ vertices has radius at most $\lceil(s-1)/2\rceil$, by taking a middle vertex on a longest path. The argument proving (4) applies with this choice of root.

A smaller depth can fail even for a path and a base colouring injective on every ball of radius $k+1$. Put $a=\lfloor k/2\rfloor\ge1$ and take an even period $P>2(k+1)$. On the path of $P+2a$ vertices numbered from zero, use the two alternating matchings and base colour $i\bmod P$. Test the first $a$ and last $a$ vertices together. There are two boundary edges. Their left endpoints differ by $P$, as do their right endpoints. The corresponding records agree for depth $a-1$. No matching word that short can observe the missing outward edge at either end. The labels therefore cancel with opposite orientation and $B(U)=0$. Every nonempty set of at most $k$ vertices in this path has positive boundary, contradicting (2). This gives necessity **for the stated record rule with an arbitrary admissible base colouring**. It is not a lower bound on every possible graph-dependent labelling. The improved radius and sharpness here are paper observations, with exact path tests in [the script](check.py).

## 5. Uncrossing supports of repeated copies

When a graph is a disjoint union of copies of the same connected graph $F$, orient and name each edge by its identity in $F$. Distinct copies use the same names. Write $h(v)$ for the number of occurrences of vertex $v$ in a test. Then
$$
 B(U)=\sum_{xy\in E(F)}|h(x)-h(y)|\ \ge\
 |\partial_F\{x:h(x)>0\}|.                                        \tag{5}
$$
The inequality is just the lowest level in the level-set sum. If a vertex of $F$ is missing and $B(U)\le K$, then every $h(x)\le K$ by following a simple path to a missing vertex.

Suppose a tree of occurrences has $B(U)\le K$ at every descendant test. Its supports give a hierarchy on the vertices of $F$ with width at most $K$, but the two child sets may overlap. The following lemma removes all repetitions.

**Uncrossing lemma.** Let $f$ be nonnegative integer valued on finite sets, zero at the empty set, submodular and posimodular. A binary hierarchy of sets formed from singletons or empty leaves by unions, all of value at most $K$, can be replaced by one with disjoint children and the same root set and cap. Graph boundary satisfies both inequalities by checking one edge at a time.

Inductively make the two children with sets $A,B$ disjoint internally. Choose $Z\subseteq A$ minimizing $f(Z)$ subject to $Z\cup B=A\cup B$. In the first child restrict every $X$ to $X\cap Z$. Since $X\cup Z$ is feasible, submodularity gives
$$
 f(X\cap Z)\le f(X)+f(Z)-f(X\cup Z)\le f(X).
$$
In the second child replace each $Y$ by $Y\setminus Z$. Now $Z\setminus Y$ remains feasible, so posimodularity gives
$$
 f(Y\setminus Z)\le f(Y)+f(Z)-f(Z\setminus Y)\le f(Y).
$$
The new children are disjoint and cover the original union. Empty nodes may be pruned. This is the formal **uncrossing** theorem. For a linear order of occurrences use just the first occurrence of each vertex. Every prefix support then occurs among the original prefixes.
