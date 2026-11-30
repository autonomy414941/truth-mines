# Graphs with an isolated leafless vertex

Say that a vertex *carries* the leaves adjacent to it, and call a vertex
*leafless* when its degree is at least two and it carries no leaf. A sunlike
graph of order at least three has no leafless vertex, and every vertex that
is not a leaf carries one or two leaves. This note proves Oboudi's conjecture
for graphs that have a leafless vertex far enough from the others.

**Theorem.** Let $G$ be a connected graph of order at least 3 with a leafless
vertex $w$ such that

- no other leafless vertex lies within distance 2 of $w$;
- every neighbour of $w$ carries at most three leaves.

Then $D(G,x)$ has a non-real root.

So $G$ is not a counterexample to the conjecture. The theorem covers every
graph with exactly one leafless vertex whose neighbours carry at most three
leaves. The smallest such graph is the path $P_5$, with $w$ at its centre.

## A product formula

For $m\ge1$ let $f_m(x)=(1+x)^m+x^{m-1}$. In a connected graph of order at
least 3, every vertex is a leaf, a leafless vertex, or a vertex that carries
$m_v\ge1$ leaves. Let $W$ be the set of leafless vertices, $B$ the set of
vertices that carry leaves, and $M=\sum_{v\in B}m_v$.

Take a set $S$ of vertices and let $R=S\cap(B\cup W)$. A leaf of $v$ is
dominated only by itself or by $v$. If $v\in R$, its leaves are free. If
$v\notin R$, all $m_v$ of its leaves are in $S$, and they dominate $v$. A
leafless vertex $w$ is dominated exactly when $R$ meets its closed
neighbourhood $N[w]$. Put $t_v=x\bigl(\tfrac{1+x}{x}\bigr)^{m_v}$ for $v\in B$
and $t_w=x$ for $w\in W$. Then

$$D(G,x)=x^M\sum_{R\subseteq B\cup W}\ \prod_{u\in R}t_u\cdot
\bigl[\,R\cap N[w]\ne\emptyset\text{ for every }w\in W\,\bigr].$$

Note that $1+t_v=f_{m_v}(x)/x^{m_v-1}$ and $1+t_w=1+x$.

If $W$ is empty, the sum is $\prod_{v\in B}(1+t_v)$, and
$D(G,x)=\prod_{v\in B}x\,f_{m_v}(x)$.

Now let $w$ be as in the theorem. Its closed neighbourhood $N[w]$ meets no
$N[w']$ for another leafless $w'$, because such a $w'$ is at distance at
least 3. So the condition for $w$ depends only on $R\cap N[w]$, and the
conditions for the other leafless vertices depend only on $R\setminus N[w]$.
The neighbours of $w$ are in $B$. The sum splits:

$$D(G,x)=x^M\Bigl(\prod_{u\in N[w]}(1+t_u)-1\Bigr)\,Q(x)
=x^{M-K}\,h_w(x)\,Q(x),$$

where $Q$ is a polynomial in $x$ and $1/x$, $K=\sum_{v\in N(w)}(m_v-1)$, and

$$h_w(x)=(1+x)\prod_{v\in N(w)}f_{m_v}(x)-x^{K}.$$

The constant term of $h_w$ is not zero (see below), so $h_w$ is prime to every
power of $x$. Hence $h_w$ divides $D(G,x)$ in $\mathbb Q[x]$, and every root
of $h_w$ is a root of $D(G,x)$. It remains to show that $h_w$ has a non-real
root.

## Three or more leaves give a non-real root of f_m

This part settles the case without leafless vertices. The coefficients of
$f_m$ are $\binom mk$, except that the coefficient of $x^{m-1}$ is $m+1$. A
polynomial of degree $e$ with only real roots satisfies Newton's inequality
$a_k^2\,k(e-k)\ge a_{k-1}a_{k+1}(k+1)(e-k+1)$. For $f_m$ with $m\ge3$ and
$k=m-2$, the left side minus the right side is

$$\binom m2^2\cdot2(m-2)-\binom m3(m+1)\cdot3(m-1)
=-\tfrac12\,m(m-1)^2(m-2)<0.$$

So $f_m$ has a non-real root when $m\ge3$. A connected graph of order at
least 3 with no leafless vertex therefore has only real roots exactly when it
is sunlike.

## At most 13 real roots for h_w

Let $a$, $b$, and $c$ count the neighbours of $w$ that carry one, two, and
three leaves. Then $a+b+c=\deg w\ge2$, and $h_w$ has degree $1+a+2b+3c$.

The polynomial $h_w$ has no root in $[0,\infty)$. At $x=0$ it equals $2^a$,
or $2^a-1\ge3$ when $b=c=0$. For $x>0$, $f_m(x)>x^{m-1}$ and $1+x>1$, so
the first term of $h_w$ exceeds $x^K$.

For $x<0$ write $h_w=x^K(\varphi-1)$, where

$$\varphi(x)=(1+x)\,(x+2)^a\left(\frac{f_2(x)}{x}\right)^b\left(\frac{f_3(x)}{x^2}\right)^c,$$

with $f_2=x^2+3x+1$ and $f_3=x^3+4x^2+3x+1$. The negative roots of $h_w$
are the solutions of $\varphi=1$, with the same multiplicities. The zeros of
$\varphi$ on $(-\infty,0)$ lie among five points: $-1$, $-2$, the two roots
of $f_2$, and the one real root of $f_3$ (its discriminant is $-31$). Which
of them are zeros depends on which of $a$, $b$, and $c$ are positive. Removing
the zeros leaves at most six open intervals. On an interval where
$\varphi>0$, the solutions of $\varphi=1$ are the zeros of $L=\ln\varphi$,
with the same multiplicities, and

$$L'=\frac1{1+x}+\frac a{x+2}+b\Bigl(\frac{f_2'}{f_2}-\frac1x\Bigr)+c\Bigl(\frac{f_3'}{f_3}-\frac2x\Bigr)=\frac{N(x)}{E(x)},\qquad
E(x)=(1+x)(x+2)\,x\,f_2(x)\,f_3(x).$$

The denominator $E$ has degree 8. Each of the four terms behaves like a
constant over $x$ for large $x$, with constants $1$, $a$, $b$, and $c$. So
$N$ has degree 7 and leading coefficient $1+a+b+c>0$.

Inside an interval, $L'$ is analytic and $N=E\,L'$. Where $E\ne0$, a zero of
$L'$ is a zero of $N$ of the same multiplicity. $E$ can also vanish inside an
interval, at one of the five points that is not a zero of $\varphi$. There
the identity $N=E\,L'$ still holds by continuity, so a zero of $L'$ is a zero
of $N$ of at least the same multiplicity. By Rolle's theorem, each zero of
$L$ of multiplicity $k$ is a zero of $L'$ of multiplicity $k-1$, and $L'$ has
a further zero between any two consecutive zeros of $L$. So an interval holds
at most one more zero of $L$, counted with multiplicity, than zeros of $N$.
Adding over the intervals, $h_w$ has at most $7+6=13$ real roots, counted
with multiplicity.

## The remaining cases

If $1+a+2b+3c\ge14$, the degree of $h_w$ exceeds 13, so $h_w$ has a non-real
root. That leaves the 98 triples with $a+b+c\ge2$ and $1+a+2b+3c\le13$.
`isolated_leafless_vertex.py` counts the real roots of $h_w$ for each of
them exactly with PARI's `polsturm`, and finds fewer real roots than the
degree.

The script also checks the product formula and the divisibility by $h_w$
against a direct count of dominating sets on random graphs. It checks
Newton's inequality for $f_m$ up to $m=60$, and counts the real roots of
$h_w$ for every $a,b\le20$ and $c\le6$. No $h_w$ in that range has more than
4 real roots, so the bound of 13 is far from tight.

```sh
python3 isolated_leafless_vertex.py
```

## Clusters of leafless vertices

Group the leafless vertices into clusters: the classes of the relation
"within distance 2", closed under chains. Distinct clusters have disjoint
closed neighbourhoods, so the sum of the product formula splits over them:

$$D(G,x)=x^M\prod_{C}P_C(x)\prod_{v}(1+t_v),\qquad
P_C=\sum_{R\subseteq N[C]\cap(B\cup W)}\ \prod_{u\in R}t_u\cdot\bigl[R\cap N[w]\ne\emptyset\text{ for every }w\in C\bigr],$$

where the last product runs over the vertices of $B$ outside every $N[w]$.
Each $P_C$ is a polynomial divided by a power of $x$. So $D(G,x)$ has only
real roots exactly when those vertices carry at most two leaves and the
numerator of every cluster factor has only real roots. $P_C$ depends only
on the edges at the vertices of $C$ and on the leaf counts of their
neighbours. Edges between vertices of $B$ do not matter.

Let $G_C$ be the graph induced on $N[C]$, with the leaves of every vertex of
$N(C)$ attached, and let $M_C$ be the number of those leaves. The leafless
vertices of $G_C$ are the vertices of $C$, and $D(G_C,x)=x^{M_C}P_C(x)$, a
polynomial with integer coefficients. For a cluster of one vertex $w$,
$x^{M_C}P_C=x^{\deg w}h_w$. So $P_C$ has a non-real root whenever $G_C$
does.

The same factorization follows from irrelevant edges, an edge whose removal
leaves $D$ unchanged ([arXiv:2611.37797v1, §4.2][galois]). An edge between
two vertices of $B$ is irrelevant, because each end is dominated by its own
leaves whenever it is not in the dominating set. Removing all such edges
leaves one component for each cluster, which is $G_C$ without its edges
between vertices of $B$ and so has the same polynomial, and a star
$K_{1,m_v}$ for each vertex of $B$ outside every $N[w]$. The polynomial of a graph is the product
over its components, and $D(K_{1,m},x)=x\,f_m(x)$.
The search in [the README](README.md) covers every graph made from a
connected core on at most 8 vertices with at most 4 leaves at each core
vertex, and from a connected core on 9 vertices with at most 2 leaves at each
core vertex. $G_C$ is such a graph when $|N[C]|\le8$ and the vertices of
$N(C)$ carry at most 4 leaves, or when $|N[C]|=9$ and they carry at most 2,
and the search finds a non-real root in each of them. So in a counterexample
to the conjecture, every cluster has a closed neighbourhood of at least 10
vertices, or one of 9 vertices with a neighbour that carries at least 3
leaves, or a neighbour that carries at least 5 leaves. By the theorem, a cluster of one vertex also has a neighbour that
carries at least 4 leaves. A counterexample has at least one cluster, because
a graph without leafless vertices has only real roots exactly when it is
sunlike.

### Clusters of two vertices

For a cluster $\{w_1,w_2\}$ the factor is $P=ABI-A-B+1$, where $A$, $B$, and
$I$ are the products of $1+t_u$ over $N[w_1]\setminus N[w_2]$,
$N[w_2]\setminus N[w_1]$, and $N[w_1]\cap N[w_2]$. It depends only on
whether $w_1$ and $w_2$ are adjacent and on how many neighbours of each leaf
count lie in each of the three regions, not on the order of the graph.
`leafless_pairs.py` tests every such cluster with at most 7 neighbours with
one leaf, at most 7 with two leaves, and at most 1 with three leaves in each
region: 4,176,900 clusters, the largest of order 119. Each factor has a non-real
root. The script checks the factor against a direct count of dominating sets
on 1,364 small graphs first.

The closest cases found in a scan of adjacent pairs have no neighbour
private to $w_1$. Then $A=1$ and $P=B(I-1)$. $B$ has only real roots, and
$I-1$ is the factor that $w_1$ would have alone, with $w_2$ counted as a
neighbour that carries no leaf. With two common neighbours that carry one
leaf each, $I-1=(x^2+3x+1)(x^2+3x+3)$, so $P$ keeps exactly two non-real
roots however many neighbours $w_2$ has. With 15 private neighbours of
$w_2$ carrying one leaf and 15 carrying two, $P$ has degree 49 and 47 real
roots.

The theorem settles clusters of one vertex whose neighbours carry at most
three leaves. Two cases remain open: clusters of two or more leafless
vertices, and a lone leafless vertex with a neighbour that carries four or
more leaves. For the second case, the same argument works for any fixed
bound on the leaf counts, with a larger finite check, but each new value
adds to the degree of $N$.

[galois]: https://arxiv.org/abs/2611.37797v1
