# Graphs with one leafless vertex

Say that a vertex *carries* the leaves adjacent to it. In a sunlike graph,
every vertex that is not a leaf carries one or two leaves. This note proves
Oboudi's conjecture for graphs that miss this shape at one vertex.

**Theorem.** Let $G$ be a connected graph with a vertex $w$ such that

- $w$ is not a leaf and carries no leaf;
- every other vertex that is not a leaf carries at least one leaf;
- every neighbour of $w$ carries at most three leaves.

Then $D(G,x)$ has a non-real root.

So $G$ is not a counterexample to the conjecture. The base graph, that is,
the edges among the vertices that are not leaves, can be anything, and the
graphs have every order from 5 on. The smallest is the path $P_5$, with
$w$ at its centre.

## The polynomial factors

For $m\ge1$ let $f_m(x)=(1+x)^m+x^{m-1}$. Let $B$ be the set of vertices
other than $w$ that are not leaves. Each $v\in B$ carries $m_v\ge1$ leaves.

Take a set $S$ of vertices and let $R=S\cap(B\cup\{w\})$. A leaf of $v$ is
dominated only by itself or by $v$. If $v\in R$, its leaves are free. If
$v\notin R$, all $m_v$ of its leaves are in $S$, and they dominate $v$. The
vertex $w$ carries no leaf, so $S$ dominates $w$ exactly when $R$ meets the
closed neighbourhood $N[w]$. Summing over $R$:

- every $R$ together gives $(1+x)\prod_{v\in B}g_v$, where
  $g_v=x^{m_v}+x(1+x)^{m_v}=x\,f_{m_v}(x)$;
- the sets $R$ that miss $N[w]$ give
  $\prod_{v\in N(w)}x^{m_v}\prod_{v\in B\setminus N(w)}g_v$.

The difference is

$$D(G,x)=\prod_{v\in B\setminus N(w)}x\,f_{m_v}(x)\cdot x^{d}\,h(x),\qquad
h(x)=(1+x)\prod_{v\in N(w)}f_{m_v}(x)-x^{K},$$

where $d=|N(w)|\ge2$ and $K=\sum_{v\in N(w)}(m_v-1)$. Only the numbers
$m_v$ matter, not the edges of the base graph.

## A vertex with three or more leaves away from w

The coefficients of $f_m$ are $\binom mk$, except that the coefficient of
$x^{m-1}$ is $m+1$. A polynomial of degree $e$ with only real roots satisfies
Newton's inequality $a_k^2\,k(e-k)\ge a_{k-1}a_{k+1}(k+1)(e-k+1)$. For
$f_m$ with $m\ge3$ and $k=m-2$, the left side minus the right side is

$$\binom m2^2\cdot2(m-2)-\binom m3(m+1)\cdot3(m-1)
=-\tfrac12\,m(m-1)^2(m-2)<0.$$

So $f_m$ has a non-real root when $m\ge3$. If some $v\in B\setminus N(w)$
carries three or more leaves, $D(G,x)$ has a non-real root.

## At most 13 real roots for h

Otherwise, let $a$, $b$, and $c$ count the neighbours of $w$ that carry one,
two, and three leaves. Then $a+b+c=d\ge2$, and $h$ has degree
$1+a+2b+3c$.

The polynomial $h$ has no root in $[0,\infty)$. At $x=0$ it equals $2^a$,
or $2^a-1\ge3$ when $b=c=0$. For $x>0$, $f_m(x)>x^{m-1}$ and $1+x>1$, so
the first term of $h$ exceeds $x^K$.

For $x<0$ write $h=x^K(\varphi-1)$, where

$$\varphi(x)=(1+x)\,(x+2)^a\left(\frac{f_2(x)}{x}\right)^b\left(\frac{f_3(x)}{x^2}\right)^c,$$

with $f_2=x^2+3x+1$ and $f_3=x^3+4x^2+3x+1$. The negative roots of $h$ are
the solutions of $\varphi=1$, with the same multiplicities. Remove from
$(-\infty,0)$ the zeros of $\varphi$. They are $-1$, $-2$, the two roots of
$f_2$, and the one real root of $f_3$ (its discriminant is $-31$). At most
six open intervals remain. On an interval where $\varphi>0$, the solutions
of $\varphi=1$ are the zeros of $L=\ln\varphi$, with the same
multiplicities, and

$$L'=\frac1{1+x}+\frac a{x+2}+b\Bigl(\frac{f_2'}{f_2}-\frac1x\Bigr)+c\Bigl(\frac{f_3'}{f_3}-\frac2x\Bigr)=\frac{N(x)}{(1+x)(x+2)\,x\,f_2(x)\,f_3(x)}.$$

The denominator has degree 8. Each of the four terms behaves like a constant
over $x$ for large $x$, with constants $1$, $a$, $b$, and $c$. So $N$ has
degree 7 and leading coefficient $1+a+b+c>0$. Inside an interval, every zero
of $L'$ is a zero of $N$ with at least the same multiplicity. By Rolle's
theorem, an interval holds at most one more zero of $L$, counted with
multiplicity, than zeros of $L'$. Adding over the intervals, $h$ has at most
$7+6=13$ real roots, counted with multiplicity.

## The remaining cases

If $1+a+2b+3c\ge14$, the degree of $h$ exceeds 13, so $h$ has a non-real
root. That leaves the 98 triples with $a+b+c\ge2$ and $1+a+2b+3c\le13$.
`one_leafless_vertex.py` counts the real roots of $h$ for each of them
exactly with PARI's `polsturm`, and finds fewer real roots than the degree.

The script also checks the factorization against a direct count of
dominating sets on random graphs, checks Newton's inequality for $f_m$ up to
$m=60$, and counts the real roots of $h$ for every $a,b\le20$ and $c\le6$.
No $h$ in that range has more than 4 real roots, so the bound of 13 is far
from tight.

```sh
python3 one_leafless_vertex.py
```

## What the proof does not reach

- A neighbour of $w$ that carries four or more leaves. The same argument
  works for any fixed bound on these numbers, with a larger finite check,
  but each new value adds to the degree of $N$.
- Two or more leafless vertices. The inclusion–exclusion then has more
  terms, and $h=0$ no longer takes the form $\varphi=1$.
