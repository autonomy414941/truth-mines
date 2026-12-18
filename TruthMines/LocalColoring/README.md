# Local and global colorability

For a finite simple graph on $n$ vertices, let $B_j(x)$ be the vertices
at distance at most $j$ from $x$, measured in the original graph. Write
$c=a+1\ge 2$ for the number of local colors. Suppose every induced
$r$-ball is $c$-colorable, but the graph has chromatic number greater
than $da+1$, with $d\ge 1$.

[Growth.lean](Growth.lean), `local_growth`, gives a single vertex $x$
such that for **every** $0\le j\le r$,

$$
|B_j(x)| \ge P_d(j) \ge
\frac{2j^d}{d!}\left(\frac{a+1}{2a}\right)^{d-1}.
$$

The integer recurrence for $P$ below gives a further exponential
estimate when $d$ and $j$ are comparable. In particular, let
$f_c(\ell,r)+1$ denote the minimum order of a graph with $c$-colorable
$r$-balls and chromatic number greater than $\ell$.
[Bounds.lean](Bounds.lean), `diagonal`, gives

$$
f_2(r,r)+1 \ \ge\ \frac{11^m}{2(m+1)^2},
\qquad 2m+2\le r.
$$

For odd girth at least $2k+1$ and chromatic number at least $d+2$,
`odd_girth` in the same file proves

$$
d!\,n \ge 2 k^d.
$$

Here we can use $k$ itself, although the induced $k$-balls need
not be bipartite.

## External problem and comparison

[Alon and Ben-Eliezer, §8.2](https://web.math.princeton.edu/~nalon/PDFS/lgcolor5.pdf#page=22)
ask for better estimates of $f_c$, specifically mentioning $f_c(r,r)$
and $f_2(\ell,r)$. See also [their Definition 1.2](https://web.math.princeton.edu/~nalon/PDFS/lgcolor5.pdf#page=2).
Two ranges illustrate the improvement.

* **Large radius.** [Kierstead, Szemerédi and Trotter, Theorem 1](https://trotter.math.gatech.edu/papers/45.pdf)
  give $f_c(da+1,r)\ge\lfloor r/(2d)\rfloor^d$. See
  [Bogdanov (2014), (1.1)](https://arxiv.org/pdf/1401.8086#page=2)
  for this formulation and [Bogdanov (2013), Theorem 1.2](https://arxiv.org/pdf/1311.2844#page=2)
  for constructions showing why the exponent jumps. The new lower
  bound on the leading coefficient of $r^d$ is larger by a factor
  $4(1+1/a)^{d-1}d^d/d!$. For odd girth the corresponding comparison
  is with the bound $(k/(2d))^d$ in
  [Berlov and Bogdanov, (1)](https://arxiv.org/pdf/1201.3271#page=2).
  In particular for $d=3$ we obtain $n\ge k^3/3$. For fixed $d\ge3$,
  the explicit systolic estimates in
  [Kamal and Karasev, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2210.17090)
  have degree $\lfloor(d+1)/2\rfloor$ in $k$. The separate
  [four-color estimate](../OddGirthOrder/README.md) is stronger
  asymptotically for $d=2$.
* **Growing radius and color threshold together.** For $c=2$,
  bipartite $r$-balls are equivalent to odd girth at least $2r+3$,
  by distance parity and by centering at a vertex of a short odd
  cycle. Set $k=r+1$ and $\chi=r+1$ in the estimates on
  [p. 3 of Kamal and Karasev](https://arxiv.org/pdf/2210.17090#page=3).
  Their largest exponential rate here is $3\sqrt{3}/2$, from
  binomial coefficients of the form
  $\binom{3r/2+O(1)}{r/2+O(1)}$ by Stirling's formula. The diagonal
  inequality above gives rate at least $\sqrt{11}$ by taking
  $m=\lfloor r/2\rfloor-1$. These are comparisons of lower bounds.
  The true rate is open.

The fixed-radius, growing-chromatic-number estimates of
[Bogdanov](https://arxiv.org/pdf/1401.8086#page=2) and
[Alon and Ben-Eliezer](https://arxiv.org/abs/1410.6236) address a
different range. No uniform improvement in that range is claimed.

## Proof of the recurrence

The local hypothesis used in the proof is slightly weaker. For every
$x$ and $j<r$, a single $(a+1)$-coloring must be proper on all edges
incident to $B_j(x)$. This follows immediately from coloring $B_r(x)$.
When the odd girth is at least $2k+1$, distance parity works for
$j<k$ since an edge violating it would give an odd closed walk of
length at most $2j+2$.

Work in any vertex set $W$ whose induced graph needs more than
$da+1$ colors. For $d=1$, take a minimal such set $T$ in $W$ and
any $x\in T$. Each layer through radius $r$ after the center contains
at least two vertices of $T$. Otherwise the local coloring can be
matched to a coloring of the exterior at the single possible overlap.
Each vertex has at least $a+1$ neighbors in $T$, so three consecutive
layers about $x$ contain at least $a+2$ vertices by considering a
vertex of the middle layer. Start with the closed neighborhood of
$x$ when $j\ge1$. [Base.lean](Base.lean) gives

$$
P_1(j)=\max\left(2j+1,\ (a+2)\left\lfloor\frac{j+2}{3}\right\rfloor\right).
$$

For the step from $d$ to $d+1$, choose a maximum set $A\subseteq W$
such that all edges of $G[W]$ incident to $A$ admit one common
$(a+1)$-coloring $b$. The complement $S=W\setminus A$ needs more
than $da+1$ colors. Indeed, given such a coloring of $S$ with at
most $da+1$ colors, replace one color class along with $A$ using
$b$ on a palette disjoint from the other $da$ colors.

Apply induction in $S$ to get the center $x$. To add $W\cap B_j(x)$
to $A$, use a local coloring $f$ on $B_{j+1}(x)$ proper on every
edge it touches, and keep $b$ outside. Remove from $A$ those points
of layers $j+1,j+2$ where $b$ and $f$ differ. On an edge crossing
the cut with a retained endpoint, that endpoint matches both
colorings, so either the old or the local coloring certifies the
edge. A cyclic shift of the palette of $f$ matches at least
$1/(a+1)$ of the points of $A$ in the two layers. Maximality gives

$$
a\,|A\cap (B_{j+2}(x)\setminus B_j(x))|
\ \ge\ (a+1)|S\cap B_j(x)|.
$$

This is [Exchange.lean](Exchange.lean). Summing on disjoint layer
pairs and including the vertices of $S$ gives

$$
P_{d+1}(j)=P_d(j)+
\sum_{s=1}^{\lfloor j/2\rfloor}
\left\lceil\frac{a+1}{a}P_d(j-2s)\right\rceil .
$$

## Extracting the bounds

[Profile.lean](Profile.lean) uses the trapezoid inequality
$(j+2)^{d+1}-j^{d+1}\le(d+1)(j^d+(j+2)^d)$
to prove the factorial bound by induction.

[Binomial.lean](Binomial.lean) uses Pascal's identity in the
recurrence. For $2t\le j$, every $i\ge0$ and positive $v,w$ with
$au^2\le(a+1)vw$, it gives

$$
(vw)^i P_d(j) \ge u^{2i}\binom{d}{i}\binom{t}{i}.
$$

Choose integer weights with $(d+1)(u+v)=(t+1)(u+w)$. The binomial
expansions of $(u+v)^t$ and $(u+w)^d$ share a largest term index,
namely $\lfloor(t+1)u/(u+v)\rfloor$. Comparing each sum to its
largest term gives the second estimate of `local_growth`,

$$
(u+v)^t(u+w)^d \le (t+1)(d+1)v^t w^d |B_j(x)|.
$$

For the diagonal take $a=1$, $d=2m+1$, $t=m$ and
$(u,v,w)=(29,9,47)$. Here $29^2\le2\cdot9\cdot47$, the two
indices agree, and $38\cdot76^2\ge11\cdot9\cdot47^2$.
