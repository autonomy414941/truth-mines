# Domination polynomials with only real roots

The domination polynomial of a graph $G$ on $n$ vertices is
$D(G,x)=\sum_k d_k x^k$, where $d_k$ counts the dominating sets of size $k$.
A sunlike graph $G(v_1^{m_1},\dots,v_r^{m_r})$ is a graph $G$ with
$m_i\in\{1,2\}$ pendant vertices attached at every vertex $v_i$. Its
polynomial is $x^r(x+2)^a(x^2+3x+1)^b$, where $a$ vertices carry one pendant
and $b$ carry two, so all its roots are real.

Oboudi conjectured that no other graph has only real roots, apart from
isolated vertices (M. R. Oboudi, *On the roots of domination polynomial of
graphs*, Discrete Appl. Math. 205 (2016), 126–131, Conjecture 1, quoted as
Conjecture 5.2 of [arXiv:2611.37797v1][galois]).

This search finds no counterexample in these classes:

- every connected graph on at most 12 vertices;
- every tree on at most 24 vertices;
- every graph made from a connected core on at most 8 vertices by attaching
  at most 4 pendant vertices at each core vertex (orders up to 40), or from a
  connected core on 9 vertices by attaching at most 2 pendant vertices at each
  core vertex (orders up to 27).

In each class, the graphs whose polynomial has only real roots are exactly
the sunlike graphs. At each order of the first two classes, their number
equals a separate count of sunlike graphs made with nauty's `vcolg`.

| Order | Connected graphs with only real roots | Trees with only real roots |
| ---: | ---: | ---: |
| 2 | 1 | 1 |
| 3 | 1 | 1 |
| 4 | 1 | 1 |
| 5 | 1 | 1 |
| 6 | 3 | 2 |
| 7 | 3 | 2 |
| 8 | 9 | 4 |
| 9 | 13 | 5 |
| 10 | 37 | 9 |
| 11 | 69 | 13 |
| 12 | 216 | 23 |
| 13 | | 35 |
| 14 | | 63 |
| 15 | | 102 |
| 16 | | 182 |
| 17 | | 310 |
| 18 | | 557 |
| 19 | | 975 |
| 20 | | 1770 |
| 21 | | 3169 |
| 22 | | 5799 |
| 23 | | 10561 |
| 24 | | 19487 |

The search covers 11,989,763 connected graphs of orders 2 to 10,
117,165,710 pairs $(H,u)$ for order 11, 11,073,706,215 pairs $(H,u)$ for
order 12 (from all 1,006,700,565 connected graphs $H$ of order 11),
63,242,255 trees, and 9,549,876,044 graphs made from cores.

## No odd Galois group below these orders

Cosme-Álvarez and Zenteno ask whether a nontrivial group of odd order is the
Galois group of a domination polynomial, and in particular $\mathbb Z/3$
([arXiv:2611.37797v1, Question 4][galois]). A polynomial over $\mathbb Q$ whose
Galois group has odd order has only real roots (their Lemma 5.1). The
polynomial of a graph is the product of the polynomials of its components,
and a product has only real roots exactly when every factor does. The Galois
group of a sunlike graph is trivial or $\mathbb Z/2$ (their Proposition 5.3).
So no graph whose components have at most 12 vertices, and no forest whose
trees have at most 24 vertices, has a domination polynomial whose Galois
group has odd order greater than one.

## A polynomial with only real roots needs a pendant edge

Let $G$ have $n\ge2$ vertices, no isolated vertex, domination number
$\gamma$, and $p$ pendant edges (edges with an endpoint of degree one). Then

- $d_n=1$;
- $d_{n-1}=n$, because $V\setminus\{u\}$ dominates when $u$ has a neighbour;
- $d_{n-2}=\binom n2-p$, because $V\setminus\{u,w\}$ fails to dominate
  exactly when one of $u$ and $w$ is a leaf whose only neighbour is the other.

Suppose every root is real. The coefficients are positive, so the $n-\gamma$
nonzero roots are $-\rho_i$ with $\rho_i>0$. Then $\sum\rho_i=n$ and
$\sum\rho_i^2=n^2-2\bigl(\binom n2-p\bigr)=n+2p$. By Cauchy–Schwarz,

$$n^2\le(n-\gamma)(n+2p).$$

If $p=0$, the inequality gives $\gamma\le0$, which is impossible. So $G$ has a
leaf. Oboudi proved this consequence by another route: all roots real implies
minimum degree one. For a corona $G\circ K_1$ every root is $-2$, and the
inequality is an equality.

## A proof for graphs with an isolated leafless vertex

Call a vertex leafless when its degree is at least two and it carries no
leaf. [isolated-leafless-vertex.md](isolated-leafless-vertex.md) proves the
conjecture, without a bound on the order, for every connected graph with a
leafless vertex $w$ that has no other leafless vertex within distance 2 and
whose neighbours carry at most three leaves. The domination polynomial is
then divisible by a polynomial $h_w$ that depends only on how many leaves the
neighbours of $w$ carry. A count of critical points bounds the real roots of
$h_w$ by 13, and `isolated_leafless_vertex.py` settles the 98 cases of lower
degree exactly. A second theorem in the same note drops the bound on the
leaf counts when every neighbour of $w$ carries an odd number of leaves. After
the substitution $x=1/(u-1)$, each neighbour contributes a term that
increases in $u$, so Rolle's theorem bounds the real roots of $h_w$ by twice
the number of distinct leaf counts, which is below the degree;
`odd_leaf_counts.py` checks the identities and the root counts. The same
product formula splits the polynomial over clusters of leafless vertices, so
the conjecture reduces to clusters. A third theorem settles a cluster with a
vertex whose closed neighbourhood lies in those of all the others, under the
same conditions on its neighbours: the cluster factor then contains the
factor of that vertex alone. `dominated_leafless_vertex.py` checks it. A
fourth theorem settles a lone leafless vertex of degree 2 or 3 with any leaf
counts: the Hankel matrix of the first power sums of the roots of $h_w$ has a
negative determinant, which a real-rooted polynomial cannot have, apart from
four small cases with non-real roots. `low_degree_leafless_vertex.py` checks
it. A fifth theorem applies the same test to clusters of any size whose
leafless vertices have degree at least 4: the cluster factor shares its
first power sums with a product, and an explicit inequality in the leaf
counts forces a non-real root. A sixth theorem uses Hermite's theorem on a
larger Hankel matrix: a cluster with a carrier of three or more leaves has a
non-real root once its leafless vertices have degree at least twice the sum
of the distinct leaf counts. `cluster_moment_criterion.py` checks both.

## Method

Every connected graph of order $n\ge3$ with a leaf is a connected graph $H$
of order $n-1$ with one pendant vertex attached at some vertex $u$ of $H$.
`leafed.c` reads $H$ from nauty's `geng -c` and computes $D$ for every $u$ in
one pass over the subsets $T$ of $V(H)$:

$$D(H+\text{leaf at }u)=(1+x)A_u+xB_u,$$

where $A_u$ counts the dominating sets of $H$ that contain $u$, and $B_u$
counts the sets without $u$ that dominate every vertex of $H$ except perhaps
$u$. With `-g`, `leafed.c` computes $D(H)$ itself.

`trees.c` reads parent arrays from nauty's `gentreeg -p` and computes $D$
with the usual three-state recurrence over a rooted tree.

`core_leaves.c` reads a connected core $C$ and attaches $m_v\le M$ pendant
vertices at each vertex $v$ of $C$, for every vector $m$. A dominating set
meets the core in a set $R$, and

$$D=\sum_R x^{|R|+|m|-m(R)}(1+x)^{m(R)},$$

summed over the sets $R$ that leave no core vertex with $m_v=0$ undominated.
Here $m(R)$ is the sum of $m_v$ over $R$, and $|m|$ is the sum over the core.

A polynomial with only real roots satisfies Newton's inequalities. Each
program keeps only the polynomials that satisfy them. A kept polynomial of the
form $x^a(x+2)^b(x^2+3x+1)^c$ has only real roots, so the program checks the
graph for the sunlike shape. It prints every other kept polynomial once, with
one graph that has it. `real_roots.py` and `real_roots_tagged.py` then count
the real roots of each printed polynomial exactly with PARI's `polsturm`, and
compare that count with the degree of the squarefree part.

## Checks

- `brute_check.py`, `brute_check_trees.py`, and `brute_check_core.py` count
  the dominating sets of every graph directly and compare the polynomials
  and the sunlike shape. They pass on every pair $(H,u)$ with $H$ of order at
  most 6, on every graph of order at most 7 with `-g`, on every tree of
  order at most 12, and on every core of at most 5 vertices with the bounds
  in [Reproduce](#reproduce).
- Order 10 is searched twice: as all connected graphs with `-g`, and as
  graphs with a leaf. Both find the same 37 graphs up to isomorphism.
- nauty's `labelg` reduces the graphs with only real roots to isomorphism
  classes. `vcolg` counts sunlike graphs as connected base graphs with each
  vertex coloured by its number of pendants. The two counts agree at every
  order of the table.

## Reproduce

The programs need nauty 2.8.9 (`geng`, `gentreeg`, `labelg`, and `vcolg`), a
C compiler, and Python 3 with `cypari2`.

```sh
gcc -O2 -o leafed leafed.c
gcc -O2 -o trees trees.c
gcc -O2 -o core_leaves core_leaves.c
for m in 2 3 4 5 6; do geng -cq $m | ./leafed -a | python3 brute_check.py; done
for m in 3 5 7; do geng -cq $m | ./leafed -g | python3 brute_check.py; done
for n in $(seq 2 12); do gentreeg -pq $n | ./trees -a | python3 brute_check_trees.py; done
geng -cq 1 | ./core_leaves 4 -a | python3 brute_check_core.py
geng -cq 2 | ./core_leaves 4 -a | python3 brute_check_core.py
geng -cq 3 | ./core_leaves 3 -a | python3 brute_check_core.py
geng -cq 4 | ./core_leaves 2 -a | python3 brute_check_core.py
geng -cq 5 | ./core_leaves 1 -a | python3 brute_check_core.py

geng -cq 10 | ./leafed -g > whole-10.txt
python3 real_roots.py whole-10.txt
geng -cq 10 | ./leafed -d > leafed-H10.txt
python3 real_roots.py --emit real-H10.g6 leafed-H10.txt
labelg -q real-H10.g6 | sort -u | wc -l
gentreeg -pq 24 | ./trees > trees-24.txt
python3 real_roots_tagged.py trees-24.txt
geng -cq 8 | ./core_leaves 4 > core-r8-M4.txt
python3 real_roots_tagged.py core-r8-M4.txt
geng -cq 9 | ./core_leaves 2 > core-r9-M2.txt
python3 real_roots_tagged.py core-r9-M2.txt
python3 isolated_leafless_vertex.py
python3 odd_leaf_counts.py
python3 dominated_leafless_vertex.py
python3 low_degree_leafless_vertex.py
python3 cluster_moment_criterion.py
```

Order 12 runs in two shares, `geng -cq 11 0/2` and `geng -cq 11 1/2`, each
piped into `./leafed -d`. The cores of 9 vertices also run in two shares,
`geng -cq 9 0/2` and `geng -cq 9 1/2`, one to two hours each.

Count the sunlike connected graphs of order 12 with `vcolg`. A base graph on
$r$ vertices with $e$ vertices of colour 1 gives order $2r+e$:

```sh
for r in 4 5 6; do geng -cq $r | vcolg -m2 -e$((12-2*r)) -u; done
```

## Prior work

[prior-work.md](prior-work.md) holds the search made before the work.

- [arXiv:2611.37797v1][galois] (27 November 2026) relates Oboudi's conjecture
  to odd Galois groups. Its Remark 4 reports Galois groups for the 143
  connected graphs of order at most 6.
- the-omega-institute/trureturing realized a cyclic cubic factor on nine
  vertices ([#36468](https://github.com/the-omega-institute/trureturing/pull/36468))
  and an $A_4$ quartic factor on eight vertices
  ([#36482](https://github.com/the-omega-institute/trureturing/pull/36482)).
  Both are irreducible factors. The pull request for the cubic says that the
  Galois group of a whole polynomial remains open.
- lefttosolve2/open-math-agents
  [#148886](https://github.com/lefttosolve2/open-math-agents/pull/148886)
  adds a Lean statement for the paper and no proof.

The original paper of Oboudi was not available to this search, so it may
report its own checks by computer.

## Limits

The result is a computation, and Lean does not check it. The exact count of
real roots relies on PARI. The searches of orders 11 and 12 cover only
graphs with a leaf, and the lemma above shows that no other graph can have
only real roots.

[galois]: https://arxiv.org/abs/2611.37797v1
