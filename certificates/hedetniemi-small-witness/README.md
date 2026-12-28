# Small finite counterexamples to Hedetniemi's conjecture

There are finite simple graphs with the following orders, sizes and chromatic numbers. The product is the categorical product: both coordinates must traverse an edge.

| Product chromatic number | Order of $G$ | Edges of $G$ | Order of $H$ | Edges of $H$ | $\chi(G)=\chi(H)$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 2001 | 7918 | 34 | 159 | 5 |
| 5 | 1176 | 8835 | 30 | 153 | 6 |

Wrochna's counterexample to multiplicativity of $K_5$ has factors of orders 4686 and 30. In the second row the reduction comes from identifying equal evaluation rows for the paired-label tests specified below, which are based on Wrochna’s construction. It removes 3510 vertices from the larger factor at the same product chromatic number and with the same smaller order. The first row treats the lowest possible factor chromatic number in a counterexample. Tardif proved the existence of such pairs and illustrated his proof with eight wide color classes and a tree of depth three. We use five classes, stop each branch at its first singleton, and keep only the distinct evaluations of the resulting functions. The first row gives explicit orders for the five-chromatic case. The numerical improvement over Wrochna applies to the six-chromatic case. The minimum orders remain open. [Wrochna, §5](https://arxiv.org/pdf/2012.13558) · [Tardif, Combinatorica](https://doi.org/10.1007/s00493-023-00047-2) · [El-Zahar and Sauer, Combinatorica](https://doi.org/10.1007/BF02579374)

## The common construction

Let $W(s,t)$ consist of the vectors in $\{0,\ldots,s\}^t$ having exactly one zero and at least one entry equal to 1. Two vectors are adjacent if their entries in every coordinate differ by one or are both equal to $s$. Gujgiczer and Simonyi give these vertex and edge rules immediately before Proposition 1 and state $\chi(W(s,t))=t$ in equation (1). After Definition 1 they give the isomorphism $W(s,t)\cong\Omega_{2s-1}(K_t)$: coordinate vector $v$ maps to the sequence of sets $A_i=\{j:v_j\le i,\ v_j\equiv i\pmod 2\}$ for $0\le i<s$. Hence the sources here are $\Omega_{13}(K_5)$ and $\Omega_7(K_6)$ respectively. Write $z(v)$ for the zero position, indexed from 0. [Gujgiczer and Simonyi, §§1–2](https://arxiv.org/pdf/2102.03120)

Let $R(v)$ be a row of colors in $\{0,\ldots,c-1\}$. Its first $c$ entries are the constants in increasing order. Define two graphs as follows.

* The vertices of $G$ are the distinct rows. Put an edge between $R(u)$ and $R(v)$ for every source edge $uv$.
* The vertices of $H$ are column indices. Distinct indices $i,j$ are adjacent when $R(u)_i\ne R(v)_j$ and $R(u)_j\ne R(v)_i$ for every source edge $uv$.

The constructions below admit a proper $t$-coloring of the rows. In particular the image graph is loopless, and $W(s,t)\to G$ gives $\chi(G)=t$. Evaluation at a column gives a proper $c$-coloring of $G\times H$, since each edge of $G$ has a source edge as a witness. Duplicate rows introduce no extra evaluations.

The constant columns form a $K_c$. Suppose $G\times K_c$ had a $(c-1)$-coloring. For each $g\in G$, select a color used at least twice among $(g,0),\ldots,(g,c-1)$. If adjacent $g,g'$ had the same selected color, we could choose two different indices carrying that color across their fibers, giving a monochromatic product edge. The selections would color $G$ with $c-1$ colors, a contradiction. Thus $\chi(G\times H)=c$.

## Four colors on the product

Take $W(7,5)$. Write $N(S)$ for the union of the open neighborhoods of vertices in $S$, and $[a:S:b]$ for the column equal to $a$ on $S$ and $b$ elsewhere. Let $A=\{v:z(v)\in\{0,1\}\}$. Append the root column $[0:A:1]$. Attach the two blocks $(0,1)$ and $(2,3,4)$ with initial data $(L,a,b,S)=(0,0,1,A)$ and $(0,1,0,V\setminus A)$, respectively. At each attachment the parent column equals $[a:S:b]$.

Let $d,e$ be the two colors outside $\{a,b\}$, in increasing order, and put $B=N(S)$.

* For a singleton block, append $[d:B:a]$, $[b:N(B):d]$, $[e:B:a]$ and $[b:N(B):e]$, in that order.
* Otherwise let $i$ be the first label of the block and let $D$ consist of its remaining labels. Put $P=\{v\in B:v_i\le L+1,\ v_i\equiv L+1\pmod 2\}$ and $Q=B\setminus P$. Append a column equal to $d$ on $P$, $e$ on $Q$, and $a$ elsewhere. For $(J,h,U)=(\{i\},d,P),(D,e,Q)$ in that order, append $[b:N(U):h]$ and recurse on block $J$ with data $(L+2,b,h,N(U))$.

This defines 34 columns including the four anchors. The zero position is constant on the preimages of each of the 2001 rows, as verified by enumerating the 5525 source vertices. It gives a proper 5-coloring because adjacent source vertices have different zero positions.

Here is a direct obstruction to a 4-coloring of $H$. Normalize the constant clique, so each column must be colored by a value in its image. At the root the chosen color selects a block whose parent is colored $a$. At a split that parent is adjacent to the three-valued column: its only shared potential collision is at color $a$, and neighbors of $S$ lie in $B$. The new column must receive $d$ or $e$. If it receives $h$, the corresponding child is adjacent to it and must receive $b$, since every neighbor of $U$ lies in $N(U)$. Thus the condition propagates to a singleton.

For a block at level $L$, each member of $S$ has some block coordinate at most $L$ and congruent to $L$ modulo two. This holds at the root. A step raises the bound by one and reverses parity. Before the two steps the respective bounds are $L$ and $L+1$, with $L+1\le5<7$, so neither step can use the self-adjacency at coordinate 7. The definition of $P$ and $Q$ retains an eligible coordinate in the chosen child, and a further step proves the induction. At a singleton, every vertex of $N(B)$ therefore has its particular coordinate at most $L+2\le 6$ and of a fixed parity. This makes $N(B)$ independent. If the parent is colored $a$, the first and third appended columns must receive $d$ and $e$. Their respective neighbors, the second and fourth columns, must both receive $b$. These two columns are adjacent because their common value $b$ is supported on the independent set $N(B)$. This proves $\chi(H)\ge5$.

## Five colors on the product

Take $W(4,6)$. Append the root value $q_0=\lfloor z(v)/2\rfloor$ to the five anchors. For $q=0,1,2$ set $(x,y)=(v_{2q},v_{2q+1})$ and $r=q+2\pmod3$. Let $B$ mean that $x$ or $y$ equals 1, and $D$ that one belongs to $\{0,2\}$. Append five columns in the order shown.

| | First | Second | Third | Fourth | Fifth |
| --- | --- | --- | --- | --- | --- |
| Condition | $B$ | $B$ | $D$ | $D$ | $D$ |
| True value | 3 | 4 | 4 | 3 | $r$ |
| False value | $q$ | $q$ | 3 | 4 | 4 |

Then append three columns $g_w$, for $w=3,4,r$. Each equals $q$ if $x$ is odd, $q+1\pmod3$ if only $y$ is odd, and $w$ otherwise. These are Wrochna's paired-label tests, with ties settled by the first coordinate. The full compatible-column graph has 153 edges. Eriksson also reported this induced edge count on the original source. [Wrochna, §5](https://arxiv.org/abs/2012.13558) · [Eriksson, Theorem 4](https://airr.science/papers/ARR-2026-15VKK084F08M1VNS/)

The order 1176 also follows by hand. For each pair the row encodes $(B,D,Z)$, where $Z$ records whether the first odd coordinate is the first, the second or absent. The first, third and $g_3$ entries of a block recover the triple, and the triple determines the whole block. In the pair containing zero, either coordinate can be zero. Together the two positions give 5 triples, 3 with $B$ false. In each other pair there are 10 triples, 6 with $B$ false. These counts follow by letting the partner of zero range from 1 to 4 and, in the other pairs, letting each coordinate range independently from 1 to 4. Excluding states with no 1 leaves $3(5\cdot10^2-3\cdot6^2)=1176$ distinct rows.

Color each row by $2q_0+\mathbf1\{g_3=q_0\}$, using the block $q_0$. If the root groups on an edge differ, the colors lie in disjoint pairs. If the groups agree, their coordinate pairs must be $(0,1)$ and $(1,0)$. Exactly one has $g_3=q_0$. This proves the required 6-coloring.

Suppose $H$ had a 5-coloring normalized at the anchors. The root receives a color $q\in\{0,1,2\}$. In block $q$ the first two columns are adjacent to the root, forcing colors 3 and 4. Those columns in turn rule out the false values of the third, fourth and fifth columns, forcing $4,3,r$. Indeed a neighbor of a vertex satisfying $B$ satisfies $D$. Each forced color $w\in\{3,4,r\}$ now rules out the outside color of $g_w$, since a neighbor of a vertex satisfying $D$ has an odd coordinate in the pair. The other values in the corresponding columns are disjoint. The three $g_w$ are pairwise adjacent: a shared inside value requires the same coordinate to be odd at both ends, which the adjacency rule forbids because the only coordinate allowed to stay fixed is 4. They cannot all be colored from $\{q,q+1\pmod3\}$. This proves $\chi(H)\ge6$.

## Reproduction and scope

Run `python3 -E -B -O verify.py` in this directory. The program constructs both graphs from integers, checks both orientations of every product edge and exhausts the possible normalized colorings of each small factor. It finds and checks a $(c+1)$-coloring for each $H$, completing the upper bounds. Both small factors are vertex-critical. For each of the 34 and 30 single-vertex deletions, the verifier finds a $c$-coloring and checks its colors on every surviving edge. Targeted collision-forcing single-color mutations on a small factor and single-evaluation mutations on the product produce a monochromatic edge in the corresponding graph (not arbitrary single-color changes). The source chromatic numbers use the cited wide-coloring theorem.

Explicit colorings of the two small factors are given below. Each digit colors one column in the construction order, beginning with the constant clique.

| $H$ | Coloring |
| --- | --- |
| 34 vertices | `0123021023430312120102021302130214` |
| 30 vertices | `012341003320413443012522331042` |

A separate search of arXiv, DataCite and published sources located Raanes's arbitrarily high factor chromatic numbers at product chromatic number four. His finite extraction in Remark 3.8 uses compactness and gives no orders for the factors. The size comparison here concerns explicit classical finite witnesses. [Raanes, Theorem 3.7 and Remark 3.8](https://arxiv.org/html/2608.07818v1#S3)

Claude Opus 5.5 wrote [independent.py](independent.py) from the construction specification without access to the first implementation. Run `python3 -E -B -O independent.py` to reproduce the independent checks. It builds the small factor on the original source edges in two ways, exhausts small-factor colorings in two search orders and verifies every one-vertex deletion. Both implementations reproduced the table and checked all 2,517,924 and 2,703,510 product edges, respectively. A separate manuscript audit checked the propagation proofs, the product lower bound and the count of 1176 by hand.
