# A square-root logarithmic ceiling for spectral wire bounds

For every $N\ge2$ there is **one** trivalent topology of volume
$O(N\sqrt{\log N})$ on $N$ exterior bits which, over every field,
asymptotically restricts to **every** tensor of that format. Even the
stronger test using all Hadamard metrics and the cost of sending every
bit to a common vertex holds for this topology. Applying it with large
blocks gives a logarithmic-depth modular counting simulation
with a single acyclic diagram and ordinary deterministic lookup gates
apart from independent choices. Exact one-bit computation is a different
question.

The order for the all-Hadamard test is sharp using two recent external
lower-bound results. The order for spectral tests alone is sharp if
the chosen field has no ports. The upper bound needs no hypothesis
about ports. The general existence part of [Tomar's Question 8.1](https://hexagonmath.org/pdf/2612.08893v2)
also has a positive answer. There are bounded-degree expanders with
squared Poincaré constant $O(\log n)$ simultaneously in all Hadamard
spaces.

* [Matrix inequality and graph construction](geometry.md) proves the
  first-moment estimate with leading constant one before reducing degree.
* [Degree and moment dependence](degree.md) gives simple graphs of every
  admissible size and degree, with a matching lower order for every
  moment $p\ge1$.
* [Independent quadrilateral proof](quadrilateral.md) gives the
  sharp bounded-degree squared-distance upper bound without any
  geodesic or averaging assumption on the target.
* [Unit wire proof](first-power.md) gives a second first-power
  construction from the midpoint inequality, with no external
  geometric or spectral input. [Small obstructions](wire_check.py)
  check this version.
* [Finite checks](check.py) test the ingredients at small sizes.
* [Formal scope](../../TruthMines/Results/HadamardCeiling/README.md)
  distinguishes the checked statements from the paper arguments.

## 1. One topology

Use one undirected unit-cost edge per bit and count parallel edges
separately. Include a degree-one vertex at every exterior bit. A trivalent
graph has maximum degree three. Removing the exterior vertices and
leaving their incident legs external gives the usual bit-network
convention, with vertices, wires and volume comparable up to constants.

**Star inequality.** There is a connected trivalent graph $G$ with $N$
distinguished leaves and $O(N\sqrt{\log N})$ edges such that for every
placement $f$ of **all** vertices in **any** Hadamard space,
$$
  \min_{z\in V(G)} \sum_{i=1}^N d(f_i,f_z)
        \le \sum_{uv\in E(G)} d(f_u,f_v).                        \tag{1}
$$
The minimization on the left can use an actual vertex. The graph does
not depend on the placement. The right side uses no multiplicative
slack.

There are two proofs. The [checked construction](first-power.md)
uses a doubled time axis and a pair of branches. Here is the argument
using the other construction.

Take the [terminal graph](geometry.md#2-an-asymmetric-recursion) at
$Q=2$ with $M$ the next power of two at least $N$. Select any $N$ of
its labels. Averaging a hub over the selected labels, and enlarging the
double sum to all $M$, bounds the cheapest star on these $N$ labels by
$$
 \frac{M^2}{N}\cdot\frac{2}{2M}\,D \le 2D,
$$
where $D$ is the sum of edge lengths. Let $\Delta$ be an absolute
integer bounding its degree. Split each vertex of degree $r$ into a
path of $r$ slots, one per incident edge, representing it by the first
slot. In an arbitrary new placement the induced old cost at the
representatives is at most $\Delta$ times the new cost. Indeed each
old edge can follow its two slot paths and its own surviving edge,
and a path edge is used at most $r$ times. Each representative has
a spare incidence.

Take $2\Delta$ copies of this split graph. At each of the $N$ labels
connect the representatives across copies as the leaves of a binary
tree, with a new external leaf on a stalk at the root. No vertex
exceeds degree three. For a uniform copy, first move the $N$ actual
terminals to their representatives there, then use that copy's cheapest
hub. Every connecting edge is used at most once per choice of copy in
the first step. The mean second cost is at most the sum of all split
graph costs, by the number of copies. This proves (1). The number of
vertices and edges has increased by at most an absolute factor plus
$O(N)$. In particular the attachment of a single exterior bit has
capacity exactly one.

Inequality (1) persists on any subset of the leaves after deleting
the other exterior stalks. Extend a given placement by placing a
deleted leaf at its former neighbour. Its edge has zero cost, its
contribution to any star can be dropped, and if chosen as hub it
can be replaced by its neighbour. The same proof removes any further
unlabelled pendant vertices.

## 2. The exact scope of the obstruction

For a field $K$ put the binary equality tensor
$\sum_{i=0}^1 e_i\otimes e_i$ on every edge. Their tensor product,
grouped by vertex, is $W_G$. For a tensor $T$ on the $N$ exterior
bits pad its format by dimension one at all internal vertices. Write
$\preceq$ for local linear restriction on these fixed sites. For every
$T$, there are integers $h_b=o(b)$ such that
$$
             T^{\otimes b}\preceq W_G^{\otimes(b+h_b)}            \tag{2}
$$
for every positive integer $b$. Powers always group corresponding
sites. The factors of dimension one at auxiliary sites are implicit.

**Proof.** Take any point of the asymptotic spectrum over $K$ on the
vertex set, using base-two logarithms for prices. Binary wire prices
give a pseudometric which, after identifying zeros, embeds in a Hadamard
space by [Euc, Theorem 4.3](#sources). The price of $W_G$ is precisely
the right side of (1). For any vertex $z$, $T$ is an ordinary local
restriction of the binary star joining all exterior sites to $z$.
The center supplies its coefficient array. If $z$ itself is exterior,
its local map keeps that output index. Therefore the price of any
nonzero $T$ is bounded by the left side. Apply Strassen's asymptotic
spectral duality over $K$ [Z, Theorem 2.15]. This yields restriction of
the $b$-th power with one extra diagonal tensor across the vertices of
order $2^{o(b)}$ (here order means its common local dimension).
A spanning tree supplied with $h_b$ bits on each edge produces a
diagonal of dimension $2^{h_b}$ by equality tests and discarding
unused edge factors. Take the ceiling of the base-two log of the
required dimension, and truncate locally. This gives (2), with zero
$T$ immediate. The topology is fixed as $b$ grows.

On each exterior vertex the output map in (2) can be absorbed into
the table at the neighbouring vertex. Thus (2) also describes an
exact contraction of one topology with internal word size $b+o(b)$
bits and exterior word size $b$. Over a fixed finite field and for fixed
$N$, the threshold for any fixed relative overhead can be chosen
uniformly over tensors by finiteness. Even a list of $b$ possibly
different tensors from a fixed finite set can be treated: group equal
tensors, take products of (2), and permute the output coordinates. The
sum of the overheads is $o(b)$ since there are only finitely many
groups.

In particular, the following methods cannot yield an
$\Omega(N\log N)$ general full-basis lower bound on a truth tensor by
the direct size-to-volume transfer.

* Excluding every small undirected trivalent topology by finding a
  placement of its vertices where a spectral price, or even the left
  side of (1), exceeds its wire budget. This includes minimization of
  auxiliary locations for a prescribed boundary point [Z, §3.3].
* Requiring that the same topology pass these tests after pinning
  input bits or summing them against local weights. Equation (1) even
  works for an arbitrary resulting tensor on the surviving leaves.
  For a joint tensor of selectors or auxiliary data the bound applies
  to the **total** number of exposed bits.
* Requiring local restriction in the asymptotic preorder, with arbitrary
  local maps on blocks. This includes simultaneously testing different
  fields, matchings or permutations with their own choices of maps.

For the matching assertion the sum of the distances of disjoint pairs
is at most the star cost by triangle. Conversely, if a graph passes the
matching tests for all placements, a uniformly random perfect matching
of an even number of terminals has expected sum
$N^2 V/(2(N-1))$ for terminal pair mean $V$. Use the witness in
[Section 3 of the degree theorem](degree.md#3-a-simultaneous-edge-and-demand-witness)
with $\Delta=3$, adding a path between components if necessary (raising
the degree bound by two). This gives $V\gtrsim\sqrt{\log N}$ while
all original edges have length at most one. For odd $N$ use $N-1$
terminals. Thus even these matching tests need
$\Omega(N\sqrt{\log N})$ edges for the class of all Hadamard spaces.
For a field without ports, [HC, Theorem 6.1] gives a product-closed
subclass of its spectral spaces still without ports, as used in
[MM, Lemma 4.1]. The same witness argument applies in this subclass.
All the matchings are Boolean tensors, so this also proves the
conditional optimality of (2) for a universal topology. It does not
give that lower bound for a particular Boolean computation by itself.

A proof that uses actual one-bit tables, the cost or signs of the local
maps, uniform algorithms, or different copies with enforced local
consistency may escape. The order of the limits in (2) matters. In
particular, a network with $b$-bit wires can have individual vertex
tables with exponentially many entries in $b$.

## 3. Acyclic word circuits with modular output

Here is an algebraic consequence of (2) that keeps acyclicity, fixed
copying and normalization. Fix a prime $p$ and a map
$F:\{0,1\}^l\to\{0,1\}^r$, $N=l+r$, $l,r\ge1$. A wire is a word
of at most $b$ bits. Each ordinary gate computes a deterministic
function of at most two such words, with **unrestricted** lookup table.
A choice source ranges independently over a prescribed finite set of
word values of cardinality $1\bmod p$, once per possible value.
Copying has its usual deterministic meaning. For fixed inputs, count
the choice tuples leading to each output tuple and reduce the counts
modulo $p$. Every local rule has total outgoing weight one over
$\mathbb F_p$, including the choice sources. For $p=2$ these are just
odd-size sets of guesses. There is no conditioning on success.

**Word theorem.** For every sufficiently large $b$ there is a fan-in
and fan-out at most two acyclic word circuit with
$O(N\sqrt{\log N})$ gates including sources and copies, of depth
$O(\log N)$, whose output counts are one on $F$ evaluated in parallel
on the $b$ columns of its input words and zero elsewhere, modulo $p$.
The constants in the size and depth are absolute. How large $b$ has
to be can depend on $F,p,N$.

Apply (2) over $\mathbb F_p$ to the indicator tensor of the graph of the function,
the array $J(x,z)=[z=F(x)]$ with $l+r$ separate legs.
Split the $b$ columns into four groups of sizes $t$ differing by at most
one. The following construction runs for each group. For all
sufficiently large $b$ the wires in the contraction of $J^{\otimes t}$
have width at most $w=t+h_t$ with $2w\le b$ and $2^w+p\le 2^b$.

* Guess each internal edge symbol and each exterior output word of
  this group once. Pad its set of choices with at most $p-1$ distinct
  invalid symbols to get cardinality one modulo $p$. A deterministic
  validity check rejects invalid symbols. Feed both ends of an
  internal edge the same guess. The exterior input words are supplied
  by restriction of the actual inputs.
* Evaluate each local table on its at most three symbols, with values
  in $\{0,\ldots,p-1\}$. Pack two valid symbols by concatenation in
  a single $b$-bit word, using any fixed default on invalid symbols.
  A lookup on this packed word and the third symbol suffices. If
  the table value is $a$, test a fresh independent choice from
  $\{0,\ldots,p\}$ for being less than $a$. Exactly $a$ choices pass.
  For $p=2$ the table value itself can serve as the success bit.
* Conjoin these checks and all validity tests by a balanced binary tree.
  Output the guessed words on success and the all-zero tuple otherwise.

For each valid output $z$, the successful count modulo $p$ is exactly
the contraction at $(x,z)$, since the independent local counts multiply
and the hidden assignments sum. Its total over $z$ is one. All choice
tuples also have total one, so rejected tuples contribute zero modulo
$p$ to the default output. Thus no success wire needs to be exposed.
Independent groups multiply the four correct count tables and their
outputs concatenate deterministically. All occurrences of a word can
be supplied via binary copy trees. In particular the joint success
bit fans out to $r$ coordinates in logarithmic depth, and the final
concatenation has bounded fan-in and constant depth. This proves the
word theorem. If source gates need a formal incoming argument, a
copy of any input may be supplied and ignored.

Consequently any lower score $L(F)$ satisfying
$$
 b L(F)\le C\big(Nb+\textstyle\sum_g b\big)
$$
for every such word circuit realizing the parallel map modulo a fixed
prime, even just for all sufficiently large $b$, obeys
$L(F)=O(N\sqrt{\log N})$. A sum of costs bounded by a constant times
the incident word widths gives the same conclusion. This is a concrete
limit on using bit capacity, unrestricted grouping and conservation
of total weight in place of deterministic gate semantics. The
obstruction does **not** allow removal of the choices or evaluation
of the arbitrary tables at unit bit cost.

## 4. Additional comparisons

For a simple regular graph on $n$ sites, the ratio of total ordered
all-pairs binary wire price to supply edge price is
$(2n/d)$ times the ratio of mean first powers. Thus for each admissible
$d$ the graph in the [degree theorem](degree.md) supplies the full
ordered all-pairs tensor asymptotically with total edge bits per copy
$O(n^2\sqrt{\log n/\log d})$. To make the rounding explicit, take
$\lceil C(n/d)\sqrt{\log n/\log d}\rceil$ bits per undirected edge
and use the proof of (2). For any graph and any field without ports,
the simultaneous edge and demand witness gives the reverse order
even for unequal edge budgets with that support. For bounded
$\log n/\log d$ the sum of the one-vertex cut tests suffices.
These are local tensor restrictions, with no causality or linear
network-coding requirement on the maps. They do not give an
unrestricted coding protocol or refute a lower bound on a particular
network instance.

A simpler $O(N\log N)$ upper bound for the direct spectral relaxation
uses a butterfly and ordinary routing. This earlier construction gives
more control of the local tables than (2). A scalar expander already gives
a linear bound if the distance tests are restricted to $L_1$ metrics.
The present improvement uses all Hadamard spaces, including those
outside $L_1$. The order $N\sqrt{\log N}$ also explains why the
direct tests alone cannot reach the next full-basis target of
$N\log N$. It leaves open strengthening the **exact**, single-copy
network lower bound in [Z, Problem 8.7].

## 5. Relation to the usual barriers

This is an unconditional obstruction for a specified relaxation of
a lower-bound proof. It applies to every truth tensor, including
nonuniform and random ones. Thus there is no useful property above
this threshold from the relaxation, regardless of constructivity
or largeness. It does not require a pseudorandomness assumption.
An oracle truth table of the same exposed format is equally subject
to the comparison. An oracle query gate with its own cost and
consistency constraints is outside the model. Extension to all
fields concerns tensor coefficients and cannot by itself supply an
algebrizing class separation. No separation of complexity classes,
new bit-circuit upper bound, or truth-table algorithm follows here.

## Sources

* **Z.** [Huanyi Zhou, *Asymptotic Spectral Geometry and the Complexity
  of Tensors*, v3](https://arxiv.org/abs/2611.38525v3). Definitions
  2.11 and 7.13, Theorems 2.15, 3.15 and 3.19, Lemma 7.15 and
  Problem 8.7.
* **Euc, MM and HC.** In the [November 24 collection](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints),
  *Euclidean geometry in the asymptotic spectrum of tensors*, Theorem
  4.3 and §11.1, *The matrix multiplication exponent is nine fourths*,
  Lemma 4.1 and *Circuit lower bounds for Hamiltonian cycle and the
  permanent*, Corollary 5.2, Theorem 6.1 and Lemma 7.3.
* [Haoyu Wang and Pei Wu, *The Nonexistence of Hadamard Expanders*,
  v1](https://hexagonmath.org/pdf/2612.02768v1), Theorem 1.1.
  [Tejasvi Singh Tomar, *Nearly optimal Hadamard Poincaré inequalities
  for explicit bounded-degree expanders*, v2](https://hexagonmath.org/pdf/2612.08893v2),
  Theorem A gives $O(\log n\log\log n)$ for a particular symmetric
  group family. See also [Tomar, vector buildings, v6](https://hexagonmath.org/pdf/2612.00227v6),
  Theorem D and §6.3.
* [Mendel and Naor, *Nonlinear spectral calculus and super-expanders*](https://arxiv.org/abs/1207.4705)
  and [*Expanders with respect to Hadamard spaces and random graphs*](https://arxiv.org/abs/1306.5434)
  for nonlinear gaps and graph products. [ADTT](https://arxiv.org/abs/2410.04394)
  and [graph-independent extrapolation](https://hexagonmath.org/pdf/2612.09531v1)
  for general comparisons of moments. The first-moment matrix argument
  here needs a coefficient tending to one.
* [Middle cell notes, §4.4](https://github.com/xennygrimmato/math/blob/13bd8bb/research/ports/middle/notes.md)
  for a related Fourier computation for nonzero rank-one steps. For
  a different network-coding question see [Cao](https://arxiv.org/abs/2612.43920v1).

External results are used as stated in these sources. No independent
verification of their full proofs or formal repositories is claimed.
