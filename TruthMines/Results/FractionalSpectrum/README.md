# Fractionally equivalent graphs with different spectral values

**[Fritz, Problem 6.8](https://arxiv.org/pdf/1901.01090#page=23) has a negative answer.**
The theorem `fritz` in [Solution.lean](Solution.lean) (specified as `Claim.fritz` in [Statement.lean](Statement.lean)) gives finite
graphs $G,H$ and a semiring-homomorphic graph invariant $f$ with

$$
G\circ K_2 \longrightarrow H\circ K_2,\qquad
H\circ K_2 \longrightarrow G\circ K_2,\qquad f(G)>f(H).
$$

Edges denote distinguishability. Arrows are graph homomorphisms and
$\circ$ is the lexicographic product. Fritz asks whether a homomorphism between
blow-ups of the same positive order forces $f(G)\le f(H)$. The proof
uses order two. The [spectral point](../../Core/Combinatorics/GraphSpectrum/Definitions.lean) takes
nonnegative real values on finite graphs, respects homomorphisms, takes
$K_n$ to $n$, adds on joins and multiplies on OR products.

Fritz's Lemma 6.7 proves fractional monotonicity for the invariants
from his Theorem 4.15. [The earlier separation](../LexicographicSpectrum/README.md)
disproves lexicographic multiplicativity (Problem 6.10). A loss under a
clique blow-up alone gives no pair of graphs ordered after a blow-up
and strictly misordered before it. This proof supplies such a pair.
[Kripner et al., §1.3](https://hexagonmath.org/pdf/2610.00268v1)
distinguish their Shannon capacity identity from an identity for all
spectral points.

## Two labelings of a pentagon

Let $D$ have sites in $\mathbb Z/5$, with differences $\pm2$ adjacent.
Write $F$ for the matrix of the **other** cycle, differences $\pm1$.
At every site of $D$, put a clique of size $d$ for $H$. For $G$, put
the disjointness graph on ordered pairs of distinct tokens from
$N=2d$ tokens. Both orders are present as nonadjacent twins of each
vertex of the Kneser graph $KG(2d,2)$.

The two tags of a doubled input vertex select its two tokens.
An arbitrary bijection from the tokens to the doubled clique gives
the forward map in [Graphs.lean](Graphs.lean). A fixed partition of
the tokens into pairs gives a map $H\to G$, hence the reverse map
on doubled graphs. The point $f$ is obtained by separation and can
depend on $d$. No small alphabet is claimed.

## A uniform obstruction in powers

Write $aG^n$ for the join of $a$ copies of the OR power.
For $d$ sufficiently large, [Barrier.lean](Barrier.lean) gives a
constant $0<r<1$ such that

$$
0<a\le b,\quad aG^n\longrightarrow bH^n
\quad\Longrightarrow\quad a^2\le 4b^2r^n.
$$

Put $\beta=(\sqrt{5}-1)/2$, $R(z)=1+2z$, $w=2(N-1)$ and $L=wR(\beta)$.
For a proposed conversion write $V=a(5dw)^n$ for its domain size.
On $H$ take the matrix $K_z=I+(z/d)F\otimes J_d$, where $J_d$ is
all ones. Pull back $K_\beta^{\otimes n}$ along the conversion,
with entries zero across distinct output copies, to obtain $C$.
The [constant component](Pullback.lean) gives $\sum C\ge(a/b)VL^n$.

On its support, $C$ has entries $(\beta/d)^\ell$, where $\ell$ counts
different output sites. Let $k$ count different input sites.
The proof bounds three entrywise reweightings, with $1\le u\le2\beta$.

| Multiplier on $C$ | Bound on the sum |
| --- | --- |
| $u^k$ | $V[wR(\beta u)]^n$ |
| $u^{-\ell}$ | $V[wR(\beta/u)]^n$ |
| $(d/\beta)^{\ell-k}$ | $(1+b/a)V[0.99L]^n$ |

* [InputBound.lean](InputBound.lean) uses a signed pentagon matrix
  with diagonal one, value $u$ on $F$ and operator norm at most
  $R(\beta u)$. To handle equal site words it uses a partition into
  $w$ cliques from a [round-robin schedule](Rounds.lean). The
  matrix comparisons tensorize via the shared [PSD product bounds](../../Core/LinearAlgebra/Matrix/PSDProducts.lean); the [pentagon kernels](../../Core/Combinatorics/PentagonKernel.lean) use Mathlib’s actual five-cycle and its adjacency matrix.
* [Boxes.lean](Boxes.lean) compares $K_z/R(z)$ in positive semidefinite
  order to its value at $1/2$. At that endpoint a row of $K_{1/2}$
  averages the indicators of independent pairs. Preimages of products
  of such pairs have size at most $(2w)^n$.
* [TokenBound.lean](TokenBound.lean) gives the strict saving. It needs
  both the token argument below and the cost of the exceptions.

## Why replacing the output distance saves exponentially

Fix the output, including its copy, and the input site word. The
projected family of input pairs at any coordinate is intersecting.
If its size exceeds eight, [Stars.lean](Stars.lean) proves that a
single token belongs to **every** pair meeting the whole family.
Orient the pairs toward this token. For two inputs on the support of
$C$ with equal sites in a coordinate, their two families there are
cross-intersecting, so large families have the same marked token.

In the third sum the entry becomes $(\beta/d)^k$. To cover small
families, assign a factor 100 to the word weight $h$ at each such
coordinate. For $d\ge100$, $8\cdot100^{2(q+1)}\le w$ and $1.01^q\ge5$,
[Exceptions.lean](Exceptions.lean) counts the fibers to get

$$
\sum h^{2(q+1)}\le(b/a)V5^n,\qquad
\sum h^2\le(1+b/a)V\cdot1.01^n .
$$

One can take $q=400$. On all ordered token pairs, including loops,
write $E_{ij}(p,t)=1_{p_i=t_j}$ and $S$ for reversal. At an equal
site use $M=E_{11}+0.01\sum_{i,j}E_{ij}$. A shared token suffices
when a factor 100 is available. The [matrix estimate](PairMatrix.lean)
is

$$
M+(2\beta/d)J \preceq \lambda(I+\tfrac23 S),\qquad \lambda=2.15N.
$$

It splits off the constant and centered one-token components, then
uses positivity of the tensor product of two centered kernels.
Since $-2I\preceq F\preceq2I$, the [full comparison](Marked.lean) is

$
-A\preceq I\otimes M+(\beta/d)F\otimes J \preceq A,
\qquad A= I\otimes \lambda(I+\tfrac23 S).
$

In the tensor power of $A$, fixing a row
leaves [at most two orderings](Sparse.lean) per position. The
quadratic form is at most $(2\lambda)^n\sum h^2$, and
$2\lambda\cdot1.01\le0.99L$.

## From the estimates to separation

Choose $u^m=d/\beta$ with $m$ large. The multipliers with exponents
$m,m,1$ cancel exactly. The first two rates have product at most
$L^2(1+(u-1)^2)$. [Parameters.lean](Parameters.lean) bounds the
accumulated second-order loss by $200/199$, which leaves a strict
saving. [Balance.lean](Balance.lean) bounds the geometric mean of
the normalized entries by their sum. Comparing with the lower bound
gives $a/b\le r^n(3+b/a)$.

Finally, choose $c$ with $r(1+1/c)^4<1$. The obstruction rules out
maps $(c^2)^nG^n\to B((c+1)^2)^nH^n$ for all $n$ at any fixed $B$.
[Amplification](../../Core/Combinatorics/GraphSpectrum/Catalyst.lean) and
[separation](../../Core/Combinatorics/GraphSpectrum/FiniteOrder.lean) then give a
point with $(c+1)f(H)\le cf(G)$. Since $f(H)\ge1$, this is strict
on the original pair.
