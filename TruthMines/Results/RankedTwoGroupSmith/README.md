# Exact two-primary Smith profiles under aggregate binary pivots

This package proves one result, Claim.ranked_cayley_laplacian, for actual
weighted Cayley multigraphs of the elementary abelian binary group. It
addresses the full Sylow-2 structure of the critical group highlighted in
Gao–Marx-Kuo–McDonald–Yuen, *Sandpile groups of Cayley graphs of F₂^r*,
[arXiv:1912.06919v3](https://arxiv.org/pdf/1912.06919), §§1.1 and 5.
The result is not a classification of every Cayley graph.

## Statement

Give each direction $v\in G=\mathbf F_2^g$ a nonnegative integer
multiplicity $w(v)$. The actual vertex-indexed Laplacian has

$$L_{xy}=\delta_{xy}\sum_vw(v)-w(x+y).$$

The direction zero cancels out. Choose any ordered linear coordinate
system. At a stage with $G=\mathbf F_2\times W$, let
$q(y)=w(0,y)+w(1,y)$ for $y\ne0$, and $q(0)=0$. The condition
PivotChain means that at this stage, there are nonnegative integer
weights $b,d$ and exponent $a$ with

$$w(v)=2^a b(v),\qquad \sum_y b(1,y)\ \text{odd},\qquad
\operatorname{aggregate}(b)(y)=2d(y).$$

Repeat on $q$, giving the exponents $a_0,\ldots,a_{g-1}$.
All these assertions concern the integer weights **before** passing to
any residue ring. No Smith invariants are assumed.

For every positive precision $N=n+1$, the formal theorem gives

$$\left|\operatorname{coker}(L\bmod 2^N)\right|
 =2^{\,N+\sum_{i=0}^{g-1}2^{g-i-1}\min(N,a_i+i)}.$$

Thus the two-primary elementary divisors, allowing exponent zero for
trivial factors, are the exponents $a_i+i$ with multiplicities
$2^{g-i-1}$; the free part contributes one power $2^N$. Indeed,
successive differences of the logarithms of these orders give the
numbers of exponents at least each precision, together with the free
contribution. This is the usual integer Smith-normal-form interpretation
of the verified finite reductions.

The criterion is not limited to mutually distinct input valuations.
For example the ordinary equal-weight square may be represented by
directions $(0,1)$ and $(1,1)$, each with weight one, and exponent
sequence $0,1$. Its quotient has one direction of weight two.
More generally, a nonzero quotient weight divisible by $2^{a+1}$
may be split into $2^a$ and the remaining weight on its two preimages.
Both have valuation $a$; choosing an odd number of such splits and
putting all other weights in the first-coordinate-zero lift gives the
required parity. This constructs admissible tied-weight families in
unbounded dimension, not obtainable by merely permuting directions of
a list with pairwise distinct nonzero valuations. Not every pattern of
ties satisfies the criterion.

## Exact algebraic mechanism

Over $R=(\mathbf Z/2^N)[W]$, splitting a binary coordinate gives a
ring with basis $1,x$, $x=[1]-1$ and $x^2=-2x$. The normalized
Laplacian is $U+xV$. Its actual coefficient action is the block
matrix

$$B=\begin{pmatrix}U&0\\V&U-2V\end{pmatrix}.$$

The odd first-coordinate sum implies that $V$ is a unit by reduction
of the coefficient augmentation modulo two; the kernel of that
reduction is nilpotent. The aggregate condition gives $U=2U_1$
with $U_1$ itself a quotient Laplacian, of augmentation zero.
Consequently $1-V^{-1}U_1$ is a unit too. Reversing block rows and
using unit block triangular multipliers makes $B$ equivalent to a
block diagonal with entries $1$ and $2U$, leaving any common
external scalar unchanged. In particular this is not a cancellation
of the nonunit $2$ in the finite residue ring. It follows that

$$K_G(2^kL(w))=2^{|W|\min(N,k+a)}K_W(2^{k+1}L(q)),$$

where $K$ denotes the size of the additive kernel in coefficient
coordinates. That map is proved to intertwine the genuine vertex
Laplacian. For a finite endomorphism, kernel and cokernel have equal
cardinalities. Starting with the trivial group, the recursion gives
the displayed profile for every precision.

## Relation to prior work

* Gao et al., Theorems 1.1–1.3, establish the generic number of cyclic
  factors, a lower bound in the nongeneric situation and an upper
  bound on the largest cyclic factor. Proposition 1.11 gives the
  group-ring presentation. The aggregate pivot above uses the
  group-ring structure to recover every exponent on a specified
  family, including distinct-weight and colliding-weight examples.
  The general Sylow-2 classification considered in their §5 remains
  outside this theorem.
* Luengo, [The Dancing Sand Theorem](https://hexagonmath.org/pdf/2610.00205v2),
  §§1.2–1.3, gives the complete profiles of the ordinary and folded
  hypercubes by the tilting-module decomposition. The present theorem
  is a different weighted-graph criterion, not a claim about improving
  or reproving that (stronger in the ordinary-cube direction) result.
* Betzer, [Sandpile groups of Cayley graphs over F₂^r: Sylow-2
  structure, isospectral counterexamples, and Boolean incidence
  algebra](https://doi.org/10.5281/zenodo.22065778), 2026, is important
  prior work. The accessible abstract describes weighted-square
  formulas and the parity of the number of cyclic factors; Luengo
  credits Theorem 11.4 for an ordinary-cube cyclic factor. Direct
  full-text retrieval was unsuccessful in the prior-art checks.
  Exact overlap beyond the checked scope therefore remains
  unaudited; no priority claim is made over that work.

Independent finite sanity checks for all weights in $\{0,1,2,3\}$
on nonzero directions, at dimensions 1, 2, 3 with the fixed coordinate
flag, found 285 admissible weightings (246 tied minima). At precisions
1–5 all 1425 direct vertex-matrix elimination checks agreed with the
formula. These checks do not substitute for the general proof.
