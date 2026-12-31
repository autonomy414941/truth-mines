# A greatest point of the infinite graph spectrum

[De Boer, Buys and Zuiddam, Remark 4.6](https://arxiv.org/abs/2404.16763)
identify the maximum spectral evaluation of an infinite graph with its
asymptotic clique covering number. They leave open whether the resulting
function is itself a spectral point. **It is.** A single spectral point
attains every one of these maxima simultaneously.

In fact every finite spectral point has a greatest extension. The formula
uses finite targets, and works even for spectral points for which no
optimisation model is given.

## Model and statement

The reusable model, finite palettes, extension, and maximum proofs live in
[Core.Combinatorics.GraphSpectrum](../../Core/Combinatorics/GraphSpectrum/README.md).
The result's Statement and Solution retain both headline claims.

Work in the authors' class of graphs on at most continuum many vertices
with finite clique cover. Write $G\le H$ for a homomorphism of their
complements. The Lean structure `Graph` stores the complement, so edges
are distinguishable pairs. In this convention the two operations are
join and OR product. The graph `clique n` stands for the channel with
$n$ perfectly distinguishable symbols. The predicate `Spectral` requires
nonnegative real values, normalisation on these channels, monotonicity,
additivity and multiplicativity. Values outside the specified class of
graphs are immaterial.

For a finite spectral point $f$ put

$$
f^+(G) = \inf\{f(T) : T\text{ finite},\ G\le T\}.
$$

- `greatest_extension` in [Solution.lean](Solution.lean) (specified as
  `Claim.greatest_extension` in [Statement.lean](Statement.lean), using
  [Extension.lean](../../Core/Combinatorics/GraphSpectrum/Extension.lean)) proves that $f^+$ is spectral and
  equals $f$ on finite graphs. For every infinite spectral point $F$,
  the inequality $F\le f^+$ holds exactly when its restriction to finite
  graphs is at most $f$.
- `spectrum_maximum` in [Solution.lean](Solution.lean) (specified as
  `Claim.spectrum_maximum` in [Statement.lean](Statement.lean), using
  [Maximum.lean](../../Core/Combinatorics/GraphSpectrum/Maximum.lean)) applies this to the finite fractional
  clique cover and proves that the resulting point is greatest. It also
  identifies its value with the infimum of $a/b$ for finite palettes of
  $a$ colours assigning at least $b>0$ colours to every vertex, with
  disjoint sets on distinguishable pairs.

## Why the product works

Consider any comparison from the product of two possibly infinite
graphs to a finite target $C$. Regard the map as a rectangular array of
entries in $C$. Replace each row by the set of its entries, and each
column likewise. Adjacent rows in the distinguishability graph give
sets completely joined in $C$, and the same holds for columns. These
sets give finite targets $A,B$ of the two operands. A finite colouring
tag on each set keeps the targets loopless even in empty dimensions.

Every row set meets every column set. Choose any entry in each
intersection. This defines a comparison from the product of $A$ and
$B$ to $C$, since an edge in either factor forces the chosen entries
to be adjacent. Hence $f(C)\ge f(A)f(B)\ge f^+(G)f^+(H)$. Taking
the infimum proves the harder direction of multiplicativity. Products
of separate maps give the other direction. The analogous argument for
joins uses the two induced images. See [Factor.lean](../../Core/Combinatorics/GraphSpectrum/Factor.lean).

To make the maximum theorem unconditional the development reproves
the finite maximum. First take the infimum of palette costs. For
multiplicativity, union the assigned colours along each row and choose
a row using the fewest colours. To bound any other spectral point,
take product palettes at block length $n$. A list of
$\lceil(a/b)^n\rceil$ random colours misses a given word with
probability at most one half. Repeating $n|V|+1$ times and counting
bad lists gives an ordinary colouring. The linear overhead disappears
by Bernoulli's inequality. Finally every palette on an infinite graph
factors through a finite graph of subsets of its colours.

## Relation to previous work

The finite maximum is classical and is Theorem 2.1 of the cited paper.
Its Theorem 4.8 gives existence of extensions by duality.
[Fritz](https://arxiv.org/abs/1901.01090) treats the graph semiring,
including infinite graphs, and constructs finite invariants from
linear-like families. The [Oli Research density argument](https://github.com/skishore23/Oli-Research/blob/HEAD/conjectures/graph-spectrum-accumulation/DENSITY.md)
uses the least extension by finite induced subgraphs and chooses a
maximiser for a particular infinite graph. The finite-target formula
here gives the opposite extremum for every finite point and a common
maximiser for all graphs. Completeness of the graph space and left
continuity at nonintegral rational circle parameters remain separate
questions.
