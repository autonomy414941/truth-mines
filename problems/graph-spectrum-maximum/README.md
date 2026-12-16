# The upper envelope of the infinite graph spectrum

Status: solved

## Target

Resolve [de Boer, Buys and Zuiddam, Remark 4.6](https://arxiv.org/abs/2404.16763)
by proving that the pointwise maximum of the spectrum is itself a
spectral point on graphs of cardinality at most the continuum with finite
clique cover. More generally, seek a greatest extension of every finite
spectral point, a missing direction in the analysis of graph limits.

## Central gap

Solved in Lean. In the distinguishability graph convention, put
f⁺(G) = inf { f(T) | T finite, G → T }. This is a spectral point
whenever f is finite spectral. Every extension of f is bounded above
by f⁺. In fact F ≤ f⁺ exactly when the restriction of F is ≤ f.

For the product inequality, given a homomorphism from an OR product
into a finite graph C, use sets of colours of rows and columns as
finite targets for the factors. Two adjacent rows are completely
joined, and similarly for columns. A finite colouring tag keeps
the relation irreflexive in empty dimensions. Any row and column
intersect, so the two targets have OR product mapping to C.

Apply this extension to the finite maximum, the fractional clique
cover. The result is a simultaneous maximum on the whole class.
It equals the infimum of a/b for finite palettes of a colours giving
every vertex at least b colours with disjoint sets on distinguishable
pairs. The Lean proof also reconstructs finite maximality by counting
uncovered words in product palettes.

## Ruled out


- **Argument.** Taking the supremum over finite induced subgraphs
  looks in the wrong direction for a maximum. The countable shift
  construction in [Oli Research](https://github.com/skishore23/Oli-Research/tree/HEAD/conjectures/graph-spectrum-accumulation)
  has a gap between this value and the global maximum. That project
  also treats Problems 7.3 and 7.4. No attempt to claim those results.

## Next

Separate questions include completeness (Problem 7.2) and left
continuity at noninteger rational circle parameters (Problem 7.1).
The upper formula means that any graph in the closure of the finite
ones has matching suprema over finite subgraphs and infima over finite
targets at every finite spectral point.

## Branch / PR

[Ready PR 574](https://github.com/tomato414941/truth-mines/pull/574),
branch graph-spectrum-maximum. All eight modules passed the local build,
compiled proof audit and submission checks.
