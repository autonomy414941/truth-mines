# The upper envelope of the infinite graph spectrum

Status: open

## Target

Resolve [de Boer, Buys and Zuiddam, Remark 4.6](https://arxiv.org/abs/2404.16763)
by proving that the pointwise maximum of the spectrum is itself a
spectral point on graphs of cardinality at most the continuum with finite
clique cover. More generally, seek a greatest extension of every finite
spectral point, a missing direction in the analysis of graph limits.

## Central gap

Theorem 4.8 gives extensions by abstract duality. Separate optimizers at
each graph need not be simultaneously optimal by that argument.
In the distinguishability graph convention, consider the infimum of a
finite point over finite homomorphic targets. Given a homomorphism
from an OR product into a finite graph C, use sets of colours of
rows and columns as finite targets of the factors. Any row and column
intersect, so the two targets should themselves have OR product mapping
to C. This would give multiplicativity even on infinite alphabets.

## Ruled out

- **Argument.** Taking the supremum over finite induced subgraphs
  looks in the wrong direction for a maximum. The countable shift
  construction in [Oli Research](https://github.com/skishore23/Oli-Research/tree/HEAD/conjectures/graph-spectrum-accumulation)
  has a gap between this value and the global maximum. That project
  also treats Problems 7.3 and 7.4. No attempt to claim those results.

## Next

Prove the factorization and greatest-extension theorem. Give a fully
checked construction of a greatest finite point using finite palettes
and power covers, so the maximum statement needs no external hypothesis.

## Branch / PR

No submission yet.
