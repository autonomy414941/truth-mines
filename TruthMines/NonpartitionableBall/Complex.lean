module

public import TruthMines.Core.Combinatorics.SimplicialComplex
public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Finite pure complexes and partitions by intervals

Re-exports the shared augmented simplicial complex, Frohmader
constructibility, and interval partitionability definitions from
`TruthMines.Core.Combinatorics.SimplicialComplex` inside
`TruthMines.NonpartitionableBall`.
-/

@[expose] public section

namespace TruthMines.NonpartitionableBall

export TruthMines.Core.Combinatorics
  (Complex Facet Constructible Partitionable BoundaryIncidence)

namespace Constructible

export TruthMines.Core.Combinatorics.Constructible (simplex glue)

end Constructible

end TruthMines.NonpartitionableBall
