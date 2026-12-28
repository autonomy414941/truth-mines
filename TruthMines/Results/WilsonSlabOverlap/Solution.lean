module

public import TruthMines.Results.WilsonSlabOverlap.Statement
import TruthMines.Results.WilsonSlabOverlap.Disorder
import TruthMines.Results.WilsonSlabOverlap.Order

namespace TruthMines.Results.WilsonSlabOverlap

/-- The charged conditional two-spin matrix of an actual Wilson slab
has a short-range regime and a regime of uniform replica order. -/
public theorem replicaOrder : Claim.replicaOrder :=
  ⟨exact_identity, disorder, order⟩

end TruthMines.Results.WilsonSlabOverlap
