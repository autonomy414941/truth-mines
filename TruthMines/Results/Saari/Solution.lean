module

public import TruthMines.Results.Saari.Statement
import TruthMines.Results.Saari.Rotation

namespace TruthMines.Results.Saari

public theorem saari_planar_rank_two.{u} : Claim.saari_planar_rank_two.{u} :=
  fun h hI hrank => saari_planar_rank_two_proof h hI hrank

end TruthMines.Results.Saari
