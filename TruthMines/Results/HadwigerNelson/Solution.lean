module

public import TruthMines.Results.HadwigerNelson.Statement
import TruthMines.Results.HadwigerNelson.WaveBound

/-!
# Solution: Six-Colouring Unit-Distance Graphs of at Most 348,200 Edges
-/

namespace TruthMines.Results.HadwigerNelson

public theorem six_colours_of_card_le : Claim.six_colours_of_card_le :=
  fun hE hsize => six_colours_of_card_le_aux hE hsize

end TruthMines.Results.HadwigerNelson
