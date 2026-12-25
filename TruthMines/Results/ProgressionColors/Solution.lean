module

public import TruthMines.Results.ProgressionColors.Statement
import TruthMines.Results.ProgressionColors.Upper
import TruthMines.Results.ProgressionColors.ChordUpper

namespace TruthMines.Results.ProgressionColors

public theorem upper : Claim.upper := upper_aux

public theorem chord_upper : Claim.chord_upper := Chord.upper_aux

end TruthMines.Results.ProgressionColors
