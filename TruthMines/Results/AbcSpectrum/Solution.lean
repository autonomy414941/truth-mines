module

public import TruthMines.Results.AbcSpectrum.Statement
import TruthMines.Results.AbcSpectrum.Uniform
import TruthMines.Results.AbcSpectrum.Height

/-!
# Solutions for Quantitative Counts of Exceptional `abc` Triples
-/

namespace TruthMines.Results.AbcSpectrum

public theorem scale_count : Claim.scale_count :=
  fun ha hd hd' hk => scale_count_proof ha hd hd' hk

public theorem height_count : Claim.height_count :=
  fun hr hc => height_count_proof hr hc

end TruthMines.Results.AbcSpectrum
