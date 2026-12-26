module

public import TruthMines.Results.Quantization.Statement
import TruthMines.Results.Quantization.Tarpey

/-!
# Solutions for Tarpey's Gaussian simplex conjecture
-/

namespace TruthMines.Results.Quantization

public theorem distortion_bound.{u, v} : Claim.distortion_bound.{u, v} :=
  fun {_ _ _ _ _ _ _ _ _} c => by
    classical
    exact distortion_bound_proof c

public theorem tarpey.{u, v} : Claim.tarpey.{u, v} :=
  fun {_ _ _ _ _ _ _ _ _} hd => by
    classical
    exact tarpey_proof hd

end TruthMines.Results.Quantization
