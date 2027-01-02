module

public import TruthMines.Analysis.OperatorInterpolation.Statement
import TruthMines.Analysis.OperatorInterpolation.Proof.RieszThorin
import TruthMines.Analysis.OperatorInterpolation.Proof.Marcinkiewicz

/-!
# Proofs of the Riesz–Thorin and Marcinkiewicz Interpolation Theorems
-/

set_option autoImplicit false

namespace TruthMines.Analysis.OperatorInterpolation

public theorem riesz_thorin_interpolation.{u, v} :
    Claim.riesz_thorin_interpolation.{u, v} :=
  Proof.riesz_thorin_interpolation_proof

public theorem marcinkiewicz_interpolation.{u, v, w₁, w₂} :
    Claim.marcinkiewicz_interpolation.{u, v, w₁, w₂} :=
  Proof.marcinkiewicz_interpolation_proof

end TruthMines.Analysis.OperatorInterpolation
