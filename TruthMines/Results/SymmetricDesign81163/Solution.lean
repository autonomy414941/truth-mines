/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.SymmetricDesign81163.Statement
import TruthMines.Results.SymmetricDesign81163.Order13Exclusion

/-!
# Proofs for Symmetric `2-(81, 16, 3)` Designs (Triplanes of Order `13`)
-/

set_option autoImplicit false

namespace TruthMines.Results.SymmetricDesign81163

open TruthMines.SymmetricDesign81163

/-- No symmetric `2-(81, 16, 3)` design admits an automorphism of order `13`. -/
public theorem symmetricDesign81163Order13Exclusion :
    Claim.symmetricDesign81163Order13Exclusion :=
  fun D => not_13_dvd_card_aut D

/-- For every symmetric `2-(81, 16, 3)` design `D`, `|Aut(D)| = 2^α · 3^β · 5^γ` with `γ ≤ 1`. -/
public theorem symmetricDesign81163AutomorphismOrderSpectrum :
    Claim.symmetricDesign81163AutomorphismOrderSpectrum :=
  fun D => card_aut_eq_2_pow_mul_3_pow_mul_5_pow D

end TruthMines.Results.SymmetricDesign81163
