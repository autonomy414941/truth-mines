/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.CalibratedTuranSystems.Statement
import TruthMines.Results.CalibratedTuranSystems.CoveringCodeApplications

set_option autoImplicit false

namespace TruthMines.Results.CalibratedTuranSystems

public theorem calibratedOddShiftTuranImprovement :
    Claim.calibratedOddShiftTuranImprovement :=
  fun _ _ _ hn hρ hr hodd =>
    ⟨turanRatio_lt_gkpw_of_odd hn hρ hr hodd, turanDensity_lt_gkpw_of_odd hρ hr hodd⟩

public theorem calibratedUniversalAsymptoticTuranDominance :
    Claim.calibratedUniversalAsymptoticTuranDominance :=
  ⟨fun _ hρ =>
    ⟨muStar_lt_pikhurko hρ,
     muStar_lt_gkpw hρ,
     fun _ hε => turanRatio_le_muStar hρ hε,
     eventually_turanRatio_lt_gkpw hρ⟩,
   muStar_2_lt, muStar_3_lt, muStar_4_lt, muStar_5_lt, muStar_6_lt⟩

public theorem calibratedGrowingShiftTuranSharpening :
    Claim.calibratedGrowingShiftTuranSharpening :=
  fun _ hε => growing_shift_turan_bound hε

public theorem calibratedCoveringCodeRecords :
    Claim.calibratedCoveringCodeRecords :=
  ⟨fun _ hρ _ hε => ⟨asymmetricCoveringCode_le_muStar hρ hε, insertionCoveringDensity_lt_muStar hρ hε⟩,
   fun _ hε => asymmetricCoveringCode_rho2_le hε,
   fun _ hε => asymmetricCoveringCode_rho3_le hε⟩

end TruthMines.Results.CalibratedTuranSystems
