module

public import TruthMines.Results.HadamardMaximalDeterminant.Statement
public import TruthMines.Results.HadamardMaximalDeterminant.MultiplierOrbits
public import TruthMines.Results.HadamardMaximalDeterminant.PafObstructions
public import TruthMines.Results.HadamardMaximalDeterminant.WitnessOrder123
public import TruthMines.Results.HadamardMaximalDeterminant.WitnessOrder135
public import TruthMines.Results.HadamardMaximalDeterminant.WitnessOrder139
public import TruthMines.Results.HadamardMaximalDeterminant.WitnessOrder143

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace TruthMines.Results.HadamardMaximalDeterminant

theorem ehlichAdmissibleBicirculant_123_summary_aux :
    Claim.ehlichAdmissibleBicirculant_123_summary :=
  ⟨hadamardMaxDetLowerBound_123,
   ⟨signVecOfBools 61 aBools123,
    signVecOfBools 61 bBools123,
    signVecOfBools_isSign 61 aBools123,
    signVecOfBools_isSign 61 bBools123,
    ehlichAdmissible_123⟩,
   ehlichRatioLowerBound_123⟩

theorem borderedBicirculant_143_summary_aux :
    Claim.borderedBicirculant_143_summary :=
  ⟨hadamardMaxDetLowerBound_143,
   ehlichRatioLowerBound_143,
   strictlyBeatsPriorGeneralBounds_143⟩

theorem ehlichAdmissiblePairLength67_paley_aux :
    Claim.ehlichAdmissiblePairLength67_paley :=
  ⟨signVecOfBools 67 paleyBools67,
   signVecOfBools 67 paleyBools67,
   signVecOfBools_isSign 67 paleyBools67,
   signVecOfBools_isSign 67 paleyBools67,
   ehlichAdmissible_paley67⟩

theorem hadamardMaxDetRecordOrder135_proved_aux :
    Claim.hadamardMaxDetRecordOrder135_proved :=
  ⟨hadamardMaxDetLowerBound_135,
   ehlichRatioLowerBound_135,
   strictlyBeatsPriorGeneralBounds_135⟩

theorem hadamardMaxDetRecordOrder139_proved_aux :
    Claim.hadamardMaxDetRecordOrder139_proved :=
  ⟨hadamardMaxDetLowerBound_139,
   ehlichRatioLowerBound_139,
   strictlyBeatsDjokovicKotsireasBound_139,
   strictlyBeatsPriorGeneralBounds_139⟩

theorem hadamardMaxDetOrder123FourFifthsEhlich_proved_aux :
    Claim.hadamardMaxDetOrder123FourFifthsEhlich_proved := by
  refine ⟨order123.matrix, order123.isSign, ?_⟩
  have h := ehlichRatio_of_check (n := 123) (ratioNum := 4) (ratioDen := 5)
    (bound := order123.determinant) rfl rfl
  exact h.le.trans_eq (congrArg (fun d => 25 * ehlichSquaredDenominator * d ^ 2)
    order123_certified_aux.1.symm)

theorem order123_beats_anottra_aux : Claim.order123_beats_anottra := by
  refine lt_of_lt_of_eq ?_ (congrArg (100 * ·) order123_certified_aux.1.symm)
  decide +kernel

theorem order131_factorization_aux : Claim.order131_factorization := by
  exact order131_certified_aux.1.trans (by rfl)

theorem order135_beats_interval_bound_aux : Claim.order135_beats_interval_bound := by
  refine lt_of_lt_of_eq ?_ (congrArg (2 * ·) order135_certified_aux.1.symm)
  decide +kernel

theorem order139_beats_interval_bound_aux : Claim.order139_beats_interval_bound := by
  refine lt_of_lt_of_eq ?_ (congrArg (4 * ·) order139_certified_aux.1.symm)
  decide +kernel

theorem beat_skew_hadamard_bounds_aux : Claim.beat_skew_hadamard_bounds := by
  refine ⟨lt_of_lt_of_eq ?_ (congrArg (100 * ·) order127_certified_aux.1.symm),
    lt_of_lt_of_eq ?_ (congrArg (100 * ·) order143_certified_aux.1.symm),
    lt_of_lt_of_eq ?_ (congrArg (100 * ·) order159_certified_aux.1.symm)⟩ <;> decide +kernel

end TruthMines.Results.HadamardMaximalDeterminant
