module

public import TruthMines.Results.PlanarHappyEndingProblem.Statement
import TruthMines.Results.PlanarHappyEndingProblem.OverlappingShiftResidualBounds
import TruthMines.Results.PlanarHappyEndingProblem.HereditaryNonagonBound
import TruthMines.Results.PlanarHappyEndingProblem.HereditaryDecagonBound
import TruthMines.Results.PlanarHappyEndingProblem.ShiftedLWalkCompression
import TruthMines.Results.PlanarHappyEndingProblem.HendecagonES11UpperBound

/-!
# Proofs for Explicit and General Planar Erdős–Szekeres Upper Bounds (`ES(n)`)
-/

namespace TruthMines.Results.PlanarHappyEndingProblem

public theorem nonagonErdosSzekeresUpperBound1278_proved : Claim.nonagonErdosSzekeresUpperBound1278_proved :=
  erdos_szekeres_9_le_1278

public theorem decagonErdosSzekeresUpperBound5144_proved : Claim.decagonErdosSzekeresUpperBound5144_proved :=
  erdos_szekeres_10_le_5144

public theorem hendecagonErdosSzekeresUpperBound19992_proved : Claim.hendecagonErdosSzekeresUpperBound19992_proved :=
  erdos_szekeres_11_le_19992

public theorem nonagonErdosSzekeresUpperBound1384_proved : Claim.nonagonErdosSzekeresUpperBound1384_proved :=
  erdos_szekeres_9_le_1384

public theorem decagonErdosSzekeresUpperBound5325_proved : Claim.decagonErdosSzekeresUpperBound5325_proved :=
  erdos_szekeres_10_le_5325

public theorem hendecagonErdosSzekeresUpperBound20409_proved : Claim.hendecagonErdosSzekeresUpperBound20409_proved :=
  erdos_szekeres_11_le_20409

public theorem dodecagonErdosSzekeresUpperBound78561_proved : Claim.dodecagonErdosSzekeresUpperBound78561_proved :=
  erdos_szekeres_12_le_78561

public theorem tridecagonErdosSzekeresUpperBound303296_proved : Claim.tridecagonErdosSzekeresUpperBound303296_proved :=
  erdos_szekeres_13_le_303296

/-- **Sharpened Explicit 14-Gon Upper Bound (`ES(14) ≤ 1172186`)**:
every general-position set of `1172186` points in `ℝ²` contains `14` points in convex position
(improving Nassajian Mojarrad & Vlachos 2016's `1184120` by `11934` points and `1174542` by `2356`
points). -/
public theorem erdos_szekeres_14_le_1172186 : Claim.erdos_szekeres_14_le_1172186 :=
  by
  have h := erdos_szekeres_lwalk_overlapping_upper_bound (n := 14) (by decide)
  have hVal : (2 * 14 - 5).choose (14 - 2) - (2 * 14 - 8).choose (14 - 3) + 2 -
      ((14 - 2) * (2 * 14 - 10).choose (14 - 2) + (14 - 6).choose 2 - 1) / (14 - 6).choose 2 -
      ((2 * 14 - 10).choose (14 - 3) + (14 - 7)) / (14 - 6) = 1172186 := by decide
  rwa [hVal] at h

public theorem tetradecagonErdosSzekeresUpperBound1172186_proved : Claim.tetradecagonErdosSzekeresUpperBound1172186_proved :=
  erdos_szekeres_14_le_1172186

public theorem tetradecagonErdosSzekeresUpperBound1174542_proved : Claim.tetradecagonErdosSzekeresUpperBound1174542_proved :=
  erdos_szekeres_14_le_1174542

public theorem pentadecagonErdosSzekeresUpperBound4511665_proved : Claim.pentadecagonErdosSzekeresUpperBound4511665_proved :=
  erdos_szekeres_15_le_4511665

public theorem hexadecagonErdosSzekeresUpperBound17412932_proved : Claim.hexadecagonErdosSzekeresUpperBound17412932_proved :=
  erdos_szekeres_16_le_17412932

public theorem shiftedLWalkGeneralErdosSzekeresUpperBound_proved : Claim.shiftedLWalkGeneralErdosSzekeresUpperBound_proved :=
  fun _ hn => erdos_szekeres_lwalk_overlapping_upper_bound hn

public theorem overlappingShiftGeneralErdosSzekeresUpperBound_proved : Claim.overlappingShiftGeneralErdosSzekeresUpperBound_proved :=
  fun _ hn => erdos_szekeres_overlapping_shift_upper_bound hn

public theorem nonagonErdosSzekeresUpperBound1443_proved : Claim.nonagonErdosSzekeresUpperBound1443_proved :=
  erdos_szekeres_9_le_1443

public theorem blockCompressed2DGeneralErdosSzekeresUpperBound_proved : Claim.blockCompressed2DGeneralErdosSzekeresUpperBound_proved :=
  fun _ hn => erdos_szekeres_2d_block_compressed_upper_bound hn

end TruthMines.Results.PlanarHappyEndingProblem
