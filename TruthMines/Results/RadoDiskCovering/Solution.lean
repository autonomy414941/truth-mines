module

public import TruthMines.Results.RadoDiskCovering.Statement
import TruthMines.Results.RadoDiskCovering.Defs
import TruthMines.Results.RadoDiskCovering.VoronoiShell
import TruthMines.Results.RadoDiskCovering.MainBound

/-!
# Solutions for Radó's Covering Problem on Congruent Unit Disks
-/

set_option autoImplicit false

namespace TruthMines.Results.RadoDiskCovering

public theorem dallAraDumitrescuOpenProblem2 : Claim.dallAraDumitrescuOpenProblem2 :=
  ⟨571 / 2500, rado_1949_bound_lt_571_2500, unitDiskCoveringRatio_571_2500⟩

public theorem radoUnitDisksBeats1949 : Claim.radoUnitDisksBeats1949 :=
  rado_unit_disks_beats_1949

public theorem radoUnitDisks571Div2500 : Claim.radoUnitDisks571Div2500 :=
  unitDiskCoveringRatio_571_2500

public theorem voronoiShellHomothety : Claim.voronoiShellHomothety :=
  fun _ X _ hr0 hr1 => volume_unionClosedBalls_homothety X hr0 hr1

end TruthMines.Results.RadoDiskCovering
