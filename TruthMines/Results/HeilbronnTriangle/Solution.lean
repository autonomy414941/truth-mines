module

public import TruthMines.Results.HeilbronnTriangle.Statement
import TruthMines.Results.HeilbronnTriangle.LowerBound
import TruthMines.Results.HeilbronnTriangle.UnitDiskExactValues
import TruthMines.Results.HeilbronnTriangle.DiskInteriorRigidity

/-!
# Proofs for Heilbronn Triangle Bounds in the Unit Square and Unit Disk
-/

set_option autoImplicit false

namespace TruthMines.Results.HeilbronnTriangle

public theorem beyleveldMinimum_proved : Claim.beyleveldMinimum_proved :=
  exists_configuration_minimum

public theorem recordArea_le_heilbronnNumber : Claim.recordArea_le_heilbronnNumber :=
  recordArea_le_heilbronnNumber_aux

public theorem diskConvexHeilbronnNumber_eq : Claim.diskConvexHeilbronnNumber_eq :=
  fun hn => diskConvexHeilbronnNumber_eq_aux hn

public theorem diskHeilbronnNumber_three : Claim.diskHeilbronnNumber_three :=
  diskHeilbronnNumber_three_aux

public theorem diskHeilbronnNumber_four : Claim.diskHeilbronnNumber_four :=
  diskHeilbronnNumber_four_aux

public theorem unitDiskHeilbronnFive_proved : Claim.unitDiskHeilbronnFive_proved :=
  diskHeilbronnNumber_five

public theorem unitDiskHeilbronnSix_proved : Claim.unitDiskHeilbronnSix_proved :=
  diskHeilbronnNumber_six

public theorem diskConvexHeilbronnNumber_eight_lt_diskHeilbronnNumber_eight :
    Claim.diskConvexHeilbronnNumber_eight_lt_diskHeilbronnNumber_eight :=
  diskConvexHeilbronnNumber_eight_lt_diskHeilbronnNumber_eight_aux

public theorem disk_alternating_bound : Claim.disk_alternating_bound :=
  fun hm ha hb hc hd he hf hab heb hef hcf hcd had hea hfb hce hdf hac hbd hfa hbc hde =>
    disk_alternating_bound_aux hm ha hb hc hd he hf hab heb hef hcf hcd had hea hfb hce hdf hac hbd hfa hbc hde

public theorem centeredTrianglePair_unique : Claim.centeredTrianglePair_unique :=
  fun hace hp hbc hde hfa hac =>
    centeredTrianglePair_unique_aux hace hp hbc hde hfa hac

public theorem centeredTrianglePair_minimum : Claim.centeredTrianglePair_minimum :=
  centeredTrianglePair_minimum_aux

public theorem quarter_lt_diskConvexPositionValue_seven :
    Claim.quarter_lt_diskConvexPositionValue_seven :=
  quarter_lt_diskConvexPositionValue_seven_aux

end TruthMines.Results.HeilbronnTriangle
