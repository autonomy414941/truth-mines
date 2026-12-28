module

public import TruthMines.Results.ShannonCapacitySevenCycle.UnitLetterData

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem unitLetter_cert_ok :
    checkLetterShape 12 unitLetterRowsList unitLetterSizesList unitLetterSepUpper unitLetterSepByA = true := by
  decide +kernel

theorem unitLetter_sz_ok :
    checkListMatchesBST unitLetterSizesList unitLetterSizes 0 = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
