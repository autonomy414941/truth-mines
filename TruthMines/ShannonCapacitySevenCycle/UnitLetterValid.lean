import TruthMines.ShannonCapacitySevenCycle.GrammarSoundness
import TruthMines.ShannonCapacitySevenCycle.UnitLetterCert

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem unitLetter_valid : ValidShape 1 12 unitLetterSizes unitLetterSepByA :=
  validShape_of_letter (by decide) unitLetter_cert_ok unitLetter_sz_ok

end TruthMines.ShannonCapacitySevenCycle
