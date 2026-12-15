import TruthMines.ShannonCapacitySevenCycle.GrammarSoundness
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalMixedCert
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalNarrowValid

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

theorem quadragesimalMixed_valid : ValidShape 40 19 quadragesimalMixedSizes quadragesimalMixedSepByA :=
  validShape_of_mixed (by decide)
    (by
      intro s hs
      cases s with
    | zero => exact quadragesimalNarrow_valid
    | succ s =>
      dsimp only [List.length] at hs; omega)
    quadragesimalMixed_cert_ok quadragesimalMixed_sz_ok

end TruthMines.ShannonCapacitySevenCycle
