module

public import TruthMines.Results.FugledeLonelyPdTiles.Statement
import TruthMines.Results.FugledeLonelyPdTiles.RealUnitIntervalNonSpectrality

set_option autoImplicit false

namespace TruthMines.Results.FugledeLonelyPdTiles

public theorem pullagurlaCyclicWitnessSpectralQuestion_refuted :
    Claim.pullagurlaCyclicWitnessSpectralQuestion_refuted :=
  pullagurlaCyclicTile_isLonelyPdTile.1.2.2

public theorem pullagurlaReal60IntervalSpectralQuestion_refuted :
    Claim.pullagurlaReal60IntervalSpectralQuestion_refuted :=
  not_isRealUnitIntervalSpectral_pullagurlaShifted

public theorem pullagurlaCanonical60IntervalSpectralQuestion_refuted :
    Claim.pullagurlaCanonical60IntervalSpectralQuestion_refuted :=
  not_isRealUnitIntervalSpectral_pullagurlaCanonical

public theorem primeTripleCommonPdComplementPhaseTransition_proved :
    Claim.primeTripleCommonPdComplementPhaseTransition_proved :=
  primeTriple_commonPdComplement_iff

public theorem infiniteBertrandLonelyPdTilesAndRecord_proved :
    Claim.infiniteBertrandLonelyPdTilesAndRecord_proved :=
  ⟨infinite_lonelyPdTiles,
    pullagurlaCyclicTile_isLonelyPdTile.1,
    pullagurlaCyclicTile_isLonelyPdTile.2.1⟩

end TruthMines.Results.FugledeLonelyPdTiles
