import TruthMines.ShannonCapacitySevenCycle.DecicPrimaryData
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalSymmetricData
import TruthMines.ShannonCapacitySevenCycle.TrigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def quadragesimalSymmetricSpecs : List TileSpec := [
  { uLo := 0, uCnt := 6, vLo := 0, V := 6, wBits := 5, actAvPacked := 0x4ca04c904c804c704c604c504c404c3000b000a0007, bvGroups := [(0, 769), (1, 0xa06000905000803000702000004), (2, 0x801000206000104), (3, 0x701000205000104), (4, 0x501000403), (5, 0x601000402)], auHints := [(6, 0xb000a0008), (9, 0x50003), (10, 2), (1218, 0x90008), (1219, 0x90008000700060002), (1220, 0x800070005), (1221, 0x900060005), (1222, 0xa0006000500040001), (1223, 0xb000700050004), (1224, 0xb00080001), (1225, 0xa00090001)], buGroups := [(0, 0x4c3), (1, 0x4ca04c904c804c70007), (2, 0x4c8000b000a), (3, 0x4c7000b000a), (4, 0x4c504c4), (5, 0x4c604c4)] }
]

theorem quadragesimalSymmetric_meta_ok :
    checkTiledProductMeta 1229 1295 6 trigesimalPrimarySizes decicPrimarySizes quadragesimalSymmetricSizes
      decicPrimarySepRPacked decicPrimarySepByA quadragesimalSymmetricRowsPacked quadragesimalSymmetricSepByA
      [(0, 6)] [(0, 6)] = true := by
  decide +kernel

theorem quadragesimalSymmetric_cov_ok :
    checkTileListCovers 6 (tileSpecRects quadragesimalSymmetricSpecs) = true := by
  decide +kernel

theorem quadragesimalSymmetric_tiles_ok :
    checkProductTileBatch trigesimalPrimarySepByA decicPrimarySepRPacked quadragesimalSymmetricRowsPacked
      quadragesimalSymmetricSepByA 6 quadragesimalSymmetricSpecs = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
