import TruthMines.ShannonCapacitySevenCycle.OctogesimalSquareData
import TruthMines.ShannonCapacitySevenCycle.QuadragesimalSymmetricData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def octogesimalSquareSpecs : List TileSpec := [
  { uLo := 0, uCnt := 2, vLo := 0, V := 2, wBits := 5, actAvPacked := 0x600050004000300020001, bvGroups := [(0, 1), (1, 0x401000302), (2, 0x501), (3, 514), (4, 513), (5, 257)], auHints := [(0, 0x30002), (1, 0x500040001), (2, 0x60001), (3, 0x600050002), (4, 0x600040002), (5, 0x500040003)], buGroups := [(0, 1), (1, 0x50004), (2, 6), (3, 3), (4, 3), (5, 2)] }
]

theorem octogesimalSquare_meta_ok :
    checkTiledProductMeta 6 6 2 quadragesimalSymmetricSizes quadragesimalSymmetricSizes octogesimalSquareSizes
      quadragesimalSymmetricSepRPacked quadragesimalSymmetricSepByA octogesimalSquareRowsPacked octogesimalSquareSepByA
      [(0, 2)] [(0, 2)] = true := by
  decide +kernel

theorem octogesimalSquare_cov_ok :
    checkTileListCovers 2 (tileSpecRects octogesimalSquareSpecs) = true := by
  decide +kernel

theorem octogesimalSquare_tiles_ok :
    checkProductTileBatch quadragesimalSymmetricSepByA quadragesimalSymmetricSepRPacked octogesimalSquareRowsPacked
      octogesimalSquareSepByA 2 octogesimalSquareSpecs = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
