import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.PentadecicTowerData
import TruthMines.ShannonCapacitySevenCycle.QuinticPowerData
import TruthMines.ShannonCapacitySevenCycle.VigesimalPrimaryData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def vigesimalPrimaryLocSepR_RLRLRRRRL : BST (Nat) := (@BST.node (Nat) 3 0x600030002 (@BST.node (Nat) 1 0x6000500040003 (@BST.node (Nat) 0 0x60005 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.node (Nat) 2 0x500040002 (@BST.empty (Nat)) (@BST.empty (Nat)))) (@BST.node (Nat) 5 0x40002 (@BST.node (Nat) 4 0x30002 (@BST.empty (Nat)) (@BST.empty (Nat))) (@BST.empty (Nat))))

noncomputable def vigesimalPrimarySpecs_RLRLRRRRL : List TileSpec := [
  { uLo := 0, uCnt := 4728, vLo := 4720, V := 8, wBits := 5, actAvPacked := 0x131c131b131a131913181317131613131311000b000a000400030002, bvGroups := [(1, 0xd08000c07000b06000a04000903000802000701000205000105), (2, 0x507000506000404000308000005), (3, 0x506000403000308000307000005), (4, 0x602), (5, 0x601)], auHints := [(1, 0x6000400030002), (2, 0xe000d000c00030001), (3, 0xe000d000c00020001), (4, 0xe000d000c00020001), (5, 0xe000d000c00030001), (6, 0xb000a00080003), (7, 0xe000d0003), (8, 0xe0002), (9, 0x700050001), (10, 4), (4880, 1), (4881, 0x90008), (4882, 0x900080004), (4883, 0x80007), (4884, 0x90007), (4885, 0xa0007), (4886, 0xb0007), (4887, 0xb0008), (4888, 0xa0009), (4889, 0x30002), (4890, 0x30002), (4891, 0x30002)], buGroups := [(0, 0x1312), (1, 0x131c131b131a131913181317131613151314131300090008000700060005000400030002), (2, 0x13171315131413131311000b000a000400030002), (3, 0x13161315131413131311000b000a000400030002), (4, 0x131413130002), (5, 0x131513130002)] }
]

theorem vigesimalPrimary_tiles_RLRLRRRRL_ok :
    checkLocalProductTileShard 107 4728 pentadecicTowerSepByA quinticPowerSepByA
      vigesimalPrimaryLocSepR_RLRLRRRRL vigesimalPrimaryRowsPacked vigesimalPrimarySepByA vigesimalPrimarySpecs_RLRLRRRRL = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
