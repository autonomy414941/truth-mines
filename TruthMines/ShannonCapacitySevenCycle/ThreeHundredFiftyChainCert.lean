import TruthMines.ShannonCapacitySevenCycle.QuadragesimalMixedData
import TruthMines.ShannonCapacitySevenCycle.ThreeHundredFiftyChainData
import TruthMines.ShannonCapacitySevenCycle.ThreeHundredTenChainData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

noncomputable def threeHundredFiftyChainSpecs : List TileSpec := [
  { uLo := 0, uCnt := 43, vLo := 0, V := 43, wBits := 6, actAvPacked := 0x130007000600050004000300020001, bvGroups := [(0, 0x701000603), (1, 257), (2, 0x401), (3, 1), (4, 513), (5, 0x501), (6, 769), (7, 0x502), (8, 770), (9, 0x403), (10, 0x503), (11, 771), (12, 0x205000104), (13, 772), (14, 773), (15, 262), (16, 0x406), (17, 0x506), (18, 6), (19, 0x706), (20, 774), (21, 518), (22, 0x507), (23, 775), (24, 519), (25, 0x707), (26, 7), (27, 0x407), (28, 263), (29, 0x508), (30, 0x408), (31, 776), (32, 0x608), (33, 777), (34, 0x409), (35, 0x20c00020b00010a), (36, 778), (37, 779), (38, 0x21000011100010c), (39, 780), (40, 781), (41, 269), (42, 782), (43, 0x40e), (44, 0x50e), (45, 783), (46, 0x50f), (47, 0x40f), (48, 0x60f), (49, 784), (50, 0x212000211000113000110), (51, 785), (52, 786), (53, 787), (54, 0x414), (55, 788), (56, 532), (57, 0x514), (58, 276), (59, 20), (60, 0x71400062500061e000619), (61, 0x415), (62, 0x31f000315), (63, 0x521000516), (64, 0x723000720000621000616), (65, 0x321000316), (66, 0x416), (67, 0x217000122000118), (68, 791), (69, 792), (70, 793), (71, 0x52500051e000419), (72, 0x519), (73, 794), (74, 0x21d00021c00011a), (75, 0x51b), (76, 795), (77, 796), (78, 797), (79, 0x32500031e), (80, 0x41e), (81, 0x41f), (82, 0x423000420), (83, 0x23000020), (84, 0x523000520), (85, 0x123000120), (86, 800), (87, 0x223000220), (88, 0x421), (89, 802), (90, 803), (91, 804), (92, 0x425), (93, 294), (94, 0x526), (95, 550), (96, 806), (97, 38), (98, 0x726), (99, 0x426), (100, 0x527), (101, 807), (102, 0x427), (103, 0x428), (104, 0x628), (105, 808), (106, 0x528), (107, 0x22a000129), (108, 809), (109, 0x22900012a), (110, 810), (111, 811), (112, 299)], auHints := [(0, 0x30002), (1, 0x8000500040001), (2, 0x600040001), (3, 0x6000500030002), (4, 0x600040002), (5, 0x8000500040003), (6, 0), (18, 0x60002)], buGroups := [(0, 0x130007), (1, 2), (2, 5), (3, 1), (4, 3), (5, 6), (6, 4), (7, 6), (8, 4), (9, 5), (10, 6), (11, 4), (12, 0x30002), (13, 4), (14, 4), (15, 2), (16, 5), (17, 6), (18, 1), (19, 19), (20, 4), (21, 3), (22, 6), (23, 4), (24, 3), (25, 19), (26, 1), (27, 5), (28, 2), (29, 6), (30, 5), (31, 4), (32, 7), (33, 4), (34, 5), (35, 0x30002), (36, 4), (37, 4), (38, 0x30002), (39, 4), (40, 4), (41, 2), (42, 4), (43, 5), (44, 6), (45, 4), (46, 6), (47, 5), (48, 7), (49, 4), (50, 0x30002), (51, 4), (52, 4), (53, 4), (54, 5), (55, 4), (56, 3), (57, 6), (58, 2), (59, 1), (60, 0x130007), (61, 5), (62, 4), (63, 6), (64, 0x130007), (65, 4), (66, 5), (67, 0x30002), (68, 4), (69, 4), (70, 4), (71, 0x60005), (72, 6), (73, 4), (74, 0x30002), (75, 6), (76, 4), (77, 4), (78, 4), (79, 4), (80, 5), (81, 5), (82, 5), (83, 1), (84, 6), (85, 2), (86, 4), (87, 3), (88, 5), (89, 4), (90, 4), (91, 4), (92, 5), (93, 2), (94, 6), (95, 3), (96, 4), (97, 1), (98, 19), (99, 5), (100, 6), (101, 4), (102, 5), (103, 5), (104, 7), (105, 4), (106, 6), (107, 0x30002), (108, 4), (109, 0x30002), (110, 4), (111, 4), (112, 2)] }
]

theorem threeHundredFiftyChain_meta_ok :
    checkTiledProductMeta 19 113 43 quadragesimalMixedSizes threeHundredTenChainSizes threeHundredFiftyChainSizes
      threeHundredTenChainSepRPacked threeHundredTenChainSepByA threeHundredFiftyChainRowsPacked threeHundredFiftyChainSepByA
      [(0, 43)] [(0, 43)] = true := by
  decide +kernel

theorem threeHundredFiftyChain_cov_ok :
    checkTileListCovers 43 (tileSpecRects threeHundredFiftyChainSpecs) = true := by
  decide +kernel

theorem threeHundredFiftyChain_tiles_ok :
    checkProductTileBatch quadragesimalMixedSepByA threeHundredTenChainSepRPacked threeHundredFiftyChainRowsPacked
      threeHundredFiftyChainSepByA 43 threeHundredFiftyChainSpecs = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
