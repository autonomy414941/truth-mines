import TruthMines.ShannonCapacitySevenCycle.FastSymmEvaluator
import TruthMines.ShannonCapacitySevenCycle.DecicPrimaryData
import TruthMines.ShannonCapacitySevenCycle.TrigesimalCrossData
import TruthMines.ShannonCapacitySevenCycle.VigesimalCrossData

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

def trigesimalCrossSizeChunks : List (Nat × Nat) := [(0, 512), (512, 512), (1024, 512), (1536, 432)]

def trigesimalCrossSymmBlocks_LLL : List (Nat × Nat) :=
  [(0, 0), (1, 0), (1, 1)]

def trigesimalCrossSymmBlocks_LLR : List (Nat × Nat) :=
  [(2, 0), (2, 1), (2, 2)]

def trigesimalCrossSymmBlocks_LRL : List (Nat × Nat) :=
  [(3, 0), (3, 1), (3, 2)]

def trigesimalCrossSymmBlocks_LRR : List (Nat × Nat) :=
  [(3, 3), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (5, 0), (5, 1), (5, 2)]

def trigesimalCrossSymmBlocks_RLL : List (Nat × Nat) :=
  [(5, 3), (5, 4), (5, 5), (6, 0), (6, 1), (6, 2)]

def trigesimalCrossSymmBlocks_RLR : List (Nat × Nat) :=
  [(6, 3), (6, 4), (6, 5)]

def trigesimalCrossSymmBlocks_RRL : List (Nat × Nat) :=
  [(6, 6), (7, 0), (7, 1), (7, 2), (7, 3), (7, 4)]

def trigesimalCrossSymmBlocks_RRR : List (Nat × Nat) :=
  [(7, 5), (7, 6), (7, 7)]

def trigesimalCrossSymmNodeBlocks_LL : List (Nat × Nat) :=
  trigesimalCrossSymmBlocks_LLL ++ trigesimalCrossSymmBlocks_LLR

def trigesimalCrossSymmNodeBlocks_LR : List (Nat × Nat) :=
  trigesimalCrossSymmBlocks_LRL ++ trigesimalCrossSymmBlocks_LRR

def trigesimalCrossSymmNodeBlocks_L : List (Nat × Nat) :=
  trigesimalCrossSymmNodeBlocks_LL ++ trigesimalCrossSymmNodeBlocks_LR

def trigesimalCrossSymmNodeBlocks_RL : List (Nat × Nat) :=
  trigesimalCrossSymmBlocks_RLL ++ trigesimalCrossSymmBlocks_RLR

def trigesimalCrossSymmNodeBlocks_RR : List (Nat × Nat) :=
  trigesimalCrossSymmBlocks_RRL ++ trigesimalCrossSymmBlocks_RRR

def trigesimalCrossSymmNodeBlocks_R : List (Nat × Nat) :=
  trigesimalCrossSymmNodeBlocks_RL ++ trigesimalCrossSymmNodeBlocks_RR

def trigesimalCrossAllSymmBlocks : List (Nat × Nat) :=
  trigesimalCrossSymmNodeBlocks_L ++ trigesimalCrossSymmNodeBlocks_R

def trigesimalCrossRects_LLLLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 8, 0, 8), (0, 9, 8, 1)]

def trigesimalCrossRects_LLLLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 9, 9, 1)]

def trigesimalCrossRects_LLLLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(9, 1, 9, 1), (0, 12, 10, 2), (0, 16, 12, 4), (0, 32, 16, 16)]

def trigesimalCrossRects_LLLLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 64, 32, 32)]

def trigesimalCrossRects_LLLLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 49, 64, 16)]

def trigesimalCrossRects_LLLLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(49, 31, 64, 16)]

def trigesimalCrossRects_LLLLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 77, 80, 16)]

def trigesimalCrossRects_LLLLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(77, 19, 80, 16)]

def trigesimalCrossRects_LLLLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 66, 96, 32)]

def trigesimalCrossRects_LLLLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(66, 47, 96, 32)]

def trigesimalCrossRects_LLLLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(113, 15, 96, 32)]

def trigesimalCrossRects_LLLLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 139, 128, 16)]

def trigesimalCrossRects_LLLLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(139, 5, 128, 16), (0, 152, 144, 8)]

def trigesimalCrossRects_LLLLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 123, 152, 8)]

def trigesimalCrossRects_LLLLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(123, 37, 152, 8)]

def trigesimalCrossRects_LLLLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 71, 160, 16)]

def trigesimalCrossRects_LLLLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(71, 43, 160, 16)]

def trigesimalCrossRects_LLLLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(114, 62, 160, 16)]

def trigesimalCrossRects_LLLLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 180, 176, 4)]

def trigesimalCrossRects_LLLLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 184, 180, 4)]

def trigesimalCrossRects_LLLLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 186, 184, 2)]

def trigesimalCrossRects_LLLLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 188, 186, 2)]

def trigesimalCrossRects_LLLLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 186, 188, 4)]

def trigesimalCrossRects_LLLLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(186, 6, 188, 4)]

def trigesimalCrossRects_LLLLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 66, 192, 32)]

def trigesimalCrossRects_LLLLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(66, 19, 192, 32)]

def trigesimalCrossRects_LLLLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(85, 30, 192, 32)]

def trigesimalCrossRects_LLLLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(115, 45, 192, 32)]

def trigesimalCrossRects_LLLLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(160, 23, 192, 32)]

def trigesimalCrossRects_LLLLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(183, 36, 192, 32)]

def trigesimalCrossRects_LLLLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(219, 5, 192, 32)]

def trigesimalCrossRects_LLLLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 228, 224, 4)]

def trigesimalCrossRects_LLLLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 170, 228, 4)]

def trigesimalCrossRects_LLLLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(170, 62, 228, 4)]

def trigesimalCrossRects_LLLLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 209, 232, 8)]

def trigesimalCrossRects_LLLLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(209, 31, 232, 8)]

def trigesimalCrossRects_LLLLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 171, 240, 16)]

def trigesimalCrossRects_LLLLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(171, 38, 240, 16)]

def trigesimalCrossRects_LLLLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(209, 29, 240, 16)]

def trigesimalCrossRects_LLLLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(238, 18, 240, 16)]

def trigesimalCrossRects_LLLLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 237, 256, 16)]

def trigesimalCrossRects_LLLLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(237, 35, 256, 16)]

def trigesimalCrossRects_LLLLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 274, 272, 2)]

def trigesimalCrossRects_LLLLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 276, 274, 2)]

def trigesimalCrossRects_LLLLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 209, 276, 4)]

def trigesimalCrossRects_LLLLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(209, 71, 276, 4)]

def trigesimalCrossRects_LLLLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 160, 280, 8)]

def trigesimalCrossRects_LLLLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(160, 110, 280, 8)]

def trigesimalCrossRects_LLLLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(270, 18, 280, 8)]

def trigesimalCrossRects_LLLLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 88, 288, 16)]

def trigesimalCrossRects_LLLLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(88, 68, 288, 16)]

def trigesimalCrossRects_LLLLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(156, 32, 288, 16)]

def trigesimalCrossRects_LLLLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(188, 40, 288, 16)]

def trigesimalCrossRects_LLLLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(228, 50, 288, 16)]

def trigesimalCrossRects_LLLLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(278, 26, 288, 16)]

def trigesimalCrossRects_LLLLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 81, 304, 16)]

def trigesimalCrossRects_LLLLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(81, 70, 304, 16)]

def trigesimalCrossRects_LLLLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(151, 38, 304, 16)]

def trigesimalCrossRects_LLLLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(189, 61, 304, 16)]

def trigesimalCrossRects_LLLLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(250, 47, 304, 16)]

def trigesimalCrossRects_LLLLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(297, 23, 304, 16)]

def trigesimalCrossRects_LLLLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 63, 320, 32)]

def trigesimalCrossRects_LLLLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(63, 19, 320, 32)]

def trigesimalCrossRects_LLLLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(82, 21, 320, 32)]

def trigesimalCrossRects_LLLRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(103, 56, 320, 32)]

def trigesimalCrossRects_LLLRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(159, 24, 320, 32)]

def trigesimalCrossRects_LLLRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(183, 48, 320, 32)]

def trigesimalCrossRects_LLLRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(231, 22, 320, 32)]

def trigesimalCrossRects_LLLRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(253, 25, 320, 32)]

def trigesimalCrossRects_LLLRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(278, 20, 320, 32)]

def trigesimalCrossRects_LLLRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(298, 54, 320, 32)]

def trigesimalCrossRects_LLLRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 350, 352, 1)]

def trigesimalCrossRects_LLLRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(350, 3, 352, 1)]

def trigesimalCrossRects_LLLRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 314, 353, 1)]

def trigesimalCrossRects_LLLRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(314, 40, 353, 1)]

def trigesimalCrossRects_LLLRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 356, 354, 2)]

def trigesimalCrossRects_LLLRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 90, 356, 4)]

def trigesimalCrossRects_LLLRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(90, 148, 356, 4)]

def trigesimalCrossRects_LLLRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(238, 55, 356, 4)]

def trigesimalCrossRects_LLLRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(293, 63, 356, 4)]

def trigesimalCrossRects_LLLRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(356, 4, 356, 4)]

def trigesimalCrossRects_LLLRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 237, 360, 4)]

def trigesimalCrossRects_LLLRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(237, 127, 360, 4)]

def trigesimalCrossRects_LLLRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 350, 364, 2)]

def trigesimalCrossRects_LLLRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(350, 16, 364, 2)]

def trigesimalCrossRects_LLLRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 253, 366, 2)]

def trigesimalCrossRects_LLLRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(253, 115, 366, 2)]

def trigesimalCrossRects_LLLRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 154, 368, 4)]

def trigesimalCrossRects_LLLRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(154, 101, 368, 4)]

def trigesimalCrossRects_LLLRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(255, 105, 368, 4)]

def trigesimalCrossRects_LLLRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(360, 12, 368, 4)]

def trigesimalCrossRects_LLLRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 238, 372, 4)]

def trigesimalCrossRects_LLLRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(238, 118, 372, 4)]

def trigesimalCrossRects_LLLRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(356, 20, 372, 4)]

def trigesimalCrossRects_LLLRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 309, 376, 2)]

def trigesimalCrossRects_LLLRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(309, 69, 376, 2)]

def trigesimalCrossRects_LLLRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 357, 378, 2)]

def trigesimalCrossRects_LLLRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(357, 23, 378, 2)]

def trigesimalCrossRects_LLLRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 243, 380, 4)]

def trigesimalCrossRects_LLLRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(243, 98, 380, 4)]

def trigesimalCrossRects_LLLRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(341, 43, 380, 4)]

def trigesimalCrossRects_LLLRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 185, 384, 16)]

def trigesimalCrossRects_LLLRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(185, 103, 384, 16)]

def trigesimalCrossRects_LLLRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(288, 86, 384, 16)]

def trigesimalCrossRects_LLLRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(374, 26, 384, 16)]

def trigesimalCrossRects_LLLRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 280, 400, 8)]

def trigesimalCrossRects_LLLRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(280, 128, 400, 8)]

def trigesimalCrossRects_LLLRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 112, 408, 8)]

def trigesimalCrossRects_LLLRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(112, 92, 408, 8)]

def trigesimalCrossRects_LLLRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(204, 89, 408, 8)]

def trigesimalCrossRects_LLLRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(293, 70, 408, 8)]

def trigesimalCrossRects_LLLRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(363, 47, 408, 8)]

def trigesimalCrossRects_LLLRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(410, 6, 408, 8)]

def trigesimalCrossRects_LLLRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 77, 416, 32)]

def trigesimalCrossRects_LLLRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(77, 65, 416, 32)]

def trigesimalCrossRects_LLLRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(142, 20, 416, 32)]

def trigesimalCrossRects_LLLRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(162, 15, 416, 32)]

def trigesimalCrossRects_LLLRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(177, 33, 416, 32)]

def trigesimalCrossRects_LLLRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(210, 22, 416, 32)]

def trigesimalCrossRects_LLLRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(232, 33, 416, 32)]

def trigesimalCrossRects_LLLRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(265, 41, 416, 32)]

def trigesimalCrossRects_LLLRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(306, 24, 416, 32)]

def trigesimalCrossRects_LLLRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(330, 24, 416, 32)]

def trigesimalCrossRects_LLLRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(354, 9, 416, 32)]

def trigesimalCrossRects_LLLRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(363, 18, 416, 32)]

def trigesimalCrossRects_LLLRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(381, 32, 416, 32)]

def trigesimalCrossRects_LLLRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(413, 27, 416, 32)]

def trigesimalCrossRects_LLLRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(440, 8, 416, 32)]

def trigesimalCrossRects_LLRLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 81, 448, 32)]

def trigesimalCrossRects_LLRLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(81, 73, 448, 32)]

def trigesimalCrossRects_LLRLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(154, 32, 448, 32)]

def trigesimalCrossRects_LLRLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(186, 52, 448, 32)]

def trigesimalCrossRects_LLRLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(238, 40, 448, 32)]

def trigesimalCrossRects_LLRLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(278, 60, 448, 32)]

def trigesimalCrossRects_LLRLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(338, 25, 448, 32)]

def trigesimalCrossRects_LLRLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(363, 20, 448, 32)]

def trigesimalCrossRects_LLRLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(383, 39, 448, 32)]

def trigesimalCrossRects_LLRLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(422, 57, 448, 32)]

def trigesimalCrossRects_LLRLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(479, 1, 448, 32)]

def trigesimalCrossRects_LLRLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 185, 480, 16)]

def trigesimalCrossRects_LLRLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(185, 152, 480, 16)]

def trigesimalCrossRects_LLRLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(337, 87, 480, 16)]

def trigesimalCrossRects_LLRLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(424, 72, 480, 16)]

def trigesimalCrossRects_LLRLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 153, 496, 16)]

def trigesimalCrossRects_LLRLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(153, 75, 496, 16)]

def trigesimalCrossRects_LLRLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(228, 122, 496, 16)]

def trigesimalCrossRects_LLRLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(350, 47, 496, 16)]

def trigesimalCrossRects_LLRLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(397, 114, 496, 16)]

def trigesimalCrossRects_LLRLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(511, 1, 496, 16)]

def trigesimalCrossRects_LLRLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 75, 512, 32)]

def trigesimalCrossRects_LLRLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(75, 63, 512, 32)]

def trigesimalCrossRects_LLRLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(138, 47, 512, 32)]

def trigesimalCrossRects_LLRLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(185, 59, 512, 32)]

def trigesimalCrossRects_LLRLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(244, 56, 512, 32)]

def trigesimalCrossRects_LLRLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(300, 59, 512, 32)]

def trigesimalCrossRects_LLRLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(359, 22, 512, 32)]

def trigesimalCrossRects_LLRLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(381, 43, 512, 32)]

def trigesimalCrossRects_LLRLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(424, 77, 512, 32)]

def trigesimalCrossRects_LLRLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(501, 43, 512, 32)]

def trigesimalCrossRects_LLRLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 66, 544, 32)]

def trigesimalCrossRects_LLRLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(66, 19, 544, 32)]

def trigesimalCrossRects_LLRLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(85, 35, 544, 32)]

def trigesimalCrossRects_LLRLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(120, 49, 544, 32)]

def trigesimalCrossRects_LLRLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(169, 41, 544, 32)]

def trigesimalCrossRects_LLRLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(210, 43, 544, 32)]

def trigesimalCrossRects_LLRLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(253, 42, 544, 32)]

def trigesimalCrossRects_LLRLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(295, 46, 544, 32)]

def trigesimalCrossRects_LLRLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(341, 22, 544, 32)]

def trigesimalCrossRects_LLRLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(363, 18, 544, 32)]

def trigesimalCrossRects_LLRLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(381, 41, 544, 32)]

def trigesimalCrossRects_LLRLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(422, 55, 544, 32)]

def trigesimalCrossRects_LLRLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(477, 87, 544, 32)]

def trigesimalCrossRects_LLRLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(564, 12, 544, 32)]

def trigesimalCrossRects_LLRLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 85, 576, 16)]

def trigesimalCrossRects_LLRLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(85, 71, 576, 16)]

def trigesimalCrossRects_LLRLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(156, 51, 576, 16)]

def trigesimalCrossRects_LLRLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(207, 58, 576, 16)]

def trigesimalCrossRects_LLRLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(265, 70, 576, 16)]

def trigesimalCrossRects_LLRLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(335, 33, 576, 16)]

def trigesimalCrossRects_LLRLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(368, 42, 576, 16)]

def trigesimalCrossRects_LLRLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(410, 57, 576, 16)]

def trigesimalCrossRects_LLRLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(467, 114, 576, 16)]

def trigesimalCrossRects_LLRLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(581, 11, 576, 16)]

def trigesimalCrossRects_LLRLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 160, 592, 8)]

def trigesimalCrossRects_LLRLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(160, 62, 592, 8)]

def trigesimalCrossRects_LLRLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(222, 75, 592, 8)]

def trigesimalCrossRects_LLRLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(297, 56, 592, 8)]

def trigesimalCrossRects_LLRLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(353, 57, 592, 8)]

def trigesimalCrossRects_LLRLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(410, 70, 592, 8)]

def trigesimalCrossRects_LLRLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(480, 109, 592, 8)]

def trigesimalCrossRects_LLRLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(589, 11, 592, 8)]

def trigesimalCrossRects_LLRLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 216, 600, 8)]

def trigesimalCrossRects_LLRRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(216, 127, 600, 8)]

def trigesimalCrossRects_LLRRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(343, 81, 600, 8)]

def trigesimalCrossRects_LLRRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(424, 169, 600, 8)]

def trigesimalCrossRects_LLRRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(593, 15, 600, 8)]

def trigesimalCrossRects_LLRRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 110, 608, 32)]

def trigesimalCrossRects_LLRRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(110, 73, 608, 32)]

def trigesimalCrossRects_LLRRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(183, 64, 608, 32)]

def trigesimalCrossRects_LLRRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(247, 93, 608, 32)]

def trigesimalCrossRects_LLRRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(340, 28, 608, 32)]

def trigesimalCrossRects_LLRRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(368, 60, 608, 32)]

def trigesimalCrossRects_LLRRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(428, 102, 608, 32)]

def trigesimalCrossRects_LLRRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(530, 101, 608, 32)]

def trigesimalCrossRects_LLRRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(631, 9, 608, 32)]

def trigesimalCrossRects_LLRRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 85, 640, 32)]

def trigesimalCrossRects_LLRRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(85, 68, 640, 32)]

def trigesimalCrossRects_LLRRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(153, 16, 640, 32)]

def trigesimalCrossRects_LLRRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(169, 20, 640, 32)]

def trigesimalCrossRects_LLRRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(189, 31, 640, 32)]

def trigesimalCrossRects_LLRRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(220, 23, 640, 32)]

def trigesimalCrossRects_LLRRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(243, 37, 640, 32)]

def trigesimalCrossRects_LLRRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(280, 33, 640, 32)]

def trigesimalCrossRects_LLRRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(313, 30, 640, 32)]

def trigesimalCrossRects_LLRRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(343, 13, 640, 32)]

def trigesimalCrossRects_LLRRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(356, 7, 640, 32)]

def trigesimalCrossRects_LLRRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(363, 18, 640, 32)]

def trigesimalCrossRects_LLRRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(381, 31, 640, 32)]

def trigesimalCrossRects_LLRRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(412, 12, 640, 32)]

def trigesimalCrossRects_LLRRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(424, 26, 640, 32)]

def trigesimalCrossRects_LLRRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(450, 47, 640, 32)]

def trigesimalCrossRects_LLRRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(497, 66, 640, 32)]

def trigesimalCrossRects_LLRRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(563, 30, 640, 32)]

def trigesimalCrossRects_LLRRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(593, 43, 640, 32)]

def trigesimalCrossRects_LLRRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(636, 33, 640, 32)]

def trigesimalCrossRects_LLRRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(669, 3, 640, 32)]

def trigesimalCrossRects_LLRRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 154, 672, 16)]

def trigesimalCrossRects_LLRRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(154, 68, 672, 16)]

def trigesimalCrossRects_LLRRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(222, 72, 672, 16)]

def trigesimalCrossRects_LLRRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(294, 59, 672, 16)]

def trigesimalCrossRects_LLRRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(353, 33, 672, 16)]

def trigesimalCrossRects_LLRRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(386, 96, 672, 16)]

def trigesimalCrossRects_LLRRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(482, 113, 672, 16)]

def trigesimalCrossRects_LLRRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(595, 93, 672, 16)]

def trigesimalCrossRects_LLRRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 154, 688, 16)]

def trigesimalCrossRects_LLRRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(154, 93, 688, 16)]

def trigesimalCrossRects_LLRRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(247, 110, 688, 16)]

def trigesimalCrossRects_LLRRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(357, 107, 688, 16)]

def trigesimalCrossRects_LLRRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(464, 182, 688, 16)]

def trigesimalCrossRects_LLRRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(646, 58, 688, 16)]

def trigesimalCrossRects_LLRRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 94, 704, 32)]

def trigesimalCrossRects_LLRRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(94, 83, 704, 32)]

def trigesimalCrossRects_LLRRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(177, 76, 704, 32)]

def trigesimalCrossRects_LLRRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(253, 97, 704, 32)]

def trigesimalCrossRects_LLRRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(350, 46, 704, 32)]

def trigesimalCrossRects_LLRRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(396, 103, 704, 32)]

def trigesimalCrossRects_LLRRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(499, 100, 704, 32)]

def trigesimalCrossRects_LLRRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(599, 137, 704, 32)]

def trigesimalCrossRects_LLRRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 153, 736, 16)]

def trigesimalCrossRects_LLRRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(153, 45, 736, 16)]

def trigesimalCrossRects_LLRRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(198, 73, 736, 16)]

def trigesimalCrossRects_LLRRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(271, 79, 736, 16)]

def trigesimalCrossRects_LLRRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(350, 28, 736, 16)]

def trigesimalCrossRects_LLRRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(378, 50, 736, 16)]

def trigesimalCrossRects_LLRRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(428, 135, 736, 16)]

def trigesimalCrossRects_LLRRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(563, 88, 736, 16)]

def trigesimalCrossRects_LRLLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(651, 101, 736, 16)]

def trigesimalCrossRects_LRLLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 185, 752, 16)]

def trigesimalCrossRects_LRLLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(185, 169, 752, 16)]

def trigesimalCrossRects_LRLLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(354, 144, 752, 16)]

def trigesimalCrossRects_LRLLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(498, 244, 752, 16)]

def trigesimalCrossRects_LRLLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(742, 26, 752, 16)]

def trigesimalCrossRects_LRLLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 72, 768, 32)]

def trigesimalCrossRects_LRLLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(72, 44, 768, 32)]

def trigesimalCrossRects_LRLLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(116, 44, 768, 32)]

def trigesimalCrossRects_LRLLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(160, 44, 768, 32)]

def trigesimalCrossRects_LRLLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(204, 36, 768, 32)]

def trigesimalCrossRects_LRLLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(240, 57, 768, 32)]

def trigesimalCrossRects_LRLLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(297, 53, 768, 32)]

def trigesimalCrossRects_LRLLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(350, 13, 768, 32)]

def trigesimalCrossRects_LRLLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(363, 24, 768, 32)]

def trigesimalCrossRects_LRLLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(387, 41, 768, 32)]

def trigesimalCrossRects_LRLLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(428, 76, 768, 32)]

def trigesimalCrossRects_LRLLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(504, 86, 768, 32)]

def trigesimalCrossRects_LRLLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(590, 58, 768, 32)]

def trigesimalCrossRects_LRLLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(648, 71, 768, 32)]

def trigesimalCrossRects_LRLLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(719, 81, 768, 32)]

def trigesimalCrossRects_LRLLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 151, 800, 32)]

def trigesimalCrossRects_LRLLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(151, 80, 800, 32)]

def trigesimalCrossRects_LRLLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(231, 123, 800, 32)]

def trigesimalCrossRects_LRLLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(354, 58, 800, 32)]

def trigesimalCrossRects_LRLLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(412, 149, 800, 32)]

def trigesimalCrossRects_LRLLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(561, 126, 800, 32)]

def trigesimalCrossRects_LRLLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(687, 145, 800, 32)]

def trigesimalCrossRects_LRLLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 75, 832, 32)]

def trigesimalCrossRects_LRLLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(75, 78, 832, 32)]

def trigesimalCrossRects_LRLLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(153, 50, 832, 32)]

def trigesimalCrossRects_LRLLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(203, 70, 832, 32)]

def trigesimalCrossRects_LRLLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(273, 77, 832, 32)]

def trigesimalCrossRects_LRLLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(350, 27, 832, 32)]

def trigesimalCrossRects_LRLLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(377, 44, 832, 32)]

def trigesimalCrossRects_LRLLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(421, 79, 832, 32)]

def trigesimalCrossRects_LRLLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(500, 93, 832, 32)]

def trigesimalCrossRects_LRLLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(593, 70, 832, 32)]

def trigesimalCrossRects_LRLLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(663, 89, 832, 32)]

def trigesimalCrossRects_LRLLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(752, 112, 832, 32)]

def trigesimalCrossRects_LRLLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 97, 864, 32)]

def trigesimalCrossRects_LRLLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(97, 86, 864, 32)]

def trigesimalCrossRects_LRLLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(183, 92, 864, 32)]

def trigesimalCrossRects_LRLLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(275, 82, 864, 32)]

def trigesimalCrossRects_LRLLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(357, 49, 864, 32)]

def trigesimalCrossRects_LRLLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(406, 100, 864, 32)]

def trigesimalCrossRects_LRLLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(506, 121, 864, 32)]

def trigesimalCrossRects_LRLLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(627, 121, 864, 32)]

def trigesimalCrossRects_LRLLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(748, 148, 864, 32)]

def trigesimalCrossRects_LRLLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 90, 896, 32)]

def trigesimalCrossRects_LRLLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(90, 81, 896, 32)]

def trigesimalCrossRects_LRLLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(171, 57, 896, 32)]

def trigesimalCrossRects_LRLLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(228, 85, 896, 32)]

def trigesimalCrossRects_LRLLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(313, 47, 896, 32)]

def trigesimalCrossRects_LRLLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(360, 55, 896, 32)]

def trigesimalCrossRects_LRLLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(415, 115, 896, 32)]

def trigesimalCrossRects_LRLLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(530, 106, 896, 32)]

def trigesimalCrossRects_LRLLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(636, 107, 896, 32)]

def trigesimalCrossRects_LRLLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(743, 185, 896, 32)]

def trigesimalCrossRects_LRLLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 122, 928, 32)]

def trigesimalCrossRects_LRLLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(122, 81, 928, 32)]

def trigesimalCrossRects_LRLLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(203, 75, 928, 32)]

def trigesimalCrossRects_LRLLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(278, 75, 928, 32)]

def trigesimalCrossRects_LRLLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(353, 57, 928, 32)]

def trigesimalCrossRects_LRLRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(410, 103, 928, 32)]

def trigesimalCrossRects_LRLRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(513, 121, 928, 32)]

def trigesimalCrossRects_LRLRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(634, 134, 928, 32)]

def trigesimalCrossRects_LRLRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(768, 192, 928, 32)]

def trigesimalCrossRects_LRLRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 154, 960, 32)]

def trigesimalCrossRects_LRLRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(154, 96, 960, 32)]

def trigesimalCrossRects_LRLRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(250, 106, 960, 32)]

def trigesimalCrossRects_LRLRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(356, 77, 960, 32)]

def trigesimalCrossRects_LRLRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(433, 207, 960, 32)]

def trigesimalCrossRects_LRLRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(640, 222, 960, 32)]

def trigesimalCrossRects_LRLRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(862, 130, 960, 32), (0, 1024, 992, 32), (0, 1040, 1024, 16)]

def trigesimalCrossRects_LRLRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1043, 1040, 16)]

def trigesimalCrossRects_LRLRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1043, 13, 1040, 16)]

def trigesimalCrossRects_LRLRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1064, 1056, 8)]

def trigesimalCrossRects_LRLRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1072, 1064, 8)]

def trigesimalCrossRects_LRLRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1088, 1072, 16)]

def trigesimalCrossRects_LRLRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1056, 1088, 32)]

def trigesimalCrossRects_LRLRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1056, 64, 1088, 32)]

def trigesimalCrossRects_LRLRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1093, 1120, 16)]

def trigesimalCrossRects_LRLRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1093, 43, 1120, 16)]

def trigesimalCrossRects_LRLRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1135, 1136, 8)]

def trigesimalCrossRects_LRLRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1135, 9, 1136, 8)]

def trigesimalCrossRects_LRLRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1152, 1144, 8)]

def trigesimalCrossRects_LRLRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1156, 1152, 4)]

def trigesimalCrossRects_LRLRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1160, 1156, 4), (0, 1164, 1160, 4)]

def trigesimalCrossRects_LRLRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1168, 1164, 4)]

def trigesimalCrossRects_LRLRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1135, 1168, 16)]

def trigesimalCrossRects_LRLRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1135, 49, 1168, 16)]

def trigesimalCrossRects_LRLRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1069, 1184, 16)]

def trigesimalCrossRects_LRLRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1069, 87, 1184, 16)]

def trigesimalCrossRects_LRLRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1156, 44, 1184, 16)]

def trigesimalCrossRects_LRLRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1169, 1200, 4)]

def trigesimalCrossRects_LRLRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1169, 35, 1200, 4), (0, 1208, 1204, 4)]

def trigesimalCrossRects_LRLRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1123, 1208, 8)]

def trigesimalCrossRects_LRLRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1123, 93, 1208, 8)]

def trigesimalCrossRects_LRLRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1224, 1216, 8)]

def trigesimalCrossRects_LRLRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1232, 1224, 8)]

def trigesimalCrossRects_LRLRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1166, 1232, 16)]

def trigesimalCrossRects_LRLRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1166, 71, 1232, 16)]

def trigesimalCrossRects_LRLRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1237, 11, 1232, 16)]

def trigesimalCrossRects_LRLRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1201, 1248, 8)]

def trigesimalCrossRects_LRLRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1201, 55, 1248, 8)]

def trigesimalCrossRects_LRLRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1246, 1256, 4)]

def trigesimalCrossRects_LRLRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1246, 14, 1256, 4)]

def trigesimalCrossRects_LRLRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1262, 1260, 2)]

def trigesimalCrossRects_LRLRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1264, 1262, 2)]

def trigesimalCrossRects_LRLRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1134, 1264, 16)]

def trigesimalCrossRects_LRLRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1134, 59, 1264, 16)]

def trigesimalCrossRects_LRLRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1193, 66, 1264, 16)]

def trigesimalCrossRects_LRLRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1259, 21, 1264, 16)]

def trigesimalCrossRects_LRLRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1176, 1280, 8)]

def trigesimalCrossRects_LRLRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1176, 112, 1280, 8)]

def trigesimalCrossRects_LRLRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1200, 1288, 8)]

def trigesimalCrossRects_LRLRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1200, 96, 1288, 8)]

def trigesimalCrossRects_LRLRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1058, 1296, 16)]

def trigesimalCrossRects_LRLRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1058, 23, 1296, 16)]

def trigesimalCrossRects_LRLRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1081, 85, 1296, 16)]

def trigesimalCrossRects_LRLRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1166, 70, 1296, 16)]

def trigesimalCrossRects_LRLRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1236, 41, 1296, 16)]

def trigesimalCrossRects_LRLRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1277, 35, 1296, 16)]

def trigesimalCrossRects_LRLRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1160, 1312, 16)]

def trigesimalCrossRects_LRLRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1160, 117, 1312, 16)]

def trigesimalCrossRects_LRLRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1277, 51, 1312, 16)]

def trigesimalCrossRects_LRLRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1224, 1328, 4)]

def trigesimalCrossRects_LRRLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1224, 108, 1328, 4)]

def trigesimalCrossRects_LRRLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1334, 1332, 2)]

def trigesimalCrossRects_LRRLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1335, 1334, 1)]

def trigesimalCrossRects_LRRLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1336, 1335, 1)]

def trigesimalCrossRects_LRRLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1071, 1336, 8)]

def trigesimalCrossRects_LRRLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1071, 108, 1336, 8)]

def trigesimalCrossRects_LRRLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1179, 61, 1336, 8)]

def trigesimalCrossRects_LRRLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1240, 95, 1336, 8)]

def trigesimalCrossRects_LRRLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1335, 9, 1336, 8)]

def trigesimalCrossRects_LRRLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1075, 1344, 8)]

def trigesimalCrossRects_LRRLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1075, 80, 1344, 8)]

def trigesimalCrossRects_LRRLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1155, 96, 1344, 8)]

def trigesimalCrossRects_LRRLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1251, 82, 1344, 8)]

def trigesimalCrossRects_LRRLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1333, 13, 1344, 8)]

def trigesimalCrossRects_LRRLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1346, 6, 1344, 8)]

def trigesimalCrossRects_LRRLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1236, 1352, 4)]

def trigesimalCrossRects_LRRLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1236, 120, 1352, 4)]

def trigesimalCrossRects_LRRLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1288, 1356, 4)]

def trigesimalCrossRects_LRRLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1288, 72, 1356, 4)]

def trigesimalCrossRects_LRRLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1218, 1360, 8)]

def trigesimalCrossRects_LRRLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1218, 98, 1360, 8)]

def trigesimalCrossRects_LRRLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1316, 52, 1360, 8)]

def trigesimalCrossRects_LRRLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1254, 1368, 8)]

def trigesimalCrossRects_LRRLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1254, 118, 1368, 8)]

def trigesimalCrossRects_LRRLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1372, 4, 1368, 8)]

def trigesimalCrossRects_LRRLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1115, 1376, 16)]

def trigesimalCrossRects_LRRLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1115, 146, 1376, 16)]

def trigesimalCrossRects_LRRLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1261, 98, 1376, 16)]

def trigesimalCrossRects_LRRLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1359, 33, 1376, 16)]

def trigesimalCrossRects_LRRLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1140, 1392, 8)]

def trigesimalCrossRects_LRRLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1140, 134, 1392, 8)]

def trigesimalCrossRects_LRRLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1274, 70, 1392, 8)]

def trigesimalCrossRects_LRRLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1344, 56, 1392, 8)]

def trigesimalCrossRects_LRRLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1212, 1400, 8)]

def trigesimalCrossRects_LRRLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1212, 107, 1400, 8)]

def trigesimalCrossRects_LRRLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1319, 83, 1400, 8)]

def trigesimalCrossRects_LRRLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1402, 6, 1400, 8)]

def trigesimalCrossRects_LRRLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1068, 1408, 32)]

def trigesimalCrossRects_LRRLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1068, 70, 1408, 32)]

def trigesimalCrossRects_LRRLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1138, 29, 1408, 32)]

def trigesimalCrossRects_LRRLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1167, 46, 1408, 32)]

def trigesimalCrossRects_LRRLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1213, 45, 1408, 32)]

def trigesimalCrossRects_LRRLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1258, 41, 1408, 32)]

def trigesimalCrossRects_LRRLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1299, 36, 1408, 32)]

def trigesimalCrossRects_LRRLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1335, 21, 1408, 32)]

def trigesimalCrossRects_LRRLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1356, 35, 1408, 32)]

def trigesimalCrossRects_LRRLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1391, 32, 1408, 32)]

def trigesimalCrossRects_LRRLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1423, 17, 1408, 32)]

def trigesimalCrossRects_LRRLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1147, 1440, 16)]

def trigesimalCrossRects_LRRLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1147, 74, 1440, 16)]

def trigesimalCrossRects_LRRLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1221, 73, 1440, 16)]

def trigesimalCrossRects_LRRLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1294, 61, 1440, 16)]

def trigesimalCrossRects_LRRLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1355, 49, 1440, 16)]

def trigesimalCrossRects_LRRLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1404, 52, 1440, 16)]

def trigesimalCrossRects_LRRLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1161, 1456, 16)]

def trigesimalCrossRects_LRRLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1161, 135, 1456, 16)]

def trigesimalCrossRects_LRRLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1296, 92, 1456, 16)]

def trigesimalCrossRects_LRRLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1388, 84, 1456, 16)]

def trigesimalCrossRects_LRRLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1098, 1472, 32)]

def trigesimalCrossRects_LRRLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1098, 77, 1472, 32)]

def trigesimalCrossRects_LRRLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1175, 86, 1472, 32)]

def trigesimalCrossRects_LRRLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1261, 80, 1472, 32)]

def trigesimalCrossRects_LRRLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1341, 50, 1472, 32)]

def trigesimalCrossRects_LRRLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1391, 76, 1472, 32)]

def trigesimalCrossRects_LRRRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1467, 37, 1472, 32)]

def trigesimalCrossRects_LRRRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1053, 1504, 32)]

def trigesimalCrossRects_LRRRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1053, 37, 1504, 32)]

def trigesimalCrossRects_LRRRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1090, 59, 1504, 32)]

def trigesimalCrossRects_LRRRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1149, 52, 1504, 32)]

def trigesimalCrossRects_LRRRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1201, 53, 1504, 32)]

def trigesimalCrossRects_LRRRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1254, 57, 1504, 32)]

def trigesimalCrossRects_LRRRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1311, 35, 1504, 32)]

def trigesimalCrossRects_LRRRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1346, 22, 1504, 32)]

def trigesimalCrossRects_LRRRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1368, 41, 1504, 32)]

def trigesimalCrossRects_LRRRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1409, 98, 1504, 32)]

def trigesimalCrossRects_LRRRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1507, 29, 1504, 32)]

def trigesimalCrossRects_LRRRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1049, 1536, 32)]

def trigesimalCrossRects_LRRRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1049, 18, 1536, 32)]

def trigesimalCrossRects_LRRRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1067, 46, 1536, 32)]

def trigesimalCrossRects_LRRRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1113, 45, 1536, 32)]

def trigesimalCrossRects_LRRRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1158, 45, 1536, 32)]

def trigesimalCrossRects_LRRRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1203, 48, 1536, 32)]

def trigesimalCrossRects_LRRRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1251, 36, 1536, 32)]

def trigesimalCrossRects_LRRRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1287, 50, 1536, 32)]

def trigesimalCrossRects_LRRRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1337, 19, 1536, 32)]

def trigesimalCrossRects_LRRRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1356, 35, 1536, 32)]

def trigesimalCrossRects_LRRRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1391, 32, 1536, 32)]

def trigesimalCrossRects_LRRRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1423, 90, 1536, 32)]

def trigesimalCrossRects_LRRRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1513, 55, 1536, 32)]

def trigesimalCrossRects_LRRRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1068, 1568, 32)]

def trigesimalCrossRects_LRRRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1068, 67, 1568, 32)]

def trigesimalCrossRects_LRRRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1135, 25, 1568, 32)]

def trigesimalCrossRects_LRRRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1160, 33, 1568, 32)]

def trigesimalCrossRects_LRRRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1193, 20, 1568, 32)]

def trigesimalCrossRects_LRRRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1213, 41, 1568, 32)]

def trigesimalCrossRects_LRRRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1254, 36, 1568, 32)]

def trigesimalCrossRects_LRRRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1290, 26, 1568, 32)]

def trigesimalCrossRects_LRRRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1316, 19, 1568, 32)]

def trigesimalCrossRects_LRRRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1335, 11, 1568, 32)]

def trigesimalCrossRects_LRRRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1346, 22, 1568, 32)]

def trigesimalCrossRects_LRRRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1368, 32, 1568, 32)]

def trigesimalCrossRects_LRRRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1400, 33, 1568, 32)]

def trigesimalCrossRects_LRRRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1433, 45, 1568, 32)]

def trigesimalCrossRects_LRRRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1478, 51, 1568, 32)]

def trigesimalCrossRects_LRRRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1529, 39, 1568, 32)]

def trigesimalCrossRects_LRRRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1568, 23, 1568, 32)]

def trigesimalCrossRects_LRRRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1591, 9, 1568, 32)]

def trigesimalCrossRects_LRRRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1078, 1600, 32)]

def trigesimalCrossRects_LRRRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1078, 71, 1600, 32)]

def trigesimalCrossRects_LRRRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1149, 44, 1600, 32)]

def trigesimalCrossRects_LRRRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1193, 29, 1600, 32)]

def trigesimalCrossRects_LRRRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1222, 59, 1600, 32)]

def trigesimalCrossRects_LRRRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1281, 50, 1600, 32)]

def trigesimalCrossRects_LRRRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1331, 13, 1600, 32)]

def trigesimalCrossRects_LRRRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1344, 44, 1600, 32)]

def trigesimalCrossRects_LRRRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1388, 49, 1600, 32)]

def trigesimalCrossRects_LRRRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1437, 69, 1600, 32)]

def trigesimalCrossRects_LRRRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1506, 68, 1600, 32)]

def trigesimalCrossRects_LRRRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1574, 58, 1600, 32)]

def trigesimalCrossRects_LRRRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1147, 1632, 16)]

def trigesimalCrossRects_LRRRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1147, 68, 1632, 16)]

def trigesimalCrossRects_LRRRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1215, 82, 1632, 16)]

def trigesimalCrossRects_LRRRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1297, 52, 1632, 16)]

def trigesimalCrossRects_LRRRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1349, 54, 1632, 16)]

def trigesimalCrossRects_LRRRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1403, 94, 1632, 16)]

def trigesimalCrossRects_LRRRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1497, 124, 1632, 16)]

def trigesimalCrossRects_LRRRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1621, 27, 1632, 16)]

def trigesimalCrossRects_LRRRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1169, 1648, 16)]

def trigesimalCrossRects_RLLLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1169, 59, 1648, 16)]

def trigesimalCrossRects_RLLLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1228, 83, 1648, 16)]

def trigesimalCrossRects_RLLLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1311, 30, 1648, 16)]

def trigesimalCrossRects_RLLLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1341, 53, 1648, 16)]

def trigesimalCrossRects_RLLLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1394, 73, 1648, 16)]

def trigesimalCrossRects_RLLLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1467, 107, 1648, 16)]

def trigesimalCrossRects_RLLLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1574, 76, 1648, 16)]

def trigesimalCrossRects_RLLLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1650, 14, 1648, 16)]

def trigesimalCrossRects_RLLLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1122, 1664, 32)]

def trigesimalCrossRects_RLLLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1122, 62, 1664, 32)]

def trigesimalCrossRects_RLLLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1184, 64, 1664, 32)]

def trigesimalCrossRects_RLLLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1248, 85, 1664, 32)]

def trigesimalCrossRects_RLLLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1333, 28, 1664, 32)]

def trigesimalCrossRects_RLLLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1361, 82, 1664, 32)]

def trigesimalCrossRects_RLLLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1443, 128, 1664, 32)]

def trigesimalCrossRects_RLLLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1571, 122, 1664, 32)]

def trigesimalCrossRects_RLLLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1693, 3, 1664, 32)]

def trigesimalCrossRects_RLLLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1069, 1696, 32)]

def trigesimalCrossRects_RLLLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1069, 74, 1696, 32)]

def trigesimalCrossRects_RLLLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1143, 42, 1696, 32)]

def trigesimalCrossRects_RLLLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1185, 51, 1696, 32)]

def trigesimalCrossRects_RLLLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1236, 60, 1696, 32)]

def trigesimalCrossRects_RLLLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1296, 40, 1696, 32)]

def trigesimalCrossRects_RLLLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1336, 25, 1696, 32)]

def trigesimalCrossRects_RLLLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1361, 44, 1696, 32)]

def trigesimalCrossRects_RLLLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1405, 72, 1696, 32)]

def trigesimalCrossRects_RLLLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1477, 89, 1696, 32)]

def trigesimalCrossRects_RLLLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1566, 78, 1696, 32)]

def trigesimalCrossRects_RLLLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1644, 84, 1696, 32)]

def trigesimalCrossRects_RLLLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1068, 1728, 32)]

def trigesimalCrossRects_RLLLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1068, 69, 1728, 32)]

def trigesimalCrossRects_RLLLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1137, 32, 1728, 32)]

def trigesimalCrossRects_RLLLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1169, 50, 1728, 32)]

def trigesimalCrossRects_RLLLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1219, 65, 1728, 32)]

def trigesimalCrossRects_RLLLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1284, 51, 1728, 32)]

def trigesimalCrossRects_RLLLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1335, 18, 1728, 32)]

def trigesimalCrossRects_RLLLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1353, 43, 1728, 32)]

def trigesimalCrossRects_RLLLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1396, 54, 1728, 32)]

def trigesimalCrossRects_RLLLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1450, 104, 1728, 32)]

def trigesimalCrossRects_RLLLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1554, 58, 1728, 32)]

def trigesimalCrossRects_RLLLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1612, 69, 1728, 32)]

def trigesimalCrossRects_RLLLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1681, 79, 1728, 32)]

def trigesimalCrossRects_RLLLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1056, 1760, 32)]

def trigesimalCrossRects_RLLLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1056, 54, 1760, 32)]

def trigesimalCrossRects_RLLLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1110, 37, 1760, 32)]

def trigesimalCrossRects_RLLLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1147, 53, 1760, 32)]

def trigesimalCrossRects_RLLLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1200, 52, 1760, 32)]

def trigesimalCrossRects_RLLLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1252, 70, 1760, 32)]

def trigesimalCrossRects_RLLLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1322, 20, 1760, 32)]

def trigesimalCrossRects_RLLLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1342, 21, 1760, 32)]

def trigesimalCrossRects_RLLLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1363, 40, 1760, 32)]

def trigesimalCrossRects_RLLLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1403, 55, 1760, 32)]

def trigesimalCrossRects_RLLLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1458, 100, 1760, 32)]

def trigesimalCrossRects_RLLLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1558, 50, 1760, 32)]

def trigesimalCrossRects_RLLLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1608, 55, 1760, 32)]

def trigesimalCrossRects_RLLLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1663, 92, 1760, 32)]

def trigesimalCrossRects_RLLLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1755, 37, 1760, 32)]

def trigesimalCrossRects_RLLLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1114, 1792, 32)]

def trigesimalCrossRects_RLLLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1114, 93, 1792, 32)]

def trigesimalCrossRects_RLLLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1207, 126, 1792, 32)]

def trigesimalCrossRects_RLLLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1333, 39, 1792, 32)]

def trigesimalCrossRects_RLLLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1372, 106, 1792, 32)]

def trigesimalCrossRects_RLLLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1478, 137, 1792, 32)]

def trigesimalCrossRects_RLLLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1615, 145, 1792, 32)]

def trigesimalCrossRects_RLLRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1760, 64, 1792, 32)]

def trigesimalCrossRects_RLLRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1066, 1824, 32)]

def trigesimalCrossRects_RLLRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1066, 81, 1824, 32)]

def trigesimalCrossRects_RLLRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1147, 73, 1824, 32)]

def trigesimalCrossRects_RLLRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1220, 61, 1824, 32)]

def trigesimalCrossRects_RLLRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1281, 66, 1824, 32)]

def trigesimalCrossRects_RLLRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1347, 49, 1824, 32)]

def trigesimalCrossRects_RLLRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1396, 89, 1824, 32)]

def trigesimalCrossRects_RLLRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1485, 95, 1824, 32)]

def trigesimalCrossRects_RLLRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1580, 83, 1824, 32)]

def trigesimalCrossRects_RLLRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1663, 117, 1824, 32)]

def trigesimalCrossRects_RLLRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1780, 76, 1824, 32)]

def trigesimalCrossRects_RLLRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1097, 1856, 32)]

def trigesimalCrossRects_RLLRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1097, 72, 1856, 32)]

def trigesimalCrossRects_RLLRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1169, 93, 1856, 32)]

def trigesimalCrossRects_RLLRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1262, 76, 1856, 32)]

def trigesimalCrossRects_RLLRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1338, 46, 1856, 32)]

def trigesimalCrossRects_RLLRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1384, 101, 1856, 32)]

def trigesimalCrossRects_RLLRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1485, 127, 1856, 32)]

def trigesimalCrossRects_RLLRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1612, 121, 1856, 32)]

def trigesimalCrossRects_RLLRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1733, 155, 1856, 32)]

def trigesimalCrossRects_RLLRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1080, 1888, 32)]

def trigesimalCrossRects_RLLRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1080, 108, 1888, 32)]

def trigesimalCrossRects_RLLRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1188, 87, 1888, 32)]

def trigesimalCrossRects_RLLRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1275, 65, 1888, 32)]

def trigesimalCrossRects_RLLRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1340, 71, 1888, 32)]

def trigesimalCrossRects_RLLRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1411, 157, 1888, 32)]

def trigesimalCrossRects_RLLRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1568, 140, 1888, 32)]

def trigesimalCrossRects_RLLRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1708, 212, 1888, 32)]

def trigesimalCrossRects_RLLRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1138, 1920, 32)]

def trigesimalCrossRects_RLLRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1138, 84, 1920, 32)]

def trigesimalCrossRects_RLLRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1222, 111, 1920, 32)]

def trigesimalCrossRects_RLLRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1333, 40, 1920, 32)]

def trigesimalCrossRects_RLLRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1373, 115, 1920, 32)]

def trigesimalCrossRects_RLLRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1488, 133, 1920, 32)]

def trigesimalCrossRects_RLLRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1621, 138, 1920, 32)]

def trigesimalCrossRects_RLLRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1759, 193, 1920, 32)]

def trigesimalCrossRects_RLLRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1201, 1952, 8)]

def trigesimalCrossRects_RLLRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1201, 189, 1952, 8)]

def trigesimalCrossRects_RLLRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1390, 332, 1952, 8)]

def trigesimalCrossRects_RLLRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1722, 238, 1952, 8)]

def trigesimalCrossRects_RLLRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1491, 1960, 2)]

def trigesimalCrossRects_RLLRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1491, 471, 1960, 2)]

def trigesimalCrossRects_RLLRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1964, 1962, 2)]

def trigesimalCrossRects_RLLRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1964, 1964, 1)]

def trigesimalCrossRects_RLLRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1964, 1, 1964, 1), (0, 1966, 1965, 1), (0, 1968, 1966, 2)]

def trigesimalCrossRectNode_LLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLLLLLL ++ trigesimalCrossRects_LLLLLLLLLR

def trigesimalCrossRectNode_LLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLLLLRL ++ trigesimalCrossRects_LLLLLLLLRR

def trigesimalCrossRectNode_LLLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLLLLL ++ trigesimalCrossRectNode_LLLLLLLR

def trigesimalCrossRectNode_LLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLLLRLL ++ trigesimalCrossRects_LLLLLLLRLR

def trigesimalCrossRectNode_LLLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLLLRRR ++ trigesimalCrossRects_LLLLLLRLLL

def trigesimalCrossRectNode_LLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLLLRRL ++ trigesimalCrossRectNode_LLLLLLRRR

def trigesimalCrossRectNode_LLLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLLLRL ++ trigesimalCrossRectNode_LLLLLLRR

def trigesimalCrossRectNode_LLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLLLL ++ trigesimalCrossRectNode_LLLLLLR

def trigesimalCrossRectNode_LLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLLRLLR ++ trigesimalCrossRects_LLLLLLRLRL

def trigesimalCrossRectNode_LLLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLLRRLL ++ trigesimalCrossRects_LLLLLLRRLR

def trigesimalCrossRectNode_LLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLLRLRR ++ trigesimalCrossRectNode_LLLLLRLRR

def trigesimalCrossRectNode_LLLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLLRLL ++ trigesimalCrossRectNode_LLLLLRLR

def trigesimalCrossRectNode_LLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLLRRRL ++ trigesimalCrossRects_LLLLLLRRRR

def trigesimalCrossRectNode_LLLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLRLLLR ++ trigesimalCrossRects_LLLLLRLLRL

def trigesimalCrossRectNode_LLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLRLLLL ++ trigesimalCrossRectNode_LLLLLRRRR

def trigesimalCrossRectNode_LLLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLLRRL ++ trigesimalCrossRectNode_LLLLLRRR

def trigesimalCrossRectNode_LLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLLRL ++ trigesimalCrossRectNode_LLLLLRR

def trigesimalCrossRectNode_LLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLLL ++ trigesimalCrossRectNode_LLLLLR

def trigesimalCrossRectNode_LLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLRLLRR ++ trigesimalCrossRects_LLLLLRLRLL

def trigesimalCrossRectNode_LLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLRLRLR ++ trigesimalCrossRects_LLLLLRLRRL

def trigesimalCrossRectNode_LLLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLRLLL ++ trigesimalCrossRectNode_LLLLRLLR

def trigesimalCrossRectNode_LLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLRLRRR ++ trigesimalCrossRects_LLLLLRRLLL

def trigesimalCrossRectNode_LLLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLRRLRL ++ trigesimalCrossRects_LLLLLRRLRR

def trigesimalCrossRectNode_LLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLRRLLR ++ trigesimalCrossRectNode_LLLLRLRRR

def trigesimalCrossRectNode_LLLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLRLRL ++ trigesimalCrossRectNode_LLLLRLRR

def trigesimalCrossRectNode_LLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLRLL ++ trigesimalCrossRectNode_LLLLRLR

def trigesimalCrossRectNode_LLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLRRRLL ++ trigesimalCrossRects_LLLLLRRRLR

def trigesimalCrossRectNode_LLLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLRRRRR ++ trigesimalCrossRects_LLLLRLLLLL

def trigesimalCrossRectNode_LLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLRRRRL ++ trigesimalCrossRectNode_LLLLRRLRR

def trigesimalCrossRectNode_LLLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLRRLL ++ trigesimalCrossRectNode_LLLLRRLR

def trigesimalCrossRectNode_LLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRLLLLR ++ trigesimalCrossRects_LLLLRLLLRL

def trigesimalCrossRectNode_LLLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRLLRLL ++ trigesimalCrossRects_LLLLRLLRLR

def trigesimalCrossRectNode_LLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRLLLRR ++ trigesimalCrossRectNode_LLLLRRRRR

def trigesimalCrossRectNode_LLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLRRRL ++ trigesimalCrossRectNode_LLLLRRRR

def trigesimalCrossRectNode_LLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLRRL ++ trigesimalCrossRectNode_LLLLRRR

def trigesimalCrossRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLRL ++ trigesimalCrossRectNode_LLLLRR

def trigesimalCrossRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLL ++ trigesimalCrossRectNode_LLLLR

def trigesimalCrossRectNode_LLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRLLRRL ++ trigesimalCrossRects_LLLLRLLRRR

def trigesimalCrossRectNode_LLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRLRLLL ++ trigesimalCrossRects_LLLLRLRLLR

def trigesimalCrossRectNode_LLLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRLLLL ++ trigesimalCrossRectNode_LLLRLLLR

def trigesimalCrossRectNode_LLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRLRLRL ++ trigesimalCrossRects_LLLLRLRLRR

def trigesimalCrossRectNode_LLLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRLRRLR ++ trigesimalCrossRects_LLLLRLRRRL

def trigesimalCrossRectNode_LLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRLRRLL ++ trigesimalCrossRectNode_LLLRLLRRR

def trigesimalCrossRectNode_LLLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRLLRL ++ trigesimalCrossRectNode_LLLRLLRR

def trigesimalCrossRectNode_LLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRLLL ++ trigesimalCrossRectNode_LLLRLLR

def trigesimalCrossRectNode_LLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRLRRRR ++ trigesimalCrossRects_LLLLRRLLLL

def trigesimalCrossRectNode_LLLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRRLLRL ++ trigesimalCrossRects_LLLLRRLLRR

def trigesimalCrossRectNode_LLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRRLLLR ++ trigesimalCrossRectNode_LLLRLRLRR

def trigesimalCrossRectNode_LLLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRLRLL ++ trigesimalCrossRectNode_LLLRLRLR

def trigesimalCrossRectNode_LLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRRLRLL ++ trigesimalCrossRects_LLLLRRLRLR

def trigesimalCrossRectNode_LLLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRRLRRR ++ trigesimalCrossRects_LLLLRRRLLL

def trigesimalCrossRectNode_LLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRRLRRL ++ trigesimalCrossRectNode_LLLRLRRRR

def trigesimalCrossRectNode_LLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRLRRL ++ trigesimalCrossRectNode_LLLRLRRR

def trigesimalCrossRectNode_LLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRLRL ++ trigesimalCrossRectNode_LLLRLRR

def trigesimalCrossRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRLL ++ trigesimalCrossRectNode_LLLRLR

def trigesimalCrossRectNode_LLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRRRLLR ++ trigesimalCrossRects_LLLLRRRLRL

def trigesimalCrossRectNode_LLLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRRRRLL ++ trigesimalCrossRects_LLLLRRRRLR

def trigesimalCrossRectNode_LLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRRRLRR ++ trigesimalCrossRectNode_LLLRRLLRR

def trigesimalCrossRectNode_LLLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRRLLL ++ trigesimalCrossRectNode_LLLRRLLR

def trigesimalCrossRectNode_LLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRRRRRL ++ trigesimalCrossRects_LLLLRRRRRR

def trigesimalCrossRectNode_LLLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLLLLR ++ trigesimalCrossRects_LLLRLLLLRL

def trigesimalCrossRectNode_LLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLLLLL ++ trigesimalCrossRectNode_LLLRRLRRR

def trigesimalCrossRectNode_LLLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRRLRL ++ trigesimalCrossRectNode_LLLRRLRR

def trigesimalCrossRectNode_LLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRRLL ++ trigesimalCrossRectNode_LLLRRLR

def trigesimalCrossRectNode_LLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLLLRR ++ trigesimalCrossRects_LLLRLLLRLL

def trigesimalCrossRectNode_LLLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLLRRL ++ trigesimalCrossRects_LLLRLLLRRR

def trigesimalCrossRectNode_LLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLLRLR ++ trigesimalCrossRectNode_LLLRRRLRR

def trigesimalCrossRectNode_LLLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRRRLL ++ trigesimalCrossRectNode_LLLRRRLR

def trigesimalCrossRectNode_LLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLRLLL ++ trigesimalCrossRects_LLLRLLRLLR

def trigesimalCrossRectNode_LLLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLRLRR ++ trigesimalCrossRects_LLLRLLRRLL

def trigesimalCrossRectNode_LLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLRLRL ++ trigesimalCrossRectNode_LLLRRRRRR

def trigesimalCrossRectNode_LLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRRRRL ++ trigesimalCrossRectNode_LLLRRRRR

def trigesimalCrossRectNode_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRRRL ++ trigesimalCrossRectNode_LLLRRRR

def trigesimalCrossRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRRL ++ trigesimalCrossRectNode_LLLRRR

def trigesimalCrossRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRL ++ trigesimalCrossRectNode_LLLRR

def trigesimalCrossRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLL ++ trigesimalCrossRectNode_LLLR

def trigesimalCrossRectNode_LLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLRRLR ++ trigesimalCrossRects_LLLRLLRRRL

def trigesimalCrossRectNode_LLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLRRRR ++ trigesimalCrossRects_LLLRLRLLLL

def trigesimalCrossRectNode_LLRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLLLLL ++ trigesimalCrossRectNode_LLRLLLLR

def trigesimalCrossRectNode_LLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLRLLLR ++ trigesimalCrossRects_LLLRLRLLRL

def trigesimalCrossRectNode_LLRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLRLRLL ++ trigesimalCrossRects_LLLRLRLRLR

def trigesimalCrossRectNode_LLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLRLLRR ++ trigesimalCrossRectNode_LLRLLLRRR

def trigesimalCrossRectNode_LLRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLLLRL ++ trigesimalCrossRectNode_LLRLLLRR

def trigesimalCrossRectNode_LLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLLLL ++ trigesimalCrossRectNode_LLRLLLR

def trigesimalCrossRectNode_LLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLRLRRL ++ trigesimalCrossRects_LLLRLRLRRR

def trigesimalCrossRectNode_LLRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLRRLLR ++ trigesimalCrossRects_LLLRLRRLRL

def trigesimalCrossRectNode_LLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLRRLLL ++ trigesimalCrossRectNode_LLRLLRLRR

def trigesimalCrossRectNode_LLRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLLRLL ++ trigesimalCrossRectNode_LLRLLRLR

def trigesimalCrossRectNode_LLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLRRLRR ++ trigesimalCrossRects_LLLRLRRRLL

def trigesimalCrossRectNode_LLRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLRRRRL ++ trigesimalCrossRects_LLLRLRRRRR

def trigesimalCrossRectNode_LLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLRRRLR ++ trigesimalCrossRectNode_LLRLLRRRR

def trigesimalCrossRectNode_LLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLLRRL ++ trigesimalCrossRectNode_LLRLLRRR

def trigesimalCrossRectNode_LLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLLRL ++ trigesimalCrossRectNode_LLRLLRR

def trigesimalCrossRectNode_LLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLLL ++ trigesimalCrossRectNode_LLRLLR

def trigesimalCrossRectNode_LLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLLLLL ++ trigesimalCrossRects_LLLRRLLLLR

def trigesimalCrossRectNode_LLRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLLLRR ++ trigesimalCrossRects_LLLRRLLRLL

def trigesimalCrossRectNode_LLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLLLRL ++ trigesimalCrossRectNode_LLRLRLLRR

def trigesimalCrossRectNode_LLRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLRLLL ++ trigesimalCrossRectNode_LLRLRLLR

def trigesimalCrossRectNode_LLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLLRLR ++ trigesimalCrossRects_LLLRRLLRRL

def trigesimalCrossRectNode_LLRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLRLLL ++ trigesimalCrossRects_LLLRRLRLLR

def trigesimalCrossRectNode_LLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLLRRR ++ trigesimalCrossRectNode_LLRLRLRRR

def trigesimalCrossRectNode_LLRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLRLRL ++ trigesimalCrossRectNode_LLRLRLRR

def trigesimalCrossRectNode_LLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLRLL ++ trigesimalCrossRectNode_LLRLRLR

def trigesimalCrossRectNode_LLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLRLRL ++ trigesimalCrossRects_LLLRRLRLRR

def trigesimalCrossRectNode_LLRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLRRLR ++ trigesimalCrossRects_LLLRRLRRRL

def trigesimalCrossRectNode_LLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLRRLL ++ trigesimalCrossRectNode_LLRLRRLRR

def trigesimalCrossRectNode_LLRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLRRLL ++ trigesimalCrossRectNode_LLRLRRLR

def trigesimalCrossRectNode_LLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLRRRR ++ trigesimalCrossRects_LLLRRRLLLL

def trigesimalCrossRectNode_LLRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRRLLRL ++ trigesimalCrossRects_LLLRRRLLRR

def trigesimalCrossRectNode_LLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRRLLLR ++ trigesimalCrossRectNode_LLRLRRRRR

def trigesimalCrossRectNode_LLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLRRRL ++ trigesimalCrossRectNode_LLRLRRRR

def trigesimalCrossRectNode_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLRRL ++ trigesimalCrossRectNode_LLRLRRR

def trigesimalCrossRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLRL ++ trigesimalCrossRectNode_LLRLRR

def trigesimalCrossRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLL ++ trigesimalCrossRectNode_LLRLR

def trigesimalCrossRectNode_LLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRRLRLL ++ trigesimalCrossRects_LLLRRRLRLR

def trigesimalCrossRectNode_LLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRRLRRL ++ trigesimalCrossRects_LLLRRRLRRR

def trigesimalCrossRectNode_LLRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRLLLL ++ trigesimalCrossRectNode_LLRRLLLR

def trigesimalCrossRectNode_LLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRRRLLL ++ trigesimalCrossRects_LLLRRRRLLR

def trigesimalCrossRectNode_LLRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRRRLRR ++ trigesimalCrossRects_LLLRRRRRLL

def trigesimalCrossRectNode_LLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRRRLRL ++ trigesimalCrossRectNode_LLRRLLRRR

def trigesimalCrossRectNode_LLRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRLLRL ++ trigesimalCrossRectNode_LLRRLLRR

def trigesimalCrossRectNode_LLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRLLL ++ trigesimalCrossRectNode_LLRRLLR

def trigesimalCrossRectNode_LLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRRRRLR ++ trigesimalCrossRects_LLLRRRRRRL

def trigesimalCrossRectNode_LLRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLLLLL ++ trigesimalCrossRects_LLRLLLLLLR

def trigesimalCrossRectNode_LLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRRRRRR ++ trigesimalCrossRectNode_LLRRLRLRR

def trigesimalCrossRectNode_LLRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRLRLL ++ trigesimalCrossRectNode_LLRRLRLR

def trigesimalCrossRectNode_LLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLLLRL ++ trigesimalCrossRects_LLRLLLLLRR

def trigesimalCrossRectNode_LLRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLLRLR ++ trigesimalCrossRects_LLRLLLLRRL

def trigesimalCrossRectNode_LLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLLRLL ++ trigesimalCrossRectNode_LLRRLRRRR

def trigesimalCrossRectNode_LLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRLRRL ++ trigesimalCrossRectNode_LLRRLRRR

def trigesimalCrossRectNode_LLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRLRL ++ trigesimalCrossRectNode_LLRRLRR

def trigesimalCrossRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRLL ++ trigesimalCrossRectNode_LLRRLR

def trigesimalCrossRectNode_LLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLLRRR ++ trigesimalCrossRects_LLRLLLRLLL

def trigesimalCrossRectNode_LLRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLRLRL ++ trigesimalCrossRects_LLRLLLRLRR

def trigesimalCrossRectNode_LLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLRLLR ++ trigesimalCrossRectNode_LLRRRLLRR

def trigesimalCrossRectNode_LLRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRRLLL ++ trigesimalCrossRectNode_LLRRRLLR

def trigesimalCrossRectNode_LLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLRRLL ++ trigesimalCrossRects_LLRLLLRRLR

def trigesimalCrossRectNode_LLRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLRRRR ++ trigesimalCrossRects_LLRLLRLLLL

def trigesimalCrossRectNode_LLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLRRRL ++ trigesimalCrossRectNode_LLRRRLRRR

def trigesimalCrossRectNode_LLRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRRLRL ++ trigesimalCrossRectNode_LLRRRLRR

def trigesimalCrossRectNode_LLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRRLL ++ trigesimalCrossRectNode_LLRRRLR

def trigesimalCrossRectNode_LLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLRLLLR ++ trigesimalCrossRects_LLRLLRLLRL

def trigesimalCrossRectNode_LLRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLRLRLL ++ trigesimalCrossRects_LLRLLRLRLR

def trigesimalCrossRectNode_LLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLRLLRR ++ trigesimalCrossRectNode_LLRRRRLRR

def trigesimalCrossRectNode_LLRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRRRLL ++ trigesimalCrossRectNode_LLRRRRLR

def trigesimalCrossRectNode_LLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLRLRRL ++ trigesimalCrossRects_LLRLLRLRRR

def trigesimalCrossRectNode_LLRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLRRLLR ++ trigesimalCrossRects_LLRLLRRLRL

def trigesimalCrossRectNode_LLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLRRLLL ++ trigesimalCrossRectNode_LLRRRRRRR

def trigesimalCrossRectNode_LLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRRRRL ++ trigesimalCrossRectNode_LLRRRRRR

def trigesimalCrossRectNode_LLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRRRL ++ trigesimalCrossRectNode_LLRRRRR

def trigesimalCrossRectNode_LLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRRL ++ trigesimalCrossRectNode_LLRRRR

def trigesimalCrossRectNode_LLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRL ++ trigesimalCrossRectNode_LLRRR

def trigesimalCrossRectNode_LLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRL ++ trigesimalCrossRectNode_LLRR

def trigesimalCrossRectNode_LL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLL ++ trigesimalCrossRectNode_LLR

def trigesimalCrossRectNode_LRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLRRLRR ++ trigesimalCrossRects_LLRLLRRRLL

def trigesimalCrossRectNode_LRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLRRRLR ++ trigesimalCrossRects_LLRLLRRRRL

def trigesimalCrossRectNode_LRLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLLLLL ++ trigesimalCrossRectNode_LRLLLLLR

def trigesimalCrossRectNode_LRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLRRRRR ++ trigesimalCrossRects_LLRLRLLLLL

def trigesimalCrossRectNode_LRLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRLLLRL ++ trigesimalCrossRects_LLRLRLLLRR

def trigesimalCrossRectNode_LRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRLLLLR ++ trigesimalCrossRectNode_LRLLLLRRR

def trigesimalCrossRectNode_LRLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLLLRL ++ trigesimalCrossRectNode_LRLLLLRR

def trigesimalCrossRectNode_LRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLLLL ++ trigesimalCrossRectNode_LRLLLLR

def trigesimalCrossRectNode_LRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRLLRLL ++ trigesimalCrossRects_LLRLRLLRLR

def trigesimalCrossRectNode_LRLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRLLRRR ++ trigesimalCrossRects_LLRLRLRLLL

def trigesimalCrossRectNode_LRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRLLRRL ++ trigesimalCrossRectNode_LRLLLRLRR

def trigesimalCrossRectNode_LRLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLLRLL ++ trigesimalCrossRectNode_LRLLLRLR

def trigesimalCrossRectNode_LRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRLRLLR ++ trigesimalCrossRects_LLRLRLRLRL

def trigesimalCrossRectNode_LRLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRLRRLL ++ trigesimalCrossRects_LLRLRLRRLR

def trigesimalCrossRectNode_LRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRLRLRR ++ trigesimalCrossRectNode_LRLLLRRRR

def trigesimalCrossRectNode_LRLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLLRRL ++ trigesimalCrossRectNode_LRLLLRRR

def trigesimalCrossRectNode_LRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLLRL ++ trigesimalCrossRectNode_LRLLLRR

def trigesimalCrossRectNode_LRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLLL ++ trigesimalCrossRectNode_LRLLLR

def trigesimalCrossRectNode_LRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRLRRRL ++ trigesimalCrossRects_LLRLRLRRRR

def trigesimalCrossRectNode_LRLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRLLLR ++ trigesimalCrossRects_LLRLRRLLRL

def trigesimalCrossRectNode_LRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRLLLL ++ trigesimalCrossRectNode_LRLLRLLRR

def trigesimalCrossRectNode_LRLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLRLLL ++ trigesimalCrossRectNode_LRLLRLLR

def trigesimalCrossRectNode_LRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRLLRR ++ trigesimalCrossRects_LLRLRRLRLL

def trigesimalCrossRectNode_LRLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRLRRL ++ trigesimalCrossRects_LLRLRRLRRR

def trigesimalCrossRectNode_LRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRLRLR ++ trigesimalCrossRectNode_LRLLRLRRR

def trigesimalCrossRectNode_LRLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLRLRL ++ trigesimalCrossRectNode_LRLLRLRR

def trigesimalCrossRectNode_LRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLRLL ++ trigesimalCrossRectNode_LRLLRLR

def trigesimalCrossRectNode_LRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRRLLL ++ trigesimalCrossRects_LLRLRRRLLR

def trigesimalCrossRectNode_LRLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRRLRR ++ trigesimalCrossRects_LLRLRRRRLL

def trigesimalCrossRectNode_LRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRRLRL ++ trigesimalCrossRectNode_LRLLRRLRR

def trigesimalCrossRectNode_LRLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLRRLL ++ trigesimalCrossRectNode_LRLLRRLR

def trigesimalCrossRectNode_LRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRRRLR ++ trigesimalCrossRects_LLRLRRRRRL

def trigesimalCrossRectNode_LRLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLLLLLL ++ trigesimalCrossRects_LLRRLLLLLR

def trigesimalCrossRectNode_LRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRRRRR ++ trigesimalCrossRectNode_LRLLRRRRR

def trigesimalCrossRectNode_LRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLRRRL ++ trigesimalCrossRectNode_LRLLRRRR

def trigesimalCrossRectNode_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLRRL ++ trigesimalCrossRectNode_LRLLRRR

def trigesimalCrossRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLRL ++ trigesimalCrossRectNode_LRLLRR

def trigesimalCrossRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLL ++ trigesimalCrossRectNode_LRLLR

def trigesimalCrossRectNode_LRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLLLLRL ++ trigesimalCrossRects_LLRRLLLLRR

def trigesimalCrossRectNode_LRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLLLRLL ++ trigesimalCrossRects_LLRRLLLRLR

def trigesimalCrossRectNode_LRLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRLLLL ++ trigesimalCrossRectNode_LRLRLLLR

def trigesimalCrossRectNode_LRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLLLRRL ++ trigesimalCrossRects_LLRRLLLRRR

def trigesimalCrossRectNode_LRLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLLRLLR ++ trigesimalCrossRects_LLRRLLRLRL

def trigesimalCrossRectNode_LRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLLRLLL ++ trigesimalCrossRectNode_LRLRLLRRR

def trigesimalCrossRectNode_LRLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRLLRL ++ trigesimalCrossRectNode_LRLRLLRR

def trigesimalCrossRectNode_LRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRLLL ++ trigesimalCrossRectNode_LRLRLLR

def trigesimalCrossRectNode_LRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLLRLRR ++ trigesimalCrossRects_LLRRLLRRLL

def trigesimalCrossRectNode_LRLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLLRRRL ++ trigesimalCrossRects_LLRRLLRRRR

def trigesimalCrossRectNode_LRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLLRRLR ++ trigesimalCrossRectNode_LRLRLRLRR

def trigesimalCrossRectNode_LRLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRLRLL ++ trigesimalCrossRectNode_LRLRLRLR

def trigesimalCrossRectNode_LRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRLLLL ++ trigesimalCrossRects_LLRRLRLLLR

def trigesimalCrossRectNode_LRLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRLLRR ++ trigesimalCrossRects_LLRRLRLRLL

def trigesimalCrossRectNode_LRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRLLRL ++ trigesimalCrossRectNode_LRLRLRRRR

def trigesimalCrossRectNode_LRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRLRRL ++ trigesimalCrossRectNode_LRLRLRRR

def trigesimalCrossRectNode_LRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRLRL ++ trigesimalCrossRectNode_LRLRLRR

def trigesimalCrossRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRLL ++ trigesimalCrossRectNode_LRLRLR

def trigesimalCrossRectNode_LRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRLRLR ++ trigesimalCrossRects_LLRRLRLRRL

def trigesimalCrossRectNode_LRLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRRLLL ++ trigesimalCrossRects_LLRRLRRLLR

def trigesimalCrossRectNode_LRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRLRRR ++ trigesimalCrossRectNode_LRLRRLLRR

def trigesimalCrossRectNode_LRLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRRLLL ++ trigesimalCrossRectNode_LRLRRLLR

def trigesimalCrossRectNode_LRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRRLRL ++ trigesimalCrossRects_LLRRLRRLRR

def trigesimalCrossRectNode_LRLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRRRLR ++ trigesimalCrossRects_LLRRLRRRRL

def trigesimalCrossRectNode_LRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRRRLL ++ trigesimalCrossRectNode_LRLRRLRRR

def trigesimalCrossRectNode_LRLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRRLRL ++ trigesimalCrossRectNode_LRLRRLRR

def trigesimalCrossRectNode_LRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRRLL ++ trigesimalCrossRectNode_LRLRRLR

def trigesimalCrossRectNode_LRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRRRRR ++ trigesimalCrossRects_LLRRRLLLLL

def trigesimalCrossRectNode_LRLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRLLLRL ++ trigesimalCrossRects_LLRRRLLLRR

def trigesimalCrossRectNode_LRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRLLLLR ++ trigesimalCrossRectNode_LRLRRRLRR

def trigesimalCrossRectNode_LRLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRRRLL ++ trigesimalCrossRectNode_LRLRRRLR

def trigesimalCrossRectNode_LRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRLLRLL ++ trigesimalCrossRects_LLRRRLLRLR

def trigesimalCrossRectNode_LRLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRLLRRR ++ trigesimalCrossRects_LLRRRLRLLL

def trigesimalCrossRectNode_LRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRLLRRL ++ trigesimalCrossRectNode_LRLRRRRRR

def trigesimalCrossRectNode_LRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRRRRL ++ trigesimalCrossRectNode_LRLRRRRR

def trigesimalCrossRectNode_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRRRL ++ trigesimalCrossRectNode_LRLRRRR

def trigesimalCrossRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRRL ++ trigesimalCrossRectNode_LRLRRR

def trigesimalCrossRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRL ++ trigesimalCrossRectNode_LRLRR

def trigesimalCrossRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLL ++ trigesimalCrossRectNode_LRLR

def trigesimalCrossRectNode_LRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRLRLLR ++ trigesimalCrossRects_LLRRRLRLRL

def trigesimalCrossRectNode_LRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRLRLRR ++ trigesimalCrossRects_LLRRRLRRLL

def trigesimalCrossRectNode_LRRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLLLLL ++ trigesimalCrossRectNode_LRRLLLLR

def trigesimalCrossRectNode_LRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRLRRLR ++ trigesimalCrossRects_LLRRRLRRRL

def trigesimalCrossRectNode_LRRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRLLLL ++ trigesimalCrossRects_LLRRRRLLLR

def trigesimalCrossRectNode_LRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRLRRRR ++ trigesimalCrossRectNode_LRRLLLRRR

def trigesimalCrossRectNode_LRRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLLLRL ++ trigesimalCrossRectNode_LRRLLLRR

def trigesimalCrossRectNode_LRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLLLL ++ trigesimalCrossRectNode_LRRLLLR

def trigesimalCrossRectNode_LRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRLLRL ++ trigesimalCrossRects_LLRRRRLLRR

def trigesimalCrossRectNode_LRRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRLRLR ++ trigesimalCrossRects_LLRRRRLRRL

def trigesimalCrossRectNode_LRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRLRLL ++ trigesimalCrossRectNode_LRRLLRLRR

def trigesimalCrossRectNode_LRRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLLRLL ++ trigesimalCrossRectNode_LRRLLRLR

def trigesimalCrossRectNode_LRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRLRRR ++ trigesimalCrossRects_LLRRRRRLLL

def trigesimalCrossRectNode_LRRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRRLRL ++ trigesimalCrossRects_LLRRRRRLRR

def trigesimalCrossRectNode_LRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRRLLR ++ trigesimalCrossRectNode_LRRLLRRRR

def trigesimalCrossRectNode_LRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLLRRL ++ trigesimalCrossRectNode_LRRLLRRR

def trigesimalCrossRectNode_LRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLLRL ++ trigesimalCrossRectNode_LRRLLRR

def trigesimalCrossRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLLL ++ trigesimalCrossRectNode_LRRLLR

def trigesimalCrossRectNode_LRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRRRLL ++ trigesimalCrossRects_LLRRRRRRLR

def trigesimalCrossRectNode_LRRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRRRRR ++ trigesimalCrossRects_LRLLLLLLLL

def trigesimalCrossRectNode_LRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRRRRL ++ trigesimalCrossRectNode_LRRLRLLRR

def trigesimalCrossRectNode_LRRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLRLLL ++ trigesimalCrossRectNode_LRRLRLLR

def trigesimalCrossRectNode_LRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLLLLLR ++ trigesimalCrossRects_LRLLLLLLRL

def trigesimalCrossRectNode_LRRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLLLRLL ++ trigesimalCrossRects_LRLLLLLRLR

def trigesimalCrossRectNode_LRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLLLLRR ++ trigesimalCrossRectNode_LRRLRLRRR

def trigesimalCrossRectNode_LRRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLRLRL ++ trigesimalCrossRectNode_LRRLRLRR

def trigesimalCrossRectNode_LRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLRLL ++ trigesimalCrossRectNode_LRRLRLR

def trigesimalCrossRectNode_LRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLLLRRL ++ trigesimalCrossRects_LRLLLLLRRR

def trigesimalCrossRectNode_LRRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLLRLLR ++ trigesimalCrossRects_LRLLLLRLRL

def trigesimalCrossRectNode_LRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLLRLLL ++ trigesimalCrossRectNode_LRRLRRLRR

def trigesimalCrossRectNode_LRRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLRRLL ++ trigesimalCrossRectNode_LRRLRRLR

def trigesimalCrossRectNode_LRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLLRLRR ++ trigesimalCrossRects_LRLLLLRRLL

def trigesimalCrossRectNode_LRRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLLRRRL ++ trigesimalCrossRects_LRLLLLRRRR

def trigesimalCrossRectNode_LRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLLRRLR ++ trigesimalCrossRectNode_LRRLRRRRR

def trigesimalCrossRectNode_LRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLRRRL ++ trigesimalCrossRectNode_LRRLRRRR

def trigesimalCrossRectNode_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLRRL ++ trigesimalCrossRectNode_LRRLRRR

def trigesimalCrossRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLRL ++ trigesimalCrossRectNode_LRRLRR

def trigesimalCrossRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLL ++ trigesimalCrossRectNode_LRRLR

def trigesimalCrossRectNode_LRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLRLLLL ++ trigesimalCrossRects_LRLLLRLLLR

def trigesimalCrossRectNode_LRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLRLLRL ++ trigesimalCrossRects_LRLLLRLLRR

def trigesimalCrossRectNode_LRRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRLLLL ++ trigesimalCrossRectNode_LRRRLLLR

def trigesimalCrossRectNode_LRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLRLRLL ++ trigesimalCrossRects_LRLLLRLRLR

def trigesimalCrossRectNode_LRRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLRLRRR ++ trigesimalCrossRects_LRLLLRRLLL

def trigesimalCrossRectNode_LRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLRLRRL ++ trigesimalCrossRectNode_LRRRLLRRR

def trigesimalCrossRectNode_LRRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRLLRL ++ trigesimalCrossRectNode_LRRRLLRR

def trigesimalCrossRectNode_LRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRLLL ++ trigesimalCrossRectNode_LRRRLLR

def trigesimalCrossRectNode_LRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLRRLLR ++ trigesimalCrossRects_LRLLLRRLRL

def trigesimalCrossRectNode_LRRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLRRRLL ++ trigesimalCrossRects_LRLLLRRRLR

def trigesimalCrossRectNode_LRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLRRLRR ++ trigesimalCrossRectNode_LRRRLRLRR

def trigesimalCrossRectNode_LRRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRLRLL ++ trigesimalCrossRectNode_LRRRLRLR

def trigesimalCrossRectNode_LRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLRRRRL ++ trigesimalCrossRects_LRLLLRRRRR

def trigesimalCrossRectNode_LRRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLLLLR ++ trigesimalCrossRects_LRLLRLLLRL

def trigesimalCrossRectNode_LRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLLLLL ++ trigesimalCrossRectNode_LRRRLRRRR

def trigesimalCrossRectNode_LRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRLRRL ++ trigesimalCrossRectNode_LRRRLRRR

def trigesimalCrossRectNode_LRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRLRL ++ trigesimalCrossRectNode_LRRRLRR

def trigesimalCrossRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRLL ++ trigesimalCrossRectNode_LRRRLR

def trigesimalCrossRectNode_LRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLLLRR ++ trigesimalCrossRects_LRLLRLLRLL

def trigesimalCrossRectNode_LRRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLLRRL ++ trigesimalCrossRects_LRLLRLLRRR

def trigesimalCrossRectNode_LRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLLRLR ++ trigesimalCrossRectNode_LRRRRLLRR

def trigesimalCrossRectNode_LRRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRRLLL ++ trigesimalCrossRectNode_LRRRRLLR

def trigesimalCrossRectNode_LRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLRLLL ++ trigesimalCrossRects_LRLLRLRLLR

def trigesimalCrossRectNode_LRRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLRLRR ++ trigesimalCrossRects_LRLLRLRRLL

def trigesimalCrossRectNode_LRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLRLRL ++ trigesimalCrossRectNode_LRRRRLRRR

def trigesimalCrossRectNode_LRRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRRLRL ++ trigesimalCrossRectNode_LRRRRLRR

def trigesimalCrossRectNode_LRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRRLL ++ trigesimalCrossRectNode_LRRRRLR

def trigesimalCrossRectNode_LRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLRRLR ++ trigesimalCrossRects_LRLLRLRRRL

def trigesimalCrossRectNode_LRRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRRLLLL ++ trigesimalCrossRects_LRLLRRLLLR

def trigesimalCrossRectNode_LRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLRRRR ++ trigesimalCrossRectNode_LRRRRRLRR

def trigesimalCrossRectNode_LRRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRRRLL ++ trigesimalCrossRectNode_LRRRRRLR

def trigesimalCrossRectNode_LRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRRLLRL ++ trigesimalCrossRects_LRLLRRLLRR

def trigesimalCrossRectNode_LRRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRRLRLR ++ trigesimalCrossRects_LRLLRRLRRL

def trigesimalCrossRectNode_LRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRRLRLL ++ trigesimalCrossRectNode_LRRRRRRRR

def trigesimalCrossRectNode_LRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRRRRL ++ trigesimalCrossRectNode_LRRRRRRR

def trigesimalCrossRectNode_LRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRRRL ++ trigesimalCrossRectNode_LRRRRRR

def trigesimalCrossRectNode_LRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRRL ++ trigesimalCrossRectNode_LRRRRR

def trigesimalCrossRectNode_LRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRL ++ trigesimalCrossRectNode_LRRRR

def trigesimalCrossRectNode_LRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRL ++ trigesimalCrossRectNode_LRRR

def trigesimalCrossRectNode_LR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRL ++ trigesimalCrossRectNode_LRR

def trigesimalCrossRectNode_L : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LL ++ trigesimalCrossRectNode_LR

def trigesimalCrossRectNode_RLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRRLRRR ++ trigesimalCrossRects_LRLLRRRLLL

def trigesimalCrossRectNode_RLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRRRLLR ++ trigesimalCrossRects_LRLLRRRLRL

def trigesimalCrossRectNode_RLLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLLLLL ++ trigesimalCrossRectNode_RLLLLLLR

def trigesimalCrossRectNode_RLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRRRLRR ++ trigesimalCrossRects_LRLLRRRRLL

def trigesimalCrossRectNode_RLLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRRRRRL ++ trigesimalCrossRects_LRLLRRRRRR

def trigesimalCrossRectNode_RLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRRRRLR ++ trigesimalCrossRectNode_RLLLLLRRR

def trigesimalCrossRectNode_RLLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLLLRL ++ trigesimalCrossRectNode_RLLLLLRR

def trigesimalCrossRectNode_RLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLLLL ++ trigesimalCrossRectNode_RLLLLLR

def trigesimalCrossRectNode_RLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLLLLLL ++ trigesimalCrossRects_LRLRLLLLLR

def trigesimalCrossRectNode_RLLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLLLLRR ++ trigesimalCrossRects_LRLRLLLRLL

def trigesimalCrossRectNode_RLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLLLLRL ++ trigesimalCrossRectNode_RLLLLRLRR

def trigesimalCrossRectNode_RLLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLLRLL ++ trigesimalCrossRectNode_RLLLLRLR

def trigesimalCrossRectNode_RLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLLLRLR ++ trigesimalCrossRects_LRLRLLLRRL

def trigesimalCrossRectNode_RLLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLLRLLL ++ trigesimalCrossRects_LRLRLLRLLR

def trigesimalCrossRectNode_RLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLLLRRR ++ trigesimalCrossRectNode_RLLLLRRRR

def trigesimalCrossRectNode_RLLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLLRRL ++ trigesimalCrossRectNode_RLLLLRRR

def trigesimalCrossRectNode_RLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLLRL ++ trigesimalCrossRectNode_RLLLLRR

def trigesimalCrossRectNode_RLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLLL ++ trigesimalCrossRectNode_RLLLLR

def trigesimalCrossRectNode_RLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLLRLRL ++ trigesimalCrossRects_LRLRLLRLRR

def trigesimalCrossRectNode_RLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLLRRLL ++ trigesimalCrossRects_LRLRLLRRLR

def trigesimalCrossRectNode_RLLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLRLLL ++ trigesimalCrossRectNode_RLLLRLLR

def trigesimalCrossRectNode_RLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLLRRRL ++ trigesimalCrossRects_LRLRLLRRRR

def trigesimalCrossRectNode_RLLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRLLLR ++ trigesimalCrossRects_LRLRLRLLRL

def trigesimalCrossRectNode_RLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRLLLL ++ trigesimalCrossRectNode_RLLLRLRRR

def trigesimalCrossRectNode_RLLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLRLRL ++ trigesimalCrossRectNode_RLLLRLRR

def trigesimalCrossRectNode_RLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLRLL ++ trigesimalCrossRectNode_RLLLRLR

def trigesimalCrossRectNode_RLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRLLRR ++ trigesimalCrossRects_LRLRLRLRLL

def trigesimalCrossRectNode_RLLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRLRRL ++ trigesimalCrossRects_LRLRLRLRRR

def trigesimalCrossRectNode_RLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRLRLR ++ trigesimalCrossRectNode_RLLLRRLRR

def trigesimalCrossRectNode_RLLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLRRLL ++ trigesimalCrossRectNode_RLLLRRLR

def trigesimalCrossRectNode_RLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRRLLL ++ trigesimalCrossRects_LRLRLRRLLR

def trigesimalCrossRectNode_RLLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRRLRR ++ trigesimalCrossRects_LRLRLRRRLL

def trigesimalCrossRectNode_RLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRRLRL ++ trigesimalCrossRectNode_RLLLRRRRR

def trigesimalCrossRectNode_RLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLRRRL ++ trigesimalCrossRectNode_RLLLRRRR

def trigesimalCrossRectNode_RLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLRRL ++ trigesimalCrossRectNode_RLLLRRR

def trigesimalCrossRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLRL ++ trigesimalCrossRectNode_RLLLRR

def trigesimalCrossRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLL ++ trigesimalCrossRectNode_RLLLR

def trigesimalCrossRectNode_RLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRRRLR ++ trigesimalCrossRects_LRLRLRRRRL

def trigesimalCrossRectNode_RLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRRRRR ++ trigesimalCrossRects_LRLRRLLLLL

def trigesimalCrossRectNode_RLLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRLLLL ++ trigesimalCrossRectNode_RLLRLLLR

def trigesimalCrossRectNode_RLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRLLLLR ++ trigesimalCrossRects_LRLRRLLLRL

def trigesimalCrossRectNode_RLLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRLLRLL ++ trigesimalCrossRects_LRLRRLLRLR

def trigesimalCrossRectNode_RLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRLLLRR ++ trigesimalCrossRectNode_RLLRLLRRR

def trigesimalCrossRectNode_RLLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRLLRL ++ trigesimalCrossRectNode_RLLRLLRR

def trigesimalCrossRectNode_RLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRLLL ++ trigesimalCrossRectNode_RLLRLLR

def trigesimalCrossRectNode_RLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRLLRRL ++ trigesimalCrossRects_LRLRRLLRRR

def trigesimalCrossRectNode_RLLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRLRLLR ++ trigesimalCrossRects_LRLRRLRLRL

def trigesimalCrossRectNode_RLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRLRLLL ++ trigesimalCrossRectNode_RLLRLRLRR

def trigesimalCrossRectNode_RLLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRLRLL ++ trigesimalCrossRectNode_RLLRLRLR

def trigesimalCrossRectNode_RLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRLRLRR ++ trigesimalCrossRects_LRLRRLRRLL

def trigesimalCrossRectNode_RLLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRLRRRL ++ trigesimalCrossRects_LRLRRLRRRR

def trigesimalCrossRectNode_RLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRLRRLR ++ trigesimalCrossRectNode_RLLRLRRRR

def trigesimalCrossRectNode_RLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRLRRL ++ trigesimalCrossRectNode_RLLRLRRR

def trigesimalCrossRectNode_RLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRLRL ++ trigesimalCrossRectNode_RLLRLRR

def trigesimalCrossRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRLL ++ trigesimalCrossRectNode_RLLRLR

def trigesimalCrossRectNode_RLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRLLLL ++ trigesimalCrossRects_LRLRRRLLLR

def trigesimalCrossRectNode_RLLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRLLRR ++ trigesimalCrossRects_LRLRRRLRLL

def trigesimalCrossRectNode_RLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRLLRL ++ trigesimalCrossRectNode_RLLRRLLRR

def trigesimalCrossRectNode_RLLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRRLLL ++ trigesimalCrossRectNode_RLLRRLLR

def trigesimalCrossRectNode_RLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRLRLR ++ trigesimalCrossRects_LRLRRRLRRL

def trigesimalCrossRectNode_RLLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRRLLL ++ trigesimalCrossRects_LRLRRRRLLR

def trigesimalCrossRectNode_RLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRLRRR ++ trigesimalCrossRectNode_RLLRRLRRR

def trigesimalCrossRectNode_RLLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRRLRL ++ trigesimalCrossRectNode_RLLRRLRR

def trigesimalCrossRectNode_RLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRRLL ++ trigesimalCrossRectNode_RLLRRLR

def trigesimalCrossRectNode_RLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRRLRL ++ trigesimalCrossRects_LRLRRRRLRR

def trigesimalCrossRectNode_RLLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRRRLR ++ trigesimalCrossRects_LRLRRRRRRL

def trigesimalCrossRectNode_RLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRRRLL ++ trigesimalCrossRectNode_RLLRRRLRR

def trigesimalCrossRectNode_RLLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRRRLL ++ trigesimalCrossRectNode_RLLRRRLR

def trigesimalCrossRectNode_RLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRRRRR ++ trigesimalCrossRects_LRRLLLLLLL

def trigesimalCrossRectNode_RLLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLLLLRL ++ trigesimalCrossRects_LRRLLLLLRR

def trigesimalCrossRectNode_RLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLLLLLR ++ trigesimalCrossRectNode_RLLRRRRRR

def trigesimalCrossRectNode_RLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRRRRL ++ trigesimalCrossRectNode_RLLRRRRR

def trigesimalCrossRectNode_RLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRRRL ++ trigesimalCrossRectNode_RLLRRRR

def trigesimalCrossRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRRL ++ trigesimalCrossRectNode_RLLRRR

def trigesimalCrossRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRL ++ trigesimalCrossRectNode_RLLRR

def trigesimalCrossRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLL ++ trigesimalCrossRectNode_RLLR

def trigesimalCrossRectNode_RLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLLLRLL ++ trigesimalCrossRects_LRRLLLLRLR

def trigesimalCrossRectNode_RLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLLLRRL ++ trigesimalCrossRects_LRRLLLLRRR

def trigesimalCrossRectNode_RLRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLLLLL ++ trigesimalCrossRectNode_RLRLLLLR

def trigesimalCrossRectNode_RLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLLRLLL ++ trigesimalCrossRects_LRRLLLRLLR

def trigesimalCrossRectNode_RLRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLLRLRR ++ trigesimalCrossRects_LRRLLLRRLL

def trigesimalCrossRectNode_RLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLLRLRL ++ trigesimalCrossRectNode_RLRLLLRRR

def trigesimalCrossRectNode_RLRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLLLRL ++ trigesimalCrossRectNode_RLRLLLRR

def trigesimalCrossRectNode_RLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLLLL ++ trigesimalCrossRectNode_RLRLLLR

def trigesimalCrossRectNode_RLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLLRRLR ++ trigesimalCrossRects_LRRLLLRRRL

def trigesimalCrossRectNode_RLRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLRLLLL ++ trigesimalCrossRects_LRRLLRLLLR

def trigesimalCrossRectNode_RLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLLRRRR ++ trigesimalCrossRectNode_RLRLLRLRR

def trigesimalCrossRectNode_RLRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLLRLL ++ trigesimalCrossRectNode_RLRLLRLR

def trigesimalCrossRectNode_RLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLRLLRL ++ trigesimalCrossRects_LRRLLRLLRR

def trigesimalCrossRectNode_RLRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLRLRLR ++ trigesimalCrossRects_LRRLLRLRRL

def trigesimalCrossRectNode_RLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLRLRLL ++ trigesimalCrossRectNode_RLRLLRRRR

def trigesimalCrossRectNode_RLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLLRRL ++ trigesimalCrossRectNode_RLRLLRRR

def trigesimalCrossRectNode_RLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLLRL ++ trigesimalCrossRectNode_RLRLLRR

def trigesimalCrossRectNode_RLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLLL ++ trigesimalCrossRectNode_RLRLLR

def trigesimalCrossRectNode_RLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLRLRRR ++ trigesimalCrossRects_LRRLLRRLLL

def trigesimalCrossRectNode_RLRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLRRLRL ++ trigesimalCrossRects_LRRLLRRLRR

def trigesimalCrossRectNode_RLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLRRLLR ++ trigesimalCrossRectNode_RLRLRLLRR

def trigesimalCrossRectNode_RLRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLRLLL ++ trigesimalCrossRectNode_RLRLRLLR

def trigesimalCrossRectNode_RLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLRRRLL ++ trigesimalCrossRects_LRRLLRRRLR

def trigesimalCrossRectNode_RLRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLRRRRR ++ trigesimalCrossRects_LRRLRLLLLL

def trigesimalCrossRectNode_RLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLRRRRL ++ trigesimalCrossRectNode_RLRLRLRRR

def trigesimalCrossRectNode_RLRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLRLRL ++ trigesimalCrossRectNode_RLRLRLRR

def trigesimalCrossRectNode_RLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLRLL ++ trigesimalCrossRectNode_RLRLRLR

def trigesimalCrossRectNode_RLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRLLLLR ++ trigesimalCrossRects_LRRLRLLLRL

def trigesimalCrossRectNode_RLRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRLLRLL ++ trigesimalCrossRects_LRRLRLLRLR

def trigesimalCrossRectNode_RLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRLLLRR ++ trigesimalCrossRectNode_RLRLRRLRR

def trigesimalCrossRectNode_RLRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLRRLL ++ trigesimalCrossRectNode_RLRLRRLR

def trigesimalCrossRectNode_RLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRLLRRL ++ trigesimalCrossRects_LRRLRLLRRR

def trigesimalCrossRectNode_RLRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRLRLLR ++ trigesimalCrossRects_LRRLRLRLRL

def trigesimalCrossRectNode_RLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRLRLLL ++ trigesimalCrossRectNode_RLRLRRRRR

def trigesimalCrossRectNode_RLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLRRRL ++ trigesimalCrossRectNode_RLRLRRRR

def trigesimalCrossRectNode_RLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLRRL ++ trigesimalCrossRectNode_RLRLRRR

def trigesimalCrossRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLRL ++ trigesimalCrossRectNode_RLRLRR

def trigesimalCrossRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLL ++ trigesimalCrossRectNode_RLRLR

def trigesimalCrossRectNode_RLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRLRLRR ++ trigesimalCrossRects_LRRLRLRRLL

def trigesimalCrossRectNode_RLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRLRRLR ++ trigesimalCrossRects_LRRLRLRRRL

def trigesimalCrossRectNode_RLRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRLLLL ++ trigesimalCrossRectNode_RLRRLLLR

def trigesimalCrossRectNode_RLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRLRRRR ++ trigesimalCrossRects_LRRLRRLLLL

def trigesimalCrossRectNode_RLRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRRLLRL ++ trigesimalCrossRects_LRRLRRLLRR

def trigesimalCrossRectNode_RLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRRLLLR ++ trigesimalCrossRectNode_RLRRLLRRR

def trigesimalCrossRectNode_RLRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRLLRL ++ trigesimalCrossRectNode_RLRRLLRR

def trigesimalCrossRectNode_RLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRLLL ++ trigesimalCrossRectNode_RLRRLLR

def trigesimalCrossRectNode_RLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRRLRLL ++ trigesimalCrossRects_LRRLRRLRLR

def trigesimalCrossRectNode_RLRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRRLRRR ++ trigesimalCrossRects_LRRLRRRLLL

def trigesimalCrossRectNode_RLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRRLRRL ++ trigesimalCrossRectNode_RLRRLRLRR

def trigesimalCrossRectNode_RLRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRLRLL ++ trigesimalCrossRectNode_RLRRLRLR

def trigesimalCrossRectNode_RLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRRRLLR ++ trigesimalCrossRects_LRRLRRRLRL

def trigesimalCrossRectNode_RLRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRRRRLL ++ trigesimalCrossRects_LRRLRRRRLR

def trigesimalCrossRectNode_RLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRRRLRR ++ trigesimalCrossRectNode_RLRRLRRRR

def trigesimalCrossRectNode_RLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRLRRL ++ trigesimalCrossRectNode_RLRRLRRR

def trigesimalCrossRectNode_RLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRLRL ++ trigesimalCrossRectNode_RLRRLRR

def trigesimalCrossRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRLL ++ trigesimalCrossRectNode_RLRRLR

def trigesimalCrossRectNode_RLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRRRRRL ++ trigesimalCrossRects_LRRLRRRRRR

def trigesimalCrossRectNode_RLRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLLLLR ++ trigesimalCrossRects_LRRRLLLLRL

def trigesimalCrossRectNode_RLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLLLLL ++ trigesimalCrossRectNode_RLRRRLLRR

def trigesimalCrossRectNode_RLRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRRLLL ++ trigesimalCrossRectNode_RLRRRLLR

def trigesimalCrossRectNode_RLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLLLRR ++ trigesimalCrossRects_LRRRLLLRLL

def trigesimalCrossRectNode_RLRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLLRRL ++ trigesimalCrossRects_LRRRLLLRRR

def trigesimalCrossRectNode_RLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLLRLR ++ trigesimalCrossRectNode_RLRRRLRRR

def trigesimalCrossRectNode_RLRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRRLRL ++ trigesimalCrossRectNode_RLRRRLRR

def trigesimalCrossRectNode_RLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRRLL ++ trigesimalCrossRectNode_RLRRRLR

def trigesimalCrossRectNode_RLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLRLLL ++ trigesimalCrossRects_LRRRLLRLLR

def trigesimalCrossRectNode_RLRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLRLRR ++ trigesimalCrossRects_LRRRLLRRLL

def trigesimalCrossRectNode_RLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLRLRL ++ trigesimalCrossRectNode_RLRRRRLRR

def trigesimalCrossRectNode_RLRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRRRLL ++ trigesimalCrossRectNode_RLRRRRLR

def trigesimalCrossRectNode_RLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLRRLR ++ trigesimalCrossRects_LRRRLLRRRL

def trigesimalCrossRectNode_RLRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLRLLLL ++ trigesimalCrossRects_LRRRLRLLLR

def trigesimalCrossRectNode_RLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLRRRR ++ trigesimalCrossRectNode_RLRRRRRRR

def trigesimalCrossRectNode_RLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRRRRL ++ trigesimalCrossRectNode_RLRRRRRR

def trigesimalCrossRectNode_RLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRRRL ++ trigesimalCrossRectNode_RLRRRRR

def trigesimalCrossRectNode_RLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRRL ++ trigesimalCrossRectNode_RLRRRR

def trigesimalCrossRectNode_RLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRL ++ trigesimalCrossRectNode_RLRRR

def trigesimalCrossRectNode_RLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRL ++ trigesimalCrossRectNode_RLRR

def trigesimalCrossRectNode_RL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLL ++ trigesimalCrossRectNode_RLR

def trigesimalCrossRectNode_RRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLRLLRL ++ trigesimalCrossRects_LRRRLRLLRR

def trigesimalCrossRectNode_RRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLRLRLL ++ trigesimalCrossRects_LRRRLRLRLR

def trigesimalCrossRectNode_RRLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLLLLL ++ trigesimalCrossRectNode_RRLLLLLR

def trigesimalCrossRectNode_RRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLRLRRL ++ trigesimalCrossRects_LRRRLRLRRR

def trigesimalCrossRectNode_RRLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLRRLLR ++ trigesimalCrossRects_LRRRLRRLRL

def trigesimalCrossRectNode_RRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLRRLLL ++ trigesimalCrossRectNode_RRLLLLRRR

def trigesimalCrossRectNode_RRLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLLLRL ++ trigesimalCrossRectNode_RRLLLLRR

def trigesimalCrossRectNode_RRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLLLL ++ trigesimalCrossRectNode_RRLLLLR

def trigesimalCrossRectNode_RRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLRRLRR ++ trigesimalCrossRects_LRRRLRRRLL

def trigesimalCrossRectNode_RRLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLRRRRL ++ trigesimalCrossRects_LRRRLRRRRR

def trigesimalCrossRectNode_RRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLRRRLR ++ trigesimalCrossRectNode_RRLLLRLRR

def trigesimalCrossRectNode_RRLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLLRLL ++ trigesimalCrossRectNode_RRLLLRLR

def trigesimalCrossRectNode_RRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLLLLL ++ trigesimalCrossRects_LRRRRLLLLR

def trigesimalCrossRectNode_RRLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLLLRR ++ trigesimalCrossRects_LRRRRLLRLL

def trigesimalCrossRectNode_RRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLLLRL ++ trigesimalCrossRectNode_RRLLLRRRR

def trigesimalCrossRectNode_RRLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLLRRL ++ trigesimalCrossRectNode_RRLLLRRR

def trigesimalCrossRectNode_RRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLLRL ++ trigesimalCrossRectNode_RRLLLRR

def trigesimalCrossRectNode_RRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLLL ++ trigesimalCrossRectNode_RRLLLR

def trigesimalCrossRectNode_RRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLLRLR ++ trigesimalCrossRects_LRRRRLLRRL

def trigesimalCrossRectNode_RRLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLRLLL ++ trigesimalCrossRects_LRRRRLRLLR

def trigesimalCrossRectNode_RRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLLRRR ++ trigesimalCrossRectNode_RRLLRLLRR

def trigesimalCrossRectNode_RRLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLRLLL ++ trigesimalCrossRectNode_RRLLRLLR

def trigesimalCrossRectNode_RRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLRLRL ++ trigesimalCrossRects_LRRRRLRLRR

def trigesimalCrossRectNode_RRLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLRRLR ++ trigesimalCrossRects_LRRRRLRRRL

def trigesimalCrossRectNode_RRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLRRLL ++ trigesimalCrossRectNode_RRLLRLRRR

def trigesimalCrossRectNode_RRLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLRLRL ++ trigesimalCrossRectNode_RRLLRLRR

def trigesimalCrossRectNode_RRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLRLL ++ trigesimalCrossRectNode_RRLLRLR

def trigesimalCrossRectNode_RRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLRRRR ++ trigesimalCrossRects_LRRRRRLLLL

def trigesimalCrossRectNode_RRLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRRLLRL ++ trigesimalCrossRects_LRRRRRLLRR

def trigesimalCrossRectNode_RRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRRLLLR ++ trigesimalCrossRectNode_RRLLRRLRR

def trigesimalCrossRectNode_RRLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLRRLL ++ trigesimalCrossRectNode_RRLLRRLR

def trigesimalCrossRectNode_RRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRRLRLL ++ trigesimalCrossRects_LRRRRRLRLR

def trigesimalCrossRectNode_RRLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRRLRRR ++ trigesimalCrossRects_LRRRRRRLLL

def trigesimalCrossRectNode_RRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRRLRRL ++ trigesimalCrossRectNode_RRLLRRRRR

def trigesimalCrossRectNode_RRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLRRRL ++ trigesimalCrossRectNode_RRLLRRRR

def trigesimalCrossRectNode_RRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLRRL ++ trigesimalCrossRectNode_RRLLRRR

def trigesimalCrossRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLRL ++ trigesimalCrossRectNode_RRLLRR

def trigesimalCrossRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLL ++ trigesimalCrossRectNode_RRLLR

def trigesimalCrossRectNode_RRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRRRLLR ++ trigesimalCrossRects_LRRRRRRLRL

def trigesimalCrossRectNode_RRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRRRLRR ++ trigesimalCrossRects_LRRRRRRRLL

def trigesimalCrossRectNode_RRLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRLLLL ++ trigesimalCrossRectNode_RRLRLLLR

def trigesimalCrossRectNode_RRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRRRRLR ++ trigesimalCrossRects_LRRRRRRRRL

def trigesimalCrossRectNode_RRLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLLLLL ++ trigesimalCrossRects_RLLLLLLLLR

def trigesimalCrossRectNode_RRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRRRRRR ++ trigesimalCrossRectNode_RRLRLLRRR

def trigesimalCrossRectNode_RRLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRLLRL ++ trigesimalCrossRectNode_RRLRLLRR

def trigesimalCrossRectNode_RRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRLLL ++ trigesimalCrossRectNode_RRLRLLR

def trigesimalCrossRectNode_RRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLLLRL ++ trigesimalCrossRects_RLLLLLLLRR

def trigesimalCrossRectNode_RRLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLLRLR ++ trigesimalCrossRects_RLLLLLLRRL

def trigesimalCrossRectNode_RRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLLRLL ++ trigesimalCrossRectNode_RRLRLRLRR

def trigesimalCrossRectNode_RRLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRLRLL ++ trigesimalCrossRectNode_RRLRLRLR

def trigesimalCrossRectNode_RRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLLRRR ++ trigesimalCrossRects_RLLLLLRLLL

def trigesimalCrossRectNode_RRLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLRLRL ++ trigesimalCrossRects_RLLLLLRLRR

def trigesimalCrossRectNode_RRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLRLLR ++ trigesimalCrossRectNode_RRLRLRRRR

def trigesimalCrossRectNode_RRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRLRRL ++ trigesimalCrossRectNode_RRLRLRRR

def trigesimalCrossRectNode_RRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRLRL ++ trigesimalCrossRectNode_RRLRLRR

def trigesimalCrossRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRLL ++ trigesimalCrossRectNode_RRLRLR

def trigesimalCrossRectNode_RRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLRRLL ++ trigesimalCrossRects_RLLLLLRRLR

def trigesimalCrossRectNode_RRLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLRRRR ++ trigesimalCrossRects_RLLLLRLLLL

def trigesimalCrossRectNode_RRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLRRRL ++ trigesimalCrossRectNode_RRLRRLLRR

def trigesimalCrossRectNode_RRLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRRLLL ++ trigesimalCrossRectNode_RRLRRLLR

def trigesimalCrossRectNode_RRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLRLLLR ++ trigesimalCrossRects_RLLLLRLLRL

def trigesimalCrossRectNode_RRLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLRLRLL ++ trigesimalCrossRects_RLLLLRLRLR

def trigesimalCrossRectNode_RRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLRLLRR ++ trigesimalCrossRectNode_RRLRRLRRR

def trigesimalCrossRectNode_RRLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRRLRL ++ trigesimalCrossRectNode_RRLRRLRR

def trigesimalCrossRectNode_RRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRRLL ++ trigesimalCrossRectNode_RRLRRLR

def trigesimalCrossRectNode_RRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLRLRRL ++ trigesimalCrossRects_RLLLLRLRRR

def trigesimalCrossRectNode_RRLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLRRLLR ++ trigesimalCrossRects_RLLLLRRLRL

def trigesimalCrossRectNode_RRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLRRLLL ++ trigesimalCrossRectNode_RRLRRRLRR

def trigesimalCrossRectNode_RRLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRRRLL ++ trigesimalCrossRectNode_RRLRRRLR

def trigesimalCrossRectNode_RRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLRRLRR ++ trigesimalCrossRects_RLLLLRRRLL

def trigesimalCrossRectNode_RRLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLRRRRL ++ trigesimalCrossRects_RLLLLRRRRR

def trigesimalCrossRectNode_RRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLRRRLR ++ trigesimalCrossRectNode_RRLRRRRRR

def trigesimalCrossRectNode_RRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRRRRL ++ trigesimalCrossRectNode_RRLRRRRR

def trigesimalCrossRectNode_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRRRL ++ trigesimalCrossRectNode_RRLRRRR

def trigesimalCrossRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRRL ++ trigesimalCrossRectNode_RRLRRR

def trigesimalCrossRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRL ++ trigesimalCrossRectNode_RRLRR

def trigesimalCrossRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLL ++ trigesimalCrossRectNode_RRLR

def trigesimalCrossRectNode_RRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRLLLLL ++ trigesimalCrossRects_RLLLRLLLLR

def trigesimalCrossRectNode_RRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRLLLRL ++ trigesimalCrossRects_RLLLRLLLRR

def trigesimalCrossRectNode_RRRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLLLLL ++ trigesimalCrossRectNode_RRRLLLLR

def trigesimalCrossRectNode_RRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRLLRLL ++ trigesimalCrossRects_RLLLRLLRLR

def trigesimalCrossRectNode_RRRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRLLRRR ++ trigesimalCrossRects_RLLLRLRLLL

def trigesimalCrossRectNode_RRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRLLRRL ++ trigesimalCrossRectNode_RRRLLLRRR

def trigesimalCrossRectNode_RRRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLLLRL ++ trigesimalCrossRectNode_RRRLLLRR

def trigesimalCrossRectNode_RRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLLLL ++ trigesimalCrossRectNode_RRRLLLR

def trigesimalCrossRectNode_RRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRLRLLR ++ trigesimalCrossRects_RLLLRLRLRL

def trigesimalCrossRectNode_RRRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRLRRLL ++ trigesimalCrossRects_RLLLRLRRLR

def trigesimalCrossRectNode_RRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRLRLRR ++ trigesimalCrossRectNode_RRRLLRLRR

def trigesimalCrossRectNode_RRRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLLRLL ++ trigesimalCrossRectNode_RRRLLRLR

def trigesimalCrossRectNode_RRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRLRRRL ++ trigesimalCrossRects_RLLLRLRRRR

def trigesimalCrossRectNode_RRRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRLLLR ++ trigesimalCrossRects_RLLLRRLLRL

def trigesimalCrossRectNode_RRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRLLLL ++ trigesimalCrossRectNode_RRRLLRRRR

def trigesimalCrossRectNode_RRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLLRRL ++ trigesimalCrossRectNode_RRRLLRRR

def trigesimalCrossRectNode_RRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLLRL ++ trigesimalCrossRectNode_RRRLLRR

def trigesimalCrossRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLLL ++ trigesimalCrossRectNode_RRRLLR

def trigesimalCrossRectNode_RRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRLLRR ++ trigesimalCrossRects_RLLLRRLRLL

def trigesimalCrossRectNode_RRRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRLRRL ++ trigesimalCrossRects_RLLLRRLRRR

def trigesimalCrossRectNode_RRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRLRLR ++ trigesimalCrossRectNode_RRRLRLLRR

def trigesimalCrossRectNode_RRRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLRLLL ++ trigesimalCrossRectNode_RRRLRLLR

def trigesimalCrossRectNode_RRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRRLLL ++ trigesimalCrossRects_RLLLRRRLLR

def trigesimalCrossRectNode_RRRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRRLRR ++ trigesimalCrossRects_RLLLRRRRLL

def trigesimalCrossRectNode_RRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRRLRL ++ trigesimalCrossRectNode_RRRLRLRRR

def trigesimalCrossRectNode_RRRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLRLRL ++ trigesimalCrossRectNode_RRRLRLRR

def trigesimalCrossRectNode_RRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLRLL ++ trigesimalCrossRectNode_RRRLRLR

def trigesimalCrossRectNode_RRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRRRLR ++ trigesimalCrossRects_RLLLRRRRRL

def trigesimalCrossRectNode_RRRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLLLLLL ++ trigesimalCrossRects_RLLRLLLLLR

def trigesimalCrossRectNode_RRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRRRRR ++ trigesimalCrossRectNode_RRRLRRLRR

def trigesimalCrossRectNode_RRRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLRRLL ++ trigesimalCrossRectNode_RRRLRRLR

def trigesimalCrossRectNode_RRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLLLLRL ++ trigesimalCrossRects_RLLRLLLLRR

def trigesimalCrossRectNode_RRRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLLLRLR ++ trigesimalCrossRects_RLLRLLLRRL

def trigesimalCrossRectNode_RRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLLLRLL ++ trigesimalCrossRectNode_RRRLRRRRR

def trigesimalCrossRectNode_RRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLRRRL ++ trigesimalCrossRectNode_RRRLRRRR

def trigesimalCrossRectNode_RRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLRRL ++ trigesimalCrossRectNode_RRRLRRR

def trigesimalCrossRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLRL ++ trigesimalCrossRectNode_RRRLRR

def trigesimalCrossRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLL ++ trigesimalCrossRectNode_RRRLR

def trigesimalCrossRectNode_RRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLLLRRR ++ trigesimalCrossRects_RLLRLLRLLL

def trigesimalCrossRectNode_RRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLLRLLR ++ trigesimalCrossRects_RLLRLLRLRL

def trigesimalCrossRectNode_RRRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRLLLL ++ trigesimalCrossRectNode_RRRRLLLR

def trigesimalCrossRectNode_RRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLLRLRR ++ trigesimalCrossRects_RLLRLLRRLL

def trigesimalCrossRectNode_RRRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLLRRRL ++ trigesimalCrossRects_RLLRLLRRRR

def trigesimalCrossRectNode_RRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLLRRLR ++ trigesimalCrossRectNode_RRRRLLRRR

def trigesimalCrossRectNode_RRRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRLLRL ++ trigesimalCrossRectNode_RRRRLLRR

def trigesimalCrossRectNode_RRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRLLL ++ trigesimalCrossRectNode_RRRRLLR

def trigesimalCrossRectNode_RRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRLLLL ++ trigesimalCrossRects_RLLRLRLLLR

def trigesimalCrossRectNode_RRRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRLLRR ++ trigesimalCrossRects_RLLRLRLRLL

def trigesimalCrossRectNode_RRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRLLRL ++ trigesimalCrossRectNode_RRRRLRLRR

def trigesimalCrossRectNode_RRRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRLRLL ++ trigesimalCrossRectNode_RRRRLRLR

def trigesimalCrossRectNode_RRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRLRLR ++ trigesimalCrossRects_RLLRLRLRRL

def trigesimalCrossRectNode_RRRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRRLLL ++ trigesimalCrossRects_RLLRLRRLLR

def trigesimalCrossRectNode_RRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRLRRR ++ trigesimalCrossRectNode_RRRRLRRRR

def trigesimalCrossRectNode_RRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRLRRL ++ trigesimalCrossRectNode_RRRRLRRR

def trigesimalCrossRectNode_RRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRLRL ++ trigesimalCrossRectNode_RRRRLRR

def trigesimalCrossRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRLL ++ trigesimalCrossRectNode_RRRRLR

def trigesimalCrossRectNode_RRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRRLRL ++ trigesimalCrossRects_RLLRLRRLRR

def trigesimalCrossRectNode_RRRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRRRLR ++ trigesimalCrossRects_RLLRLRRRRL

def trigesimalCrossRectNode_RRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRRRLL ++ trigesimalCrossRectNode_RRRRRLLRR

def trigesimalCrossRectNode_RRRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRRLLL ++ trigesimalCrossRectNode_RRRRRLLR

def trigesimalCrossRectNode_RRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRRRRR ++ trigesimalCrossRects_RLLRRLLLLL

def trigesimalCrossRectNode_RRRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRRLLLRL ++ trigesimalCrossRects_RLLRRLLLRR

def trigesimalCrossRectNode_RRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRRLLLLR ++ trigesimalCrossRectNode_RRRRRLRRR

def trigesimalCrossRectNode_RRRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRRLRL ++ trigesimalCrossRectNode_RRRRRLRR

def trigesimalCrossRectNode_RRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRRLL ++ trigesimalCrossRectNode_RRRRRLR

def trigesimalCrossRectNode_RRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRRLLRLL ++ trigesimalCrossRects_RLLRRLLRLR

def trigesimalCrossRectNode_RRRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRRLLRRR ++ trigesimalCrossRects_RLLRRLRLLL

def trigesimalCrossRectNode_RRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRRLLRRL ++ trigesimalCrossRectNode_RRRRRRLRR

def trigesimalCrossRectNode_RRRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRRRLL ++ trigesimalCrossRectNode_RRRRRRLR

def trigesimalCrossRectNode_RRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRRLRLLR ++ trigesimalCrossRects_RLLRRLRLRL

def trigesimalCrossRectNode_RRRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRRLRRLL ++ trigesimalCrossRects_RLLRRLRRLR

def trigesimalCrossRectNode_RRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRRLRLRR ++ trigesimalCrossRectNode_RRRRRRRRR

def trigesimalCrossRectNode_RRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRRRRL ++ trigesimalCrossRectNode_RRRRRRRR

def trigesimalCrossRectNode_RRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRRRL ++ trigesimalCrossRectNode_RRRRRRR

def trigesimalCrossRectNode_RRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRRL ++ trigesimalCrossRectNode_RRRRRR

def trigesimalCrossRectNode_RRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRL ++ trigesimalCrossRectNode_RRRRR

def trigesimalCrossRectNode_RRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRL ++ trigesimalCrossRectNode_RRRR

def trigesimalCrossRectNode_RR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRL ++ trigesimalCrossRectNode_RRR

def trigesimalCrossRectNode_R : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RL ++ trigesimalCrossRectNode_RR

def trigesimalCrossAllTileRects : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_L ++ trigesimalCrossRectNode_R

theorem trigesimalCross_sz_cov_ok :
    checkRangeCovers 1968 0 trigesimalCrossSizeChunks = true := by
  decide +kernel

theorem trigesimalCross_sz_batch_ok :
    checkProductSizesBatch 5636 1295 1968 vigesimalCrossSizes decicPrimarySizes
      trigesimalCrossSizes trigesimalCrossRowsPacked trigesimalCrossSizeChunks = true := by
  decide +kernel

theorem trigesimalCross_symm_cov_ok :
    checkSymmBlocksCover 1968 trigesimalCrossAllSymmBlocks = true := by
  decide +kernel

theorem trigesimalCross_cov_ok :
    checkTileListCovers 1968 trigesimalCrossAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
