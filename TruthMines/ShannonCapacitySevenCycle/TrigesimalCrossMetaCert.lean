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

def trigesimalCrossRects_LLLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 16, 0, 16)]

def trigesimalCrossRects_LLLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 32, 16, 16), (0, 64, 32, 32)]

def trigesimalCrossRects_LLLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 80, 64, 16)]

def trigesimalCrossRects_LLLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 96, 80, 16)]

def trigesimalCrossRects_LLLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 109, 96, 32)]

def trigesimalCrossRects_LLLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(109, 19, 96, 32), (0, 144, 128, 16)]

def trigesimalCrossRects_LLLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 142, 144, 16)]

def trigesimalCrossRects_LLLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(142, 18, 144, 16)]

def trigesimalCrossRects_LLLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 110, 160, 16)]

def trigesimalCrossRects_LLLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(110, 66, 160, 16)]

def trigesimalCrossRects_LLLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 142, 176, 16)]

def trigesimalCrossRects_LLLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(142, 50, 176, 16)]

def trigesimalCrossRects_LLLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 85, 192, 32)]

def trigesimalCrossRects_LLLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(85, 71, 192, 32)]

def trigesimalCrossRects_LLLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(156, 48, 192, 32)]

def trigesimalCrossRects_LLLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(204, 20, 192, 32), (0, 228, 224, 4)]

def trigesimalCrossRects_LLLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 232, 228, 4)]

def trigesimalCrossRects_LLLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 240, 232, 8)]

def trigesimalCrossRects_LLLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 212, 240, 16)]

def trigesimalCrossRects_LLLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(212, 44, 240, 16)]

def trigesimalCrossRects_LLLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 99, 256, 32)]

def trigesimalCrossRects_LLLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(99, 86, 256, 32)]

def trigesimalCrossRects_LLLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(185, 70, 256, 32)]

def trigesimalCrossRects_LLLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(255, 33, 256, 32)]

def trigesimalCrossRects_LLLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 156, 288, 16)]

def trigesimalCrossRects_LLLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(156, 79, 288, 16)]

def trigesimalCrossRects_LLLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(235, 69, 288, 16)]

def trigesimalCrossRects_LLLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 145, 304, 16)]

def trigesimalCrossRects_LLLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(145, 98, 304, 16)]

def trigesimalCrossRects_LLLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(243, 77, 304, 16)]

def trigesimalCrossRects_LLLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 80, 320, 32)]

def trigesimalCrossRects_LLLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(80, 74, 320, 32)]

def trigesimalCrossRects_LLLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(154, 68, 320, 32)]

def trigesimalCrossRects_LLLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(222, 54, 320, 32)]

def trigesimalCrossRects_LLLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(276, 74, 320, 32)]

def trigesimalCrossRects_LLLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(350, 2, 320, 32), (0, 353, 352, 1)]

def trigesimalCrossRects_LLLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 354, 353, 1)]

def trigesimalCrossRects_LLLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 356, 354, 2)]

def trigesimalCrossRects_LLLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 243, 356, 4)]

def trigesimalCrossRects_LLLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(243, 114, 356, 4)]

def trigesimalCrossRects_LLLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(357, 3, 356, 4)]

def trigesimalCrossRects_LLLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 364, 360, 4)]

def trigesimalCrossRects_LLLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 366, 364, 2)]

def trigesimalCrossRects_LLLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 368, 366, 2)]

def trigesimalCrossRects_LLLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 243, 368, 4)]

def trigesimalCrossRects_LLLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(243, 129, 368, 4)]

def trigesimalCrossRects_LLLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 356, 372, 4)]

def trigesimalCrossRects_LLLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(356, 20, 372, 4)]

def trigesimalCrossRects_LLLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 378, 376, 2)]

def trigesimalCrossRects_LLLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 380, 378, 2)]

def trigesimalCrossRects_LLLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 353, 380, 4)]

def trigesimalCrossRects_LLLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(353, 31, 380, 4)]

def trigesimalCrossRects_LLLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 280, 384, 16)]

def trigesimalCrossRects_LLLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(280, 120, 384, 16)]

def trigesimalCrossRects_LLLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 408, 400, 8)]

def trigesimalCrossRects_LLLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 195, 408, 8)]

def trigesimalCrossRects_LLLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(195, 168, 408, 8)]

def trigesimalCrossRects_LLLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(363, 53, 408, 8)]

def trigesimalCrossRects_LLLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 142, 416, 32)]

def trigesimalCrossRects_LLLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(142, 43, 416, 32)]

def trigesimalCrossRects_LLLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(185, 53, 416, 32)]

def trigesimalCrossRects_LLLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(238, 71, 416, 32)]

def trigesimalCrossRects_LLLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(309, 44, 416, 32)]

def trigesimalCrossRects_LLLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(353, 24, 416, 32)]

def trigesimalCrossRects_LLRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(377, 45, 416, 32)]

def trigesimalCrossRects_LLRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(422, 26, 416, 32)]

def trigesimalCrossRects_LLRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 85, 448, 64)]

def trigesimalCrossRects_LLRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(85, 75, 448, 64)]

def trigesimalCrossRects_LLRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(160, 44, 448, 64)]

def trigesimalCrossRects_LLRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(204, 49, 448, 64)]

def trigesimalCrossRects_LLRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(253, 48, 448, 64)]

def trigesimalCrossRects_LLRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(301, 56, 448, 64)]

def trigesimalCrossRects_LLRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(357, 24, 448, 64)]

def trigesimalCrossRects_LLRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(381, 41, 448, 64)]

def trigesimalCrossRects_LLRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(422, 64, 448, 64)]

def trigesimalCrossRects_LLRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(486, 26, 448, 64)]

def trigesimalCrossRects_LLRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 72, 512, 64)]

def trigesimalCrossRects_LLRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(72, 48, 512, 64)]

def trigesimalCrossRects_LLRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(120, 60, 512, 64)]

def trigesimalCrossRects_LLRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(180, 63, 512, 64)]

def trigesimalCrossRects_LLRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(243, 60, 512, 64)]

def trigesimalCrossRects_LLRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(303, 57, 512, 64)]

def trigesimalCrossRects_LLRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(360, 29, 512, 64)]

def trigesimalCrossRects_LLRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(389, 58, 512, 64)]

def trigesimalCrossRects_LLRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(447, 114, 512, 64)]

def trigesimalCrossRects_LLRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(561, 15, 512, 64)]

def trigesimalCrossRects_LLRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 154, 576, 16)]

def trigesimalCrossRects_LLRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(154, 104, 576, 16)]

def trigesimalCrossRects_LLRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(258, 107, 576, 16)]

def trigesimalCrossRects_LLRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(365, 79, 576, 16)]

def trigesimalCrossRects_LLRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(444, 148, 576, 16)]

def trigesimalCrossRects_LLRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 217, 592, 8)]

def trigesimalCrossRects_LLRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(217, 137, 592, 8)]

def trigesimalCrossRects_LLRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(354, 136, 592, 8)]

def trigesimalCrossRects_LLRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(490, 110, 592, 8)]

def trigesimalCrossRects_LLRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 349, 600, 8)]

def trigesimalCrossRects_LLRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(349, 255, 600, 8)]

def trigesimalCrossRects_LLRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(604, 4, 600, 8)]

def trigesimalCrossRects_LLRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 180, 608, 32)]

def trigesimalCrossRects_LLRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(180, 164, 608, 32)]

def trigesimalCrossRects_LLRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(344, 86, 608, 32)]

def trigesimalCrossRects_LLRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(430, 203, 608, 32)]

def trigesimalCrossRects_LLRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(633, 7, 608, 32)]

def trigesimalCrossRects_LLRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 88, 640, 64)]

def trigesimalCrossRects_LLRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(88, 68, 640, 64)]

def trigesimalCrossRects_LLRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(156, 27, 640, 64)]

def trigesimalCrossRects_LLRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(183, 36, 640, 64)]

def trigesimalCrossRects_LLRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(219, 25, 640, 64)]

def trigesimalCrossRects_LLRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(244, 50, 640, 64)]

def trigesimalCrossRects_LLRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(294, 36, 640, 64)]

def trigesimalCrossRects_LLRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(330, 26, 640, 64)]

def trigesimalCrossRects_LLRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(356, 12, 640, 64)]

def trigesimalCrossRects_LLRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(368, 33, 640, 64)]

def trigesimalCrossRects_LLRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(401, 27, 640, 64)]

def trigesimalCrossRects_LLRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(428, 54, 640, 64)]

def trigesimalCrossRects_LLRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(482, 74, 640, 64)]

def trigesimalCrossRects_LLRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(556, 39, 640, 64)]

def trigesimalCrossRects_LLRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(595, 47, 640, 64)]

def trigesimalCrossRects_LLRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(642, 39, 640, 64)]

def trigesimalCrossRects_LLRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(681, 23, 640, 64)]

def trigesimalCrossRects_LLRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 174, 704, 32)]

def trigesimalCrossRects_LLRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(174, 176, 704, 32)]

def trigesimalCrossRects_LLRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(350, 154, 704, 32)]

def trigesimalCrossRects_LLRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(504, 232, 704, 32)]

def trigesimalCrossRects_LLRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 198, 736, 16)]

def trigesimalCrossRects_LLRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(198, 155, 736, 16)]

def trigesimalCrossRects_LLRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(353, 80, 736, 16)]

def trigesimalCrossRects_LLRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(433, 235, 736, 16)]

def trigesimalCrossRects_LRLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(668, 84, 736, 16)]

def trigesimalCrossRects_LRLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 352, 752, 16)]

def trigesimalCrossRects_LRLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(352, 378, 752, 16)]

def trigesimalCrossRects_LRLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(730, 38, 752, 16)]

def trigesimalCrossRects_LRLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 88, 768, 64)]

def trigesimalCrossRects_LRLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(88, 69, 768, 64)]

def trigesimalCrossRects_LRLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(157, 65, 768, 64)]

def trigesimalCrossRects_LRLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(222, 74, 768, 64)]

def trigesimalCrossRects_LRLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(296, 60, 768, 64)]

def trigesimalCrossRects_LRLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(356, 25, 768, 64)]

def trigesimalCrossRects_LRLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(381, 54, 768, 64)]

def trigesimalCrossRects_LRLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(435, 132, 768, 64)]

def trigesimalCrossRects_LRLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(567, 75, 768, 64)]

def trigesimalCrossRects_LRLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(642, 100, 768, 64)]

def trigesimalCrossRects_LRLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(742, 90, 768, 64)]

def trigesimalCrossRects_LRLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 87, 832, 64)]

def trigesimalCrossRects_LRLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(87, 75, 832, 64)]

def trigesimalCrossRects_LRLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(162, 76, 832, 64)]

def trigesimalCrossRects_LRLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(238, 80, 832, 64)]

def trigesimalCrossRects_LRLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(318, 53, 832, 64)]

def trigesimalCrossRects_LRLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(371, 51, 832, 64)]

def trigesimalCrossRects_LRLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(422, 104, 832, 64)]

def trigesimalCrossRects_LRLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(526, 99, 832, 64)]

def trigesimalCrossRects_LRLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(625, 109, 832, 64)]

def trigesimalCrossRects_LRLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(734, 162, 832, 64)]

def trigesimalCrossRects_LRLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 110, 896, 64)]

def trigesimalCrossRects_LRLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(110, 78, 896, 64)]

def trigesimalCrossRects_LRLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(188, 68, 896, 64)]

def trigesimalCrossRects_LRLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(256, 94, 896, 64)]

def trigesimalCrossRects_LRLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(350, 33, 896, 64)]

def trigesimalCrossRects_LRLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(383, 88, 896, 64)]

def trigesimalCrossRects_LRLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(471, 128, 896, 64)]

def trigesimalCrossRects_LRLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(599, 120, 896, 64)]

def trigesimalCrossRects_LRLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(719, 198, 896, 64)]

def trigesimalCrossRects_LRLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(917, 43, 896, 64)]

def trigesimalCrossRects_LRLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 238, 960, 32)]

def trigesimalCrossRects_LRLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(238, 190, 960, 32)]

def trigesimalCrossRects_LRLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(428, 433, 960, 32)]

def trigesimalCrossRects_LRLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(861, 131, 960, 32), (0, 1024, 992, 32), (0, 1040, 1024, 16)]

def trigesimalCrossRects_LRLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1056, 1040, 16)]

def trigesimalCrossRects_LRLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1077, 1056, 32)]

def trigesimalCrossRects_LRLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1077, 11, 1056, 32)]

def trigesimalCrossRects_LRLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1120, 1088, 32)]

def trigesimalCrossRects_LRLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1136, 1120, 16)]

def trigesimalCrossRects_LRLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1144, 1136, 8)]

def trigesimalCrossRects_LRLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1152, 1144, 8)]

def trigesimalCrossRects_LRLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1160, 1152, 8)]

def trigesimalCrossRects_LRLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1168, 1160, 8)]

def trigesimalCrossRects_LRLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1184, 1168, 16)]

def trigesimalCrossRects_LRLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1156, 1184, 16)]

def trigesimalCrossRects_LRLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1156, 44, 1184, 16)]

def trigesimalCrossRects_LRLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1208, 1200, 8)]

def trigesimalCrossRects_LRLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1216, 1208, 8)]

def trigesimalCrossRects_LRLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1232, 1216, 16)]

def trigesimalCrossRects_LRLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1248, 1232, 16)]

def trigesimalCrossRects_LRLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1256, 1248, 8)]

def trigesimalCrossRects_LRLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1260, 1256, 4)]

def trigesimalCrossRects_LRLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1264, 1260, 4)]

def trigesimalCrossRects_LRLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1193, 1264, 16)]

def trigesimalCrossRects_LRLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1193, 87, 1264, 16)]

def trigesimalCrossRects_LRLRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1288, 1280, 8)]

def trigesimalCrossRects_LRLRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1296, 1288, 8)]

def trigesimalCrossRects_LRLRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1090, 1296, 16)]

def trigesimalCrossRects_LRLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1090, 146, 1296, 16)]

def trigesimalCrossRects_LRRLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1236, 76, 1296, 16)]

def trigesimalCrossRects_LRRLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1275, 1312, 16)]

def trigesimalCrossRects_LRRLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1275, 53, 1312, 16)]

def trigesimalCrossRects_LRRLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1332, 1328, 4)]

def trigesimalCrossRects_LRRLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1334, 1332, 2)]

def trigesimalCrossRects_LRRLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1336, 1334, 2)]

def trigesimalCrossRects_LRRLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1190, 1336, 8)]

def trigesimalCrossRects_LRRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1190, 145, 1336, 8)]

def trigesimalCrossRects_LRRLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1335, 9, 1336, 8)]

def trigesimalCrossRects_LRRLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1149, 1344, 8)]

def trigesimalCrossRects_LRRLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1149, 184, 1344, 8)]

def trigesimalCrossRects_LRRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1333, 19, 1344, 8)]

def trigesimalCrossRects_LRRLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1356, 1352, 4)]

def trigesimalCrossRects_LRRLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1360, 1356, 4)]

def trigesimalCrossRects_LRRLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1316, 1360, 8)]

def trigesimalCrossRects_LRRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1316, 52, 1360, 8)]

def trigesimalCrossRects_LRRLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1376, 1368, 8)]

def trigesimalCrossRects_LRRLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1256, 1376, 16)]

def trigesimalCrossRects_LRRLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1256, 136, 1376, 16)]

def trigesimalCrossRects_LRRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1394, 1392, 2)]

def trigesimalCrossRects_LRRLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1396, 1394, 2)]

def trigesimalCrossRects_LRRLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1400, 1396, 4)]

def trigesimalCrossRects_LRRLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1321, 1400, 8)]

def trigesimalCrossRects_LRRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1321, 87, 1400, 8)]

def trigesimalCrossRects_LRRLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1071, 1408, 64)]

def trigesimalCrossRects_LRRLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1071, 76, 1408, 64)]

def trigesimalCrossRects_LRRLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1147, 50, 1408, 64)]

def trigesimalCrossRects_LRRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1197, 40, 1408, 64)]

def trigesimalCrossRects_LRRLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1237, 60, 1408, 64)]

def trigesimalCrossRects_LRRLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1297, 41, 1408, 64)]

def trigesimalCrossRects_LRRLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1338, 24, 1408, 64)]

def trigesimalCrossRects_LRRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1362, 41, 1408, 64)]

def trigesimalCrossRects_LRRRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1403, 64, 1408, 64)]

def trigesimalCrossRects_LRRRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1467, 5, 1408, 64)]

def trigesimalCrossRects_LRRRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1065, 1472, 64)]

def trigesimalCrossRects_LRRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1065, 72, 1472, 64)]

def trigesimalCrossRects_LRRRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1137, 64, 1472, 64)]

def trigesimalCrossRects_LRRRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1201, 60, 1472, 64)]

def trigesimalCrossRects_LRRRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1261, 74, 1472, 64)]

def trigesimalCrossRects_LRRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1335, 27, 1472, 64)]

def trigesimalCrossRects_LRRRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1362, 47, 1472, 64)]

def trigesimalCrossRects_LRRRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1409, 102, 1472, 64)]

def trigesimalCrossRects_LRRRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1511, 25, 1472, 64)]

def trigesimalCrossRects_LRRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1069, 1536, 32)]

def trigesimalCrossRects_LRRRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1069, 91, 1536, 32)]

def trigesimalCrossRects_LRRRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1160, 96, 1536, 32)]

def trigesimalCrossRects_LRRRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1256, 82, 1536, 32)]

def trigesimalCrossRects_LRRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1338, 53, 1536, 32)]

def trigesimalCrossRects_LRRRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1391, 120, 1536, 32)]

def trigesimalCrossRects_LRRRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1511, 57, 1536, 32)]

def trigesimalCrossRects_LRRRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1135, 1568, 32)]

def trigesimalCrossRects_LRRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1135, 56, 1568, 32)]

def trigesimalCrossRects_LRRRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1191, 61, 1568, 32)]

def trigesimalCrossRects_LRRRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1252, 70, 1568, 32)]

def trigesimalCrossRects_LRRRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1322, 25, 1568, 32)]

def trigesimalCrossRects_LRRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1347, 56, 1568, 32)]

def trigesimalCrossRects_LRRRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1403, 84, 1568, 32)]

def trigesimalCrossRects_LRRRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1487, 87, 1568, 32)]

def trigesimalCrossRects_LRRRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1574, 26, 1568, 32)]

def trigesimalCrossRects_LRRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1149, 1600, 32)]

def trigesimalCrossRects_LRRRRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1149, 75, 1600, 32)]

def trigesimalCrossRects_LRRRRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1224, 107, 1600, 32)]

def trigesimalCrossRects_LRRRRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1331, 54, 1600, 32)]

def trigesimalCrossRects_LRRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1385, 118, 1600, 32)]

def trigesimalCrossRects_RLLLLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1503, 129, 1600, 32)]

def trigesimalCrossRects_RLLLLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1209, 1632, 16)]

def trigesimalCrossRects_RLLLLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1209, 139, 1632, 16)]

def trigesimalCrossRects_RLLLLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1348, 144, 1632, 16)]

def trigesimalCrossRects_RLLLLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1492, 156, 1632, 16)]

def trigesimalCrossRects_RLLLLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1231, 1648, 16)]

def trigesimalCrossRects_RLLLLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1231, 109, 1648, 16)]

def trigesimalCrossRects_RLLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1340, 88, 1648, 16)]

def trigesimalCrossRects_RLLLLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1428, 195, 1648, 16)]

def trigesimalCrossRects_RLLLLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1623, 41, 1648, 16)]

def trigesimalCrossRects_RLLLLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1178, 1664, 32)]

def trigesimalCrossRects_RLLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1178, 156, 1664, 32)]

def trigesimalCrossRects_RLLLLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1334, 140, 1664, 32)]

def trigesimalCrossRects_RLLLLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1474, 222, 1664, 32)]

def trigesimalCrossRects_RLLLLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1141, 1696, 32)]

def trigesimalCrossRects_RLLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1141, 95, 1696, 32)]

def trigesimalCrossRects_RLLLRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1236, 101, 1696, 32)]

def trigesimalCrossRects_RLLLRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1337, 68, 1696, 32)]

def trigesimalCrossRects_RLLLRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1405, 156, 1696, 32)]

def trigesimalCrossRects_RLLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1561, 167, 1696, 32)]

def trigesimalCrossRects_RLLLRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1066, 1728, 64)]

def trigesimalCrossRects_RLLLRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1066, 69, 1728, 64)]

def trigesimalCrossRects_RLLLRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1135, 37, 1728, 64)]

def trigesimalCrossRects_RLLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1172, 58, 1728, 64)]

def trigesimalCrossRects_RLLLRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1230, 70, 1728, 64)]

def trigesimalCrossRects_RLLLRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1300, 38, 1728, 64)]

def trigesimalCrossRects_RLLLRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1338, 23, 1728, 64)]

def trigesimalCrossRects_RLLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1361, 42, 1728, 64)]

def trigesimalCrossRects_RLLLRRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1403, 73, 1728, 64)]

def trigesimalCrossRects_RLLLRRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1476, 97, 1728, 64)]

def trigesimalCrossRects_RLLLRRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1573, 65, 1728, 64)]

def trigesimalCrossRects_RLLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  [(1638, 81, 1728, 64)]

def trigesimalCrossRects_RLLRLLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1719, 73, 1728, 64)]

def trigesimalCrossRects_RLLRLLLLR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1079, 1792, 64)]

def trigesimalCrossRects_RLLRLLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1079, 87, 1792, 64)]

def trigesimalCrossRects_RLLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  [(1166, 91, 1792, 64)]

def trigesimalCrossRects_RLLRLLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1257, 84, 1792, 64)]

def trigesimalCrossRects_RLLRLLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1341, 52, 1792, 64)]

def trigesimalCrossRects_RLLRLLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1393, 95, 1792, 64)]

def trigesimalCrossRects_RLLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1488, 116, 1792, 64)]

def trigesimalCrossRects_RLLRLRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1604, 119, 1792, 64)]

def trigesimalCrossRects_RLLRLRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1723, 133, 1792, 64)]

def trigesimalCrossRects_RLLRLRLRL : List (Nat × Nat × Nat × Nat) :=
  [(0, 1166, 1856, 32)]

def trigesimalCrossRects_RLLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  [(1166, 172, 1856, 32)]

def trigesimalCrossRects_RLLRLRRLL : List (Nat × Nat × Nat × Nat) :=
  [(1338, 132, 1856, 32)]

def trigesimalCrossRects_RLLRLRRLR : List (Nat × Nat × Nat × Nat) :=
  [(1470, 251, 1856, 32)]

def trigesimalCrossRects_RLLRLRRRL : List (Nat × Nat × Nat × Nat) :=
  [(1721, 167, 1856, 32)]

def trigesimalCrossRects_RLLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1184, 1888, 32)]

def trigesimalCrossRects_RLLRRLLLL : List (Nat × Nat × Nat × Nat) :=
  [(1184, 162, 1888, 32)]

def trigesimalCrossRects_RLLRRLLLR : List (Nat × Nat × Nat × Nat) :=
  [(1346, 249, 1888, 32)]

def trigesimalCrossRects_RLLRRLLRL : List (Nat × Nat × Nat × Nat) :=
  [(1595, 325, 1888, 32)]

def trigesimalCrossRects_RLLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  [(0, 1141, 1920, 48)]

def trigesimalCrossRects_RLLRRLRLL : List (Nat × Nat × Nat × Nat) :=
  [(1141, 108, 1920, 48)]

def trigesimalCrossRects_RLLRRLRLR : List (Nat × Nat × Nat × Nat) :=
  [(1249, 95, 1920, 48)]

def trigesimalCrossRects_RLLRRLRRL : List (Nat × Nat × Nat × Nat) :=
  [(1344, 117, 1920, 48)]

def trigesimalCrossRects_RLLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  [(1461, 177, 1920, 48)]

def trigesimalCrossRects_RLLRRRLLL : List (Nat × Nat × Nat × Nat) :=
  [(1638, 243, 1920, 48)]

def trigesimalCrossRects_RLLRRRLLR : List (Nat × Nat × Nat × Nat) :=
  [(1881, 83, 1920, 48)]

def trigesimalCrossRects_RLLRRRLRL : List (Nat × Nat × Nat × Nat) :=
  [(1964, 4, 1920, 48)]

def trigesimalCrossRectNode_LLLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLLLLL ++ trigesimalCrossRects_LLLLLLLLR

def trigesimalCrossRectNode_LLLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLLLRL ++ trigesimalCrossRects_LLLLLLLRR

def trigesimalCrossRectNode_LLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLLLL ++ trigesimalCrossRectNode_LLLLLLR

def trigesimalCrossRectNode_LLLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLLRLL ++ trigesimalCrossRects_LLLLLLRLR

def trigesimalCrossRectNode_LLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLLRRR ++ trigesimalCrossRects_LLLLLRLLL

def trigesimalCrossRectNode_LLLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLLRRL ++ trigesimalCrossRectNode_LLLLLRRR

def trigesimalCrossRectNode_LLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLLRL ++ trigesimalCrossRectNode_LLLLLRR

def trigesimalCrossRectNode_LLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLLL ++ trigesimalCrossRectNode_LLLLLR

def trigesimalCrossRectNode_LLLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLRLLR ++ trigesimalCrossRects_LLLLLRLRL

def trigesimalCrossRectNode_LLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLRRLL ++ trigesimalCrossRects_LLLLLRRLR

def trigesimalCrossRectNode_LLLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLRLRR ++ trigesimalCrossRectNode_LLLLRLRR

def trigesimalCrossRectNode_LLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLRLL ++ trigesimalCrossRectNode_LLLLRLR

def trigesimalCrossRectNode_LLLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLLRRRL ++ trigesimalCrossRects_LLLLLRRRR

def trigesimalCrossRectNode_LLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRLLLR ++ trigesimalCrossRects_LLLLRLLRL

def trigesimalCrossRectNode_LLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRLLLL ++ trigesimalCrossRectNode_LLLLRRRR

def trigesimalCrossRectNode_LLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLRRL ++ trigesimalCrossRectNode_LLLLRRR

def trigesimalCrossRectNode_LLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLRL ++ trigesimalCrossRectNode_LLLLRR

def trigesimalCrossRectNode_LLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLLL ++ trigesimalCrossRectNode_LLLLR

def trigesimalCrossRectNode_LLLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRLLRR ++ trigesimalCrossRects_LLLLRLRLL

def trigesimalCrossRectNode_LLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRLRRL ++ trigesimalCrossRects_LLLLRLRRR

def trigesimalCrossRectNode_LLLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRLRLR ++ trigesimalCrossRectNode_LLLRLLRR

def trigesimalCrossRectNode_LLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRLLL ++ trigesimalCrossRectNode_LLLRLLR

def trigesimalCrossRectNode_LLLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRRLLL ++ trigesimalCrossRects_LLLLRRLLR

def trigesimalCrossRectNode_LLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRRLRR ++ trigesimalCrossRects_LLLLRRRLL

def trigesimalCrossRectNode_LLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRRLRL ++ trigesimalCrossRectNode_LLLRLRRR

def trigesimalCrossRectNode_LLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRLRL ++ trigesimalCrossRectNode_LLLRLRR

def trigesimalCrossRectNode_LLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRLL ++ trigesimalCrossRectNode_LLLRLR

def trigesimalCrossRectNode_LLLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRRRLR ++ trigesimalCrossRects_LLLLRRRRL

def trigesimalCrossRectNode_LLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLLLL ++ trigesimalCrossRects_LLLRLLLLR

def trigesimalCrossRectNode_LLLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLLRRRRR ++ trigesimalCrossRectNode_LLLRRLRR

def trigesimalCrossRectNode_LLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRRLL ++ trigesimalCrossRectNode_LLLRRLR

def trigesimalCrossRectNode_LLLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLLRL ++ trigesimalCrossRects_LLLRLLLRR

def trigesimalCrossRectNode_LLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLRLR ++ trigesimalCrossRects_LLLRLLRRL

def trigesimalCrossRectNode_LLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLRLL ++ trigesimalCrossRectNode_LLLRRRRR

def trigesimalCrossRectNode_LLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRRRL ++ trigesimalCrossRectNode_LLLRRRR

def trigesimalCrossRectNode_LLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRRL ++ trigesimalCrossRectNode_LLLRRR

def trigesimalCrossRectNode_LLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLRL ++ trigesimalCrossRectNode_LLLRR

def trigesimalCrossRectNode_LLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLLL ++ trigesimalCrossRectNode_LLLR

def trigesimalCrossRectNode_LLRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLLRRR ++ trigesimalCrossRects_LLLRLRLLL

def trigesimalCrossRectNode_LLRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLRLLR ++ trigesimalCrossRects_LLLRLRLRL

def trigesimalCrossRectNode_LLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLLLL ++ trigesimalCrossRectNode_LLRLLLR

def trigesimalCrossRectNode_LLRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLRLRR ++ trigesimalCrossRects_LLLRLRRLL

def trigesimalCrossRectNode_LLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLRRRL ++ trigesimalCrossRects_LLLRLRRRR

def trigesimalCrossRectNode_LLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRLRRLR ++ trigesimalCrossRectNode_LLRLLRRR

def trigesimalCrossRectNode_LLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLLRL ++ trigesimalCrossRectNode_LLRLLRR

def trigesimalCrossRectNode_LLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLLL ++ trigesimalCrossRectNode_LLRLLR

def trigesimalCrossRectNode_LLRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLLLL ++ trigesimalCrossRects_LLLRRLLLR

def trigesimalCrossRectNode_LLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLLRR ++ trigesimalCrossRects_LLLRRLRLL

def trigesimalCrossRectNode_LLRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLLRL ++ trigesimalCrossRectNode_LLRLRLRR

def trigesimalCrossRectNode_LLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLRLL ++ trigesimalCrossRectNode_LLRLRLR

def trigesimalCrossRectNode_LLRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLRLR ++ trigesimalCrossRects_LLLRRLRRL

def trigesimalCrossRectNode_LLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRRLLL ++ trigesimalCrossRects_LLLRRRLLR

def trigesimalCrossRectNode_LLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRLRRR ++ trigesimalCrossRectNode_LLRLRRRR

def trigesimalCrossRectNode_LLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLRRL ++ trigesimalCrossRectNode_LLRLRRR

def trigesimalCrossRectNode_LLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLRL ++ trigesimalCrossRectNode_LLRLRR

def trigesimalCrossRectNode_LLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRLL ++ trigesimalCrossRectNode_LLRLR

def trigesimalCrossRectNode_LLRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRRLRL ++ trigesimalCrossRects_LLLRRRLRR

def trigesimalCrossRectNode_LLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRRRLR ++ trigesimalCrossRects_LLLRRRRRL

def trigesimalCrossRectNode_LLRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRRRLL ++ trigesimalCrossRectNode_LLRRLLRR

def trigesimalCrossRectNode_LLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRLLL ++ trigesimalCrossRectNode_LLRRLLR

def trigesimalCrossRectNode_LLRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLLRRRRRR ++ trigesimalCrossRects_LLRLLLLLL

def trigesimalCrossRectNode_LLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLLRL ++ trigesimalCrossRects_LLRLLLLRR

def trigesimalCrossRectNode_LLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLLLR ++ trigesimalCrossRectNode_LLRRLRRR

def trigesimalCrossRectNode_LLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRLRL ++ trigesimalCrossRectNode_LLRRLRR

def trigesimalCrossRectNode_LLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRLL ++ trigesimalCrossRectNode_LLRRLR

def trigesimalCrossRectNode_LLRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLRLL ++ trigesimalCrossRects_LLRLLLRLR

def trigesimalCrossRectNode_LLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLRRR ++ trigesimalCrossRects_LLRLLRLLL

def trigesimalCrossRectNode_LLRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLLRRL ++ trigesimalCrossRectNode_LLRRRLRR

def trigesimalCrossRectNode_LLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LLRRRLL ++ trigesimalCrossRectNode_LLRRRLR

def trigesimalCrossRectNode_LLRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLRLLR ++ trigesimalCrossRects_LLRLLRLRL

def trigesimalCrossRectNode_LLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLRRLL ++ trigesimalCrossRects_LLRLLRRLR

def trigesimalCrossRectNode_LLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLRLRR ++ trigesimalCrossRectNode_LLRRRRRR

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

def trigesimalCrossRectNode_LRLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLLRRRL ++ trigesimalCrossRects_LLRLLRRRR

def trigesimalCrossRectNode_LRLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRLLLL ++ trigesimalCrossRects_LLRLRLLLR

def trigesimalCrossRectNode_LRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLLLL ++ trigesimalCrossRectNode_LRLLLLR

def trigesimalCrossRectNode_LRLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRLLRL ++ trigesimalCrossRects_LLRLRLLRR

def trigesimalCrossRectNode_LRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRLRLR ++ trigesimalCrossRects_LLRLRLRRL

def trigesimalCrossRectNode_LRLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRLRLL ++ trigesimalCrossRectNode_LRLLLRRR

def trigesimalCrossRectNode_LRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLLRL ++ trigesimalCrossRectNode_LRLLLRR

def trigesimalCrossRectNode_LRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLLL ++ trigesimalCrossRectNode_LRLLLR

def trigesimalCrossRectNode_LRLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRLRRR ++ trigesimalCrossRects_LLRLRRLLL

def trigesimalCrossRectNode_LRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRLRL ++ trigesimalCrossRects_LLRLRRLRR

def trigesimalCrossRectNode_LRLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRLLR ++ trigesimalCrossRectNode_LRLLRLRR

def trigesimalCrossRectNode_LRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLRLL ++ trigesimalCrossRectNode_LRLLRLR

def trigesimalCrossRectNode_LRLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRRLL ++ trigesimalCrossRects_LLRLRRRLR

def trigesimalCrossRectNode_LRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRRRR ++ trigesimalCrossRects_LLRRLLLLL

def trigesimalCrossRectNode_LRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRLRRRRL ++ trigesimalCrossRectNode_LRLLRRRR

def trigesimalCrossRectNode_LRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLRRL ++ trigesimalCrossRectNode_LRLLRRR

def trigesimalCrossRectNode_LRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLRL ++ trigesimalCrossRectNode_LRLLRR

def trigesimalCrossRectNode_LRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLLL ++ trigesimalCrossRectNode_LRLLR

def trigesimalCrossRectNode_LRLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLLLLR ++ trigesimalCrossRects_LLRRLLLRL

def trigesimalCrossRectNode_LRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLLRLL ++ trigesimalCrossRects_LLRRLLRLR

def trigesimalCrossRectNode_LRLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLLLRR ++ trigesimalCrossRectNode_LRLRLLRR

def trigesimalCrossRectNode_LRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRLLL ++ trigesimalCrossRectNode_LRLRLLR

def trigesimalCrossRectNode_LRLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLLRRL ++ trigesimalCrossRects_LLRRLLRRR

def trigesimalCrossRectNode_LRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRLLR ++ trigesimalCrossRects_LLRRLRLRL

def trigesimalCrossRectNode_LRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRLLL ++ trigesimalCrossRectNode_LRLRLRRR

def trigesimalCrossRectNode_LRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRLRL ++ trigesimalCrossRectNode_LRLRLRR

def trigesimalCrossRectNode_LRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRLL ++ trigesimalCrossRectNode_LRLRLR

def trigesimalCrossRectNode_LRLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRLRR ++ trigesimalCrossRects_LLRRLRRLL

def trigesimalCrossRectNode_LRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRRRL ++ trigesimalCrossRects_LLRRLRRRR

def trigesimalCrossRectNode_LRLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRLRRLR ++ trigesimalCrossRectNode_LRLRRLRR

def trigesimalCrossRectNode_LRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRRLL ++ trigesimalCrossRectNode_LRLRRLR

def trigesimalCrossRectNode_LRLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRLLLL ++ trigesimalCrossRects_LLRRRLLLR

def trigesimalCrossRectNode_LRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRLLRR ++ trigesimalCrossRects_LLRRRLRLL

def trigesimalCrossRectNode_LRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRLLRL ++ trigesimalCrossRectNode_LRLRRRRR

def trigesimalCrossRectNode_LRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRRRL ++ trigesimalCrossRectNode_LRLRRRR

def trigesimalCrossRectNode_LRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRRL ++ trigesimalCrossRectNode_LRLRRR

def trigesimalCrossRectNode_LRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLRL ++ trigesimalCrossRectNode_LRLRR

def trigesimalCrossRectNode_LRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRLL ++ trigesimalCrossRectNode_LRLR

def trigesimalCrossRectNode_LRRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRLRLR ++ trigesimalCrossRects_LLRRRLRRL

def trigesimalCrossRectNode_LRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRLLL ++ trigesimalCrossRects_LLRRRRLLR

def trigesimalCrossRectNode_LRRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRLRRR ++ trigesimalCrossRectNode_LRRLLLRR

def trigesimalCrossRectNode_LRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLLLL ++ trigesimalCrossRectNode_LRRLLLR

def trigesimalCrossRectNode_LRRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRLRL ++ trigesimalCrossRects_LLRRRRLRR

def trigesimalCrossRectNode_LRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRRLR ++ trigesimalCrossRects_LLRRRRRRL

def trigesimalCrossRectNode_LRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRRLL ++ trigesimalCrossRectNode_LRRLLRRR

def trigesimalCrossRectNode_LRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLLRL ++ trigesimalCrossRectNode_LRRLLRR

def trigesimalCrossRectNode_LRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLLL ++ trigesimalCrossRectNode_LRRLLR

def trigesimalCrossRectNode_LRRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LLRRRRRRR ++ trigesimalCrossRects_LRLLLLLLL

def trigesimalCrossRectNode_LRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLLLRL ++ trigesimalCrossRects_LRLLLLLRR

def trigesimalCrossRectNode_LRRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLLLLR ++ trigesimalCrossRectNode_LRRLRLRR

def trigesimalCrossRectNode_LRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLRLL ++ trigesimalCrossRectNode_LRRLRLR

def trigesimalCrossRectNode_LRRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLLRLL ++ trigesimalCrossRects_LRLLLLRLR

def trigesimalCrossRectNode_LRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLLRRR ++ trigesimalCrossRects_LRLLLRLLL

def trigesimalCrossRectNode_LRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLLRRL ++ trigesimalCrossRectNode_LRRLRRRR

def trigesimalCrossRectNode_LRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLRRL ++ trigesimalCrossRectNode_LRRLRRR

def trigesimalCrossRectNode_LRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLRL ++ trigesimalCrossRectNode_LRRLRR

def trigesimalCrossRectNode_LRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRLL ++ trigesimalCrossRectNode_LRRLR

def trigesimalCrossRectNode_LRRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLRLLR ++ trigesimalCrossRects_LRLLLRLRL

def trigesimalCrossRectNode_LRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLRRLL ++ trigesimalCrossRects_LRLLLRRLR

def trigesimalCrossRectNode_LRRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLRLRR ++ trigesimalCrossRectNode_LRRRLLRR

def trigesimalCrossRectNode_LRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRLLL ++ trigesimalCrossRectNode_LRRRLLR

def trigesimalCrossRectNode_LRRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLLRRRL ++ trigesimalCrossRects_LRLLLRRRR

def trigesimalCrossRectNode_LRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLLLR ++ trigesimalCrossRects_LRLLRLLRL

def trigesimalCrossRectNode_LRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLLLL ++ trigesimalCrossRectNode_LRRRLRRR

def trigesimalCrossRectNode_LRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRLRL ++ trigesimalCrossRectNode_LRRRLRR

def trigesimalCrossRectNode_LRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRLL ++ trigesimalCrossRectNode_LRRRLR

def trigesimalCrossRectNode_LRRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLLRR ++ trigesimalCrossRects_LRLLRLRLL

def trigesimalCrossRectNode_LRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLRRL ++ trigesimalCrossRects_LRLLRLRRR

def trigesimalCrossRectNode_LRRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRLRLR ++ trigesimalCrossRectNode_LRRRRLRR

def trigesimalCrossRectNode_LRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_LRRRRLL ++ trigesimalCrossRectNode_LRRRRLR

def trigesimalCrossRectNode_LRRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRRLLL ++ trigesimalCrossRects_LRLLRRLLR

def trigesimalCrossRectNode_LRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRRLRR ++ trigesimalCrossRects_LRLLRRRLL

def trigesimalCrossRectNode_LRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRRLRL ++ trigesimalCrossRectNode_LRRRRRRR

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

def trigesimalCrossRectNode_RLLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRRRLR ++ trigesimalCrossRects_LRLLRRRRL

def trigesimalCrossRectNode_RLLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLLRRRRR ++ trigesimalCrossRects_LRLRLLLLL

def trigesimalCrossRectNode_RLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLLLL ++ trigesimalCrossRectNode_RLLLLLR

def trigesimalCrossRectNode_RLLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLLLLR ++ trigesimalCrossRects_LRLRLLLRL

def trigesimalCrossRectNode_RLLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLLRLL ++ trigesimalCrossRects_LRLRLLRLR

def trigesimalCrossRectNode_RLLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLLLRR ++ trigesimalCrossRectNode_RLLLLRRR

def trigesimalCrossRectNode_RLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLLRL ++ trigesimalCrossRectNode_RLLLLRR

def trigesimalCrossRectNode_RLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLLL ++ trigesimalCrossRectNode_RLLLLR

def trigesimalCrossRectNode_RLLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLLRRL ++ trigesimalCrossRects_LRLRLLRRR

def trigesimalCrossRectNode_RLLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRLLR ++ trigesimalCrossRects_LRLRLRLRL

def trigesimalCrossRectNode_RLLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRLLL ++ trigesimalCrossRectNode_RLLLRLRR

def trigesimalCrossRectNode_RLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLRLL ++ trigesimalCrossRectNode_RLLLRLR

def trigesimalCrossRectNode_RLLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRLRR ++ trigesimalCrossRects_LRLRLRRLL

def trigesimalCrossRectNode_RLLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRRRL ++ trigesimalCrossRects_LRLRLRRRR

def trigesimalCrossRectNode_RLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRLRRLR ++ trigesimalCrossRectNode_RLLLRRRR

def trigesimalCrossRectNode_RLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLRRL ++ trigesimalCrossRectNode_RLLLRRR

def trigesimalCrossRectNode_RLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLRL ++ trigesimalCrossRectNode_RLLLRR

def trigesimalCrossRectNode_RLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLLL ++ trigesimalCrossRectNode_RLLLR

def trigesimalCrossRectNode_RLLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRLLLL ++ trigesimalCrossRects_LRLRRLLLR

def trigesimalCrossRectNode_RLLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRLLRR ++ trigesimalCrossRects_LRLRRLRLL

def trigesimalCrossRectNode_RLLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRLLRL ++ trigesimalCrossRectNode_RLLRLLRR

def trigesimalCrossRectNode_RLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRLLL ++ trigesimalCrossRectNode_RLLRLLR

def trigesimalCrossRectNode_RLLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRLRLR ++ trigesimalCrossRects_LRLRRLRRL

def trigesimalCrossRectNode_RLLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRLLL ++ trigesimalCrossRects_LRLRRRLLR

def trigesimalCrossRectNode_RLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRLRRR ++ trigesimalCrossRectNode_RLLRLRRR

def trigesimalCrossRectNode_RLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRLRL ++ trigesimalCrossRectNode_RLLRLRR

def trigesimalCrossRectNode_RLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRLL ++ trigesimalCrossRectNode_RLLRLR

def trigesimalCrossRectNode_RLLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRLRL ++ trigesimalCrossRects_LRLRRRLRR

def trigesimalCrossRectNode_RLLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRRLR ++ trigesimalCrossRects_LRLRRRRRL

def trigesimalCrossRectNode_RLLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRRLL ++ trigesimalCrossRectNode_RLLRRLRR

def trigesimalCrossRectNode_RLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRRLL ++ trigesimalCrossRectNode_RLLRRLR

def trigesimalCrossRectNode_RLLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRLRRRRRR ++ trigesimalCrossRects_LRRLLLLLL

def trigesimalCrossRectNode_RLLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLLLRL ++ trigesimalCrossRects_LRRLLLLRR

def trigesimalCrossRectNode_RLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLLLLR ++ trigesimalCrossRectNode_RLLRRRRR

def trigesimalCrossRectNode_RLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRRRL ++ trigesimalCrossRectNode_RLLRRRR

def trigesimalCrossRectNode_RLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRRL ++ trigesimalCrossRectNode_RLLRRR

def trigesimalCrossRectNode_RLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLRL ++ trigesimalCrossRectNode_RLLRR

def trigesimalCrossRectNode_RLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLLL ++ trigesimalCrossRectNode_RLLR

def trigesimalCrossRectNode_RLRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLLRLL ++ trigesimalCrossRects_LRRLLLRLR

def trigesimalCrossRectNode_RLRLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLLRRR ++ trigesimalCrossRects_LRRLLRLLL

def trigesimalCrossRectNode_RLRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLLRRL ++ trigesimalCrossRectNode_RLRLLLRR

def trigesimalCrossRectNode_RLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLLLL ++ trigesimalCrossRectNode_RLRLLLR

def trigesimalCrossRectNode_RLRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLRLLR ++ trigesimalCrossRects_LRRLLRLRL

def trigesimalCrossRectNode_RLRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLRRLL ++ trigesimalCrossRects_LRRLLRRLR

def trigesimalCrossRectNode_RLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLRLRR ++ trigesimalCrossRectNode_RLRLLRRR

def trigesimalCrossRectNode_RLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLLRL ++ trigesimalCrossRectNode_RLRLLRR

def trigesimalCrossRectNode_RLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLLL ++ trigesimalCrossRectNode_RLRLLR

def trigesimalCrossRectNode_RLRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLLRRRL ++ trigesimalCrossRects_LRRLLRRRR

def trigesimalCrossRectNode_RLRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRLLLR ++ trigesimalCrossRects_LRRLRLLRL

def trigesimalCrossRectNode_RLRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRLLLL ++ trigesimalCrossRectNode_RLRLRLRR

def trigesimalCrossRectNode_RLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLRLL ++ trigesimalCrossRectNode_RLRLRLR

def trigesimalCrossRectNode_RLRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRLLRR ++ trigesimalCrossRects_LRRLRLRLL

def trigesimalCrossRectNode_RLRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRLRRL ++ trigesimalCrossRects_LRRLRLRRR

def trigesimalCrossRectNode_RLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRLRLR ++ trigesimalCrossRectNode_RLRLRRRR

def trigesimalCrossRectNode_RLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLRRL ++ trigesimalCrossRectNode_RLRLRRR

def trigesimalCrossRectNode_RLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLRL ++ trigesimalCrossRectNode_RLRLRR

def trigesimalCrossRectNode_RLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRLL ++ trigesimalCrossRectNode_RLRLR

def trigesimalCrossRectNode_RLRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRRLLL ++ trigesimalCrossRects_LRRLRRLLR

def trigesimalCrossRectNode_RLRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRRLRR ++ trigesimalCrossRects_LRRLRRRLL

def trigesimalCrossRectNode_RLRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRRLRL ++ trigesimalCrossRectNode_RLRRLLRR

def trigesimalCrossRectNode_RLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRLLL ++ trigesimalCrossRectNode_RLRRLLR

def trigesimalCrossRectNode_RLRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRRRLR ++ trigesimalCrossRects_LRRLRRRRL

def trigesimalCrossRectNode_RLRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLLLL ++ trigesimalCrossRects_LRRRLLLLR

def trigesimalCrossRectNode_RLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRLRRRRR ++ trigesimalCrossRectNode_RLRRLRRR

def trigesimalCrossRectNode_RLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRLRL ++ trigesimalCrossRectNode_RLRRLRR

def trigesimalCrossRectNode_RLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRLL ++ trigesimalCrossRectNode_RLRRLR

def trigesimalCrossRectNode_RLRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLLRL ++ trigesimalCrossRects_LRRRLLLRR

def trigesimalCrossRectNode_RLRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLRLR ++ trigesimalCrossRects_LRRRLLRRL

def trigesimalCrossRectNode_RLRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLRLL ++ trigesimalCrossRectNode_RLRRRLRR

def trigesimalCrossRectNode_RLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RLRRRLL ++ trigesimalCrossRectNode_RLRRRLR

def trigesimalCrossRectNode_RLRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLLRRR ++ trigesimalCrossRects_LRRRLRLLL

def trigesimalCrossRectNode_RLRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLRLRL ++ trigesimalCrossRects_LRRRLRLRR

def trigesimalCrossRectNode_RLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLRLLR ++ trigesimalCrossRectNode_RLRRRRRR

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

def trigesimalCrossRectNode_RRLLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLRRLL ++ trigesimalCrossRects_LRRRLRRLR

def trigesimalCrossRectNode_RRLLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRLRRRL ++ trigesimalCrossRects_LRRRLRRRR

def trigesimalCrossRectNode_RRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLLLL ++ trigesimalCrossRectNode_RRLLLLR

def trigesimalCrossRectNode_RRLLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLLLL ++ trigesimalCrossRects_LRRRRLLLR

def trigesimalCrossRectNode_RRLLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLLRR ++ trigesimalCrossRects_LRRRRLRLL

def trigesimalCrossRectNode_RRLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLLRL ++ trigesimalCrossRectNode_RRLLLRRR

def trigesimalCrossRectNode_RRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLLRL ++ trigesimalCrossRectNode_RRLLLRR

def trigesimalCrossRectNode_RRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLLL ++ trigesimalCrossRectNode_RRLLLR

def trigesimalCrossRectNode_RRLLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLRLR ++ trigesimalCrossRects_LRRRRLRRL

def trigesimalCrossRectNode_RRLLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRRLLL ++ trigesimalCrossRects_LRRRRRLLR

def trigesimalCrossRectNode_RRLLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRLRRR ++ trigesimalCrossRectNode_RRLLRLRR

def trigesimalCrossRectNode_RRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLRLL ++ trigesimalCrossRectNode_RRLLRLR

def trigesimalCrossRectNode_RRLLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRRLRL ++ trigesimalCrossRects_LRRRRRLRR

def trigesimalCrossRectNode_RRLLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRRRLR ++ trigesimalCrossRects_LRRRRRRRL

def trigesimalCrossRectNode_RRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRRRLL ++ trigesimalCrossRectNode_RRLLRRRR

def trigesimalCrossRectNode_RRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLRRL ++ trigesimalCrossRectNode_RRLLRRR

def trigesimalCrossRectNode_RRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLRL ++ trigesimalCrossRectNode_RRLLRR

def trigesimalCrossRectNode_RRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLLL ++ trigesimalCrossRectNode_RRLLR

def trigesimalCrossRectNode_RRLRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_LRRRRRRRR ++ trigesimalCrossRects_RLLLLLLLL

def trigesimalCrossRectNode_RRLRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLLRL ++ trigesimalCrossRects_RLLLLLLRR

def trigesimalCrossRectNode_RRLRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLLLR ++ trigesimalCrossRectNode_RRLRLLRR

def trigesimalCrossRectNode_RRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRLLL ++ trigesimalCrossRectNode_RRLRLLR

def trigesimalCrossRectNode_RRLRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLRLL ++ trigesimalCrossRects_RLLLLLRLR

def trigesimalCrossRectNode_RRLRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLRRR ++ trigesimalCrossRects_RLLLLRLLL

def trigesimalCrossRectNode_RRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLLRRL ++ trigesimalCrossRectNode_RRLRLRRR

def trigesimalCrossRectNode_RRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRLRL ++ trigesimalCrossRectNode_RRLRLRR

def trigesimalCrossRectNode_RRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRLL ++ trigesimalCrossRectNode_RRLRLR

def trigesimalCrossRectNode_RRLRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLRLLR ++ trigesimalCrossRects_RLLLLRLRL

def trigesimalCrossRectNode_RRLRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLRRLL ++ trigesimalCrossRects_RLLLLRRLR

def trigesimalCrossRectNode_RRLRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLRLRR ++ trigesimalCrossRectNode_RRLRRLRR

def trigesimalCrossRectNode_RRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRRLL ++ trigesimalCrossRectNode_RRLRRLR

def trigesimalCrossRectNode_RRLRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLLRRRL ++ trigesimalCrossRects_RLLLLRRRR

def trigesimalCrossRectNode_RRLRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRLLLR ++ trigesimalCrossRects_RLLLRLLRL

def trigesimalCrossRectNode_RRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRLLLL ++ trigesimalCrossRectNode_RRLRRRRR

def trigesimalCrossRectNode_RRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRRRL ++ trigesimalCrossRectNode_RRLRRRR

def trigesimalCrossRectNode_RRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRRL ++ trigesimalCrossRectNode_RRLRRR

def trigesimalCrossRectNode_RRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLRL ++ trigesimalCrossRectNode_RRLRR

def trigesimalCrossRectNode_RRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRLL ++ trigesimalCrossRectNode_RRLR

def trigesimalCrossRectNode_RRRLLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRLLRR ++ trigesimalCrossRects_RLLLRLRLL

def trigesimalCrossRectNode_RRRLLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRLRRL ++ trigesimalCrossRects_RLLLRLRRR

def trigesimalCrossRectNode_RRRLLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRLRLR ++ trigesimalCrossRectNode_RRRLLLRR

def trigesimalCrossRectNode_RRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLLLL ++ trigesimalCrossRectNode_RRRLLLR

def trigesimalCrossRectNode_RRRLLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRLLL ++ trigesimalCrossRects_RLLLRRLLR

def trigesimalCrossRectNode_RRRLLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRLRR ++ trigesimalCrossRects_RLLLRRRLL

def trigesimalCrossRectNode_RRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRLRL ++ trigesimalCrossRectNode_RRRLLRRR

def trigesimalCrossRectNode_RRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLLRL ++ trigesimalCrossRectNode_RRRLLRR

def trigesimalCrossRectNode_RRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLLL ++ trigesimalCrossRectNode_RRRLLR

def trigesimalCrossRectNode_RRRLRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRRLR ++ trigesimalCrossRects_RLLLRRRRL

def trigesimalCrossRectNode_RRRLRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLLLLL ++ trigesimalCrossRects_RLLRLLLLR

def trigesimalCrossRectNode_RRRLRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLLRRRRR ++ trigesimalCrossRectNode_RRRLRLRR

def trigesimalCrossRectNode_RRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLRLL ++ trigesimalCrossRectNode_RRRLRLR

def trigesimalCrossRectNode_RRRLRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLLLRL ++ trigesimalCrossRects_RLLRLLLRR

def trigesimalCrossRectNode_RRRLRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLLRLR ++ trigesimalCrossRects_RLLRLLRRL

def trigesimalCrossRectNode_RRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLLRLL ++ trigesimalCrossRectNode_RRRLRRRR

def trigesimalCrossRectNode_RRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLRRL ++ trigesimalCrossRectNode_RRRLRRR

def trigesimalCrossRectNode_RRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLRL ++ trigesimalCrossRectNode_RRRLRR

def trigesimalCrossRectNode_RRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRLL ++ trigesimalCrossRectNode_RRRLR

def trigesimalCrossRectNode_RRRRLLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLLRRR ++ trigesimalCrossRects_RLLRLRLLL

def trigesimalCrossRectNode_RRRRLLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRLRL ++ trigesimalCrossRects_RLLRLRLRR

def trigesimalCrossRectNode_RRRRLLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRLLR ++ trigesimalCrossRectNode_RRRRLLRR

def trigesimalCrossRectNode_RRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRLLL ++ trigesimalCrossRectNode_RRRRLLR

def trigesimalCrossRectNode_RRRRLRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRRLL ++ trigesimalCrossRects_RLLRLRRLR

def trigesimalCrossRectNode_RRRRLRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRRRR ++ trigesimalCrossRects_RLLRRLLLL

def trigesimalCrossRectNode_RRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRLRRRL ++ trigesimalCrossRectNode_RRRRLRRR

def trigesimalCrossRectNode_RRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRLRL ++ trigesimalCrossRectNode_RRRRLRR

def trigesimalCrossRectNode_RRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRLL ++ trigesimalCrossRectNode_RRRRLR

def trigesimalCrossRectNode_RRRRRLL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRRLLLR ++ trigesimalCrossRects_RLLRRLLRL

def trigesimalCrossRectNode_RRRRRLRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRRLRLL ++ trigesimalCrossRects_RLLRRLRLR

def trigesimalCrossRectNode_RRRRRLR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRRLLRR ++ trigesimalCrossRectNode_RRRRRLRR

def trigesimalCrossRectNode_RRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRectNode_RRRRRLL ++ trigesimalCrossRectNode_RRRRRLR

def trigesimalCrossRectNode_RRRRRRL : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRRLRRL ++ trigesimalCrossRects_RLLRRLRRR

def trigesimalCrossRectNode_RRRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRRRLLR ++ trigesimalCrossRects_RLLRRRLRL

def trigesimalCrossRectNode_RRRRRRR : List (Nat × Nat × Nat × Nat) :=
  trigesimalCrossRects_RLLRRRLLL ++ trigesimalCrossRectNode_RRRRRRRR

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

theorem trigesimalCross_rpacked_ok :
    checkRPackedSound 1295 decicPrimarySepRPacked decicPrimarySepByA = true := by
  decide +kernel

theorem trigesimalCross_symm_cov_ok :
    checkSymmBlocksCover 1968 trigesimalCrossAllSymmBlocks = true := by
  decide +kernel

theorem trigesimalCross_cov_ok :
    checkTileListCovers 1968 trigesimalCrossAllTileRects = true := by
  decide +kernel

end TruthMines.ShannonCapacitySevenCycle
