import TruthMines.UnitDistanceDensity11D.IntervalChecker

/-!
# Rational Planar-Hypermetric Dual Certificate Data for `m₁(ℝ¹¹) ≤ 3333 / 5000000`

Exact integer parameters at denominator `W_DEN = 10^12` (`bBoundNum = 666600000`, so
`B = 3333 / 5000000 = 0.0006666 < 1 / 1500`) combining six exact rational planar hypermetric
cuts (two planar T-shaped Pythagorean configurations `pythT(1, 24, 124/128)` and
`pythT(1, 25, 130/128)` together with four collinear alternating-weight chains) across `22`
rational radii and asymptotic tail cutoff `tTail = 1008`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity11D

/-- Certified global dual parameters for `m₁(ℝ¹¹) ≤ 3333 / 5000000 = 0.0006666`. -/
def cert11DGlobal : GlobalCert11D where
  bBoundNum := 666600000
  c11 := ⟨false, 1254534239028⟩
  c9 := ⟨true, 1234824784862⟩
  c7 := ⟨false, 1114423566885⟩
  c5 := ⟨true, 171109488888⟩
  c3 := ⟨false, 36625954672⟩
  z0_2 := 85542574
  mQuadUb := 456969720881
  mDecayC2 := 715049715106270
  errG := 462872306849324
  errL := 7912736705376072
  tTail := 1008
  cuts := [
    { -- pythT(1,24,124/128)
      arity := 4
      coordDen := 18464
      pts := [(⟨true, 1488⟩, ⟨false, 0⟩), (⟨false, 1488⟩, ⟨false, 0⟩), (⟨false, 0⟩, ⟨false, 17825⟩), (⟨false, 0⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨false, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩]
      weightNum := 209666958
      distIdxMat := [
        [0, 16, 19, 10],
        [16, 0, 19, 10],
        [19, 19, 0, 18],
        [10, 10, 18, 0]
      ]
    },
    { -- pythT(1,25,130/128)
      arity := 4
      coordDen := 20032
      pts := [(⟨true, 1625⟩, ⟨false, 0⟩), (⟨false, 1625⟩, ⟨false, 0⟩), (⟨false, 0⟩, ⟨false, 20280⟩), (⟨false, 0⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨false, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩]
      weightNum := 103419877
      distIdxMat := [
        [0, 17, 22, 11],
        [17, 0, 22, 11],
        [22, 22, 0, 21],
        [11, 11, 21, 0]
      ]
    },
    { -- chain5(10/256)
      arity := 5
      coordDen := 128
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 5⟩, ⟨false, 0⟩), (⟨false, 10⟩, ⟨false, 0⟩), (⟨false, 15⟩, ⟨false, 0⟩), (⟨false, 20⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 90202224
      distIdxMat := [
        [0, 7, 9, 13, 15],
        [7, 0, 7, 9, 13],
        [9, 7, 0, 7, 9],
        [13, 9, 7, 0, 7],
        [15, 13, 9, 7, 0]
      ]
    },
    { -- chain9(5/256)
      arity := 9
      coordDen := 256
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 5⟩, ⟨false, 0⟩), (⟨false, 10⟩, ⟨false, 0⟩), (⟨false, 15⟩, ⟨false, 0⟩), (⟨false, 20⟩, ⟨false, 0⟩), (⟨false, 25⟩, ⟨false, 0⟩), (⟨false, 30⟩, ⟨false, 0⟩), (⟨false, 35⟩, ⟨false, 0⟩), (⟨false, 40⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 18158037
      distIdxMat := [
        [0, 4, 7, 8, 9, 12, 13, 14, 15],
        [4, 0, 4, 7, 8, 9, 12, 13, 14],
        [7, 4, 0, 4, 7, 8, 9, 12, 13],
        [8, 7, 4, 0, 4, 7, 8, 9, 12],
        [9, 8, 7, 4, 0, 4, 7, 8, 9],
        [12, 9, 8, 7, 4, 0, 4, 7, 8],
        [13, 12, 9, 8, 7, 4, 0, 4, 7],
        [14, 13, 12, 9, 8, 7, 4, 0, 4],
        [15, 14, 13, 12, 9, 8, 7, 4, 0]
      ]
    },
    { -- chain3(3/256)
      arity := 3
      coordDen := 256
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 3⟩, ⟨false, 0⟩), (⟨false, 6⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 34692500
      distIdxMat := [
        [0, 2, 5],
        [2, 0, 2],
        [5, 2, 0]
      ]
    },
    { -- chain5(2/256)
      arity := 5
      coordDen := 128
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 1⟩, ⟨false, 0⟩), (⟨false, 2⟩, ⟨false, 0⟩), (⟨false, 3⟩, ⟨false, 0⟩), (⟨false, 4⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 11506391
      distIdxMat := [
        [0, 1, 3, 5, 6],
        [1, 0, 1, 3, 5],
        [3, 1, 0, 1, 3],
        [5, 3, 1, 0, 1],
        [6, 5, 3, 1, 0]
      ]
    }
  ]
  rads := [
    ⟨1, 128, 2199023255552, ⟨false, 92051128⟩⟩,
    ⟨3, 256, 3298534883328, ⟨false, 138770000⟩⟩,
    ⟨1, 64, 4398046511104, ⟨true, 69038346⟩⟩,
    ⟨5, 256, 5497558138880, ⟨false, 290528592⟩⟩,
    ⟨3, 128, 6597069766656, ⟨true, 23359436⟩⟩,
    ⟨1, 32, 8796093022208, ⟨true, 23012782⟩⟩,
    ⟨5, 128, 10995116277760, ⟨false, 467405274⟩⟩,
    ⟨15, 256, 16492674416640, ⟨false, 217896444⟩⟩,
    ⟨5, 64, 21990232555520, ⟨true, 722793714⟩⟩,
    ⟨93, 1154, 22683858608397, ⟨false, 838667832⟩⟩,
    ⟨1625, 20032, 22833308564038, ⟨false, 413679508⟩⟩,
    ⟨25, 256, 27487790694400, ⟨false, 145264296⟩⟩,
    ⟨15, 128, 32985348833280, ⟨false, 251860674⟩⟩,
    ⟨35, 256, 38482906972160, ⟨false, 72632148⟩⟩,
    ⟨5, 32, 43980465111040, ⟨true, 216720522⟩⟩,
    ⟨93, 577, 45367717216795, ⟨true, 419333916⟩⟩,
    ⟨1625, 10016, 45666617128076, ⟨true, 206839754⟩⟩,
    ⟨17825, 18464, 271733722913098, ⟨false, 419333916⟩⟩,
    ⟨31, 32, 272678883688448, ⟨true, 838667832⟩⟩,
    ⟨1, 1, 281474976710656, ⟨false, 2509068478056⟩⟩,
    ⟨2535, 2504, 284959690879198, ⟨false, 206839754⟩⟩,
    ⟨65, 64, 285873023221760, ⟨true, 413679508⟩⟩
  ]

/-- Kernel-verified global certificate check (`checkGlobalCert11D cert11DGlobal = true`). -/
theorem cert11DGlobal_valid : checkGlobalCert11D cert11DGlobal = true := by
  decide +kernel

end TruthMines.UnitDistanceDensity11D
