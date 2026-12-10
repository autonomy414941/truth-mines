import TruthMines.UnitDistanceDensity7D.IntervalChecker

/-!
# Kernel-Checked Global Rational Planar-Hypermetric Certificate Data for `m₁(ℝ⁷) ≤ 1833 / 200000`

Defines `cert7DGlobal : GlobalCert7D` (`B = 9165000000 / 10^12 = 1833 / 200000 = 0.009165`) using
four planar integer hypermetric configurations with rational coordinates. The certificate uses their
18 distinct positive pairwise distances and the unit radius, with `cCos = 0` and tail cutoff
`tTail = 336`. The theorem `cert7DGlobal_valid` verifies
`checkGlobalCert7D cert7DGlobal = true` in the Lean 4 kernel via `decide +kernel`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity7D

def cert7DCuts : List RawPlanarCut := [
  -- pythT(1,17,125/128)
  { arity := 4, coordDen := 3712,
    pts := [(⟨true, 425⟩, ⟨false, 0⟩), (⟨false, 425⟩, ⟨false, 0⟩), (⟨false, 0⟩, ⟨false, 3600⟩), (⟨false, 0⟩, ⟨false, 0⟩)],
    bs := [⟨false, 1⟩, ⟨false, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩],
    weightNum := 4854120817,
    distIdxMat := [[0, 16, 18, 11], [16, 0, 18, 11], [18, 18, 0, 17], [11, 11, 17, 0]] },
  -- chain5(14/256)
  { arity := 5, coordDen := 128,
    pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 7⟩, ⟨false, 0⟩), (⟨false, 14⟩, ⟨false, 0⟩), (⟨false, 21⟩, ⟨false, 0⟩), (⟨false, 28⟩, ⟨false, 0⟩)],
    bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩],
    weightNum := 1066003518,
    distIdxMat := [[0, 5, 10, 13, 15], [5, 0, 5, 10, 13], [10, 5, 0, 5, 10], [13, 10, 5, 0, 5], [15, 13, 10, 5, 0]] },
  -- chain9(7/256)
  { arity := 9, coordDen := 256,
    pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 7⟩, ⟨false, 0⟩), (⟨false, 14⟩, ⟨false, 0⟩), (⟨false, 21⟩, ⟨false, 0⟩), (⟨false, 28⟩, ⟨false, 0⟩), (⟨false, 35⟩, ⟨false, 0⟩), (⟨false, 42⟩, ⟨false, 0⟩), (⟨false, 49⟩, ⟨false, 0⟩), (⟨false, 56⟩, ⟨false, 0⟩)],
    bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩],
    weightNum := 261833481,
    distIdxMat := [[0, 2, 5, 8, 10, 12, 13, 14, 15], [2, 0, 2, 5, 8, 10, 12, 13, 14], [5, 2, 0, 2, 5, 8, 10, 12, 13], [8, 5, 2, 0, 2, 5, 8, 10, 12], [10, 8, 5, 2, 0, 2, 5, 8, 10], [12, 10, 8, 5, 2, 0, 2, 5, 8], [13, 12, 10, 8, 5, 2, 0, 2, 5], [14, 13, 12, 10, 8, 5, 2, 0, 2], [15, 14, 13, 12, 10, 8, 5, 2, 0]] },
  -- chain7(4/256)
  { arity := 7, coordDen := 64,
    pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 1⟩, ⟨false, 0⟩), (⟨false, 2⟩, ⟨false, 0⟩), (⟨false, 3⟩, ⟨false, 0⟩), (⟨false, 4⟩, ⟨false, 0⟩), (⟨false, 5⟩, ⟨false, 0⟩), (⟨false, 6⟩, ⟨false, 0⟩)],
    bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩],
    weightNum := 67179408,
    distIdxMat := [[0, 1, 3, 4, 6, 7, 9], [1, 0, 1, 3, 4, 6, 7], [3, 1, 0, 1, 3, 4, 6], [4, 3, 1, 0, 1, 3, 4], [6, 4, 3, 1, 0, 1, 3], [7, 6, 4, 3, 1, 0, 1], [9, 7, 6, 4, 3, 1, 0]] }
]

def cert7DRadii : List RationalRadius := [
  { rNum := 1, rDen := 64, rHi := 4398046511104, alpha := ⟨false, 806152896⟩ },
  { rNum := 7, rDen := 256, rHi := 7696581394432, alpha := ⟨false, 4189335696⟩ },
  { rNum := 1, rDen := 32, rHi := 8796093022208, alpha := ⟨true, 671794080⟩ },
  { rNum := 3, rDen := 64, rHi := 13194139533312, alpha := ⟨false, 537435264⟩ },
  { rNum := 7, rDen := 128, rHi := 15393162788864, alpha := ⟨false, 4862359410⟩ },
  { rNum := 1, rDen := 16, rHi := 17592186044416, alpha := ⟨true, 403076448⟩ },
  { rNum := 5, rDen := 64, rHi := 21990232555520, alpha := ⟨false, 268717632⟩ },
  { rNum := 21, rDen := 256, rHi := 23089744183296, alpha := ⟨false, 3142001772⟩ },
  { rNum := 3, rDen := 32, rHi := 26388279066624, alpha := ⟨true, 134358816⟩ },
  { rNum := 7, rDen := 64, rHi := 30786325577728, alpha := ⟨true, 9014355918⟩ },
  { rNum := 425, rDen := 3712, rHi := 32227064952055, alpha := ⟨false, 19416483268⟩ },
  { rNum := 35, rDen := 256, rHi := 38482906972160, alpha := ⟨false, 2094667848⟩ },
  { rNum := 21, rDen := 128, rHi := 46179488366592, alpha := ⟨false, 2693013186⟩ },
  { rNum := 49, rDen := 256, rHi := 53876069761024, alpha := ⟨false, 1047333924⟩ },
  { rNum := 7, rDen := 32, rHi := 61572651155456, alpha := ⟨true, 2655673998⟩ },
  { rNum := 425, rDen := 1856, rHi := 64454129904110, alpha := ⟨true, 9708241634⟩ },
  { rNum := 225, rDen := 232, rHi := 272982197240937, alpha := ⟨false, 9708241634⟩ },
  { rNum := 125, rDen := 128, rHi := 274877906944000, alpha := ⟨true, 19416483268⟩ },
  { rNum := 1, rDen := 1, rHi := 281474976710656, alpha := ⟨false, 2306704425564⟩ }
]

def cert7DGlobal : GlobalCert7D where
  bBoundNum := 9165000000
  c7 := ⟨false, 1153352212782⟩
  c5 := ⟨true, 390115551492⟩
  c3 := ⟨false, 232457459527⟩
  z0_2 := 1859999998
  mQuadUb := 322333674160
  errG := 444829183082724
  errL := 5253160172845786
  tTail := 336
  cuts := cert7DCuts
  rads := cert7DRadii

theorem cert7DGlobal_valid : checkGlobalCert7D cert7DGlobal = true := by
  decide +kernel

end TruthMines.UnitDistanceDensity7D
