module

public import TruthMines.Results.UnitDistanceDensity8D.IntervalChecker

/-!
# Rational Planar-Hypermetric Dual Certificate Data for `m₁(ℝ⁸) ≤ 10149 / 2000000`

Exact integer parameters at denominator `W_DEN = 10^12` (`bBoundNum = 5074500000`, so
`B = 10149 / 2000000 = 0.0050745 < 1 / 197`) combining seven exact rational planar hypermetric
cuts (two planar T-shaped Pythagorean configurations `pythT(1, 12, 511/500)` and
`pythT(1, 12, 51/50)`, one six-point shared-leg double-Pythagorean planar configuration
`shared6(1, 25; 1, 12; 41/40)`, and four collinear alternating-weight chains) across `42`
rational radii and asymptotic tail cutoff `sTail = 35` (`tTail = 1225`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

/-- Certified global dual parameters for `m₁(ℝ⁸) ≤ 10149 / 2000000 = 0.0050745`. -/
def cert8DGlobal : GlobalCert8D where
  bBoundNum := 5074500000
  c8 := ⟨false, 1166710922949⟩
  c6 := ⟨true, 503504955164⟩
  c4 := ⟨false, 335319776726⟩
  z0_2 := 50464632
  mQuadUb := 315278279889
  errG := 135495907617650
  errL := 1515095088011760
  sTail := 35
  cuts := [
    { -- pythT(1,12,511/500)
      arity := 4
      coordDen := 72500
      pts := [(⟨true, 12264⟩, ⟨false, 0⟩), (⟨false, 12264⟩, ⟨false, 0⟩), (⟨false, 0⟩, ⟨false, 73073⟩), (⟨false, 0⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨false, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩]
      weightNum := 1518716791
      distIdxMat := [
        [0, 32, 40, 20],
        [32, 0, 40, 20],
        [40, 40, 0, 37],
        [20, 20, 37, 0]
      ]
    },
    { -- pythT(1,12,51/50)
      arity := 4
      coordDen := 7250
      pts := [(⟨true, 1224⟩, ⟨false, 0⟩), (⟨false, 1224⟩, ⟨false, 0⟩), (⟨false, 0⟩, ⟨false, 7293⟩), (⟨false, 0⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨false, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩]
      weightNum := 1381672747
      distIdxMat := [
        [0, 31, 38, 19],
        [31, 0, 38, 19],
        [38, 38, 0, 36],
        [19, 19, 36, 0]
      ]
    },
    { -- shared6(1,25;1,12;41/40)
      arity := 6
      coordDen := 137720
      pts := [(⟨true, 23616⟩, ⟨false, 0⟩), (⟨true, 11275⟩, ⟨false, 0⟩), (⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 11275⟩, ⟨false, 0⟩), (⟨false, 23616⟩, ⟨false, 0⟩), (⟨false, 0⟩, ⟨false, 140712⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨false, 1⟩]
      weightNum := 696045250
      distIdxMat := [
        [0, 12, 21, 26, 33, 42],
        [12, 0, 10, 18, 26, 41],
        [21, 10, 0, 10, 21, 39],
        [26, 18, 10, 0, 12, 41],
        [33, 26, 21, 12, 0, 42],
        [42, 41, 39, 41, 42, 0]
      ]
    },
    { -- chain9(5/128)
      arity := 9
      coordDen := 128
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 5⟩, ⟨false, 0⟩), (⟨false, 10⟩, ⟨false, 0⟩), (⟨false, 15⟩, ⟨false, 0⟩), (⟨false, 20⟩, ⟨false, 0⟩), (⟨false, 25⟩, ⟨false, 0⟩), (⟨false, 30⟩, ⟨false, 0⟩), (⟨false, 35⟩, ⟨false, 0⟩), (⟨false, 40⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 107135585
      distIdxMat := [
        [0, 6, 9, 14, 17, 23, 25, 28, 30],
        [6, 0, 6, 9, 14, 17, 23, 25, 28],
        [9, 6, 0, 6, 9, 14, 17, 23, 25],
        [14, 9, 6, 0, 6, 9, 14, 17, 23],
        [17, 14, 9, 6, 0, 6, 9, 14, 17],
        [23, 17, 14, 9, 6, 0, 6, 9, 14],
        [25, 23, 17, 14, 9, 6, 0, 6, 9],
        [28, 25, 23, 17, 14, 9, 6, 0, 6],
        [30, 28, 25, 23, 17, 14, 9, 6, 0]
      ]
    },
    { -- chain9(5/256)
      arity := 9
      coordDen := 256
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 5⟩, ⟨false, 0⟩), (⟨false, 10⟩, ⟨false, 0⟩), (⟨false, 15⟩, ⟨false, 0⟩), (⟨false, 20⟩, ⟨false, 0⟩), (⟨false, 25⟩, ⟨false, 0⟩), (⟨false, 30⟩, ⟨false, 0⟩), (⟨false, 35⟩, ⟨false, 0⟩), (⟨false, 40⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 43619868
      distIdxMat := [
        [0, 3, 6, 8, 9, 13, 14, 16, 17],
        [3, 0, 3, 6, 8, 9, 13, 14, 16],
        [6, 3, 0, 3, 6, 8, 9, 13, 14],
        [8, 6, 3, 0, 3, 6, 8, 9, 13],
        [9, 8, 6, 3, 0, 3, 6, 8, 9],
        [13, 9, 8, 6, 3, 0, 3, 6, 8],
        [14, 13, 9, 8, 6, 3, 0, 3, 6],
        [16, 14, 13, 9, 8, 6, 3, 0, 3],
        [17, 16, 14, 13, 9, 8, 6, 3, 0]
      ]
    },
    { -- chain9(11/256)
      arity := 9
      coordDen := 256
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 11⟩, ⟨false, 0⟩), (⟨false, 22⟩, ⟨false, 0⟩), (⟨false, 33⟩, ⟨false, 0⟩), (⟨false, 44⟩, ⟨false, 0⟩), (⟨false, 55⟩, ⟨false, 0⟩), (⟨false, 66⟩, ⟨false, 0⟩), (⟨false, 77⟩, ⟨false, 0⟩), (⟨false, 88⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 22886496
      distIdxMat := [
        [0, 7, 11, 15, 22, 24, 27, 29, 34],
        [7, 0, 7, 11, 15, 22, 24, 27, 29],
        [11, 7, 0, 7, 11, 15, 22, 24, 27],
        [15, 11, 7, 0, 7, 11, 15, 22, 24],
        [22, 15, 11, 7, 0, 7, 11, 15, 22],
        [24, 22, 15, 11, 7, 0, 7, 11, 15],
        [27, 24, 22, 15, 11, 7, 0, 7, 11],
        [29, 27, 24, 22, 15, 11, 7, 0, 7],
        [34, 29, 27, 24, 22, 15, 11, 7, 0]
      ]
    },
    { -- chain5(1/128)
      arity := 5
      coordDen := 128
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 1⟩, ⟨false, 0⟩), (⟨false, 2⟩, ⟨false, 0⟩), (⟨false, 3⟩, ⟨false, 0⟩), (⟨false, 4⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 31109925
      distIdxMat := [
        [0, 1, 2, 4, 5],
        [1, 0, 1, 2, 4],
        [2, 1, 0, 1, 2],
        [4, 2, 1, 0, 1],
        [5, 4, 2, 1, 0]
      ]
    }
  ]
  rads := [
    ⟨1, 128, 2199023255552, ⟨false, 248879400⟩⟩,
    ⟨1, 64, 4398046511104, ⟨true, 186659550⟩⟩,
    ⟨5, 256, 5497558138880, ⟨false, 697917888⟩⟩,
    ⟨3, 128, 6597069766656, ⟨false, 124439700⟩⟩,
    ⟨1, 32, 8796093022208, ⟨true, 62219850⟩⟩,
    ⟨5, 128, 10995116277760, ⟨false, 1103491208⟩⟩,
    ⟨11, 256, 12094627905536, ⟨false, 366183936⟩⟩,
    ⟨15, 256, 16492674416640, ⟨false, 523438416⟩⟩,
    ⟨5, 64, 21990232555520, ⟨true, 1936096870⟩⟩,
    ⟨205, 2504, 23044077566167, ⟨false, 2784181000⟩⟩,
    ⟨11, 128, 24189255811072, ⟨true, 320410944⟩⟩,
    ⟨12341, 137720, 25222790354241, ⟨false, 2784181000⟩⟩,
    ⟨25, 256, 27487790694400, ⟨false, 348958944⟩⟩,
    ⟨15, 128, 32985348833280, ⟨false, 1023907812⟩⟩,
    ⟨33, 256, 36283883716608, ⟨false, 274637952⟩⟩,
    ⟨35, 256, 38482906972160, ⟨false, 174479472⟩⟩,
    ⟨5, 32, 43980465111040, ⟨true, 1158595586⟩⟩,
    ⟨205, 1252, 46088155132335, ⟨true, 1392090500⟩⟩,
    ⟨612, 3625, 47520740895702, ⟨false, 5526690988⟩⟩,
    ⟨3066, 18125, 47613918819027, ⟨false, 6074867164⟩⟩,
    ⟨2952, 17215, 48266867920409, ⟨true, 2784181000⟩⟩,
    ⟨11, 64, 48378511622144, ⟨true, 228864960⟩⟩,
    ⟨25, 128, 54975581388800, ⟨false, 857084680⟩⟩,
    ⟨55, 256, 60473139527680, ⟨false, 183091968⟩⟩,
    ⟨15, 64, 65970697666560, ⟨true, 642813510⟩⟩,
    ⟨34891, 137720, 71310945486577, ⟨false, 2784181000⟩⟩,
    ⟨33, 128, 72567767433216, ⟨true, 137318976⟩⟩,
    ⟨35, 128, 76965813944320, ⟨false, 428542340⟩⟩,
    ⟨77, 256, 84662395338752, ⟨false, 91545984⟩⟩,
    ⟨5, 16, 87960930222080, ⟨true, 214271170⟩⟩,
    ⟨1224, 3625, 95041481791404, ⟨true, 2763345494⟩⟩,
    ⟨6132, 18125, 95227837638054, ⟨true, 3037433582⟩⟩,
    ⟨5904, 17215, 96533735840819, ⟨true, 1392090500⟩⟩,
    ⟨11, 32, 96757023244288, ⟨true, 45772992⟩⟩,
    ⟨1, 1, 281474976710656, ⟨false, 2333421845898⟩⟩,
    ⟨7293, 7250, 283144414503560, ⟨false, 2763345494⟩⟩,
    ⟨73073, 72500, 283699599630038, ⟨false, 3037433582⟩⟩,
    ⟨51, 50, 287104476244869, ⟨true, 5526690988⟩⟩,
    ⟨1599, 1565, 287590088025775, ⟨true, 1392090500⟩⟩,
    ⟨511, 500, 287667426198290, ⟨true, 6074867164⟩⟩,
    ⟨41, 40, 288511851128422, ⟨false, 2784181000⟩⟩,
    ⟨3567, 3443, 291612327019143, ⟨true, 2784181000⟩⟩
  ]

/-- Kernel-verified global certificate check (`checkGlobalCert8D cert8DGlobal = true`). -/
theorem cert8DGlobal_valid : checkGlobalCert8D cert8DGlobal = true := by
  decide +kernel


theorem checkBandChain8D_append (cert : GlobalCert8D) (cur mid targetEnd : Nat)
    (hs1 hs2 : List Nat)
    (h1 : checkBandChain8D cert cur mid hs1 = true)
    (h2 : checkBandChain8D cert mid targetEnd hs2 = true) :
    checkBandChain8D cert cur targetEnd (hs1 ++ hs2) = true := by
  induction hs1 generalizing cur with
  | nil =>
    have hcm : cur = mid := Nat.beq_eq.mp h1
    subst hcm
    exact h2
  | cons h hs ih =>
    simp only [List.cons_append, checkBandChain8D, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih (Nat.add cur (Nat.mul 2 h)) h1.2⟩

end TruthMines.Results.UnitDistanceDensity8D
