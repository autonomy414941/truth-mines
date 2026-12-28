module

public import TruthMines.Results.UnitDistanceDensity6D.IntervalChecker

/-!
# Rational Planar-Hypermetric Dual Certificate Data for `m₁(ℝ⁶) ≤ 911 / 50000`

Exact integer parameters at denominator `W_DEN = 10^12` (`bBoundNum = 18220000000`, so
`B = 911 / 50000 = 0.01822 < 1 / 54`) combining nine exact rational planar hypermetric
cuts (the planar T-shaped Pythagorean configuration `pythT(1, 18, 101/100)` together with
eight short dyadic alternating-weight collinear chains) across `21` rational radii and
asymptotic tail cutoff `sTail = 32` (`tTail = 1024`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity6D

/-- Certified global dual parameters for `m₁(ℝ⁶) ≤ 911 / 50000 = 0.01822`. -/
def cert6DGlobal : GlobalCert6D where
  bBoundNum := 18220000000
  c6 := ⟨false, 1117188486521⟩
  c4 := ⟨true, 131824473236⟩
  cJ2 := ⟨true, 130486291968⟩
  zZeroScaled := 8617900388
  mQuadUb := 253681246331
  errG := 149947746002780
  errL := 54755384187186480
  sTail := 32
  cuts := [
    { -- pythT(1,18,101/100)
      arity := 4
      coordDen := 32500
      pts := [(⟨true, 3636⟩, ⟨false, 0⟩), (⟨false, 3636⟩, ⟨false, 0⟩), (⟨false, 0⟩, ⟨false, 32623⟩), (⟨false, 0⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨false, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩]
      weightNum := 3565816235
      distIdxMat := [
        [0, 18, 21, 12],
        [18, 0, 21, 12],
        [21, 21, 0, 20],
        [12, 12, 20, 0]
      ]
    },
    { -- chain3(1/32)
      arity := 3
      coordDen := 32
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 1⟩, ⟨false, 0⟩), (⟨false, 2⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 1924471533
      distIdxMat := [
        [0, 4, 7],
        [4, 0, 4],
        [7, 4, 0]
      ]
    },
    { -- chain3(1/64)
      arity := 3
      coordDen := 64
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 1⟩, ⟨false, 0⟩), (⟨false, 2⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 1979046795
      distIdxMat := [
        [0, 2, 4],
        [2, 0, 2],
        [4, 2, 0]
      ]
    },
    { -- chain5(7/128)
      arity := 5
      coordDen := 128
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 7⟩, ⟨false, 0⟩), (⟨false, 14⟩, ⟨false, 0⟩), (⟨false, 21⟩, ⟨false, 0⟩), (⟨false, 28⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 1458943871
      distIdxMat := [
        [0, 6, 11, 15, 17],
        [6, 0, 6, 11, 15],
        [11, 6, 0, 6, 11],
        [15, 11, 6, 0, 6],
        [17, 15, 11, 6, 0]
      ]
    },
    { -- chain3(1/128)
      arity := 3
      coordDen := 128
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 1⟩, ⟨false, 0⟩), (⟨false, 2⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 1348494634
      distIdxMat := [
        [0, 1, 2],
        [1, 0, 1],
        [2, 1, 0]
      ]
    },
    { -- chain3(5/64)
      arity := 3
      coordDen := 64
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 5⟩, ⟨false, 0⟩), (⟨false, 10⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 1386685319
      distIdxMat := [
        [0, 9, 14],
        [9, 0, 9],
        [14, 9, 0]
      ]
    },
    { -- chain3(7/64)
      arity := 3
      coordDen := 64
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 7⟩, ⟨false, 0⟩), (⟨false, 14⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 0
      distIdxMat := [
        [0, 11, 17],
        [11, 0, 11],
        [17, 11, 0]
      ]
    },
    { -- chain5(3/128)
      arity := 5
      coordDen := 128
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 3⟩, ⟨false, 0⟩), (⟨false, 6⟩, ⟨false, 0⟩), (⟨false, 9⟩, ⟨false, 0⟩), (⟨false, 12⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 123883674
      distIdxMat := [
        [0, 3, 5, 8, 10],
        [3, 0, 3, 5, 8],
        [5, 3, 0, 3, 5],
        [8, 5, 3, 0, 3],
        [10, 8, 5, 3, 0]
      ]
    },
    { -- chain7(1/32)
      arity := 7
      coordDen := 32
      pts := [(⟨false, 0⟩, ⟨false, 0⟩), (⟨false, 1⟩, ⟨false, 0⟩), (⟨false, 2⟩, ⟨false, 0⟩), (⟨false, 3⟩, ⟨false, 0⟩), (⟨false, 4⟩, ⟨false, 0⟩), (⟨false, 5⟩, ⟨false, 0⟩), (⟨false, 6⟩, ⟨false, 0⟩)]
      bs := [⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩, ⟨true, 1⟩, ⟨false, 1⟩]
      weightNum := 180293400
      distIdxMat := [
        [0, 4, 7, 10, 13, 14, 16],
        [4, 0, 4, 7, 10, 13, 14],
        [7, 4, 0, 4, 7, 10, 13],
        [10, 7, 4, 0, 4, 7, 10],
        [13, 10, 7, 4, 0, 4, 7],
        [14, 13, 10, 7, 4, 0, 4],
        [16, 14, 13, 10, 7, 4, 0]
      ]
    }
  ]
  rads := [
    ⟨1, 128, 2199023255552, ⟨false, 5393978536⟩⟩,
    ⟨1, 64, 4398046511104, ⟨false, 5219197912⟩⟩,
    ⟨3, 128, 6597069766656, ⟨false, 991069392⟩⟩,
    ⟨1, 32, 8796093022208, ⟨false, 5903313342⟩⟩,
    ⟨3, 64, 13194139533312, ⟨true, 743302044⟩⟩,
    ⟨7, 128, 15393162788864, ⟨false, 11671550968⟩⟩,
    ⟨1, 16, 17592186044416, ⟨true, 5651877066⟩⟩,
    ⟨9, 128, 19791209299968, ⟨false, 495534696⟩⟩,
    ⟨5, 64, 21990232555520, ⟨false, 5546741276⟩⟩,
    ⟨3, 32, 26388279066624, ⟨false, 1194579852⟩⟩,
    ⟨7, 64, 30786325577728, ⟨true, 8753663226⟩⟩,
    ⟨909, 8125, 31490554317536, ⟨false, 14263264940⟩⟩,
    ⟨1, 8, 35184372088832, ⟨true, 1081760400⟩⟩,
    ⟨5, 32, 43980465111040, ⟨true, 2052197038⟩⟩,
    ⟨21, 128, 46179488366592, ⟨false, 5835775484⟩⟩,
    ⟨3, 16, 52776558133248, ⟨true, 360586800⟩⟩,
    ⟨7, 32, 61572651155456, ⟨true, 2917887742⟩⟩,
    ⟨1818, 8125, 62981108635073, ⟨true, 7131632470⟩⟩,
    ⟨1, 1, 281474976710656, ⟨false, 2234376973042⟩⟩,
    ⟨32623, 32500, 282540251237899, ⟨false, 7131632470⟩⟩,
    ⟨101, 100, 284289726477762, ⟨true, 14263264940⟩⟩
  ]

/-- Kernel-verified global certificate check (`checkGlobalCert6D cert6DGlobal = true`). -/
theorem cert6DGlobal_valid : checkGlobalCert6D cert6DGlobal = true := by
  decide +kernel

theorem checkBandChain6D_append (cert : GlobalCert6D) (cur mid targetEnd : Nat)
    (hsFirst hsSecond : List Nat)
    (hFirst : checkBandChain6D cert cur mid hsFirst = true)
    (hSecond : checkBandChain6D cert mid targetEnd hsSecond = true) :
    checkBandChain6D cert cur targetEnd (hsFirst ++ hsSecond) = true := by
  induction hsFirst generalizing cur with
  | nil =>
    have hcm : cur = mid := Nat.beq_eq.mp hFirst
    subst hcm
    exact hSecond
  | cons h hs ih =>
    simp only [List.cons_append, checkBandChain6D, Bool.and_eq_true] at hFirst ⊢
    exact ⟨hFirst.1, ih (Nat.add cur (Nat.mul 2 h)) hFirst.2⟩

end TruthMines.UnitDistanceDensity6D
